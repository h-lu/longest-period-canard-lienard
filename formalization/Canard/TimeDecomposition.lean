module

public import Canard.CappedDensity

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

def spent (slow : ℝ → ℝ) (width : ℝ) (sample : Sample) (time : ℝ) :=
  let speed := sample.bias - slow (abscissa sample.path time)
  capped width speed * (sample.eps * speed)

def subtotal (slow : ℝ → ℝ) (width : ℝ) (sample : Sample) :=
  part slow width sample.bias sample.leftGraph sample.bottom (altitude sample.path sample.west) +
  part slow width sample.bias sample.leftGraph (altitude sample.path sample.west) sample.top -
  part slow width sample.bias sample.rightGraph sample.bottom sample.top

variable {fast slow graph : ℝ → ℝ} {fold height lower upper center size low high width start stop : ℝ}
  {sample : Sample} {along : Filter Sample}

namespace Valid
variable (valid : Valid fast slow lower upper sample)
include valid

theorem spent_continuous (positive : 0 < width) (cont : Continuous slow) : Continuous (spent slow width sample) := by
  have horiz : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
  have speed := (continuous_const (y := sample.bias)).sub (cont.comp horiz)
  exact ((capped_continuous positive).comp speed).mul (continuous_const.mul speed)

theorem leg_time (positive : 0 < width) (cont : Continuous slow)
    (regular : ContinuousOn graph (Icc sample.bottom sample.top))
    (back : ∀ time ∈ uIcc start stop, graph (altitude sample.path time) = abscissa sample.path time) :
    (∫ time in start..stop, spent slow width sample time) =
      part slow width sample.bias graph (altitude sample.path start) (altitude sample.path stop) := by
  let rate := fun time => sample.eps * (sample.bias - slow (abscissa sample.path time))
  have horiz : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
  have smooth : Continuous rate := continuous_const.mul (continuous_const.sub (cont.comp horiz))
  have change (time : ℝ) (_ : time ∈ uIcc start stop) : HasDerivAt (altitude sample.path) (rate time) time :=
    valid.turns.sol.vertical time
  have covered : altitude sample.path '' uIcc start stop ⊆ Icc sample.bottom sample.top := by
    rintro _ ⟨point, _, rfl⟩
    exact valid.turns.levels _
  have subst := intervalIntegral.integral_comp_mul_deriv' change smooth.continuousOn
    ((fee_continuous positive cont regular sample.bias).mono covered)
  refine (intervalIntegral.integral_congr ?_).trans subst
  intro time mem
  simp only [spent, fee, Function.comp_apply, back time mem, rate]

theorem decomposition (positive : 0 < width) (cont : Continuous slow) :
    (∫ time in (0 : ℝ)..sample.duration, spent slow width sample time) = subtotal slow width sample := by
  have reg := (valid.spent_continuous positive cont).intervalIntegrable (μ := volume)
  have first : ∀ time ∈ uIcc 0 sample.west, sample.leftGraph (altitude sample.path time) = abscissa sample.path time := by
    intro time mem
    rw [Sample.leftGraph, valid.left_direct (uIcc_subset_Icc (left_mem_Icc.mpr valid.turns.inside.1.le)
      (Ioo_subset_Icc_self valid.turns.outward.inside) mem)]
  have second : ∀ time ∈ uIcc sample.west sample.peak,
      sample.leftGraph (altitude sample.path time) = abscissa sample.path time := by
    intro time mem
    rw [Sample.leftGraph, valid.left_direct (uIcc_subset_Icc (Ioo_subset_Icc_self valid.turns.outward.inside)
      (right_mem_Icc.mpr valid.turns.inside.1.le) mem)]
  have third : ∀ time ∈ uIcc sample.peak sample.duration,
      sample.rightGraph (altitude sample.path time) = abscissa sample.path time := by
    rw [uIcc_of_le valid.turns.inside.2.le]
    intro time mem
    rw [Sample.rightGraph, valid.right_direct mem]
  rw [← intervalIntegral.integral_add_adjacent_intervals (reg 0 sample.peak) (reg sample.peak sample.duration),
    ← intervalIntegral.integral_add_adjacent_intervals (reg 0 sample.west) (reg sample.west sample.peak),
    valid.leg_time positive cont valid.left_continuous first, valid.leg_time positive cont valid.left_continuous second,
    valid.leg_time positive cont valid.right_continuous third, valid.turns.bottom]
  unfold subtotal part Sample.bottom Sample.top
  rw [intervalIntegral.integral_symm (altitude sample.path 0) (altitude sample.path sample.peak), sub_eq_add_neg]

theorem spending_gap (positive : 0 < width)
    (cage : Cage fast slow sample.eps sample.bias sample.center size low high sample.path) (time : ℝ) :
    sample.eps - spent slow width sample time ∈
      Icc 0 (stripWeight sample.eps sample.center (width / low) (abscissa sample.path time)) := by
  let pos := abscissa sample.path time
  let speed := sample.bias - slow pos
  have paid : spent slow width sample time = sample.eps * (capped width speed * speed) := by
    unfold spent speed pos; ring
  rw [paid]
  obtain ⟨nonneg, le⟩ := capped_product positive speed
  have eps := valid.turns.positive
  refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right eps.le le), ?_⟩
  by_cases here : |pos - sample.center| ≤ width / low
  · rw [stripWeight, indicator_of_mem (show pos ∈ {point : ℝ | |point - sample.center| ≤ width / low} from here)]
    exact sub_le_self _ (mul_nonneg eps.le nonneg)
  have highSpeed : width < |speed| := by
    have lt := (div_lt_iff₀ cage.positive).mp (not_le.mp here)
    have lo := (cage.chord _ (cage.stay time).1).1
    unfold speed
    rw [abs_sub_comm, ← valid.turns.root, ← chord_mul, abs_mul, abs_of_pos (cage.positive.trans_le lo)]
    exact lt.trans_le (mul_le_mul_of_nonneg_left lo (abs_nonneg _))
  rw [stripWeight, indicator_of_notMem (show pos ∉ {point : ℝ | |point - sample.center| ≤ width / low} from here),
    capped_eq positive highSpeed.le, inv_mul_cancel₀ (abs_pos.mp (positive.trans highSpeed)), mul_one, sub_self]

end Valid
end LongestPeriod.Competitor

module

public import Canard.BoundedTest

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def priceMarginal (slow : ℝ → ℝ) (fold delta bias : ℝ) (_level coord : ℝ) :=
  deriv (density slow bias) (fold + delta * coord)

def priceBend (slow : ℝ → ℝ) (point : Sample) := deriv (deriv (density slow point.1.1)) point.2

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta small large : ℝ}
  {deltas biases bases caps : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem FoldBox.marginal_weight (box : FoldBox fast slow fold delta bias cap)
    (control : H2 slow fold lower upper) : StripWeight cap (priceMarginal slow fold delta bias) := by
  intro point mem
  have good := (box.drift _ (abs_le.mpr mem.2)).1
  have reg := partial_smooth (func := fun pair : Plane => density slow pair.1)
    (price_smooth (point := ((bias, 0), fold + delta * point.2)) control
      ((by norm_num : (0 : ℝ) < 1/2).trans_le good))
  exact reg.comp point (f := fun pair : Plane => ((bias, 0), fold + delta * pair.2)) (by fun_prop)

theorem priceBend_regular (control : H2 slow fold lower upper) : RegularTest slow (priceBend slow) := by
  intro point good
  exact (partial_smooth (func := fun pair : Plane => deriv (density slow pair.1))
    (partial_smooth (func := fun pair : Plane => density slow pair.1) (price_smooth control good))).continuousAt

theorem Crossing.cost_second (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (valid : base ∈ Ioo 0 cap) :
    HasDerivAt (deriv (entranceCost fast slow fold delta bias cap))
      (-(delta ^ 3) * responseIntegral fast slow fold delta bias cap base
        (responseChange fast slow fold delta bias cap base path (priceMarginal slow fold delta bias)) (-cap) 0) base := by
  have order := neg_nonpos.mpr box.nonneg
  have step := arc.response_diff box shape control valid (box.marginal_weight control)
    (left_mem_Icc.mpr order) (right_mem_Icc.mpr order)
  apply (step.const_mul (-(delta ^ 3))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label here
  exact ((shot_spec shape control box (Ioo_subset_Icc_self here)).cost_diff box shape control here).deriv

theorem Escape.start_limit (escape : Escape along deltas biases caps bases) (units : Normalized fast slow fold) :
    Tendsto (fun idx => startRate slow fold (deltas idx) (biases idx) (bases idx) / √(bases idx)) along (𝓝 0) := by
  have first := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop escape.recedes
  have last := (escape.rate_negligible units).mul_const (√2)
  rw [zero_mul] at last
  have result := (first.div_atTop (Real.tendsto_sqrt_atTop.comp escape.recedes)).add last
  rw [zero_add] at result
  apply result.congr
  intro idx
  simp only [startRate, Function.comp_apply, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), add_div]
  rw [mul_comm (√2), ← div_div, div_mul_cancel₀ _ (by positivity : √(2 : ℝ) ≠ 0)]

theorem VariationBounds.uniform_peak (bounds : VariationBounds fast slow fold delta bias cap base small large path)
    (positive : 0 < base) (low : 0 < small) (level : ℝ) (mem : level ∈ Icc (-cap) 0) :
    0 < sensitivity fast slow fold delta bias cap base level ∧
    |sensitivity fast slow fold delta bias cap base level / base| ≤ 2 * Real.exp (4 * small) := by
  obtain ⟨pos, short⟩ := bounds.peak _ (depth_mem_of_level mem)
  rw [neg_neg] at pos short
  refine ⟨pos, ?_⟩
  rw [abs_of_pos (div_pos pos positive), div_le_iff₀ positive]
  refine short.trans ((mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans_eq (by ring))
  exact neg_nonpos.mpr (mul_nonneg (half_pos low).le (abs_nonneg _))

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include entrance shape control

theorem slope_test (units : Normalized fast slow fold) : TestWeight along bases caps
    (fun idx => slopeBend fast slow fold (deltas idx) (biases idx) (paths idx)) 1 := by
  have result := entrance.physical_test shape control units (curvature_regular shape control)
  rw [curvature_fold shape control units] at result
  apply result.congr
  filter_upwards [entrance.escape.positive] with idx pos
  exact (funext (slopeBend_eq shape pos slow (paths idx) (biases idx))).symm

theorem peak_bound : BoundedTest along caps
    (fun idx level => sensitivity fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) level / bases idx) := by
  obtain ⟨small, low, large, _, event⟩ := entrance.variation shape control
  refine ⟨?_, ⟨2 * Real.exp (4 * small), by positivity, ?_⟩⟩
  · filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior] with idx arc box valid
    exact (arc.sensitivity_continuous box shape control valid).div_const _
  · filter_upwards [event, entrance.escape.interior] with idx bounds valid
    exact fun _ mem => (bounds.uniform_peak valid.1 low _ mem).2

theorem bend_bound (units : Normalized fast slow fold) : BoundedTest along caps
    (fun idx level => accumulatedBend fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) (paths idx)
      level / √(bases idx)) := by
  obtain ⟨small, low, large, _, event⟩ := entrance.variation shape control
  have test := entrance.slope_test shape control units
  obtain ⟨size, pos, bound⟩ := test.bounded
  refine ⟨?_, ⟨size * (8 * Real.exp (4 * small) / small), by positivity, ?_⟩⟩
  · filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior] with idx arc box valid
    exact (arc.bend_regular box shape control valid).div_const _
  · filter_upwards [event, entrance.escape.interior, entrance.boxes, test.regular, bound]
      with idx bounds valid box reg short
    intro level mem
    have start : -(bases idx) ∈ Icc (-(caps idx)) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
    have root := Real.sqrt_pos_of_pos valid.1
    rw [abs_div, abs_of_pos root, div_le_iff₀ root, mul_assoc size]
    exact (partial_mass start mem (bounds.arc.sensitivity_continuous box shape control valid) reg
      (fun _ here => (bounds.uniform_peak valid.1 low _ here).1.le) short).trans
      (mul_le_mul_of_nonneg_left bounds.mass.2 pos.le)

end Entrance
end LongestPeriod.Passage

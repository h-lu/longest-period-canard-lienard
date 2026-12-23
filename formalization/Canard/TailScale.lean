module

public import Canard.DrivenCurve
public import Canard.Departure

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage.Tail
open Driven

def ratio (radius mark delta : ℝ) := Real.sqrt (delta * mark / radius)

def scale (radius mark delta time : ℝ) := 1 - time * (1 - ratio radius mark delta)

def abscissa (radius mark delta time : ℝ) := mark / (scale radius mark delta time) ^ 2

def velocity (radius mark delta time : ℝ) :=
  2 * mark * (1 - ratio radius mark delta) / (scale radius mark delta time) ^ 3

variable {radius mark delta time : ℝ}

theorem ratio_range (positive : 0 < radius) (high : 0 < mark) (width : 0 < delta)
    (below : delta * mark < radius) : ratio radius mark delta ∈ Ioo 0 1 := by
  unfold ratio
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Real.sqrt_lt' zero_lt_one, one_pow]
  exact (div_lt_one positive).mpr below

theorem scale_range (small : ratio radius mark delta ∈ Ioo 0 1) (member : time ∈ Window) :
    scale radius mark delta time ∈ Icc (ratio radius mark delta) 1 := by
  unfold scale
  constructor <;> nlinarith [member.1, member.2, small.2]

theorem scale_pos (small : ratio radius mark delta ∈ Ioo 0 1) (member : time ∈ Window) :
    0 < scale radius mark delta time := small.1.trans_le (scale_range small member).1

theorem at_zero (radius mark delta : ℝ) : abscissa radius mark delta 0 = mark := by
  simp [abscissa, scale]

theorem at_one (positive : 0 < radius) (high : 0 < mark) (width : 0 < delta) :
    abscissa radius mark delta 1 = radius / delta := by
  unfold abscissa scale ratio
  rw [one_mul, sub_sub_cancel, Real.sq_sqrt (by positivity)]
  field_simp

theorem velocity_pos (high : 0 < mark) (small : ratio radius mark delta ∈ Ioo 0 1)
    (member : time ∈ Window) : 0 < velocity radius mark delta time := by
  unfold velocity
  have := scale_pos small member
  have := sub_pos.mpr small.2
  positivity

theorem abscissa_diff (small : ratio radius mark delta ∈ Ioo 0 1) (member : time ∈ Window) :
    HasDerivAt (abscissa radius mark delta) (velocity radius mark delta time) time := by
  have diff : HasDerivAt (scale radius mark delta) (-(1 - ratio radius mark delta)) time := by
    apply (((hasDerivAt_id' time).mul_const (1 - ratio radius mark delta)).const_sub 1).congr_deriv
    rw [one_mul]
  apply ((hasDerivAt_const time mark).fun_div (diff.pow 2) (pow_ne_zero 2 (scale_pos small member).ne')).congr_deriv
  have := scale_pos small member
  unfold velocity
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem range (positive : 0 < radius) (high : 0 < mark) (width : 0 < delta)
    (small : ratio radius mark delta ∈ Ioo 0 1) (member : time ∈ Window) :
    abscissa radius mark delta time ∈ Icc mark (radius / delta) := by
  have growth : StrictMonoOn (abscissa radius mark delta) Window := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (HasDerivAt.continuousOn fun _ mem => abscissa_diff small mem)
    intro point interior
    rw [(abscissa_diff small (interior_subset interior)).deriv]
    exact velocity_pos high small (interior_subset interior)
  have result := growth.monotoneOn.mapsTo_Icc member
  rwa [at_zero, at_one positive high width] at result

theorem weighted_continuous {Space : Type} [TopologicalSpace Space]
    {factor sample : Space → ℝ} {weight : ℝ → ℝ} {domain : Set ℝ}
    (cont : Continuous factor) (compact : IsCompact domain) (bounded : ∀ point, sample point ∈ domain)
    (regular : ContinuousOn weight domain)
    (off : ∀ point, factor point ≠ 0 → ContinuousAt sample point) :
    Continuous (fun point => factor point * weight (sample point)) := by
  rw [continuous_iff_continuousAt]
  intro point
  by_cases zero : factor point = 0
  · obtain ⟨bound, valid⟩ := compact.exists_bound_of_continuousOn regular
    have small := cont.tendsto point
    rw [zero] at small
    rw [ContinuousAt, zero, zero_mul]
    exact small.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun arg => valid (sample arg) (bounded arg)))
  have reaches : Tendsto sample (𝓝 point) (𝓝[domain] sample point) :=
    tendsto_nhdsWithin_iff.mpr ⟨off point zero, Eventually.of_forall bounded⟩
  exact cont.continuousAt.mul ((regular (sample point) (bounded point)).tendsto.comp reaches)

end LongestPeriod.Passage.Tail

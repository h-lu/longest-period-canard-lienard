module

public import Canard.BendCancellation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta level : ℝ}
  {deltas biases bases caps : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem Crossing.shot_second (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap) (mem : level ∈ Icc (-cap) 0) :
    HasDerivAt (deriv (fun label => shot fast slow fold delta cap (label, bias) level))
      (-stripAcceleration fast slow fold delta bias cap base path level) base := by
  apply (arc.sensitivity_diff box shape control valid mem).neg.congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => (neg_neg _).symm

theorem correction_algebra {total correction err price : ℝ} (positive : 0 < base)
    (same : correction = (total + price * err) / √base) :
    correction / (2 * √(2 * base)) * (2 * √2) - price * (err / base) = total / base := by
  rw [same, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  rw [Real.sq_sqrt positive.le]
  ring

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include entrance shape control units

theorem change_limit : Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx)
    (caps idx) (bases idx) (responseChange fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (paths idx) (priceMarginal slow fold (deltas idx) (biases idx))) (-(caps idx)) 0 / bases idx) along (𝓝 0) := by
  have weighted := entrance.average shape control units (entrance.correction_test shape control units)
  have result := (weighted.mul_const (2 * √2)).sub
    ((entrance.imbalance_limit shape control units).const_mul (deriv (density slow 0) fold))
  rw [zero_mul, mul_zero, sub_zero] at result
  refine result.congr' ?_
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior] with idx arc box valid
  exact correction_algebra valid.1 (arc.correction_integral box shape control valid)

theorem cost_curvature : Tendsto (fun idx =>
    deriv (deriv (entranceCost fast slow fold (deltas idx) (biases idx) (caps idx))) (bases idx) /
      (deltas idx ^ 3 * bases idx)) along (𝓝 0) := by
  have result := (entrance.change_limit shape control units).neg
  rw [neg_zero] at result
  refine result.congr' ?_
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior, entrance.escape.positive]
    with idx arc box valid positive
  rw [(arc.cost_second box shape control valid).deriv, neg_mul, neg_div, mul_div_mul_left _ _ (pow_ne_zero 3 positive.ne')]

theorem initial_rate_limit : Tendsto (fun idx =>
    (startRate slow fold (deltas idx) (biases idx) (bases idx) - accumulatedBend fast slow fold (deltas idx)
      (biases idx) (caps idx) (bases idx) (paths idx) (-(caps idx))) / √(bases idx)) along (𝓝 (√2)) := by
  have left := (entrance.half_averages shape control units (entrance.slope_test shape control units)).1
  have result := (entrance.escape.start_limit units).add left
  rw [one_mul, zero_add] at result
  apply result.congr
  intro idx
  rw [accumulatedBend, responseIntegral, responseIntegral, intervalIntegral.integral_symm (a := -(caps idx)),
    sub_div, neg_div, sub_eq_add_neg, neg_neg]

end Entrance
end LongestPeriod.Passage

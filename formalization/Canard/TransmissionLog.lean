module

public import Canard.StripIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def logTransmission (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) :=
  Real.log (sensitivity fast slow fold delta bias cap base 0)

def entranceCost (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) :=
  cost slow (fun _ => 1) fold delta bias (shot fast slow fold delta cap (base, bias)) (-cap) 0

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base coeff : ℝ}
  {Index : Type*} {along : Filter Index} {eta : ℝ} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include arc box shape control

theorem initial_rate : linearRate fast slow fold delta bias path (-base) =
    -(delta * base * deriv slow fold) / (bias - slow fold) ^ 2 := by
  rw [linearRate_eq shape control (arc.drift_pos box arc.whereAt)]
  simp only [responseRate, logChange, driftAt, slope, speed, inner, numerator, arc.initial,
    mul_zero, zero_mul, one_mul, zero_add, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp only [sq, div_eq_mul_inv, mul_inv]
  ring

theorem log_diff (valid : base ∈ Ioo 0 cap) :
    HasDerivAt (logTransmission fast slow fold delta bias cap)
      (1 / base + (-(delta * base * deriv slow fold) / (bias - slow fold) ^ 2 -
        responseIntegral fast slow fold delta bias cap base (slopeBend fast slow fold delta bias path) (-base) 0))
      base := by
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos box arc.whereAt
  have reg := arc.rate_diff box shape control valid
  rw [arc.initial_rate box shape control] at reg
  have diff := (((hasDerivAt_id' base).log valid.1.ne').sub_const (Real.log (bias - slow fold))).add reg
  apply diff.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label here
  have sol := shot_spec shape control box (Ioo_subset_Icc_self here)
  rw [logTransmission, sol.sensitivity_formula box shape control here (right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg)),
    Real.log_mul (div_pos here.1 good).ne' (Real.exp_pos _).ne', Real.log_div here.1.ne' good.ne', Real.log_exp]
  rfl

end Crossing

theorem Escape.rate_negligible (escape : Escape along deltas biases caps bases) (units : Normalized fast slow fold) :
    Tendsto (fun idx => (-(deltas idx * bases idx * deriv slow fold) / (biases idx - slow fold) ^ 2) /
      √(2 * bases idx)) along (𝓝 0) := by
  have denom := (escape.biasSmall.sub_const (slow fold)).pow 2
  have nonzero : (0 - slow fold) ^ 2 ≠ 0 := by rw [zero_sub, units.2]; norm_num
  have term := (((escape.widthSmall.mul_const (deriv slow fold)).neg).div denom nonzero).div_const (√2)
  simp only [zero_mul, neg_zero, zero_div] at term
  refine term.congr' ?_
  filter_upwards [escape.interior, denom.eventually_ne nonzero] with idx valid good
  have pos := Real.sqrt_pos_of_pos valid.1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.sq_sqrt valid.1.le, Real.sqrt_sq pos.le]
  simp only [Pi.div_apply]
  field_simp

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
include entrance

theorem log_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun idx => deriv (logTransmission fast slow fold (deltas idx) (biases idx) (caps idx)) (bases idx) /
      √(2 * bases idx)) along (𝓝 (-1)) := by
  have grows := entrance.escape.recedes
  have first := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop grows).div_atTop
    (Real.tendsto_sqrt_atTop.comp (grows.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have result := first.add ((entrance.escape.rate_negligible units).sub
    (entrance.curvature_average shape control units))
  rw [zero_add, zero_sub] at result
  refine result.congr' ?_
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior] with idx arc box valid
  rw [(arc.log_diff box shape control valid).deriv, add_div, sub_div]
  rfl

theorem density_cost_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun idx => deriv (entranceCost fast slow fold (deltas idx) (biases idx) (caps idx)) (bases idx) /
      (deltas idx ^ 3 * (2 * √(2 * bases idx)))) along (𝓝 (-deriv (density slow 0) fold)) := by
  refine (entrance.density_average shape control units).neg.congr' ?_
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior, entrance.escape.positive]
    with idx arc box valid pos
  unfold entranceCost
  rw [(arc.cost_diff box shape control valid).deriv, neg_mul, neg_div,
    mul_div_mul_left _ _ (pow_ne_zero 3 pos.ne')]

theorem cost_limit (localData : LocalData fast slow fold height lower upper 0 coeff) :
    Tendsto (fun idx => deriv (entranceCost fast slow fold (deltas idx) (biases idx) (caps idx)) (bases idx) /
      (deltas idx ^ 3 * (2 * √(2 * bases idx)))) along (𝓝 (-coeff)) := by
  simpa only [localData.finite.deriv_eq localData.shape localData.bias, ite_true] using
    entrance.density_cost_limit localData.shape localData.bias localData.units

end Entrance
end LongestPeriod.Passage

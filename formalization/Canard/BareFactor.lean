module

public import Canard.TransmissionOrder

@[expose] public section
noncomputable section
open Filter Set Topology Asymptotics
namespace LongestPeriod.Passage

def bareFactor (fast slow : ℝ → ℝ) (fold delta bias cap label : ℝ) :=
  transmitted fast slow fold delta bias cap label / (2 * delta * √(2 * label))

variable {fast slow : ℝ → ℝ} {fold height lower upper delta base : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}

theorem root_log_small : Tendsto (fun data : Plane => Real.log (2 * √(2 * data.2)) / action data.2)
    escaping (𝓝 0) := by
  have limit := universal_scale.recedes.const_div_atTop (2 * √2 / kappa)
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [universal_scale.recedes.eventually_ge_atTop 1] with data big
  have pos := zero_lt_one.trans_le big
  have root := Real.sqrt_pos_of_pos pos
  have high : 1 ≤ 2 * √(2 * data.2) := by linarith [Real.one_le_sqrt.mpr (by linarith : 1 ≤ 2 * data.2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg high) (action_pos pos).le)]
  apply (div_le_div_of_nonneg_right (Real.log_le_self (zero_le_one.trans high)) (action_pos pos).le).trans_eq
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), action, depthPower]
  have good := kappa_pos
  field_simp

theorem excursion_scale (pos : 0 < delta) (big : 0 < base) :
    √(2 * (delta ^ 2 * base)) ^ 3 = delta ^ 3 * (3 * action base) := by
  rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le, action, kappa, depthPower]
  ring

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control

theorem factor_pos : ∀ᶠ data in escaping, 0 < onBranch laps route.eta (bareFactor fast slow fold) data.1 data.2 := by
  filter_upwards [built.transmitted_pos shape control, built.scale.positive, built.scale.recedes.eventually_gt_atTop 0]
    with data good pos big
  exact div_pos good (by positivity)

theorem factor_log : ∀ᶠ data in escaping,
    Real.log (onBranch laps route.eta (bareFactor fast slow fold) data.1 data.2) =
      Real.log (onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) + Real.log data.1⁻¹ -
        Real.log (2 * √(2 * data.2)) := by
  filter_upwards [built.transmitted_pos shape control, built.scale.positive, built.scale.recedes.eventually_gt_atTop 0]
    with data good pos big
  unfold onBranch at good ⊢
  unfold bareFactor
  rw [Real.log_div good.ne' (by positivity), mul_comm (2 : ℝ) data.1, mul_assoc,
    Real.log_mul pos.ne' (by positivity), Real.log_inv]
  ring

include units

theorem factor_order : Tendsto (fun data : Plane =>
    (Real.log (onBranch laps route.eta (bareFactor fast slow fold) data.1 data.2) - Real.log data.1⁻¹) / action data.2)
    escaping (𝓝 (-1)) := by
  have limit := (built.transmission_order shape control units).sub root_log_small
  rw [sub_zero] at limit
  refine limit.congr' ?_
  filter_upwards [built.factor_log shape control] with data same
  rw [same]
  ring

theorem factor_scale (scale : Scale along deltas bases) {limit : ℝ} (positive : 0 < limit)
    (balance : Tendsto (fun idx => onBranch laps route.eta (bareFactor fast slow fold) (deltas idx) (bases idx))
      along (𝓝 limit)) :
    Tendsto (fun idx => action (bases idx) / Real.log (deltas idx)⁻¹) along (𝓝 1) := by
  have small := (balance.log positive.ne').div_atTop (action_grows.comp scale.toward)
  have diff := small.sub ((built.factor_order shape control units).comp scale.toward)
  rw [zero_sub, neg_neg] at diff
  have result := diff.inv₀ one_ne_zero
  rw [inv_one] at result
  exact result.congr fun idx => by
    simp only [Function.comp_apply, sub_div, sub_sub_cancel, inv_div]

theorem balanced_excursion (scale : Scale along deltas bases) {limit : ℝ} (positive : 0 < limit)
    (balance : Tendsto (fun idx => onBranch laps route.eta (bareFactor fast slow fold) (deltas idx) (bases idx))
      along (𝓝 limit)) :
    (fun idx => (fold - route.leftmost (deltas idx) (laps (deltas idx, bases idx))) ^ 3) ~[along]
      (fun idx => deltas idx ^ 3 * Real.log (1 / deltas idx ^ 3)) := by
  apply (((built.reindex scale).excursion shape control units).pow 3).trans
  apply isEquivalent_of_tendsto_one
  refine (built.factor_scale shape control units scale positive balance).congr' ?_
  filter_upwards [scale.positive, scale.recedes.eventually_gt_atTop 0] with idx pos big
  rw [Pi.div_apply, Pi.pow_apply, excursion_scale pos big, Real.log_inv, one_div, Real.log_inv, Real.log_pow,
    mul_div_mul_left _ _ (pow_ne_zero 3 pos.ne'), ← mul_neg]
  rw [Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

end Assembled
end LongestPeriod.Passage

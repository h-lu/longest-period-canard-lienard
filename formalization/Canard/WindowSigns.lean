module

public import Canard.CriticalGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace Assembled
variable (atlas : Atlas route laps) (inputs : LocalData fast slow fold height lower upper order coeff)
include atlas

theorem depth_transmission (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : ∀ᶠ data in escaping, depthAt data * route.bare laps data ≤ data.1 := by
  have rate := atlas.factor_order shape control units
  have decay := (decay_linear (by norm_num : (0 : ℝ) < 1/2) kappa⁻¹).comp action_grows
  filter_upwards [atlas.scale.positive, atlas.scale.recedes.eventually_ge_atTop 1, atlas.factor_pos shape control,
    rate.eventually_le_const (by norm_num : (-1 : ℝ) < -1/2), decay.eventually_le_const zero_lt_one]
    with data pos big good bound small
  have high := zero_lt_one.trans_le big
  change 0 < route.bare laps data at good
  change (Real.log (route.bare laps data) - Real.log data.1⁻¹) / action data.2 ≤ _ at bound
  have estimate : data.1 * route.bare laps data ≤ Real.exp (-(1/2 * action data.2)) := by
    rw [← Real.log_le_log_iff (mul_pos pos good) (Real.exp_pos _), Real.log_exp, Real.log_mul pos.ne' good.ne']
    rw [Real.log_inv, div_le_iff₀ (action_pos high)] at bound
    linarith only [bound]
  change kappa⁻¹ * action data.2 * Real.exp (-(1/2 * action data.2)) ≤ 1 at small
  have le : data.2 ≤ kappa⁻¹ * action data.2 := by
    rw [action, inv_mul_cancel_left₀ kappa_pos.ne']
    exact le_mul_of_one_le_right high.le (Real.one_le_sqrt.mpr big)
  have peak := (mul_le_mul le estimate (mul_pos pos good).le (high.le.trans le)).trans small
  rw [depthAt, show data.1 ^ 2 * data.2 * route.bare laps data = data.1 * (data.2 * (data.1 * route.bare laps data)) by ring]
  exact mul_le_of_le_one_right pos.le peak

include inputs

theorem early_increase : ∀ᶠ data in escaping,
    action data.2 ≤ logWidth data.1 / 2 → 0 < deriv (route.periodAt laps data.1) data.2 := by
  obtain ⟨basis⟩ := Airy.basis_exists
  let level := deriv (density slow 0) fold / returnGain fast slow fold height basis
  have limit : Tendsto (route.balanceLevel laps) escaping (𝓝 level) :=
    atlas.balance_limit basis inputs.shape inputs.bias inputs.units
  have upper : level < |level| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  have rate := atlas.factor_order inputs.shape inputs.bias inputs.units
  filter_upwards [limit.eventually_le_const upper, rate.eventually_const_le (by norm_num : (-3 : ℝ)/2 < -1),
    atlas.factor_pos inputs.shape inputs.bias, atlas.scale.recedes.eventually_gt_atTop 0,
    action_grows.eventually_gt_atTop (2 * Real.log (|level| + 1)), atlas.derivative_balance inputs]
    with data bound low positive big late result
  intro before
  change 0 < route.bare laps data at positive
  change -3/2 ≤ (Real.log (route.bare laps data) - logWidth data.1) / action data.2 at low
  rw [result.2]
  apply mul_pos result.1 (sub_pos.mpr (bound.trans_lt _))
  rw [← Real.log_lt_log_iff (by positivity) positive]
  linarith only [(le_div_iff₀ (action_pos big)).mp low, before, late]

theorem late_decrease : ∃ size > 0, ∀ᶠ data in escaping,
    size * data.1 < depthAt data ^ (order + 1) → deriv (route.periodAt laps data.1) data.2 < 0 := by
  obtain ⟨size, positive, growth⟩ := atlas.rising_depth inputs
  refine ⟨size * 2, by positivity, ?_⟩
  filter_upwards [atlas.depth_transmission inputs.shape inputs.bias inputs.units, growth, atlas.scale.positive,
    atlas.scale.recedes.eventually_gt_atTop 0, atlas.scale.shallow.eventually_le_const zero_lt_one,
    atlas.scale.small.eventually_le_const zero_lt_one] with data bound high pos big near tiny
  intro deep
  by_contra! rising
  have lower : 0 < depthAt data := mul_pos (pow_pos pos 2) big
  have cube : data.1 ^ 3 ≤ data.1 := by
    simpa only [pow_one] using pow_le_pow_of_le_one pos.le tiny (by decide : 1 ≤ (3 : ℕ))
  have product := mul_le_mul (show depthAt data ≤ 1 from near) cube (pow_pos pos 3).le zero_le_one
  have estimate := mul_le_mul_of_nonneg_left (high rising) lower.le
  rw [pow_succ] at deep
  linarith only [estimate, deep, mul_le_mul_of_nonneg_left (add_le_add product bound) positive.le]

end Assembled
end LongestPeriod.Passage

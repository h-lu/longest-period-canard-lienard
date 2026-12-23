module

public import Canard.ActionAverage

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base small large : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem VariationBounds.log_bound (bounds : VariationBounds fast slow fold delta bias cap base small large path)
    (low : 0 < small) (high : 0 < large) (big : 2 ≤ base) :
    |logTransmission fast slow fold delta bias cap base| ≤
      ((2 * large + 2 * Real.exp (4 * small)) / kappa) * action base := by
  have pos : 0 < base := by linarith
  have power : base ≤ depthPower base := le_mul_of_one_le_right pos.le (Real.one_le_sqrt.mpr (by linarith))
  have growth := pos.trans_le power
  have lower := (le_mul_of_one_le_left (Real.exp_pos _).le (show 1 ≤ base / 2 by linarith)).trans bounds.terminal.1
  have one := Real.log_le_log (Real.exp_pos _) lower
  rw [Real.log_exp] at one
  have decays := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos (half_pos low) growth).le)
  have upper := bounds.terminal.2.trans (mul_le_of_le_one_right (by positivity) decays)
  have two := (Real.log_le_self ((Real.exp_pos _).le.trans lower)).trans upper
  rw [logTransmission, action, ← mul_assoc, div_mul_cancel₀ _ kappa_pos.ne', abs_le]
  have term := mul_le_mul_of_nonneg_left power (Real.exp_pos (4 * small)).le
  constructor <;> linarith only [one, two, term, mul_pos growth (Real.exp_pos (4 * small)), mul_pos high growth]

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control units

theorem transmission_order : Tendsto (fun data : Plane =>
    Real.log (onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) / action data.2)
    escaping (𝓝 (-1)) := by
  refine action_average (func := onBranch laps route.eta (logTransmission fast slow fold))
    (built.log_derivative shape control units).moving (built.closed_log_limit shape control units) ?_
  obtain ⟨small, low, large, high, event⟩ := built.passage.entrance.variation shape control
  refine ⟨(2 * large + 2 * Real.exp (4 * small)) / kappa, ?_⟩
  filter_upwards [event, built.scale.recedes.eventually_ge_atTop 2] with data bounds big
  exact bounds.log_bound low high big

theorem transmission_small : Tendsto (fun data : Plane => onBranch laps route.eta (transmitted fast slow fold)
    data.1 data.2) escaping (𝓝 0) := by
  have order := (built.transmission_order shape control units).neg_mul_atTop (by norm_num) action_grows
  refine (Real.tendsto_exp_atBot.comp order).congr' ?_
  filter_upwards [built.transmitted_pos shape control, built.scale.recedes.eventually_gt_atTop 0] with data pos big
  rw [Function.comp_apply, div_mul_cancel₀ _ (action_pos big).ne', Real.exp_log pos]

theorem datum_small : Tendsto (fun data : Plane =>
    deriv (onBranch laps route.eta (exitDatum fast slow fold) data.1) data.2) escaping (𝓝 0) := by
  have product := (built.datum_limit shape control units).mul (built.transmission_small shape control units)
  rw [mul_zero] at product
  exact product.congr' ((built.transmitted_pos shape control).mono fun _ pos => div_mul_cancel₀ _ pos.ne')

end Assembled
end LongestPeriod.Passage

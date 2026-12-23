module

public import Canard.ClosedPrice

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def kappa : ℝ := 2 * √2 / 3

def action (base : ℝ) := kappa * depthPower base

def fromAction (value : ℝ) := (value / kappa) ^ ((2 : ℝ) / 3)

def actionDeriv (func : ℝ → ℝ) (base : ℝ) := deriv (func ∘ fromAction) (action base)

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity

variable {fast slow func : ℝ → ℝ} {fold height lower upper coeff base value : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem action_pos (pos : 0 < base) : 0 < action base :=
  mul_pos kappa_pos (mul_pos pos (Real.sqrt_pos_of_pos pos))

theorem action_diff (pos : 0 < base) : HasDerivAt action (√(2 * base)) base := by
  apply ((depthPower_deriv pos).const_mul kappa).congr_deriv
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold kappa
  ring

theorem action_power (pos : 0 < base) : action base = kappa * base ^ ((3 : ℝ) / 2) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rfl

theorem fromAction_action (pos : 0 < base) : fromAction (action base) = base := by
  rw [fromAction, action_power pos, mul_div_cancel_left₀ _ kappa_pos.ne', ← Real.rpow_mul pos.le]
  norm_num

theorem action_fromAction (pos : 0 < value) : action (fromAction value) = value := by
  have good := div_pos pos kappa_pos
  rw [fromAction, action_power (Real.rpow_pos_of_pos good _), ← Real.rpow_mul good.le,
    show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ kappa_pos.ne']

theorem fromAction_diff (pos : 0 < base) : HasDerivAt fromAction (√(2 * base))⁻¹ (action base) := by
  have center := fromAction_action pos
  have reg : ContinuousAt fromAction (action base) :=
    (continuousAt_id.div_const kappa).rpow_const (Or.inr (by norm_num))
  refine HasDerivAt.of_local_left_inverse (f := action) reg ?_ (by positivity) ?_
  · rw [center]; exact action_diff pos
  · filter_upwards [lt_mem_nhds (action_pos pos)] with point here
    exact action_fromAction here

theorem actionDeriv_eq (pos : 0 < base) (diff : DifferentiableAt ℝ func base) :
    actionDeriv func base = deriv func base / √(2 * base) := by
  have known : HasDerivAt func (deriv func base) (fromAction (action base)) := by
    rw [fromAction_action pos]; exact diff.hasDerivAt
  rw [actionDeriv, (known.comp _ (fromAction_diff pos)).deriv, div_eq_mul_inv]

theorem action_grows : Tendsto (fun data : Plane => action data.2) escaping atTop :=
  (universal_scale.recedes.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp universal_scale.recedes)).const_mul_atTop kappa_pos

namespace Assembled
variable (built : Atlas route laps)
include built

theorem action_log_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : Tendsto (fun data : Plane =>
      actionDeriv (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2) escaping (𝓝 (-1)) := by
  refine (built.closed_log_limit shape control units).congr' ?_
  filter_upwards [(built.log_derivative shape control units).moving, built.scale.recedes.eventually_gt_atTop 0]
    with data reg pos
  exact (actionDeriv_eq pos reg).symm

theorem action_price_limit (localData : LocalData fast slow fold height lower upper 0 coeff) :
    Tendsto (fun data : Plane => actionDeriv (fun label =>
      onBranch laps route.eta (entranceCost fast slow fold) data.1 label / data.1 ^ 3) data.2 / 2)
      escaping (𝓝 (-coeff)) := by
  refine (built.closed_price_limit localData).congr' ?_
  filter_upwards [(built.price_derivative localData.shape localData.bias localData.units).moving,
    built.scale.recedes.eventually_gt_atTop 0] with data reg pos
  rw [actionDeriv_eq pos (reg.div_const _), deriv_div_const, div_div, div_div, mul_comm (2 : ℝ) (√(2 * data.2))]

end Assembled
end LongestPeriod.Passage

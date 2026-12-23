module

public import Canard.HigherDatum

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Scale.logarithmic_loss (scale : Scale along deltas bases) (higher : order ≠ 0)
    (close : ∀ᶠ idx in along, action (bases idx) ≤ 2 * logWidth (deltas idx)) :
    Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0) := by
  have small := scale.small.mul (scale.bounded_powers close 3)
  rw [zero_mul] at small
  refine squeeze_zero_norm' ?_ small
  filter_upwards [scale.positive, scale.recedes.eventually_ge_atTop 1, scale.shallow.eventually_le_const zero_lt_one]
    with idx pos big short
  have depth := zero_lt_one.trans_le big
  have lower : 0 ≤ deltas idx ^ 2 * bases idx := by positivity
  have decrease : (deltas idx ^ 2 * bases idx) ^ order ≤ deltas idx ^ 2 * bases idx := by
    simpa only [pow_one] using pow_le_pow_of_le_one lower short (Nat.one_le_iff_ne_zero.mpr higher)
  have root : √(bases idx) ≤ bases idx := Real.sqrt_le_iff.mpr ⟨depth.le, by nlinarith⟩
  rw [depthPower, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul decrease (mul_le_mul_of_nonneg_left root depth.le) (by positivity) lower).trans_eq (by ring)

theorem Scale.slow_depth (scale : Scale along deltas bases) :
    Tendsto (fun idx => deltas idx ^ 3 * depthPower (bases idx)) along (𝓝 0) := by
  have small := (depthPower_cont.tendsto 0).comp scale.shallow
  rw [show depthPower 0 = 0 by simp [depthPower]] at small
  exact small.congr' (scale.positive.mono fun _ pos => depthPower_scale pos _)

namespace Assembled
variable (atlas : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (scale : Scale along deltas bases)
include atlas shape control units scale

theorem deep_factor (deep : ∀ᶠ idx in along, 2 * logWidth (deltas idx) ≤ action (bases idx)) :
    Tendsto (fun idx => route.bare laps (deltas idx, bases idx) * depthPower (bases idx)) along (𝓝 0) := by
  have limit := (decay_linear (by norm_num : (0 : ℝ) < 1 / 4) kappa⁻¹).comp (action_grows.comp scale.toward)
  have rate := (atlas.factor_order shape control units).comp scale.toward
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [deep, scale.recedes.eventually_gt_atTop 0, scale.toward.eventually (atlas.factor_pos shape control),
    rate.eventually_le_const (by norm_num : (-1 : ℝ) < -3/4)] with idx low big pos high
  change 0 < route.bare laps (deltas idx, bases idx) at pos
  change (Real.log (route.bare laps (deltas idx, bases idx)) - logWidth (deltas idx)) / action (bases idx) ≤ _ at high
  have bound : route.bare laps (deltas idx, bases idx) ≤ Real.exp (-(1 / 4 * action (bases idx))) := by
    rw [← Real.log_le_log_iff pos (Real.exp_pos _), Real.log_exp]
    linarith only [(div_le_iff₀ (action_pos big)).mp high, low]
  have power : 0 ≤ depthPower (bases idx) := mul_nonneg big.le (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg pos.le power), mul_comm]
  dsimp only [Function.comp_apply]
  rw [show kappa⁻¹ * action (bases idx) = depthPower (bases idx) by rw [action, inv_mul_cancel_left₀ kappa_pos.ne']]
  exact mul_le_mul_of_nonneg_left bound power

theorem depth_criterion (higher : order ≠ 0) (growth : (fun idx => (deltas idx ^ 2 * bases idx) ^ order) =O[along]
    (fun idx => deltas idx ^ 3 + route.bare laps (deltas idx, bases idx))) :
    Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0) := by
  let early := {idx | action (bases idx) ≤ 2 * logWidth (deltas idx)}
  let late := {idx | 2 * logWidth (deltas idx) ≤ action (bases idx)}
  have short := (scale.subfilter (inf_le_left : along ⊓ 𝓟 early ≤ along)).logarithmic_loss higher
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ mem => mem))
  have long := scale.subfilter (inf_le_left : along ⊓ 𝓟 late ≤ along)
  have decay := atlas.deep_factor shape control units long
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ mem => mem))
  have limit := long.slow_depth.add decay
  rw [add_zero] at limit
  simp only [← add_mul] at limit
  have bound := ((growth.mono inf_le_left).mul (isBigO_refl (fun idx => depthPower (bases idx))
    (along ⊓ 𝓟 late))).trans_tendsto limit
  refine tendsto_def.mpr ?_
  intro region mem
  filter_upwards [eventually_inf_principal.mp (short.eventually (eventually_mem_set.mpr mem)),
    eventually_inf_principal.mp (bound.eventually (eventually_mem_set.mpr mem))] with idx first last
  exact (le_total (action (bases idx)) (2 * logWidth (deltas idx))).elim first last

end Assembled
end LongestPeriod.Passage

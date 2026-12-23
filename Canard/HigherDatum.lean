module

public import Canard.PeriodLog

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Scale.subfilter {finer : Filter Index} (scale : Scale along deltas bases) (sub : finer ≤ along) :
    Scale finer deltas bases :=
  ⟨scale.positive.filter_mono sub, scale.recedes.mono_left sub, scale.shallow.mono_left sub⟩

theorem Scale.exp_small (scale : Scale along deltas bases)
    (away : Tendsto (fun idx => action (bases idx) - logWidth (deltas idx)) along atTop) :
    (fun idx => Real.exp (-action (bases idx))) =o[along] deltas := by
  refine isLittleO_iff.mpr ?_
  intro tol positive
  filter_upwards [scale.positive, away.eventually_ge_atTop (-Real.log tol)] with idx pos big
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_of_pos pos,
    ← Real.log_le_log_iff (Real.exp_pos _) (mul_pos positive pos), Real.log_exp, Real.log_mul positive.ne' pos.ne']
  rw [logWidth, Real.log_inv] at big
  linarith only [big]

namespace Assembled
variable (atlas : Atlas route laps) (scale : Scale along deltas bases)
  (localData : LocalData fast slow fold height lower upper order coeff) (higher : order ≠ 0)
  (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0)
include atlas scale localData higher critical

theorem higher_factor : Tendsto (fun idx => route.bare laps (deltas idx, bases idx)) along (𝓝[>] 0) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have limit := atlas.balance_limit basis localData.shape localData.bias localData.units
  rw [localData.finite.deriv_eq localData.shape localData.bias, ite_eq_right higher, zero_div] at limit
  refine tendsto_nhdsWithin_iff.mpr ⟨(limit.comp scale.toward).congr' ?_,
    scale.toward.eventually (atlas.factor_pos localData.shape localData.bias)⟩
  filter_upwards [scale.toward.eventually (atlas.critical_balance localData), critical] with idx eq zero
  exact (eq.mp zero).symm

theorem higher_action : Tendsto (fun idx => action (bases idx) - logWidth (deltas idx)) along atTop := by
  have right : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨scale.small, scale.positive⟩
  have low := Real.tendsto_log_nhdsGT_zero.comp (atlas.higher_factor scale localData higher critical)
  let early := {idx | action (bases idx) ≤ 2 * logWidth (deltas idx)}
  have small := scale.subfilter (inf_le_left : along ⊓ 𝓟 early ≤ along)
  have short := small.bounded_powers (show ∀ᶠ idx in along ⊓ 𝓟 early,
      action (bases idx) ≤ 2 * logWidth (deltas idx) from
    eventually_inf_principal.mpr (Eventually.of_forall fun _ mem => mem)) 2
  obtain ⟨bound, estimate⟩ := (atlas.factor_remainder localData.shape localData.bias localData.units small short).bound
  refine tendsto_atTop.mpr ?_
  intro target
  filter_upwards [eventually_inf_principal.mp estimate, low.eventually_le_atBot (-bound - target),
    (logWidth_grows.comp right).eventually_ge_atTop target] with idx good below large
  dsimp only [Function.comp_apply] at below large
  rcases le_total (action (bases idx)) (2 * logWidth (deltas idx)) with first | last
  · have boundAt := good first
    rw [Real.norm_eq_abs, norm_one, mul_one] at boundAt
    linarith only [below, abs_le.mp boundAt]
  linarith only [last, large]

theorem higher_datum : (fun idx => (laps (deltas idx, bases idx)).foldPath 0 - Airy.airyX 0) =O[along] deltas := by
  have decay := scale.exp_small (atlas.higher_action scale localData higher critical)
  exact ((atlas.reindex scale).airy_precision localData.shape localData.bias localData.units).trans
    ((isBigO_refl deltas along).add decay.isBigO)

theorem higher_critical_period
    (depths : Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0)) :
    (fun idx => route.periodAt laps (deltas idx) (bases idx) - periodModel fast slow fold height (deltas idx))
      =O[along] (fun _ => (1 : ℝ)) :=
  (atlas.reindex scale).higher_period localData higher depths
    (scale.exp_small (atlas.higher_action scale localData higher critical)).isBigO

end Assembled
end LongestPeriod.Passage

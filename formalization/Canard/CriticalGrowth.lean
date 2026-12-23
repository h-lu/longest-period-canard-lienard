module

public import Canard.ReducedDerivative
public import Canard.DepthCriterion

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace Assembled
variable (atlas : Atlas route laps) (inputs : LocalData fast slow fold height lower upper order coeff)
include atlas inputs

theorem rising_depth : ∃ size > 0, ∀ᶠ data in escaping,
    0 ≤ deriv (route.periodAt laps data.1) data.2 →
    depthAt data ^ order ≤ size * (data.1 ^ 3 + route.bare laps data) := by
  obtain ⟨core, tail, safe, jet⟩ := density_jet inputs
  obtain ⟨basis⟩ := Airy.basis_exists
  have shape := inputs.shape
  have control := inputs.bias
  have units := inputs.units
  have enter := atlas.passage.entrance
  have main : Tendsto (route.jetOdd laps core tail safe order) escaping (𝓝 coeff) :=
    jet.odd_average enter shape control units
  have adjust : Tendsto (route.jetChord laps core safe) escaping
      (𝓝 (chordWeight fast slow core safe height ((0, height), fold))) := jet.chord_average enter shape control units
  have cont := atlas.jet_gain_limit shape control units basis jet
  let size := |returnGain fast slow fold height basis| + |chordWeight fast slow core safe height ((0, height), fold)| + 1
  have large : 0 < size := by unfold size; positivity
  have limit : returnGain fast slow fold height basis < size := by
    unfold size
    linarith [le_abs_self (returnGain fast slow fold height basis),
      abs_nonneg (chordWeight fast slow core safe height ((0, height), fold))]
  have small : -size < chordWeight fast slow core safe height ((0, height), fold) := by
    unfold size
    linarith [abs_nonneg (returnGain fast slow fold height basis),
      neg_le_abs (chordWeight fast slow core safe height ((0, height), fold))]
  have positive := half_pos inputs.positive
  refine ⟨size / (coeff / 2), div_pos large positive, ?_⟩
  filter_upwards [atlas.reduced_derivative shape control jet, atlas.scale.positive, atlas.scale.recedes.eventually_gt_atTop 0,
    atlas.factor_pos shape control, cont.eventually_le_const limit, adjust.eventually_const_le small,
    main.eventually_const_le (half_lt_self inputs.positive)] with data eq pos big good bound cost lead
  intro rising
  have first := mul_le_mul_of_nonneg_left bound (show 0 ≤ route.bare laps data from good.le)
  have second := mul_le_mul_of_nonneg_left cost (pow_pos pos 3).le
  have last := mul_le_mul_of_nonneg_left lead (show 0 ≤ depthAt data ^ order by unfold depthAt; positivity)
  have sign := (div_nonneg rising (by positivity : 0 ≤ 2 * √(2 * data.2))).trans_eq eq
  rw [div_mul_eq_mul_div, le_div_iff₀ positive]
  linarith only [first, second, last, sign]

theorem critical_growth (scale : Scale along deltas bases)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => (deltas idx ^ 2 * bases idx) ^ order) =O[along]
      (fun idx => deltas idx ^ 3 + route.bare laps (deltas idx, bases idx)) := by
  obtain ⟨size, _, bound⟩ := atlas.rising_depth inputs
  refine isBigO_iff.mpr ⟨size, ?_⟩
  filter_upwards [scale.positive, scale.recedes.eventually_gt_atTop 0, scale.toward.eventually bound, critical,
    scale.toward.eventually (atlas.factor_pos inputs.shape inputs.bias)] with idx pos big estimate zero good
  change 0 < route.bare laps (deltas idx, bases idx) at good
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (deltas idx ^ 2 * bases idx) ^ order),
    abs_of_pos (by positivity)]
  exact estimate zero.ge

theorem critical_depth (scale : Scale along deltas bases) (higher : order ≠ 0)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0) :=
  atlas.depth_criterion inputs.shape inputs.bias inputs.units scale higher (atlas.critical_growth inputs scale critical)

theorem all_critical_period (scale : Scale along deltas bases)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => route.periodAt laps (deltas idx) (bases idx) - periodModel fast slow fold height (deltas idx))
      =O[along] (fun _ => (1 : ℝ)) := by
  rcases eq_or_ne order 0 with rfl | higher
  · exact atlas.critical_period scale inputs critical
  exact atlas.higher_critical_period scale inputs higher critical (atlas.critical_depth inputs scale higher critical)

theorem uniform_period : ∃ size > 0, ∀ᶠ data in escaping, deriv (route.periodAt laps data.1) data.2 = 0 →
    |route.periodAt laps data.1 data.2 - periodModel fast slow fold height data.1| ≤ size := by
  let stationary := {data : Plane | deriv (route.periodAt laps data.1) data.2 = 0}
  have scale := universal_scale.subfilter (inf_le_left : escaping ⊓ 𝓟 stationary ≤ escaping)
  obtain ⟨size, bound⟩ := (atlas.all_critical_period inputs scale (eventually_inf_principal.mpr
    (Eventually.of_forall fun _ mem => mem))).bound
  refine ⟨|size| + 1, by positivity, ?_⟩
  filter_upwards [eventually_inf_principal.mp bound] with data limit
  intro zero
  have estimate := limit zero
  rw [Real.norm_eq_abs, norm_one, mul_one] at estimate
  exact estimate.trans ((le_abs_self _).trans (lt_add_one _).le)

end Assembled
end LongestPeriod.Passage

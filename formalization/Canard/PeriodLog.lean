module

public import Canard.ExitExpansion

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage
open Airy

def periodModel (fast slow : ℝ → ℝ) (fold height delta : ℝ) :=
  slowTime fast slow fold height / delta ^ 3 + jumpTime fast slow fold height * airyPole / delta +
    (jumpTime fast slow fold height * foldCorrection fast slow fold - deriv (density slow 0) fold) * logWidth delta

variable {fast slow weight : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {family : Index → Lap}

namespace Assembled

theorem critical_period (atlas : Atlas route laps) (scale : Scale along deltas bases)
    (localData : LocalData fast slow fold height lower upper 0 coeff)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => route.periodAt laps (deltas idx) (bases idx) - periodModel fast slow fold height (deltas idx))
      =O[along] (fun _ => (1 : ℝ)) := by
  have near := atlas.critical_datum scale localData critical
  have correction := (atlas.reindex scale).exit_period localData.shape localData.bias localData.units near
  refine ((atlas.critical_reduction scale localData critical).add correction).congr' ?_ EventuallyEq.rfl
  filter_upwards [scale.positive] with idx pos
  dsimp only [Route.periodAt, periodModel, Pi.add_apply]
  field_simp
  ring

theorem critical_integral (atlas : Atlas route laps) (scale : Scale along deltas bases)
    (localData : LocalData fast slow fold height lower upper 0 coeff) (reg : ContDiff ℝ ∞ weight)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => periodIntegral (field fast slow (deltas idx ^ 3) (biasAt laps (deltas idx) (bases idx)))
      (route.traceAt laps (deltas idx) (bases idx)) (route.periodAt laps (deltas idx) (bases idx)) weight -
      (weightedTime fast slow weight fold height / deltas idx ^ 3 +
        weightGain fast slow weight fold height * airyPole / deltas idx +
        (weightGain fast slow weight fold height * foldCorrection fast slow fold - deriv (weighted slow weight 0) fold) *
          logWidth (deltas idx))) =O[along] (fun _ => (1 : ℝ)) := by
  have near := atlas.critical_datum scale localData critical
  have approx := (atlas.reindex scale).weighted_expansion localData.shape localData.bias localData.units reg near
  have lossRate := atlas.critical_loss scale localData reg critical
  refine (scale_quotient (approx.sub lossRate) (scale.positive.mono fun _ pos => pow_pos pos 3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [scale.positive] with idx pos
  dsimp only [Route.periodAt, Route.traceAt, biasAt, Pi.sub_apply]
  field_simp
  ring

theorem higher_period (built : Assembled along deltas bases route family)
    (localData : LocalData fast slow fold height lower upper order coeff) (higher : order ≠ 0)
    (depths : Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0))
    (decay : (fun idx => Real.exp (-action (bases idx))) =O[along] deltas) :
    (fun idx => route.period (deltas idx) (family idx) - periodModel fast slow fold height (deltas idx))
      =O[along] (fun _ => (1 : ℝ)) := by
  have near := (built.airy_precision localData.shape localData.bias localData.units).trans
    ((isBigO_refl deltas along).add decay)
  have correction := built.exit_period localData.shape localData.bias localData.units near
  refine ((built.higher_reduction localData higher depths).add correction).congr' ?_ EventuallyEq.rfl
  filter_upwards [built.scale.positive] with idx pos
  simp only [periodModel, localData.finite.deriv_eq localData.shape localData.bias, ite_eq_right higher]
  field_simp
  ring

end Assembled
end LongestPeriod.Passage

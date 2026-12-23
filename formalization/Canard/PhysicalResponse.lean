module

public import Canard.ExitResponse

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def physicalScale (weight : Plane → ℝ) (data : Plane) := data.1 ^ 2 * weight data

theorem ScaledResponse.physical {scale : Plane → ℝ} {values : ℝ → ℝ → ℝ} {point gain : ℝ}
    (first : ScaledResponse scale values point gain) (offset : ℝ) :
    ScaledResponse (physicalScale scale) (fun delta label => offset + delta ^ 2 * values delta label) offset gain := by
  have small := ((universal_scale.small.pow 2).mul first.approaches).const_add offset
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] at small
  refine ScaledResponse.mk_real small ?_ (first.real.congr' ?_)
  · exact first.regular.mono fun _ reg => (reg.const_mul _).const_add _
  filter_upwards [first.regular, universal_scale.positive] with data reg pos
  have eq := ((reg.hasDerivAt.const_mul (data.1 ^ 2)).const_add offset).deriv
  rw [eq, physicalScale, mul_div_mul_left _ _ (pow_ne_zero 2 pos.ne')]

theorem FlatError.square {error : Plane → ℝ} (small : FlatError error) :
    Tendsto (fun data => error data / data.1 ^ 2) escaping (𝓝 0) := by
  have limit := (small.scaled 1).mul universal_scale.small
  rw [zero_mul] at limit
  refine limit.congr' ?_
  filter_upwards [universal_scale.positive] with data pos
  simp only [pow_one]
  field_simp

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.outScale (route : Route fast slow fold height) (laps : Plane → Lap) :=
  physicalScale (route.transmission laps)

def outgoingHeight (height : ℝ) (laps : Plane → Lap) (delta label : ℝ) :=
  exitAt height delta (laps (delta, label)).stop

def outgoingCost (slow : ℝ → ℝ) (fold : ℝ) (laps : Plane → Lap) (delta label : ℝ) :=
  let lap := laps (delta, label)
  cost slow (fun _ => 1) fold delta lap.bias lap.foldPath 0 lap.stop

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control

theorem outScale_pos : ∀ᶠ data in escaping, 0 < route.outScale laps data := by
  filter_upwards [built.transmitted_pos shape control, built.scale.positive] with data pos width
  exact mul_pos (pow_pos width 2) pos

include units

theorem physical_bias : ScaledResponse (route.outScale laps) (biasAt laps) 0 0 := by
  have first := built.bias_response shape control units
  have flat := built.relative_flat shape control (built.bias_flat shape control units)
  refine ScaledResponse.mk_real first.approaches first.regular (flat.square.congr fun data => ?_)
  simp only [Route.outScale, physicalScale, Route.transmission, div_eq_mul_inv, mul_inv_rev]
  ring

theorem physical_exit (basis : Airy.Basis) : ScaledResponse (route.outScale laps)
    (outgoingHeight height laps) height (airyGain basis) :=
  (built.exit_response shape control units basis).fst.physical height

theorem physical_cost (basis : Airy.Basis) : ScaledResponse (route.outScale laps)
    (outgoingCost slow fold laps) 0 (airyGain basis) := by
  apply ((built.exit_response shape control units basis).snd.physical 0).congr
  exact Eventually.of_forall fun data => by
    simp only [outgoing, exitPair, elapsed, outgoingCost, cost, integrand, weighted, density,
      speed, inner, one_mul, zero_add]

end Assembled
end LongestPeriod.Passage

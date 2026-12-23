module

public import Canard.BentProbe

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff gain : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

abbrev atTurns (route : Route fast slow fold height) (laps : Plane → Lap) := bending (stationaryFilter route laps)

def secondScale (order : ℕ) (test : Probe) := test.2 ^ 2 * test.1.1 ^ order

theorem turn_center : Tendsto (Prod.fst : Probe → Plane) (atTurns route laps) escaping :=
  source.mono_right stationary_finer

theorem turn_side (sign : ℝ) : Tendsto (shift sign) (atTurns route laps) escaping := result stationary_finer sign

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem fixed_price_test : Tendsto (fun test => difference (atFixed laps route.eta (entranceCost fast slow fold))
    test / secondScale 3 test) (atTurns route laps) (𝓝 (-(2 * coeff))) := by
  have enter := built.passage.entrance
  apply (bend_iff (scale := fun data => data.1 ^ 3) stationary_finer ?_).mpr
    ((built.fixed_price_jet localData).mono_left stationary_finer)
  filter_upwards [(enter.solutions.and (enter.boxes.and enter.escape.interior)).filter_mono stationary_finer]
    with data ready
  exact ready.1.cost_ready ready.2.1 localData.shape localData.bias ready.2.2

theorem fixed_entry_test (order : ℕ) : Tendsto (fun test => difference (atFixed laps route.eta
    (entryShot fast slow fold)) test / secondScale order test) (atTurns route laps) (𝓝 0) := by
  have ready := built.entry_branch localData.shape localData.bias localData.units
  apply (bend_iff (scale := fun data => data.1 ^ order) stationary_finer
    ((ready.filter_mono stationary_finer).mono fun _ here => BendReady.smooth here.2)).mpr
  exact (built.fixed_entry_jet localData.shape localData.bias localData.units order).mono_left stationary_finer

theorem fixed_datum_test : Tendsto (fun test => difference (atFixed laps route.eta (exitDatum fast slow fold))
    test / secondScale 1 test) (atTurns route laps) (𝓝 0) := by
  have ready := built.datum_branch localData.shape localData.bias localData.units
  apply (bend_iff (scale := fun data => data.1 ^ 1) stationary_finer
    ((ready.filter_mono stationary_finer).mono fun _ here => BendReady.smooth here.2)).mpr
  simpa only [pow_one, fixedJet] using built.fixed_datum_jet localData stationary_finer stationary_zero

theorem period_bend_iff : Tendsto (fun test => difference (fun data => route.scaledPeriod laps data.1) test /
    secondScale 3 test) (atTurns route laps) (𝓝 gain) ↔
    Tendsto (fun data : Plane => deriv (deriv (route.periodAt laps data.1)) data.2 / (2 * data.2))
      (stationaryFilter route laps) (𝓝 gain) := by
  have reg := (built.projection localData.shape localData.bias localData.units).filter_mono
    (stationary_finer (route := route) (laps := laps))
  have ready : ∀ᶠ data in stationaryFilter route laps, BendReady (route.scaledPeriod laps data.1) data.2 :=
    reg.mono fun _ projected => BendReady.smooth (contDiffAt_const.mul projected.derivative.2.2)
  rw [show secondScale 3 = quadraticScale (fun data => data.1 ^ 3) from rfl, bend_iff stationary_finer ready]
  apply tendsto_congr'
  filter_upwards [stationary_zero, built.scale.positive.filter_mono stationary_finer] with data zero pos
  have first : deriv (route.scaledPeriod laps data.1) = fun label =>
      data.1 ^ 3 * deriv (route.periodAt laps data.1) label := funext fun _ => deriv_const_mul_field _
  simp only [bendJet, first, deriv_const_mul_field, zero, mul_zero, zero_div, add_zero]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 pos.ne')]

end Assembled
end LongestPeriod.Passage

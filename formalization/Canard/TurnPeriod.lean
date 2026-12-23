module

public import Canard.TurnClosure

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem rest_turn : TinyTurn route laps 3 (alongLap (fun data => route.remaining laps data.1 data.2)) :=
  (built.physical_turn localData).2.lap_add ((built.center_turn localData).lap_add (built.outer_turn localData))

theorem period_turn : Tendsto (fun test => difference (fun data => route.scaledPeriod laps data.1) test /
    secondScale 3 test) (atTurns route laps) (𝓝 (-(2 * coeff))) := by
  let price := entranceCost fast slow fold
  have change := (built.row_transfer localData.shape localData.bias localData.units).2.2.down (by decide : 3 ≤ 26)
  have small := (change.add (built.rest_turn localData)).unscale (built.closing_turn localData)
  have total := (built.fixed_price_test localData).add small
  rw [add_zero] at total
  have eq : (fun data : Plane => route.scaledPeriod laps data.1 data.2) =ᶠ[escaping]
      fun data => onBranch laps route.eta price data.1 data.2 + route.remaining laps data.1 data.2 :=
    built.period_split localData.shape localData.bias
  apply total.congr'
  filter_upwards [alongLap_congr eq] with test same
  rw [alongLap_add, alongLap_eq] at same
  rw [← add_div, ← add_assoc]
  exact congrArg (· / _) same.symm

theorem stationary_limit : Tendsto (fun data => deriv (deriv (route.periodAt laps data.1)) data.2 /
    (2 * data.2)) (stationaryFilter route laps) (𝓝 (-(2 * coeff))) :=
  (built.period_bend_iff localData).mp (built.period_turn localData)

theorem stationary_negative : ∀ᶠ data in escaping, deriv (route.periodAt laps data.1) data.2 = 0 →
    deriv (deriv (route.periodAt laps data.1)) data.2 < 0 := by
  have neg := (built.stationary_limit localData).eventually (gt_mem_nhds
    (neg_neg_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) localData.positive)))
  have result : ∀ᶠ data in stationaryFilter route laps, deriv (deriv (route.periodAt laps data.1)) data.2 < 0 := by
    filter_upwards [neg, (built.scale.recedes.eventually_gt_atTop 0).filter_mono stationary_finer]
      with data bound pos
    exact neg_of_div_neg_left bound (mul_nonneg (by norm_num) pos.le)
  exact eventually_inf_principal.mp result

theorem stationary_curvature : ∀ᶠ data in escaping, deriv (route.periodAt laps data.1) data.2 = 0 →
    ∃ levels lengths paths, BiasContinuation fast slow (data.1 ^ 3) (laps data).bias (route.orbit data.1 (laps data))
      (route.period data.1 (laps data)) (mark fold height data.1 data.2) levels lengths paths ∧
      NegativeCurvature lengths (laps data).bias := by
  filter_upwards [built.stationary_negative localData, built.projection localData.shape localData.bias localData.units,
    built.scale.positive, built.scale.recedes.eventually_gt_atTop 0] with data neg projected pos big
  intro zero
  obtain ⟨levels, lengths, paths, branch, change⟩ := projected.coordinate localData.shape localData.bias pos big
  exact ⟨_, _, _, branch, change.curvature.mp ⟨zero, neg zero⟩⟩

end Assembled
end LongestPeriod.Passage

module

public import Canard.CentralShift

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff scale : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {value scalar : Probe → ℝ}

theorem TinyTurn.multiply (small : TinyTurn route laps order value)
    (limit : Tendsto scalar (atTurns route laps) (𝓝 scale)) : TinyTurn route laps order (fun test => scalar test * value test) := by
  have result := limit.mul small
  rw [mul_zero] at result
  exact result.congr fun test => (mul_div_assoc ..).symm

theorem bias_diff_eq (laps : Plane → Lap) (test : Probe) :
    turnBias laps test = -2 * ((laps test.1).bias - medianBias laps test) := by
  simp only [turnBias, difference, secondStep, biasAt, medianBias, shift, Prod.mk.eta]; ring

theorem load_ratio (small : TinyTurn route laps 30 (turnBias laps)) :
    Tendsto (fun test => test.2 ^ 2 / turnLoad laps test) (atTurns route laps) (𝓝 1) := by
  have limit := Tendsto.const_sub 1 small.abs
  rw [sub_zero] at limit
  apply limit.congr'
  filter_upwards [turn_pos, budget_pos 0] with test pos good
  rw [budget, pow_zero, mul_one] at good
  rw [budget, mul_comm (turnLoad laps test), ← div_div, ← div_self good.ne', ← sub_div, turnLoad, add_sub_cancel_right]

theorem TinyTurn.unscale (small : TinyTurn route laps order value) (bias : TinyTurn route laps 30 (turnBias laps)) :
    Tendsto (fun test => value test / secondScale order test) (atTurns route laps) (𝓝 0) := by
  have result := Tendsto.div small (load_ratio bias) one_ne_zero
  rw [zero_div] at result
  apply result.congr'
  filter_upwards [budget_pos 0, step_ne] with test good ne
  rw [budget, pow_zero, mul_one] at good
  simp only [Pi.div_apply, budget, secondScale]
  field_simp

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem median_defect : TinyTurn route laps 30 (fun test => (laps test.1).bias - medianBias laps test) := by
  have band := route.corridor.toBand
  obtain ⟨constant, test⟩ := built.median_trial localData
  have error := (TinyTurn.stride_sq (route := route) (laps := laps) (by decide : 30 < 16 + 16)).const_mul constant
  have edge := ((built.median_edge localData).down (by decide : 0 ≤ 13)).abs.up 30
  apply (error.add edge).dominated
  filter_upwards [test, turn_center.eventually built.runs, turn_center.eventually (built.scale.cube.eventually band.long),
    turn_center.eventually (built.scale.cube.eventually (band.cost_small route.scale 1 10)), turn_pos]
    with data trial actual long cheap pos
  apply (actual.circuit.closed.segment.defect_bias trial.1 band (pow_pos pos 3) actual.tiny.le long).trans
  rw [mul_one, ← pow_mul] at cheap
  apply add_le_add_right
  rw [mul_comm |medianEdge _ _ _|]
  exact mul_le_mul cheap.le (le_abs_self _) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)

theorem closing_turn : TinyTurn route laps 30 (turnBias laps) :=
  ((built.median_defect localData).const_mul (-2)).congr (Eventually.of_forall fun test => (bias_diff_eq _ test).symm)

theorem closing_bias_limit : Tendsto (fun test => turnBias laps test / secondScale 30 test)
    (atTurns route laps) (𝓝 0) := (built.closing_turn localData).unscale (built.closing_turn localData)

theorem center_turn : TinyTurn route laps 3 (alongLap (fun data =>
    Central.slowIntegral (fun _ => 1) route.cut (laps data).center)) := by
  have band := route.corridor.toBand
  obtain ⟨constant, trial⟩ := built.median_trial localData
  have sq := TinyTurn.stride_sq (route := route) (laps := laps) (by decide : 30 < 16 + 16)
  have source := (built.median_defect localData).abs.add (sq.const_mul constant)
  have small := (Branch.cube_pos_limit (turn_small (route := route) (laps := laps))).mono_right nhdsWithin_le_nhds
  have mass := small.sqrt.const_mul (Central.massCeiling route.cut route.low route.high route.scale)
  have noise := ((source.div_pow (order := 27) (more := 3)).div_const route.low).multiply mass
  have edge := (built.median_edge localData).const_mul (Central.amplitude route.cut route.low route.scale)
  have span := (edge.down (by decide : 3 ≤ 13)).add (noise.down (by decide : 3 ≤ 27))
  have square := (sq.down (by decide : 3 ≤ 30)).const_mul (1 / (2 * route.low ^ 3) * 4)
  apply ((square.add (span.const_mul (2 / route.low ^ 2))).const_mul (route.cut - -route.cut)).dominated
  filter_upwards [trial, turn_center.eventually built.runs, (turn_side 1).eventually built.runs,
    (turn_side (-1)).eventually built.runs, turn_pos] with test approx base first last pos
  have bound := base.circuit.closed.segment.average_payment band first.circuit.closed.segment
    last.circuit.closed.segment approx.2 (fun _ mem => base.circuit.closed.segment.defect_position approx.1 band
      (pow_pos pos 3) base.tiny.le mem)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_assoc, mul_comm _ (route.cut - -route.cut)] at bound
  exact bound

end Assembled
end LongestPeriod.Passage

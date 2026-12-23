module

public import Canard.CentralDefect

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff sign point : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {first last : Plane → ℝ}

def medianPath (laps : Plane → Lap) (test : Probe) :=
  Central.halfPath (laps (shift 1 test)).center (laps (shift (-1) test)).center

def medianBias (laps : Plane → Lap) (test : Probe) :=
  ((laps (shift 1 test)).bias + (laps (shift (-1) test)).bias) / 2

def medianEdge (cap : ℝ) (laps : Plane → Lap) (test : Probe) :=
  Central.edgeGap cap (laps test.1).center (medianPath laps test)

theorem TurnDrift.congr (limit : TurnDrift route laps order first sign 0) (same : first =ᶠ[escaping] last) :
    TurnDrift route laps order last sign 0 :=
  Drift.congr limit (turn_center.eventually same) ((turn_side sign).eventually same)

theorem TurnDrift.relative (limit : TurnDrift route laps order first sign 0) :
    Tendsto (fun test => |first test.1 - first (shift sign test)| / stride order test) (atTurns route laps) (𝓝 0) := by
  have bound := Drift.abs limit
  rw [abs_zero] at bound
  apply bound.congr'
  filter_upwards [turn_pos] with test pos
  rw [signed_abs _ pos, abs_sub_comm]
  rfl

theorem median_edge_eq (cap : ℝ) (laps : Plane → Lap) (test : Probe) :
    medianEdge cap laps test = (|alongLap (fun data => (laps data).center (-cap)) test| +
      |alongLap (fun data => (laps data).center cap) test|) / 2 := by
  have eq (point : ℝ) : (laps test.1).center point - medianPath laps test point =
      -alongLap (fun data => (laps data).center point) test / 2 := by
    simp only [alongLap, difference, secondStep, medianPath, Central.halfPath, shift, Prod.mk.eta]; ring
  rw [medianEdge, Central.edgeGap, eq, eq, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    add_div]

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built

theorem edge_first : (route.beforeSample laps).read (Branch.mirror fast) route.cut Prod.fst =ᶠ[escaping]
    fun data => (laps data).center (-route.cut) :=
  built.runs.mono fun _ run => run.circuit.closed.firstAt.symm

theorem edge_last : (route.afterSample laps).read fast route.cut Prod.fst =ᶠ[escaping]
    fun data => (laps data).center route.cut :=
  built.runs.mono fun _ run => run.circuit.closed.lastAt.symm

include localData

theorem median_edge : TinyTurn route laps 13 (medianEdge route.cut laps) := by
  have first := (built.before_turn localData).endpoint_limit.congr (alongLap_congr built.edge_first)
  have last := (built.after_turn localData).endpoint_limit.congr (alongLap_congr built.edge_last)
  exact ((first.abs.add last.abs).div_const 2).congr (Eventually.of_forall fun test => (median_edge_eq _ _ test).symm)

theorem center_shift (unit : |sign| = 1) (order : ℕ) : ∀ᶠ test in atTurns route laps,
    ∀ point ∈ Icc (-route.cut) route.cut,
      |(laps test.1).center point - (laps (shift sign test)).center point| ≤ stride order test := by
  have first := ((built.before_turn localData).endpoint_flat unit order).congr built.edge_first
  have last := ((built.after_turn localData).endpoint_flat unit order).congr built.edge_last
  have bias : TurnDrift route laps (order + 3) (fun data => (laps data).bias) sign 0 :=
    built.turn_bias localData.shape localData.bias localData.units sign _
  have sides := (first.relative.add last.relative).const_mul (Central.amplitude route.cut route.low route.scale)
  have small := ((Branch.cube_pos_limit (turn_small (route := route) (laps := laps))).mono_right nhdsWithin_le_nhds).sqrt
  have error := (small.const_mul (Central.massCeiling route.cut route.low route.high route.scale)).mul
    (bias.relative.div_const route.low)
  have total := sides.add error
  simp only [zero_add, zero_div, mul_zero] at total
  filter_upwards [total.eventually_le_const zero_lt_one, stride_pos order, turn_center.eventually built.runs,
    (turn_side sign).eventually built.runs, turn_pos] with test estimate good one two pos
  intro point mem
  apply (one.circuit.closed.segment.comparison two.circuit.closed.segment route.corridor.toBand
    (pow_pos pos 3) one.tiny.le mem).trans
  rw [← div_le_one good, Central.comparisonBound]
  apply le_trans _ estimate
  rw [stride_add, Probe.width]
  exact le_of_eq (by ring)

theorem median_trial : ∃ constant : ℝ, ∀ᶠ test in atTurns route laps,
    Central.Approximation fast slow (test.1.1 ^ 3) (medianBias laps test) route.cut route.low route.high
      (constant * stride 16 test ^ 2) (medianPath laps test) ∧
    ∀ point ∈ Icc (-route.cut) route.cut,
      |(laps (shift 1 test)).center point - (laps (shift (-1) test)).center point| ≤ 2 * stride 16 test := by
  obtain ⟨size, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (route.corridor.smooth.continuousOn (s := Icc (-route.cut) route.cut))
  have param (sign : ℝ) : TurnDrift route laps 16 (fun data => (laps data).bias) sign 0 :=
    built.turn_bias localData.shape localData.bias localData.units sign 16
  refine ⟨Central.avgCost route.low (1 + size) * 4, ?_⟩
  filter_upwards [built.center_shift localData abs_one 16,
    built.center_shift localData (sign := -1) (by norm_num) 16, (param 1).bound, (param (-1)).bound,
    (turn_side 1).eventually built.runs, (turn_side (-1)).eventually built.runs, turn_pos]
    with test first last left right one two pos
  have close (point : ℝ) (mem : point ∈ Icc (-route.cut) route.cut) :
      |(laps (shift 1 test)).center point - (laps (shift (-1) test)).center point| ≤ 2 * stride 16 test := by
    rw [two_mul]
    exact (abs_sub_le _ ((laps test.1).center point) _).trans
      (add_le_add ((abs_sub_comm ..).le.trans (first point mem)) (last point mem))
  refine ⟨?_, close⟩
  rw [show Central.avgCost route.low (1 + size) * 4 * stride 16 test ^ 2 =
    Central.avgCost route.low (1 + size) * (2 * stride 16 test) ^ 2 by ring]
  apply one.circuit.closed.segment.average two.circuit.closed.segment route.corridor.toBand (pow_pos pos 3) _ close
  · simp only [abs_zero, zero_add, one_mul] at left right
    rw [two_mul]
    exact (abs_sub_le _ (laps test.1).bias _).trans (add_le_add left ((abs_sub_comm ..).le.trans right))
  · exact fun _ mem => (abs_sub _ _).trans (add_le_add two.bounded (bound _ mem))

end Assembled
end LongestPeriod.Passage

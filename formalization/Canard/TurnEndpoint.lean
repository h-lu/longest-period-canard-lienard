module

public import Canard.LateCharge

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow curve speed : ℝ → ℝ} {fold height cut root level sign width radius : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order more : ℕ}

theorem TinyTurn.stride_sq (lt : order < more + more) :
    TinyTurn route laps order (fun test => stride more test ^ 2) := by
  apply TinyTurn.of_bound (bound := 1) lt
  filter_upwards [turn_pos] with test pos
  rw [abs_of_nonneg (sq_nonneg _), one_mul, stride, mul_pow, sq_abs, budget, pow_add, sq (test.1.1 ^ more)]
  exact mul_le_mul_of_nonneg_right (load_le laps test) (by positivity)

theorem StationSweep.slope_pos (side : StationSweep station line sign test radius) :
    Branch.moves station.small station.large * station.small ≤ pathSlope curve line test.1 (line.stop test.1) := by
  have pair := side.matched
  have mem : line.stop test.1 ∈ Icc (station.delay / 2) station.length :=
    ⟨(half_le_self station.window.long.le).trans pair.first.inside.1.le, pair.first.inside.2.le⟩
  have inside := pair.first.track.bounded (Icc_subset_Icc_left (half_pos station.window.long).le mem)
  have bound := pair.down _ pair.tiny _ _ _ pair.first.track _ mem
  rw [Branch.velocity_eq, neg_le_neg_iff, le_div_iff₀ (station.box.speed_pos pair.tiny inside)] at bound
  exact (mul_le_mul_of_nonneg_left (station.box.rates _ pair.tiny _ inside).1 station.box.moves_pos.le).trans bound

theorem StationFork.slip_bound (fork : StationFork station line test width radius) (short : test.1.1 ≤ 1) :
    |slip line test| ≤ (|stationCharge speed cut line test true (line.stop test.1)| +
      2 * station.travelCost * stride 13 test ^ 2) / (Branch.moves station.small station.large * station.small) := by
  have first := fork.both 1 abs_one
  have slope := first.slope_pos
  have pos := mul_pos station.box.moves_pos station.box.positive
  rw [le_div_iff₀' pos]
  apply (mul_le_mul_of_nonneg_right (slope.trans (le_abs_self _)) (abs_nonneg _)).trans
  rw [← abs_mul]
  have bound := fork.stopping_error (pow_le_one₀ first.matched.width.le short)
  rw [show stride 16 test = stride 13 test * test.1.1 ^ 3 from stride_add 13 3 test,
    mul_div_cancel_right₀ _ fork.broad.positive.ne', ← mul_assoc] at bound
  have result := abs_sub_le (pathSlope curve line test.1 (line.stop test.1) * slip line test)
    (-stationCharge speed cut line test true (line.stop test.1)) 0
  rw [sub_zero, sub_neg_eq_add, add_comm _ (stationCharge _ _ _ _ _ _), sub_zero, abs_neg] at result
  rw [add_comm |stationCharge _ _ _ _ _ _|]
  exact result.trans (add_le_add bound le_rfl)

theorem slip_eq (line : Branch.Sample Plane) (curve : ℝ → ℝ) (cut : ℝ) (test : Probe) :
    alongLap (line.read curve cut Prod.fst) test = slip line test / test.1.1 ^ 3 := by
  simp only [alongLap, difference, secondStep, Branch.Sample.read, Branch.datum, slip, residualAt,
    offsetAt, shift, Prod.mk.eta]
  ring

theorem stop_eq (line : Branch.Sample Plane) (test : Probe) :
    alongLap line.stop test = alongLap line.entry test + slip line test := by
  simp only [alongLap, difference, secondStep, slip, residualAt, offsetAt, shift, Prod.mk.eta]
  ring

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem slip_limit : TinyTurn route laps 16 (slip line) := by
  obtain ⟨_, _, forks⟩ := turn.forks zero_lt_one
  have error := (TinyTurn.stride_sq (route := route) (laps := laps) (by decide : 16 < 13 + 13)).const_mul
    (2 * station.travelCost)
  exact ((turn.ending_charge.abs.add error).div_const (Branch.moves station.small station.large * station.small)).dominated
    ((forks.and turn_short).mono fun _ here => here.1.slip_bound here.2)

theorem stop_limit : TinyTurn route laps 3 (alongLap line.stop) :=
  (turn.entry.add (turn.slip_limit.down (by decide))).congr (Eventually.of_forall fun test => (stop_eq line test).symm)

theorem endpoint_limit : TinyTurn route laps 13 (alongLap (line.read curve cut Prod.fst)) :=
  (turn.slip_limit.div_pow (order := 13) (more := 3)).congr (Eventually.of_forall fun test =>
    (slip_eq line curve cut test).symm)

theorem endpoint_control : TurnControl route laps 3 (line.read curve cut Prod.fst) :=
  TurnControl.real (fun _ unit => ⟨0, turn.endpoint unit⟩) (turn.endpoint_limit.down (by decide))

end TurnStation
end LongestPeriod.Passage

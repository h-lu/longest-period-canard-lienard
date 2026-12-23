module

public import Canard.ChargeMove

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow curve speed : ℝ → ℝ} {fold height cut root level size width factor : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {value : Probe → ℝ}

theorem TinyTurn.up (small : TinyTurn route laps order value) (more : ℕ) :
    TinyTurn route laps (order + more) (fun test => value test * test.1.1 ^ more) := by
  apply Tendsto.congr' _ small
  filter_upwards [turn_pos] with test pos
  rw [budget_add, mul_div_mul_right _ _ (pow_ne_zero more pos.ne')]

theorem TinyTurn.square_step (lt : order < 3) :
    TinyTurn route laps order (fun test => test.2 ^ 2 * test.1.1 ^ 3) := by
  apply TinyTurn.of_bound (bound := 1) lt
  filter_upwards [turn_pos] with test pos
  rw [abs_of_nonneg (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (load_le laps test) (by positivity)

theorem StationFork.starting_bound (fork : StationFork station line test width (factor * stride 3 test))
    (gauge : PotentialGauge curve speed cut station.zone width size) (short : test.1.1 ≤ 1) :
    |stationCharge speed cut line test true (2 * test.1.1) * test.1.1 ^ 3| ≤
      stationCap station line size factor test + station.span * |alongLap line.entry test| +
        2 * station.travelCost * factor ^ 2 * (test.2 ^ 2 * test.1.1 ^ 3) := by
  let clock := 2 * test.1.1
  let eps := test.1.1 ^ 3
  have pos := fork.broad.positive
  have modest := pow_le_one₀ (fork.both 1 abs_one).matched.width.le short (n := 3)
  have first := fork.starting_error modest
  have mem := fork.narrow.inside (left_mem_Icc.mpr fork.narrow.order)
  have base := fork.broad_charge gauge mem
  have slope : |pathSlope curve line test.1 clock| ≤ station.span / eps := by
    rw [pathSlope, Branch.slope, abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right (fork.broad.center.track.gap_bound station.box.toStrip mem) pos.le
  have initial := abs_sub_le (stationCharge speed cut line test true clock)
    (stationCharge speed cut line test false clock) 0
  rw [sub_zero, sub_zero] at initial
  have price := mul_le_mul_of_nonneg_right slope (abs_nonneg (alongLap line.entry test))
  rw [← abs_mul] at price
  have move := abs_sub_le (stationCharge speed cut line test true clock - stationCharge speed cut line test false clock)
    (pathSlope curve line test.1 clock * alongLap line.entry test) 0
  rw [sub_zero, sub_zero] at move
  rw [abs_mul, abs_of_pos pos]
  refine (mul_le_mul_of_nonneg_right (initial.trans (add_le_add (move.trans (add_le_add first price)) base)) pos.le).trans ?_
  rw [add_mul, add_mul, add_comm, ← add_assoc, add_right_comm]
  have cheap := mul_le_of_le_one_right ((abs_nonneg _).trans base) modest
  have sq : (factor * stride 3 test / test.1.1 ^ 3) ^ 2 = factor ^ 2 * test.2 ^ 2 := by
    rw [stride, ← mul_assoc, mul_div_cancel_right₀ _ pos.ne', mul_pow, sq_abs]
  rw [sq, show station.span / eps * |alongLap line.entry test| * test.1.1 ^ 3 =
      station.span * |alongLap line.entry test| by rw [mul_right_comm, div_mul_cancel₀ _ pos.ne']]
  linarith only [cheap]

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem starting_charge : TinyTurn route laps 0 (fun test =>
    stationCharge speed cut line test true (2 * test.1.1) * test.1.1 ^ 3) := by
  obtain ⟨width, size, gauge⟩ := station.gauge
  obtain ⟨factor, _, forks⟩ := turn.forks gauge.curve.wide
  have base := (turn.cap_small size factor).down (by decide : 0 ≤ 3)
  have change := (turn.entry.abs.const_mul station.span).down (by decide : 0 ≤ 3)
  have allowance := (TinyTurn.square_step (route := route) (laps := laps) (by decide : 0 < 3)).const_mul
    (2 * station.travelCost * factor ^ 2)
  exact ((base.add change).add allowance).dominated ((forks.and turn_short).mono fun _ here =>
    here.1.starting_bound gauge here.2)

theorem ending_charge : TinyTurn route laps 16 (fun test => stationCharge speed cut line test true (line.stop test.1)) := by
  obtain ⟨width, size, gauge⟩ := station.gauge
  obtain ⟨factor, _, forks⟩ := turn.forks gauge.curve.wide
  have initial := turn.starting_charge.abs.up 16
  have error := (turn.fine_error size).div_const (Branch.decay station.small station.large)
  have flat := (Branch.layer_limit (turn_small (route := route) (laps := laps)) station.box.decay_pos 10).eventually_le_const
    zero_lt_one
  have tiny := ((turn_small (route := route) (laps := laps)).mono_right nhdsWithin_le_nhds).const_mul 3
  rw [mul_zero] at tiny
  apply (initial.add error).dominated
  filter_upwards [forks, flat, turn_pos, turn_short, tiny.eventually_le_const station.window.long]
    with test fork small pos short room
  have grid := fork.narrow
  have bound := grid.decay gauge (right_mem_Icc.mpr grid.order)
  apply bound.trans
  apply add_le_add_left
  rw [abs_mul, abs_of_pos grid.positive, mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have duration : test.1.1 ≤ line.stop test.1 - 2 * test.1.1 := by
    rw [Probe.width] at room
    linarith [grid.center.inside.1]
  rw [Probe.width, ← pow_mul, div_le_iff₀ (by positivity), one_mul] at small
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left duration
    (div_pos station.box.decay_pos grid.positive).le))).trans
      (small.trans (pow_le_pow_of_le_one pos.le short (by decide)))

end TurnStation
end LongestPeriod.Passage

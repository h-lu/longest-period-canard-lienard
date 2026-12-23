module

public import Canard.StationBill

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow curve speed : ℝ → ℝ} {fold height lower upper cut root level sign coeff : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {first last : Plane → ℝ}

theorem alongLap_add (first last : Plane → ℝ) (test : Probe) :
    alongLap (fun data => first data + last data) test = alongLap first test + alongLap last test := by
  simp only [alongLap, difference, secondStep]; ring

theorem TinyTurn.lap_add (one : TinyTurn route laps order (alongLap first))
    (two : TinyTurn route laps order (alongLap last)) :
    TinyTurn route laps order (alongLap (fun data => first data + last data)) :=
  (one.add two).congr (Eventually.of_forall fun test => (alongLap_add first last test).symm)

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem common_limit : TinyTurn route laps 3 (commonBill speed line) := by
  obtain ⟨width, size, gauge⟩ := station.gauge
  obtain ⟨factor, _, forks⟩ := turn.forks gauge.curve.wide
  obtain ⟨cost, lip, fare⟩ := station.fare (weight := fun _ => 1) contDiff_const
  exact ((turn.price_small size factor).const_mul station.length).dominated
    (forks.mono fun _ fork => fork.common_bound gauge fare)

theorem rate_limit : TinyTurn route laps 3 (billRate speed cut line) := by
  obtain ⟨cost, lip, fare⟩ := station.fare (weight := fun _ => 1) contDiff_const
  obtain ⟨factor, _, forks⟩ := turn.forks zero_lt_one
  apply (turn.stop_limit.abs.const_mul cost).dominated
  filter_upwards [forks] with test fork
  have pair := (fork.both 1 abs_one).matched
  have inside := pair.first.track.bounded (show line.stop test.1 ∈ Icc 0 station.length from
    ⟨station.window.long.le.trans pair.first.inside.1.le, pair.first.inside.2.le⟩)
  rw [pair.first.hit] at inside
  rw [billRate, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (fare.bound _ pair.tiny _ inside) (abs_nonneg _)

theorem tail_limit (unit : |sign| = 1) : TinyTurn route laps 3 (tailBill speed cut line sign) := by
  obtain ⟨cost, lip, fare⟩ := station.fare (weight := fun _ => 1) contDiff_const
  obtain ⟨factor, _, forks⟩ := turn.forks zero_lt_one
  have ready := turn_center (route := route) (laps := laps) |>.eventually
    (universal_scale.cube.eventually (station.box.slope_bound station.window.long))
  apply ((stride_square (by decide : 0 < 3)).const_mul
    (2 * lip * (1 + travelFactor station * 2) * factor ^ 2)).dominated
  filter_upwards [forks, ready] with test fork bound
  have side := fork.both sign unit
  have pair := side.matched
  rw [mul_assoc (2 * lip * _), ← mul_pow]
  exact side.tail_bound fork.small fare (bound _ pair.near _ _ _ pair.last.track)

theorem payment : TinyTurn route laps 3 (alongLap (line.pay speed (fun _ => 1))) := by
  have first := turn.common_limit.add turn.rate_limit
  have both := (first.add (turn.tail_limit abs_one)).add (turn.tail_limit (sign := -1) (by norm_num))
  exact both.congr (Eventually.of_forall fun test => (total_bill speed cut line test).symm)

end TurnStation

def outerCost (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  (laps data).beforeCost slow (fun _ => 1) + route.jumpAt laps data.1 data.2 + (laps data).afterCost slow (fun _ => 1)

theorem Assembled.outer_turn (built : Atlas route laps)
    (localData : LocalData fast slow fold height lower upper 0 coeff) : TinyTurn route laps 3 (alongLap (outerCost route laps)) :=
  (((built.before_turn localData).payment.lap_add (built.jump_turn localData).2).lap_add
    (built.after_turn localData).payment)

end LongestPeriod.Passage

module

public import Canard.StationShift

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

def pathCharge (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (data : Plane) (clock : ℝ) :=
  potential speed cut (line.bias data) (line.path data clock)

def pathSlope (curve : ℝ → ℝ) (line : Branch.Sample Plane) (data : Plane) :=
  Branch.slope curve (data.1 ^ 3) (line.entry data) (line.path data)

def slip (line : Branch.Sample Plane) (test : Probe) := residualAt line 1 test + residualAt line (-1) test

variable {curve speed : ℝ → ℝ} {cut root level sign width radius : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}

namespace StationSweep
variable (side : StationSweep station line sign test radius)
include side

theorem shifted_mem {clock : ℝ} (mem : clock ∈ Icc (2 * test.1.1) (line.stop test.1)) :
    clock + offsetAt line sign test ∈ Icc 0 station.length := by
  have pair := side.matched
  exact ⟨by unfold offsetAt; linarith [mem.1, pair.width, (abs_le.mp pair.close).1],
    (add_le_add_left mem.2 _).trans pair.room⟩

theorem starting_error (short : test.1.1 ^ 3 ≤ 1) :
    let clock := 2 * test.1.1
    |pathCharge speed cut line (shift sign test) (clock + offsetAt line sign test) -
      pathCharge speed cut line (shift sign test) clock - pathSlope curve line test.1 clock * offsetAt line sign test| ≤
      station.travelCost * (radius / test.1.1 ^ 3) ^ 2 := by
  have pair := side.matched
  have mem : 2 * test.1.1 ∈ Icc 0 station.length :=
    ⟨by have := pair.width; positivity, pair.range.1.trans pair.range.2.1⟩
  have result := pair.last.track.shift_error (station := station) pair.pos short pair.near mem
    (side.shifted_mem (left_mem_Icc.mpr pair.range.1)) (pair.first.track.bounded mem) (side.path _ mem)
    (target := line.entry test.1 - 2 * test.1.1) (by rw [sub_sub_sub_cancel_right]; exact side.entry)
    (by rw [add_sub_cancel_left]; exact side.entry)
  rw [add_sub_cancel_left] at result
  exact result

theorem stopping_error (short : test.1.1 ^ 3 ≤ 1) :
    |potential speed cut (line.bias (shift sign test)) cut -
      pathCharge speed cut line (shift sign test) (line.stop test.1 + offsetAt line sign test) -
      pathSlope curve line test.1 (line.stop test.1) * residualAt line sign test| ≤
      station.travelCost * (stride 16 test / test.1.1 ^ 3) ^ 2 := by
  have pair := side.matched
  have mem := right_mem_Icc.mpr pair.range.1
  have first : line.stop test.1 ∈ Icc 0 station.length :=
    ⟨station.window.long.le.trans pair.first.inside.1.le, pair.first.inside.2.le⟩
  have last : line.stop (shift sign test) ∈ Icc 0 station.length :=
    ⟨station.window.long.le.trans pair.last.inside.1.le, pair.last.inside.2.le⟩
  have result := pair.last.track.shift_error (station := station) pair.pos short pair.near
    (side.shifted_mem mem) last (pair.first.track.bounded first) (side.aligned _ mem)
    (target := line.entry test.1 - line.stop test.1) (by
      have eq : line.entry (shift sign test) - (line.stop test.1 + offsetAt line sign test) -
          (line.entry test.1 - line.stop test.1) = 0 := by unfold offsetAt; ring
      rw [eq, abs_zero]
      exact (abs_nonneg _).trans side.stop) side.stop
  rw [pair.last.hit] at result
  exact result

end StationSweep

theorem stationCharge_eq (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (test : Probe)
    (aligned : Bool) (clock : ℝ) : stationCharge speed cut line test aligned clock =
    (pathCharge speed cut line (shift 1 test) (clockAt line 1 test aligned clock) -
      pathCharge speed cut line test.1 clock) +
    (pathCharge speed cut line (shift (-1) test) (clockAt line (-1) test aligned clock) -
      pathCharge speed cut line test.1 clock) := rfl

namespace StationFork
variable (fork : StationFork station line test width radius)
include fork

theorem starting_error (short : test.1.1 ^ 3 ≤ 1) :
    let clock := 2 * test.1.1
    |stationCharge speed cut line test true clock - stationCharge speed cut line test false clock -
      pathSlope curve line test.1 clock * alongLap line.entry test| ≤
      2 * (station.travelCost * (radius / test.1.1 ^ 3) ^ 2) := by
  have one := (fork.both 1 abs_one).starting_error short
  have two := (fork.both (-1) (by norm_num)).starting_error short
  have sum := (abs_add_le _ _).trans (add_le_add one two)
  have change : alongLap line.entry test = offsetAt line 1 test + offsetAt line (-1) test :=
    (turnSample_eq line.entry test).symm
  dsimp only
  rw [two_mul (station.travelCost * _), change, stationCharge_eq, stationCharge_eq]
  simp only [clockAt, Bool.false_eq_true, ite_false, ite_true, add_zero]
  apply le_trans _ sum
  exact le_of_eq (congrArg abs (by ring))

theorem stopping_error (short : test.1.1 ^ 3 ≤ 1) :
    |stationCharge speed cut line test true (line.stop test.1) +
      pathSlope curve line test.1 (line.stop test.1) * slip line test| ≤
      2 * (station.travelCost * (stride 16 test / test.1.1 ^ 3) ^ 2) := by
  have one := (fork.both 1 abs_one).stopping_error short
  have two := (fork.both (-1) (by norm_num)).stopping_error short
  have sum := (abs_add_le _ _).trans (add_le_add one two)
  have center : ∀ bias, potential speed cut bias cut = pathCharge speed cut line test.1 (line.stop test.1) := by
    intro bias
    simp only [pathCharge, fork.broad.center.hit, potential, sub_self, mul_zero]
  rw [center, center] at sum
  rw [two_mul, stationCharge_eq, slip, ← abs_neg]
  simp only [clockAt, ite_true]
  exact (le_of_eq (congrArg abs (by ring))).trans sum

end StationFork
end LongestPeriod.Passage

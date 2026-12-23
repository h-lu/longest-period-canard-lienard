module

public import Canard.StationDecay

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow curve speed : ℝ → ℝ} {fold height cut root level size width factor : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {value : Probe → ℝ}

theorem TinyTurn.div_const (small : TinyTurn route laps order value) (denom : ℝ) :
    TinyTurn route laps order (fun test => value test / denom) := by
  simpa only [div_eq_inv_mul] using small.const_mul denom⁻¹

def stationGap (line : Branch.Sample Plane) (order : ℕ) (factor : ℝ) (test : Probe) :=
  mismatch (turnSample line.bias test) (factor * stride order test) (factor * stride order test)

def stationCap (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane)
    (size factor : ℝ) (test : Probe) :=
  size * (|alongLap line.initial test| + stationGap line 3 factor test) +
    stationError line test false size (factor * stride 3 test) / Branch.decay station.small station.large

def priceCap (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane)
    (size factor : ℝ) (test : Probe) :=
  size * (size * (stationCap station line size factor test + size * stationGap line 3 factor test) +
    stationGap line 3 factor test)

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem gap_small (pos : 0 < order) (le : order ≤ 29) (factor : ℝ) :
    TinyTurn route laps order (stationGap line order factor) := by
  apply (((turn.bias.down le).abs).add ((stride_square pos).const_mul (factor ^ 2))).congr
  exact Eventually.of_forall fun test => by simp only [stationGap, mismatch, turnSample_eq, sq]; ring

theorem cap_small (size factor : ℝ) : TinyTurn route laps 3 (stationCap station line size factor) := by
  have gap := turn.gap_small (by decide : 0 < 3) (by decide) factor
  have initial := (turn.initial.abs.add gap).const_mul size
  have error := ((gap.const_mul size).const_mul (1 + size)).add turn.entry.abs
  exact initial.add (error.div_const _)

theorem price_small (size factor : ℝ) : TinyTurn route laps 3 (priceCap station line size factor) := by
  have gap := turn.gap_small (by decide : 0 < 3) (by decide) factor
  exact ((((turn.cap_small size factor).add (gap.const_mul size)).const_mul size).add gap).const_mul size

theorem fine_error (size : ℝ) :
    TinyTurn route laps 16 (fun test => stationError line test true size (stride 16 test)) := by
  have gap := turn.gap_small (by decide : 0 < 16) (by decide) 1
  apply ((gap.const_mul size).const_mul (1 + size)).congr
  exact Eventually.of_forall fun test => by simp only [stationError, stationGap, forcing, one_mul,
    ite_true, abs_zero, add_zero]

end TurnStation

namespace StationFork
variable (fork : StationFork station line test width (factor * stride 3 test))
  (gauge : PotentialGauge curve speed cut station.zone width size)
include fork

theorem start_eq : (stationPos line test false 0).total = alongLap line.initial test := by
  have plus := (fork.both _ abs_one).matched
  have minus := (fork.both (-1) (by norm_num)).matched
  simp only [stationPos, clockAt, Bool.false_eq_true, ite_false, add_zero, Stencil.total_centered,
    plus.first.start, plus.last.start, minus.last.start]
  rfl

include gauge

theorem broad_charge {clock : ℝ} (mem : clock ∈ Icc 0 station.length) :
    |stationCharge speed cut line test false clock| ≤ stationCap station line size factor test := by
  have grid := fork.broad
  have start := grid.initial_bound gauge
  rw [fork.start_eq] at start
  have decay := grid.decay gauge mem
  have tiny := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
    (div_pos station.box.decay_pos grid.positive).le (sub_nonneg.mpr mem.1)))
  exact decay.trans (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) tiny).trans start) le_rfl)

theorem broad_price {clock : ℝ} (mem : clock ∈ Icc 0 station.length) :
    |fareTotal speed (turnSample line.bias test) (stationPos line test false clock)| ≤
      priceCap station line size factor test :=
  gauge.price_bound (fork.broad.fit mem) (gauge.position_bound (fork.broad.fit mem) (fork.broad_charge gauge mem))

end StationFork
end LongestPeriod.Passage

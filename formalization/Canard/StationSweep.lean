module

public import Canard.TurnStation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow curve speed : ℝ → ℝ} {fold height sign gain cut root level wide large : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}

def offsetAt (line : Branch.Sample Plane) (sign : ℝ) (test : Probe) :=
  line.entry (shift sign test) - line.entry test.1

def residualAt (line : Branch.Sample Plane) (sign : ℝ) (test : Probe) :=
  line.stop (shift sign test) - (line.stop test.1 + offsetAt line sign test)

structure StationSweep (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane)
    (sign : ℝ) (test : Probe) (wide : ℝ) : Prop where
  matched : Branch.Aligned station (test.1.1 ^ 3) test.1.1 (line.bias test.1) (line.bias (shift sign test))
    (line.entry test.1) (line.entry (shift sign test)) (line.initial test.1) (line.initial (shift sign test))
    (line.path test.1) (line.path (shift sign test)) (line.stop test.1) (line.stop (shift sign test))
  bias : |line.bias (shift sign test) - line.bias test.1| ≤ stride 16 test
  entry : |offsetAt line sign test| ≤ wide
  path : ∀ clock ∈ Icc 0 station.length, |line.path (shift sign test) clock - line.path test.1 clock| ≤ wide
  aligned : ∀ clock ∈ Icc (2 * test.1.1) (line.stop test.1),
    |line.path (shift sign test) (clock + offsetAt line sign test) - line.path test.1 clock| ≤ stride 16 test
  stop : |residualAt line sign test| ≤ stride 16 test

theorem StationSweep.mono (sweep : StationSweep station line sign test wide) (le : wide ≤ large) :
    StationSweep station line sign test large :=
  ⟨sweep.matched, sweep.bias, sweep.entry.trans le, fun _ mem => (sweep.path _ mem).trans le, sweep.aligned, sweep.stop⟩

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem late_limit (unit : |sign| = 1) (power : ℕ) : Tendsto (fun test =>
    station.narrow Probe.width (line.pull Prod.fst) (line.pull (shift sign)) test / stride (2 * power) test)
    (atTurns route laps) (𝓝 0) := by
  obtain ⟨gain, change⟩ := turn.drift sign
  have runs := turn.paired unit change
  have flat := Branch.layer_limit runs.small station.box.decay_pos power
  have eps := (Branch.cube_pos_limit runs.small).mono_right nhdsWithin_le_nhds
  have start := (runs.wide.mul eps).add (runs.entry.abs.const_mul (station.span / station.small))
  have param := Drift.abs (turn.param sign (2 * power))
  have limit := (((start.const_mul station.large).mul flat).add
    ((param.mul_const (station.span / station.small)).div_const (Branch.decay station.small station.large))).div_const
      station.small
  simp only [abs_zero, zero_mul, mul_zero, zero_div, add_zero] at limit
  apply limit.congr'
  filter_upwards [turn_pos] with test pos
  rw [signed_abs _ pos, signed_abs _ pos]
  simp only [Branch.Station.narrow, Branch.Station.late, Branch.response, Branch.Sample.pull, Function.comp_apply,
    Probe.width, zero_add, stride, pow_mul]
  generalize station.broad _ _ test = amount
  generalize Real.exp _ = factor
  field_simp

theorem endpoint_flat (unit : |sign| = 1) (order : ℕ) : TurnDrift route laps order (line.read curve cut Prod.fst) sign 0 := by
  obtain ⟨gain, change⟩ := turn.drift sign
  have runs := turn.paired unit change
  have late := (turn.late_limit unit (order + 2)).eventually_le_const station.box.moves_pos
  apply tiny_stride (more := order + 1) (bound := 1) (by omega)
  filter_upwards [runs.matched, late, turn_pos, turn_short, stride_pos (2 * (order + 2))]
    with test pair bound pos short good
  have fine := (div_le_iff₀' station.box.moves_pos).mpr ((div_le_iff₀ good).mp bound)
  simp only [Function.comp_apply, Branch.Sample.read, Branch.datum, shift, ← sub_div,
    abs_div, abs_of_pos (pow_pos pos 3), one_mul]
  rw [div_le_iff₀ (pow_pos pos 3), ← stride_add]
  apply le_trans _ (stride_mono pos short (show order + 1 + 3 ≤ 2 * (order + 2) by omega))
  apply le_trans _ (pair.stop_bound.trans fine)
  simp only [Branch.Sample.pull, Function.comp_apply, shift]
  exact le_of_eq (congrArg abs (by ring))

theorem sweep (unit : |sign| = 1) : ∃ factor ≥ 1, ∀ᶠ test in atTurns route laps,
    StationSweep station line sign test (factor * stride 3 test) := by
  obtain ⟨gain, change⟩ := turn.drift sign
  have runs := turn.paired unit change
  let size := station.wide 0 |gain| 0
  let factor := max (|gain| + 1) (size + 1)
  have first : 1 ≤ factor := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_left ..)
  have early := runs.wide.eventually_le_const (lt_add_one size)
  have late := (turn.late_limit unit 8).eventually_le_const (lt_min zero_lt_one station.box.moves_pos)
  have tiny := Drift.abs (turn.param sign 16)
  rw [abs_zero] at tiny
  refine ⟨factor, first, ?_⟩
  filter_upwards [turn_pos, runs.matched, early, late, change.bound, tiny.eventually_le_const zero_lt_one,
    stride_pos 3, stride_pos 16] with test pos pair broad narrow bound small low high
  rw [signed_abs _ pos] at small broad
  have fine := (div_le_iff₀ high).mp narrow
  have tight := fine.trans (mul_le_of_le_one_left high.le (min_le_left ..))
  refine ⟨pair, ((div_le_iff₀ high).mp small).trans_eq (one_mul _),
    bound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) low.le), ?_, ?_, ?_⟩
  · intro clock mem
    rw [abs_sub_comm]
    exact (pair.wide_bound mem).trans (((div_le_iff₀ low).mp broad).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) low.le))
  · intro clock mem
    rw [abs_sub_comm]
    exact (pair.late_bound mem).trans tight
  · apply pair.stop_bound.trans
    rw [div_le_iff₀' station.box.moves_pos]
    exact fine.trans (mul_le_mul_of_nonneg_right (min_le_right ..) high.le)

theorem sweeps : ∃ factor ≥ 1, ∀ᶠ test in atTurns route laps,
    StationSweep station line 1 test (factor * stride 3 test) ∧
    StationSweep station line (-1) test (factor * stride 3 test) := by
  obtain ⟨left, first, forward⟩ := turn.sweep abs_one
  obtain ⟨right, _, backward⟩ := turn.sweep (sign := -1) (by norm_num)
  refine ⟨max left right, first.trans (le_max_left ..), ?_⟩
  filter_upwards [forward, backward, stride_pos 3] with test one two pos
  exact ⟨one.mono (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le),
    two.mono (mul_le_mul_of_nonneg_right (le_max_right ..) pos.le)⟩

end TurnStation
end LongestPeriod.Passage

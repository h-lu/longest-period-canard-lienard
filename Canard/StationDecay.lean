module

public import Canard.StationCharge

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

def stationError (line : Branch.Sample Plane) (test : Probe) (aligned : Bool) (size radius : ℝ) :=
  (1 + size) * (size * mismatch (turnSample line.bias test) radius radius) + |forcing line test aligned|

variable {curve speed fast slow : ℝ → ℝ} {fold height cut root level : ℝ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}
  {aligned : Bool} {start stop width size radius clock factor : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace StationGrid
variable (grid : StationGrid station line test aligned start stop width radius)
  (gauge : PotentialGauge curve speed cut station.zone width size)
include grid gauge

theorem decay (mem : clock ∈ Icc start stop) :
    |stationCharge speed cut line test aligned clock| ≤ |stationCharge speed cut line test aligned start| *
      Real.exp (-(Branch.decay station.small station.large / test.1.1 ^ 3 * (clock - start))) +
      stationError line test aligned size radius / Branch.decay station.small station.large := by
  let velocity := Branch.rate curve speed (test.1.1 ^ 3) (line.bias test.1) (line.path test.1)
  let field := stationCharge speed cut line test aligned
  let noise := fun time => (((stationPos line test aligned time).map curve).total - forcing line test aligned) /
    test.1.1 ^ 3 - velocity time * field time
  have diff (time : ℝ) (inside : time ∈ Icc start stop) :
      HasDerivAt field (velocity time * field time + noise time) time := by
    apply (grid.derivative inside).congr_deriv
    rw [show noise time = _ from rfl, add_sub_cancel]
  have bound (time : ℝ) (inside : time ∈ Icc start stop) :
      |noise time| ≤ stationError line test aligned size radius / test.1.1 ^ 3 := by
    let row := stationPos line test aligned time
    have rate : velocity time = feedbackRate curve speed (turnSample line.bias test).center row.center / test.1.1 ^ 3 := by
      change -(deriv curve (line.path test.1 time) / (speed (line.path test.1 time) - line.bias test.1) /
        test.1.1 ^ 3) = deriv curve (line.path test.1 time) / (line.bias test.1 - speed (line.path test.1 time)) /
          test.1.1 ^ 3
      rw [← neg_sub (speed _), div_neg, neg_div]
    unfold noise
    rw [rate, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos grid.positive, sub_right_comm]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (gauge.feedback_error (grid.fit inside)) le_rfl)) grid.positive.le
  have result := linear_decay grid.order (div_pos station.box.decay_pos grid.positive)
    (le_refl |field start|) ((grid.center.track.rate_continuous station.box grid.tiny).mono grid.inside) diff
    (fun _ inside => grid.center.track.contraction station.box grid.positive grid.tiny (grid.inside inside)) bound _ mem
  rwa [envelope, div_div_div_cancel_right₀ grid.positive.ne'] at result

theorem initial_bound : |stationCharge speed cut line test aligned start| ≤
    size * (|(stationPos line test aligned start).total| + mismatch (turnSample line.bias test) radius radius) := by
  have fit := grid.fit (left_mem_Icc.mpr grid.order)
  have estimate := gauge.primitive.estimate fit.inside (fit.param.pair fit.position) fit.short
  rw [Real.norm_eq_abs, Stencil.total_pair, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at estimate
  refine estimate.trans (mul_le_mul_of_nonneg_left ?_ gauge.curve.nonneg)
  rw [mismatch, ← add_assoc]
  exact add_le_add_left (max_le (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))) _

end StationGrid

structure StationFork (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane)
    (test : Probe) (width radius : ℝ) : Prop where
  both : ∀ sign, |sign| = 1 → StationSweep station line sign test radius
  short : radius ≤ width
  small : stride 16 test ≤ radius

namespace StationFork
variable (fork : StationFork station line test width radius)
include fork

theorem broad : StationGrid station line test false 0 station.length width radius := by
  have first := fork.both 1 abs_one
  have last := fork.both (-1) (by norm_num)
  have pair := first.matched
  refine ⟨pair.first.track.length_nonneg, Subset.rfl, pair.pos, pair.tiny, pair.first, ?_,
    Stencil.centered_close ((Real.dist_eq _ _).trans_le (first.bias.trans fork.small))
      ((Real.dist_eq _ _).trans_le (last.bias.trans fork.small)), ?_, fork.short⟩
  · intro sign unit
    have other := (fork.both sign unit).matched
    exact ⟨other.near, other.last, fun _ mem => by simpa [clockAt] using mem⟩
  intro time mem
  simp only [stationPos, clockAt, Bool.false_eq_true, ite_false, add_zero]
  exact Stencil.centered_close ((Real.dist_eq _ _).trans_le (first.path _ mem))
    ((Real.dist_eq _ _).trans_le (last.path _ mem))

theorem narrow : StationGrid station line test true (2 * test.1.1) (line.stop test.1) width (stride 16 test) := by
  have first := fork.both 1 abs_one
  have last := fork.both (-1) (by norm_num)
  have pair := first.matched
  refine ⟨pair.range.1, Icc_subset_Icc (mul_nonneg (by norm_num) pair.width.le) pair.range.2.1,
    pair.pos, pair.tiny, pair.first, ?_, Stencil.centered_close ((Real.dist_eq _ _).trans_le first.bias)
      ((Real.dist_eq _ _).trans_le last.bias), ?_, fork.small.trans fork.short⟩
  · intro sign unit
    have other := (fork.both sign unit).matched
    refine ⟨other.near, other.last, ?_⟩
    intro time mem
    simp only [clockAt, ite_true]
    exact ⟨by unfold offsetAt; linarith [mem.1, pair.width, (abs_le.mp other.close).1],
      (add_le_add_left mem.2 _).trans other.room⟩
  exact fun _ mem => Stencil.centered_close ((Real.dist_eq _ _).trans_le (first.aligned _ mem))
    ((Real.dist_eq _ _).trans_le (last.aligned _ mem))

end StationFork

theorem TurnStation.forks (turn : TurnStation route laps station line) (wide : 0 < width) :
    ∃ factor ≥ 1, ∀ᶠ test in atTurns route laps, StationFork station line test width (factor * stride 3 test) := by
  obtain ⟨factor, first, both⟩ := turn.sweeps
  have tiny := (stride_limit (route := route) (laps := laps) 3).const_mul factor
  rw [mul_zero] at tiny
  refine ⟨factor, first, ?_⟩
  filter_upwards [both, turn_pos, turn_short, tiny.eventually_le_const wide, stride_pos 3]
    with test pair pos short valid good
  refine ⟨?_, valid, (stride_mono pos short (by decide : 3 ≤ 16)).trans (le_mul_of_one_le_left good.le first)⟩
  intro sign unit
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp unit with rfl | rfl
  · exact pair.1
  exact pair.2

end LongestPeriod.Passage

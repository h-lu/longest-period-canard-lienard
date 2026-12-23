module

public import Canard.RowLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod

variable {Space Target : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem QuadraticBound.near {func : Space → Target} {point : Space} (smooth : ContDiffAt ℝ 2 func point) :
    ∃ width size, QuadraticBound func (closedBall point width) width size := by
  obtain ⟨constant, region, around, lip⟩ := (smooth.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  let size := ‖fderiv ℝ func point‖ + 1
  have bound := (smooth.continuousAt_fderiv (by norm_num)).norm.tendsto.eventually_le_const
    (show ‖fderiv ℝ func point‖ < size from lt_add_one _)
  have all := (eventually_mem_set.mpr around).and ((smooth.eventually (by simp)).and bound)
  obtain ⟨rad, pos, within⟩ := nhds_basis_closedBall.eventually_iff.mp all
  have short : rad / 2 ≤ rad := half_le_self pos.le
  refine ⟨_, _, of_lipschitz (region := closedBall point rad) (size := size) (half_pos pos)
    (by unfold size; positivity) ?_ ?_ ?_ (lip.mono fun _ mem => (within mem).1)⟩
  · exact fun _ mem => closedBall_subset_closedBall' ((add_le_add le_rfl
      (mem_closedBall.mp mem)).trans_eq (add_halves rad))
  · exact fun _ mem => (within mem).2.1.differentiableAt (by norm_num)
  · exact fun _ mem => (within (closedBall_subset_closedBall short mem)).2.2

namespace Passage
open BentProbe

def stride (order : ℕ) (test : Probe) := |test.2| * test.1.1 ^ order

def turnSample {Space : Type*} (read : Plane → Space) (test : Probe) :=
  Stencil.centered (read test.1) (read (shift 1 test)) (read (shift (-1) test))

structure TurnControl {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (order : ℕ) (read : Plane → Space) : Prop where
  short : ∃ size ≥ 0, ∀ᶠ test in atTurns route laps,
    (turnSample read test).Close (size * stride order test) (size * stride order test)
  small : TinyTurn route laps order (fun test => ‖(turnSample read test).total‖)

variable {fast slow : ℝ → ℝ} {fold height : ℝ} {route : Route fast slow fold height}
  {laps : Plane → Lap} {order : ℕ} {read : Plane → Space} {other : Plane → Target}

theorem stride_pos (order : ℕ) : ∀ᶠ test in atTurns route laps, 0 < stride order test := by
  filter_upwards [turn_pos, step_ne] with test pos ne
  exact mul_pos (abs_pos.mpr ne) (pow_pos pos _)

theorem stride_limit (order : ℕ) : Tendsto (stride order) (atTurns route laps) (𝓝 0) := by
  have small := (turn_small (route := route) (laps := laps)).mono_right nhdsWithin_le_nhds
  have limit := (step (along := stationaryFilter route laps)).mono_right nhdsWithin_le_nhds
  have bound := limit.abs.mul (small.pow order)
  rw [abs_zero, zero_mul] at bound
  exact bound

theorem stride_square (pos : 0 < order) : TinyTurn route laps order (fun test => stride order test ^ 2) := by
  apply TinyTurn.of_bound (bound := 1) (more := order + order) (by omega)
  filter_upwards [turn_pos] with test width
  rw [abs_of_nonneg (sq_nonneg _), stride, mul_pow, sq_abs, one_mul, budget, pow_add, sq (test.1.1 ^ order)]
  exact mul_le_mul_of_nonneg_right (load_le laps test) (by positivity)

theorem turnSample_eq (read : Plane → ℝ) (test : Probe) : (turnSample read test).total = alongLap read test :=
  Stencil.total_centered _ _ _

theorem TinyTurn.zero (route : Route fast slow fold height) (laps : Plane → Lap) (order : ℕ) :
    TinyTurn route laps order (fun _ => 0) := by simp [TinyTurn]; exact tendsto_const_nhds

namespace TurnControl

omit [NormedSpace ℝ Space] in
theorem const (route : Route fast slow fold height) (laps : Plane → Lap) (order : ℕ) (value : ℝ → Space) :
    TurnControl route laps order (fun data => value data.1) := by
  refine ⟨⟨0, le_rfl, ?_⟩, (TinyTurn.zero route laps order).congr ?_⟩
  · exact Eventually.of_forall fun test => Stencil.centered_close (by simp [shift]) (by simp [shift])
  · exact Eventually.of_forall fun test => by simp [turnSample, Stencil.centered, Stencil.total, shift]

omit [NormedSpace ℝ Space] [NormedSpace ℝ Target] in
theorem pair (one : TurnControl route laps order read) (two : TurnControl route laps order other) :
    TurnControl route laps order (fun data => (read data, other data)) := by
  obtain ⟨left, first, small⟩ := one.short
  obtain ⟨right, last, tiny⟩ := two.short
  refine ⟨⟨left + right, add_nonneg first last, ?_⟩, (one.small.add two.small).dominated ?_⟩
  · filter_upwards [small, tiny, stride_pos order] with test low high pos
    have large := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := left) last) pos.le
    have big := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := right) first) pos.le
    exact (low.mono large large).pair (high.mono big big)
  · refine Eventually.of_forall fun test => ?_
    change |‖((turnSample read test).pair (turnSample other test)).total‖| ≤ _
    rw [abs_of_nonneg (norm_nonneg _), Stencil.total_pair, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem apply {func : Space → ℝ} {point : Space} (input : TurnControl route laps order read) (pos : 0 < order)
    (limit : Tendsto read escaping (𝓝 point)) (reg : ContDiffAt ℝ ∞ func point) :
    TinyTurn route laps order (alongLap (fun data => func (read data))) := by
  obtain ⟨width, size, bound⟩ := QuadraticBound.near (contDiffAt_infty.mp reg 2)
  obtain ⟨factor, _, small⟩ := input.short
  have near := (limit.comp (turn_center (route := route) (laps := laps))).eventually
    (eventually_mem_set.mpr (closedBall_mem_nhds _ bound.wide))
  have short := (stride_limit (route := route) (laps := laps) order).const_mul factor
  rw [mul_zero] at short
  apply ((input.small.add ((stride_square pos).const_mul (factor ^ 2))).const_mul size).dominated
  filter_upwards [small, near, short.eventually_le_const bound.wide] with test close here valid
  rw [← turnSample_eq, ← Real.norm_eq_abs, ← mul_pow, sq]
  exact bound.estimate (test := turnSample read test) here close valid

theorem map_pair {func : Space → Plane} {point : Space} {first last : Plane → ℝ}
    (input : TurnControl route laps order read) (pos : 0 < order) (limit : Tendsto read escaping (𝓝 point))
    (reg : ContDiffAt ℝ ∞ func point) (eq : ∀ᶠ data in escaping, func (read data) = (first data, last data)) :
    TinyTurn route laps order (alongLap first) ∧ TinyTurn route laps order (alongLap last) := by
  refine ⟨(input.apply pos limit reg.fst).congr (alongLap_congr ?_),
    (input.apply pos limit reg.snd).congr (alongLap_congr ?_)⟩
  · exact eq.mono fun _ here => congrArg Prod.fst here
  · exact eq.mono fun _ here => congrArg Prod.snd here

end TurnControl
end Passage
end LongestPeriod

module

public import Canard.Periodize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LongestPeriod

def Observed (rhs : Plane → Plane) (trace : Set Plane) (entry leave : Plane) (duration : ℝ)
    (observable : Plane → ℝ) (amount : ℝ) : Prop :=
  0 < duration ∧ ∃ trajectory : ℝ → Plane, Follows rhs trajectory (Icc 0 duration) ∧
    trajectory 0 = entry ∧ trajectory duration = leave ∧ trajectory '' Icc 0 duration = trace ∧
    (∫ time in (0 : ℝ)..duration, observable (trajectory time)) = amount

def scaled (eps : ℝ) (weight : ℝ → ℝ) (point : Plane) := eps * weight point.1

theorem scaled_continuous (eps : ℝ) {weight : ℝ → ℝ} (regular : Continuous weight) :
    Continuous (scaled eps weight) := continuous_const.mul (regular.comp continuous_fst)

variable {rhs : Plane → Plane} {trace first last : Set Plane} {entry pivot leave : Plane}
  {duration early late amount one two start stop : ℝ} {observable coord velocity : Plane → ℝ}
  {domain : Set ℝ} {price : ℝ → ℝ}

theorem TraceSegment.observe (segment : TraceSegment rhs trace entry leave duration)
    (initial : coord entry = start) (final : coord leave = stop)
    (regular : ContinuousOn price domain) (cont : Continuous velocity)
    (change : ∀ (path : ℝ → Plane) (time : ℝ), HasDerivAt path (rhs (path time)) time →
      HasDerivAt (coord ∘ path) (velocity (path time)) time)
    (formula : ∀ state ∈ trace, coord state ∈ domain ∧ price (coord state) * velocity state = observable state) :
    Observed rhs trace entry leave duration observable (∫ level in start..stop, price level) := by
  obtain ⟨pos, path, follows, fromEq, toEq, image⟩ := segment
  refine ⟨pos, path, follows, fromEq, toEq, image, ?_⟩
  have inside (time : ℝ) (mem : time ∈ uIcc 0 duration) : path time ∈ trace := by
    rw [← image]
    exact mem_image_of_mem _ (by rwa [uIcc_of_le pos.le] at mem)
  have diff (time : ℝ) (mem : time ∈ uIcc 0 duration) :
      HasDerivAt (coord ∘ path) ((velocity ∘ path) time) time :=
    change path time (follows _ (by rwa [uIcc_of_le pos.le] at mem))
  have slope : ContinuousOn (velocity ∘ path) (uIcc 0 duration) := by
    rw [uIcc_of_le pos.le]
    exact cont.comp_continuousOn (HasDerivAt.continuousOn follows)
  have valid : (coord ∘ path) '' uIcc 0 duration ⊆ domain := by
    rintro _ ⟨time, mem, rfl⟩
    exact (formula _ (inside time mem)).1
  have subst := intervalIntegral.integral_comp_mul_deriv' diff slope (regular.mono valid)
  rw [Function.comp_apply, Function.comp_apply, fromEq, toEq, initial, final] at subst
  exact (intervalIntegral.integral_congr fun time mem => (formula _ (inside time mem)).2.symm).trans subst

theorem Observed.append (left : Observed rhs first entry pivot early observable one)
    (right : Observed rhs last pivot leave late observable two) (regular : Continuous observable) :
    Observed rhs (first ∪ last) entry leave (early + late) observable (one + two) := by
  obtain ⟨pos, before, firstODE, initial, leftEnd, rfl, rfl⟩ := left
  obtain ⟨length, after, lastODE, rightEnd, final, rfl, rfl⟩ := right
  have join := leftEnd.trans rightEnd.symm
  have combined := firstODE.concatenate lastODE join
  refine ⟨add_pos pos length, _, combined, (concatenate_first _ _ pos.le).trans initial, ?_,
    concatenate_image pos length join, ?_⟩
  · rw [concatenate_last join (le_add_of_nonneg_right length.le), add_sub_cancel_left, final]
  have cont : ContinuousOn (fun time => observable (concatenate before after early time)) (Icc 0 (early + late)) :=
    regular.comp_continuousOn (HasDerivAt.continuousOn combined)
  have order := le_add_of_nonneg_right (a := early) length.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc_right order)).intervalIntegrable_of_Icc pos.le)
    ((cont.mono (Icc_subset_Icc_left pos.le)).intervalIntegrable_of_Icc order)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le pos.le]
    exact fun _ mem => congrArg observable (concatenate_first _ _ mem.2)
  · have shift := intervalIntegral.integral_comp_sub_right (a := early) (b := early + late)
      (fun time => observable (after time)) early
    rw [sub_self, add_sub_cancel_left] at shift
    rw [← shift]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le order]
    exact fun _ mem => congrArg observable (concatenate_last join mem.1)

theorem Observed.full_period (closed : Observed rhs trace entry entry duration observable amount)
    (smooth : ContDiff ℝ 1 rhs) {path : ℝ → Plane} (sol : Solves rhs path) (image : range path = trace) :
    (∫ time in (0 : ℝ)..duration, observable (path time)) = amount := by
  obtain ⟨pos, arc, follows, first, last, covers, measured⟩ := closed
  obtain ⟨full, solution, periodic, same, traceEq⟩ := follows.periodize pos (last.trans first.symm)
  obtain ⟨phase, shift⟩ := (solution.shift_iff smooth ⟨pos, periodic⟩ sol).mp
    (traceEq.trans (covers.trans image.symm))
  have moved := intervalIntegral.integral_comp_add_right (a := 0) (b := duration)
    (fun time => observable (full time)) phase
  rw [zero_add, add_comm duration phase] at moved
  have fixed := (periodic.comp observable).intervalIntegral_add_eq phase 0
  rw [zero_add] at fixed
  refine (intervalIntegral.integral_congr (fun time _ => congrArg observable (shift time))).trans
    (moved.trans (fixed.trans (Eq.trans ?_ measured)))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pos.le]
  exact fun _ mem => congrArg observable (same mem)

theorem first_change (rhs : Plane → Plane) (path : ℝ → Plane) (time : ℝ)
    (sol : HasDerivAt path (rhs (path time)) time) : HasDerivAt (Prod.fst ∘ path) (rhs (path time)).1 time :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time sol

theorem second_change (rhs : Plane → Plane) (path : ℝ → Plane) (time : ℝ)
    (sol : HasDerivAt path (rhs (path time)) time) : HasDerivAt (Prod.snd ∘ path) (rhs (path time)).2 time :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time sol

end LongestPeriod

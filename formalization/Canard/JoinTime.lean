module

public import Canard.PhysicalTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

section
variable {State : Type} {before after : ℝ → State} {start stop cut time : ℝ}

def splice (before after : ℝ → State) (cut time : ℝ) := if time ≤ cut then before time else after time

theorem splice_early (before after : ℝ → State) (early : time ≤ cut) :
    splice before after cut time = before time := ite_eq_left early

theorem splice_late (join : before cut = after cut) (late : cut ≤ time) :
    splice before after cut time = after time := by
  rcases late.eq_or_lt with rfl | strict
  · exact (splice_early _ _ le_rfl).trans join
  · exact ite_eq_right strict.not_ge

theorem splice_deriv [NormedAddCommGroup State] [NormedSpace ℝ State]
    {rate : ℝ → State → State} (join : before cut = after cut)
    (first : ∀ time ∈ Icc start cut, HasDerivAt before (rate time (before time)) time)
    (last : ∀ time ∈ Icc cut stop, HasDerivAt after (rate time (after time)) time) :
    ∀ time ∈ Icc start stop, HasDerivAt (splice before after cut) (rate time (splice before after cut time)) time := by
  intro time mem
  let value := rate time (splice before after cut time)
  have past (early : time ≤ cut) : HasDerivWithinAt (splice before after cut) value (Iic cut) time := by
    have diff : HasDerivAt before value time := by
      unfold value
      rw [splice_early _ _ early]
      exact first time ⟨mem.1, early⟩
    exact diff.hasDerivWithinAt.congr (fun _ inside => splice_early _ _ inside) (splice_early _ _ early)
  have future (late : cut ≤ time) : HasDerivWithinAt (splice before after cut) value (Ici cut) time := by
    have diff : HasDerivAt after value time := by
      unfold value
      rw [splice_late join late]
      exact last time ⟨late, mem.2⟩
    exact diff.hasDerivWithinAt.congr (fun _ inside => splice_late join inside) (splice_late join late)
  rcases lt_trichotomy time cut with early | rfl | late
  · exact (past early.le).hasDerivAt (Iic_mem_nhds early)
  · exact ((past le_rfl).union (future le_rfl)).hasDerivAt (by simp [Iic_union_Ici])
  · exact (future late.le).hasDerivAt (Ici_mem_nhds late)

end

variable {rhs : Plane → Plane} {first second : ℝ → Plane} {initial middle final : Plane}
  {early late : ℝ} {former latter : Set Plane}

def concatenate (first second : ℝ → Plane) (early : ℝ) :=
  splice first (fun time => second (time - early)) early

theorem concatenate_first (first second : ℝ → Plane) {time : ℝ} (short : time ≤ early) :
    concatenate first second early time = first time := splice_early _ _ short

theorem concatenate_last (join : first early = second 0) {time : ℝ} (long : early ≤ time) :
    concatenate first second early time = second (time - early) :=
  splice_late (after := fun time => second (time - early)) (by simpa using join) long

theorem Follows.concatenate (left : Follows rhs first (Icc 0 early)) (right : Follows rhs second (Icc 0 late))
    (join : first early = second 0) : Follows rhs (LongestPeriod.concatenate first second early) (Icc 0 (early + late)) := by
  refine splice_deriv (rate := fun _ => rhs) (by simpa using join) left ?_
  intro time mem
  have inside : time - early ∈ Icc 0 late := ⟨sub_nonneg.mpr mem.1, by linarith [mem.2]⟩
  simpa only [one_smul, Function.comp_def] using
    (right _ inside).scomp time ((hasDerivAt_id' time).sub_const early)

theorem concatenate_image (pos : 0 < early) (length : 0 < late) (join : first early = second 0) :
    concatenate first second early '' Icc 0 (early + late) = first '' Icc 0 early ∪ second '' Icc 0 late := by
  ext point
  constructor
  · rintro ⟨time, mem, rfl⟩
    rcases le_total time early with short | long
    · exact Or.inl ⟨time, ⟨mem.1, short⟩, (concatenate_first _ _ short).symm⟩
    · exact Or.inr ⟨time - early, ⟨sub_nonneg.mpr long, by linarith [mem.2]⟩, (concatenate_last join long).symm⟩
  · rintro (⟨time, mem, rfl⟩ | ⟨time, mem, rfl⟩)
    · exact ⟨time, ⟨mem.1, by linarith [mem.2]⟩, concatenate_first _ _ mem.2⟩
    · refine ⟨early + time, ⟨add_nonneg pos.le mem.1, by linarith [mem.2]⟩, ?_⟩
      rw [concatenate_last join (by linarith [mem.1]), add_sub_cancel_left]

theorem TraceSegment.append (left : TraceSegment rhs former initial middle early)
    (right : TraceSegment rhs latter middle final late) :
    TraceSegment rhs (former ∪ latter) initial final (early + late) := by
  obtain ⟨pos, first, one, start, stop, rfl⟩ := left
  obtain ⟨length, second, two, beginEq, endEq, rfl⟩ := right
  have join := stop.trans beginEq.symm
  refine ⟨add_pos pos length, concatenate first second early, one.concatenate two join,
    (concatenate_first _ _ pos.le).trans start, ?_, concatenate_image pos length join⟩
  rw [concatenate_last join (le_add_of_nonneg_right length.le), add_sub_cancel_left, endEq]

theorem TraceSegment.reverse (segment : TraceSegment (fun state => -rhs state) former initial final early) :
    TraceSegment rhs former final initial early := by
  obtain ⟨pos, path, follow, start, stop, rfl⟩ := segment
  have within (time : ℝ) (inside : time ∈ Icc 0 early) : early - time ∈ Icc 0 early :=
    ⟨sub_nonneg.mpr inside.2, sub_le_self _ inside.1⟩
  refine ⟨pos, fun time => path (early - time), ?_, by simpa using stop, by simpa using start, ?_⟩
  · intro time inside
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using
      (follow _ (within time inside)).scomp time ((hasDerivAt_id' time).const_sub early)
  · ext point
    constructor
    · rintro ⟨time, mem, rfl⟩
      exact ⟨early - time, within time mem, rfl⟩
    · rintro ⟨time, mem, rfl⟩
      exact ⟨early - time, within time mem, by simp⟩

theorem TraceSegment.compact (segment : TraceSegment rhs former initial final early) : IsCompact former := by
  obtain ⟨_, path, follow, _, _, rfl⟩ := segment
  exact isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn follow)

end LongestPeriod

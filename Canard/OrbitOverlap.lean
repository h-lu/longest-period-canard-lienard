module

public import Canard.Nearby
public import Canard.AnchorUnique

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {rhs : Plane → Plane} {entry leave point : Plane} {arc trace : Set Plane} {duration elapsed : ℝ}

theorem TraceSegment.endpoints (segment : TraceSegment rhs arc entry leave elapsed) : entry ∈ arc ∧ leave ∈ arc := by
  obtain ⟨positive, curve, _, rfl, rfl, rfl⟩ := segment
  exact ⟨mem_image_of_mem _ (left_mem_Icc.mpr positive.le), mem_image_of_mem _ (right_mem_Icc.mpr positive.le)⟩

theorem TraceSegment.on_cycle (segment : TraceSegment rhs arc entry leave elapsed) (cycle : Cycle rhs trace duration)
    (smooth : ContDiff ℝ 1 rhs) (inside : point ∈ arc) (hit : point ∈ trace) : arc ⊆ trace := by
  obtain ⟨curve, sol, rfl, base, least⟩ := cycle.through hit
  obtain ⟨pos, path, follows, _, _, rfl⟩ := segment
  obtain ⟨start, mem, shared⟩ := inside
  let moved := fun time => curve (time + -start)
  have solves : Solves rhs moved := sol.shift _
  have same : path start = moved start := by simpa only [moved, add_neg_cancel, base] using shared
  have cont : ContinuousOn path (Icc 0 elapsed) := HasDerivAt.continuousOn follows
  let region := path '' Icc 0 elapsed ∪ range curve
  obtain ⟨size, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cont).union (sol.compact least.1)) smooth.locallyLipschitz.locallyLipschitzOn
  have small (time : ℝ) (here : time ∈ Icc 0 elapsed) : path time ∈ region := Or.inl (mem_image_of_mem _ here)
  have big (time : ℝ) : moved time ∈ region := Or.inr (mem_range_self _)
  have early : EqOn path moved (Icc 0 start) := by
    have sub : Icc 0 start ⊆ Icc 0 elapsed := Icc_subset_Icc_right mem.2
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => rhs) (s := fun _ => region) (K := size)
      (fun _ _ => lip) (cont.mono sub) (fun _ here => (follows _ (sub (Ioc_subset_Icc_self here))).hasDerivWithinAt)
      (fun _ here => small _ (sub (Ioc_subset_Icc_self here))) solves.continuous.continuousOn
      (fun _ _ => (solves _).hasDerivWithinAt) (fun _ _ => big _) same
  have late : EqOn path moved (Icc start elapsed) := by
    have sub : Icc start elapsed ⊆ Icc 0 elapsed := Icc_subset_Icc_left mem.1
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => rhs) (s := fun _ => region) (K := size)
      (fun _ _ => lip) (cont.mono sub) (fun _ here => (follows _ (sub (Ico_subset_Icc_self here))).hasDerivWithinAt)
      (fun _ here => small _ (sub (Ico_subset_Icc_self here))) solves.continuous.continuousOn
      (fun _ _ => (solves _).hasDerivWithinAt) (fun _ _ => big _) same
  rintro _ ⟨time, here, rfl⟩
  refine ⟨time + -start, Eq.symm ?_⟩
  rcases le_total time start with before | after
  · exact early ⟨here.1, before⟩
  exact late ⟨after, here.2⟩

namespace Competitor.Turns

variable {fast slow : ℝ → ℝ} {eps bias center peak west east pos level other : ℝ} {path : ℝ → Plane}
  (turns : Turns fast slow eps bias center duration peak west east path)
include turns

theorem negative_time (low : level < fast pos) (mem : (pos, level) ∈ range path) :
    ∃ time ∈ Icc 0 west ∪ Icc east duration, path time = (pos, level) := by
  obtain ⟨time, here, eq⟩ := (show (pos, level) ∈ path '' Icc 0 duration by rwa [turns.image])
  refine ⟨time, ?_, eq⟩
  rcases le_or_gt time west with early | after
  · exact Or.inl ⟨here.1, early⟩
  rcases le_or_gt east time with late | before
  · exact Or.inr ⟨late, here.2⟩
  have high := turns.eastward ⟨after, before⟩
  rw [velocity, eq] at high
  exact (low.not_ge (sub_pos.mp high).le).elim

theorem across {early late : ℝ} (first : early ∈ Icc 0 west) (last : late ∈ Icc east duration)
    (eq : abscissa path early = abscissa path late) : path early = path late := by
  have beginAt := left_mem_Icc.mpr turns.outward.inside.1.le
  have finishAt := right_mem_Icc.mpr turns.inward.inside.2.le
  have one := (turns.departing.antitoneOn beginAt first first.1).trans_eq turns.base
  have two := turns.finish.symm.trans_le (turns.returning.antitoneOn last finishAt last.2)
  have hit := le_antisymm one (two.trans_eq eq.symm)
  have start := turns.departing.injOn first beginAt (hit.trans turns.base.symm)
  have stop := turns.returning.injOn last finishAt (eq.symm.trans (hit.trans turns.finish.symm))
  rw [start, stop, turns.closed]

theorem lower_unique (low : level < fast pos) (one : (pos, level) ∈ range path)
    (below : other < fast pos) (two : (pos, other) ∈ range path) : level = other := by
  obtain ⟨first, early, left⟩ := turns.negative_time low one
  obtain ⟨last, late, right⟩ := turns.negative_time below two
  have eq : abscissa path first = abscissa path last := (congrArg Prod.fst left).trans (congrArg Prod.fst right).symm
  have same : path first = path last := by
    rcases early with early | early <;> rcases late with late | late
    · exact congrArg path (turns.departing.injOn early late eq)
    · exact turns.across early late eq
    · exact (turns.across late early eq.symm).symm
    exact congrArg path (turns.returning.injOn early late eq)
  exact congrArg Prod.snd (left.symm.trans (same.trans right))

end Competitor.Turns
end LongestPeriod

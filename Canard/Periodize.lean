module

public import Canard.JoinTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {rhs : Plane → Plane} {path full : ℝ → Plane} {duration early late : ℝ}
  {former latter : Set Plane} {initial final point : Plane}

theorem periodic_solve (positive : 0 < duration) (periodic : Function.Periodic full duration)
    (follow : Follows rhs path (Icc 0 duration)) (same : EqOn full path (Icc 0 duration)) : Solves rhs full := by
  have basic (time : ℝ) (inside : time ∈ Ico 0 duration) : HasDerivAt full (rhs (full time)) time := by
    rcases inside.1.eq_or_lt with zero | pos
    · subst time
      have right : HasDerivWithinAt full (rhs (full 0)) (Ici 0) 0 := by
        have eq := same (left_mem_Icc.mpr positive.le)
        rw [eq]
        exact ((follow 0 (left_mem_Icc.mpr positive.le)).hasDerivWithinAt.congr
          (s := Icc 0 duration) (fun _ mem => same mem) eq).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE positive)
      have left : HasDerivWithinAt full (rhs (full 0)) (Iic 0) 0 := by
        have eq : full 0 = path (0 + duration) := (periodic 0).symm.trans
          (same (by simpa using right_mem_Icc.mpr positive.le))
        have diff : HasDerivAt (fun time => path (time + duration)) (rhs (full 0)) 0 := by
          rw [eq]
          simpa only [Function.comp_def, one_smul] using (follow (0 + duration)
            (by simpa using right_mem_Icc.mpr positive.le)).scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const duration)
        refine diff.hasDerivWithinAt.congr_of_eventuallyEq ?_ eq
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_neg_of_pos positive))]
          with time nonpos good
        have early : time ≤ 0 := nonpos
        exact (periodic time).symm.trans (same ⟨by linarith, by linarith⟩)
      exact (left.union right).hasDerivAt (by simp [Iic_union_Ici])
    · have eq : full =ᶠ[𝓝 time] path := by
        filter_upwards [Icc_mem_nhds pos inside.2] with _ mem
        exact same mem
      rw [eq.eq_of_nhds]
      exact (follow _ (Ico_subset_Icc_self inside)).congr_of_eventuallyEq eq
  intro time
  let shift := toIcoDiv positive 0 time • duration
  have reduced : time - shift ∈ Ico 0 duration := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico positive 0 time
  have invariant : Function.Periodic full shift := periodic.zsmul _
  have diff := (basic _ reduced).scomp time ((hasDerivAt_id' time).sub_const shift)
  simpa only [Function.comp_def, one_smul, invariant.sub_eq] using diff

theorem Follows.periodize (follow : Follows rhs path (Icc 0 duration)) (positive : 0 < duration)
    (join : path duration = path 0) :
    ∃ full, Solves rhs full ∧ Function.Periodic full duration ∧ EqOn full path (Icc 0 duration) ∧
      range full = path '' Icc 0 duration := by
  let full := path ∘ toIcoMod positive 0
  have periodic : Function.Periodic full duration := (toIcoMod_periodic positive 0).comp path
  have inside : EqOn full path (Ico 0 duration) := fun _ mem =>
    congrArg path ((toIcoMod_eq_self positive).mpr (by rwa [zero_add]))
  have same : EqOn full path (Icc 0 duration) := by
    intro time mem
    rcases mem.2.eq_or_lt with rfl | short
    · have eq := periodic 0
      rw [zero_add] at eq
      exact eq.trans ((inside ⟨le_rfl, positive⟩).trans join.symm)
    exact inside ⟨mem.1, short⟩
  refine ⟨full, periodic_solve positive periodic follow same, periodic, same, ?_⟩
  rw [← periodic.image_Icc positive 0, zero_add, same.image_eq]

theorem least_of_single_visit (positive : 0 < duration) (periodic : Function.Periodic full duration)
    {mark : ℝ} (valid : mark ∈ Icc 0 duration)
    (once : ∀ time ∈ Icc 0 duration, full time = full mark → time = mark) :
    IsLeast (periods full) duration := by
  refine ⟨⟨positive, periodic⟩, ?_⟩
  rintro candidate ⟨pos, per⟩
  by_contra! short
  rcases le_total (mark + candidate) duration with early | late
  · have eq := once _ ⟨add_nonneg valid.1 pos.le, early⟩ (per mark)
    linarith
  · have eq := once (mark + candidate - duration) ⟨sub_nonneg.mpr late, by linarith [valid.2]⟩
      ((periodic.sub_eq _).trans (per mark))
    linarith

theorem TraceSegment.cycle (left : TraceSegment rhs former initial final early)
    (right : TraceSegment rhs latter final initial late)
    (decreasing : ∀ state ∈ former, (rhs state).1 < 0) (visit : point ∈ former) (avoid : point ∉ latter) :
    Cycle rhs (former ∪ latter) (early + late) := by
  obtain ⟨pos, first, one, start, stop, rfl⟩ := left
  obtain ⟨length, second, two, beginEq, endEq, rfl⟩ := right
  have join := stop.trans beginEq.symm
  have endPoint : concatenate first second early (early + late) = concatenate first second early 0 := by
    rw [concatenate_last join (le_add_of_nonneg_right length.le), add_sub_cancel_left, endEq,
      concatenate_first _ _ pos.le, start]
  obtain ⟨full, sol, period, same, trace⟩ := (one.concatenate two join).periodize (add_pos pos length) endPoint
  rw [concatenate_image pos length join] at trace
  have step (time : ℝ) (mem : time ∈ Icc 0 early) : HasDerivAt (fun time => (first time).1)
      (rhs (first time)).1 time :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time (one _ mem)
  have anti : StrictAntiOn (fun time => (first time).1) (Icc 0 early) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..) (HasDerivAt.continuousOn step) ?_
    intro time mem
    rw [(step _ (interior_subset mem)).deriv]
    exact decreasing _ (mem_image_of_mem _ (interior_subset mem))
  have small : Icc 0 early ⊆ Icc 0 (early + late) := Icc_subset_Icc_right (le_add_of_nonneg_right length.le)
  have firstPart : EqOn full first (Icc 0 early) := fun _ mem =>
    (same (small mem)).trans (concatenate_first _ _ mem.2)
  obtain ⟨mark, inside, rfl⟩ := visit
  refine ⟨full, sol, trace, ⟨early, ?_⟩, least_of_single_visit (add_pos pos length) period (small inside) ?_⟩
  · intro equal
    rw [firstPart (right_mem_Icc.mpr pos.le), firstPart (left_mem_Icc.mpr pos.le)] at equal
    exact (anti (left_mem_Icc.mpr pos.le) (right_mem_Icc.mpr pos.le) pos).ne (congrArg Prod.fst equal)
  · intro time mem equal
    rw [firstPart inside] at equal
    rcases le_total time early with short | long
    · have here : time ∈ Icc 0 early := ⟨mem.1, short⟩
      rw [firstPart here] at equal
      exact anti.injOn here inside (congrArg Prod.fst equal)
    · rw [same mem, concatenate_last join long] at equal
      exact (avoid ⟨time - early, ⟨sub_nonneg.mpr long, by linarith [mem.2]⟩, equal⟩).elim

end LongestPeriod

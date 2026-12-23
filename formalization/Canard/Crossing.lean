module

public import Canard.Wing

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure Crossing (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) : Prop where
  whereAt : base ∈ Icc 0 cap
  initial : path (-base) = 0
  equation : EquationOn fast slow fold (inner delta bias) path (Icc (-cap) 0)
  above : ∀ depth ∈ Icc 0 cap, |path (-depth)| ≤ wall depth
  below : ∀ depth ∈ Icc 0 cap, 2 ≤ depth → gap depth ≤ |depth - base| → √depth / 16 ≤ |path (-depth)|
  positive : ∀ depth ∈ Icc 0 cap, base < depth → 0 < path (-depth)
  negative : ∀ depth ∈ Icc 0 cap, depth < base → 0 < depth → path (-depth) < 0
  nonpositive : ∀ depth ∈ Icc 0 base, path (-depth) ≤ 0

variable {fast slow past future path : ℝ → ℝ} {fold height lower upper delta bias cap base : ℝ}

def splice (base : ℝ) (past future : ℝ → ℝ) (level : ℝ) :=
  if level ≤ -base then past (-level - base) else -future (base + level)

theorem splice_left {level : ℝ} (early : level ≤ -base) :
    splice base past future level = past (-level - base) := ite_eq_left early

theorem splice_right (pastZero : past 0 = 0) (futureZero : future 0 = 0)
    {level : ℝ} (late : -base ≤ level) : splice base past future level = -future (base + level) := by
  rcases late.eq_or_lt with rfl | strict
  · simp [splice, pastZero, futureZero]
  · exact ite_eq_right strict.not_ge

theorem splice_equation (left : Wing fast slow fold delta bias cap base 1 (cap - base) past)
    (right : Wing fast slow fold (-delta) bias cap base (-1) base future) :
    EquationOn fast slow fold (inner delta bias) (splice base past future) (Icc (-cap) 0) := by
  intro level member
  let value := slope fast slow fold (inner delta bias) level (splice base past future level)
  have before (early : level ≤ -base) :
      HasDerivWithinAt (splice base past future) value (Iic (-base)) level := by
    have inside : -level - base ∈ Icc 0 (cap - base) := ⟨by linarith, by linarith [member.1]⟩
    have diff := (left.equation _ inside).comp level ((hasDerivAt_id' level).neg.sub_const base)
    have rate : HasDerivAt (fun point => past (-point - base)) value level := by
      apply diff.congr_deriv
      simp only [value, splice_left early, slope, numerator, wingRate, inner, one_mul, zero_add,
        show base + (-level - base) = -level by ring]
      ring
    exact rate.hasDerivWithinAt.congr (fun _ earlier => splice_left earlier) (splice_left early)
  have after (late : -base ≤ level) :
      HasDerivWithinAt (splice base past future) value (Ici (-base)) level := by
    have inside : base + level ∈ Icc 0 base := ⟨by linarith, by linarith [member.2]⟩
    have diff := ((right.equation _ inside).comp level ((hasDerivAt_id' level).const_add base)).neg
    have rate : HasDerivAt (fun point => -future (base + point)) value level := by
      apply diff.congr_deriv
      simp only [value, splice_right left.initial right.initial late, slope, numerator, wingRate, speed,
        inner, mul_neg, neg_mul, neg_sq, one_mul, zero_add, mul_one]
      ring
    exact rate.hasDerivWithinAt.congr (fun _ later => splice_right left.initial right.initial later)
      (splice_right left.initial right.initial late)
  rcases lt_trichotomy level (-base) with early | rfl | late
  · exact (before early.le).hasDerivAt (Iic_mem_nhds early)
  · exact ((after le_rfl).union (before le_rfl)).hasDerivAt (by simp [Ici_union_Iic])
  · exact (after late.le).hasDerivAt (Ici_mem_nhds late)

theorem crossing_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (whereAt : base ∈ Icc 0 cap) :
    ∃ path, Crossing fast slow fold delta bias cap base path := by
  have leftIn (time : ℝ) (member : time ∈ Icc 0 (cap - base)) : base + 1 * time ∈ Icc 0 cap :=
    ⟨by linarith [member.1, whereAt.1], by linarith [member.2]⟩
  have rightIn (time : ℝ) (member : time ∈ Icc 0 base) : base + -1 * time ∈ Icc 0 cap :=
    ⟨by linarith [member.2], by linarith [member.1, whereAt.2]⟩
  obtain ⟨past, left⟩ := wing_exists shape control box (by norm_num) (sub_nonneg.mpr whereAt.2) leftIn
  obtain ⟨future, right⟩ := wing_exists shape control box.reverse (by norm_num) whereAt.1 rightIn
  have leftTime (depth : ℝ) (inside : depth ∈ Icc 0 cap) (early : base ≤ depth) :
      depth - base ∈ Icc 0 (cap - base) := ⟨sub_nonneg.mpr early, sub_le_sub_right inside.2 _⟩
  have rightTime (depth : ℝ) (inside : depth ∈ Icc 0 base) : base - depth ∈ Icc 0 base :=
    ⟨sub_nonneg.mpr inside.2, sub_le_self _ inside.1⟩
  have pastEq (depth : ℝ) (early : base ≤ depth) :
      splice base past future (-depth) = past (depth - base) := by rw [splice_left (neg_le_neg early), neg_neg]
  have futureEq (depth : ℝ) (late : depth ≤ base) :
      splice base past future (-depth) = -future (base - depth) :=
    splice_right left.initial right.initial (neg_le_neg late)
  have prev (depth : ℝ) : base + 1 * (depth - base) = depth := by ring
  have next (depth : ℝ) : base + -1 * (base - depth) = depth := by ring
  refine ⟨splice base past future, whereAt, by rw [pastEq base le_rfl, sub_self, left.initial],
    splice_equation left right, ?_, ?_, ?_, ?_, ?_⟩
  · intro depth inside
    rcases le_total base depth with early | late
    · obtain ⟨lo, hi⟩ := left.bounds _ (leftTime depth inside early)
      rw [pastEq depth early, abs_of_nonneg lo]
      simpa only [prev] using hi
    · obtain ⟨lo, hi⟩ := right.bounds _ (rightTime depth ⟨inside.1, late⟩)
      rw [futureEq depth late, abs_neg, abs_of_nonneg lo]
      simpa only [next] using hi
  · intro depth inside large away
    rcases le_total base depth with early | late
    · have member := leftTime depth inside early
      rw [abs_of_nonneg (sub_nonneg.mpr early)] at away
      rw [pastEq depth early, abs_of_nonneg (left.bounds _ member).1]
      simpa only [prev] using left.lower_bound shape control box member (by rwa [prev]) (by rwa [prev])
    · have member := rightTime depth ⟨inside.1, late⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr late)] at away
      rw [futureEq depth late, abs_neg, abs_of_nonneg (right.bounds _ member).1]
      simpa only [next] using right.lower_bound shape control box.reverse member (by rwa [next]) (by rwa [next])
  · intro depth inside early
    rw [pastEq depth early.le]
    exact left.positive box (leftTime depth inside early.le) (sub_pos.mpr early)
      (by rw [prev]; exact whereAt.1.trans_lt early)
  · intro depth _ late above
    rw [futureEq depth late.le]
    exact neg_neg_of_pos (right.positive box.reverse (rightTime depth ⟨above.le, late.le⟩)
      (sub_pos.mpr late) (by rwa [next]))
  · intro depth inside
    rw [futureEq depth inside.2]
    exact neg_nonpos.mpr (right.bounds _ (rightTime depth inside)).1

theorem Crossing.regular (crossing : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) {level : ℝ} (inside : level ∈ Icc (-cap) 0) :
    0 < speed slow fold (inner delta bias) (path level) := by
  have member : -level ∈ Icc 0 cap := ⟨neg_nonneg.mpr inside.2, neg_le.mp inside.1⟩
  apply box.speed_pos
  simpa only [neg_neg] using (crossing.above _ member).trans (wall_mono member.2)

end LongestPeriod.Passage

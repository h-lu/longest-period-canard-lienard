module

public import Canard.FoldStroke

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary cut limit depth start : ℝ} {sample : Sample}

theorem Valid.exit_test (valid : Valid fast slow lower upper sample)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (no : ¬ Deep fold height boundary sample.eps sample.trace) (stroke : FoldStroke sample start (fold + cut))
    (before : start ≤ height + sample.delta ^ 2 * (-depth)) (beyond : boundary < depth) (large : 0 < depth)
    (first : fold - cut ≤ sample.minimum) (positive : 0 < limit)
    (test : ∀ path : ℝ → ℝ, EquationOn fast slow fold (inner sample.delta sample.bias) path (Icc (-depth) limit) →
      0 ≤ path (-depth) → (∀ time ∈ Icc 0 limit, |path time| ≤ cut / sample.delta) →
      ∃ time ∈ Icc 0 limit, cut / sample.delta ≤ path time) :
    sample.leave (fold + cut) ≤ height + sample.delta ^ 2 * limit := by
  by_contra! late
  have pos := valid.delta_pos
  have square := pow_pos pos 2
  have inside (time : ℝ) (mem : time ∈ Icc (-depth) limit) :
      height + sample.delta ^ 2 * time ∈ Ico start (sample.leave (fold + cut)) :=
    ⟨before.trans (by gcongr; exact mem.1), (show height + sample.delta ^ 2 * time ≤ height + sample.delta ^ 2 * limit
      by gcongr; exact mem.2).trans_lt late⟩
  have active (time : ℝ) (mem : time ∈ Icc (-depth) limit) :=
    valid.stroke_inside stroke (Ico_subset_Icc_self (inside _ mem))
  have entry : 0 ≤ sample.scaled fold height (-depth) := by
    apply div_nonneg _ pos.le
    apply sub_nonneg.mpr
    by_contra! left
    obtain ⟨mem, eq⟩ := valid.left_reading (Ioo_subset_Icc_self (active _ (left_mem_Icc.mpr
      ((neg_nonpos.mpr large.le).trans positive.le))))
    have low := valid.shallow_height shape control no mem left
    rw [eq] at low
    linarith [mul_lt_mul_of_pos_left beyond square]
  have within (time : ℝ) (mem : time ∈ Icc 0 limit) :
      sample.scaled fold height time ∈ Ico (-(cut / sample.delta)) (cut / sample.delta) := by
    have upper := valid.stroke_below stroke (inside time ⟨(neg_nonpos.mpr large.le).trans mem.1, mem.2⟩)
    have lower : fold - cut ≤ sample.leftGraph (height + sample.delta ^ 2 * time) :=
      first.trans (valid.turns.positions _).1
    rw [Sample.scaled, mem_Ico, ← neg_div, div_le_div_iff_of_pos_right pos, div_lt_div_iff_of_pos_right pos]
    constructor <;> linarith
  obtain ⟨time, mem, reached⟩ := test (sample.scaled fold height)
    (fun time mem => valid.scaled_derivative shape control (active _ mem)) entry
    (fun time mem => abs_le.mpr (Ico_subset_Icc_self (within _ mem)))
  exact (within _ mem).2.not_ge reached

theorem shallow_exit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < boundary) :
    ∃ radius ∈ Ioo 0 (-fold), ∃ limit ∈ Ioo 0 Airy.airyPole, ∀ cut ∈ Ioc 0 radius,
      ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
        sample.leave (fold + cut) ≤ height + sample.delta ^ 2 * limit := by
  have limits := shallow_cluster shape control boundary
  have small := limits.delta
  have tiny := limits.bias_limit
  rw [control.zero] at tiny
  have large : 0 < boundary + 1 := by positivity
  obtain ⟨room, fits, limit, good, test⟩ := early_exit shape control units large small tiny
  obtain ⟨radius, positive, less⟩ := exists_between (lt_min fits (neg_pos.mpr shape.negative))
  refine ⟨radius, ⟨positive, (lt_min_iff.mp less).2⟩, limit, good, ?_⟩
  intro cut size
  have port : fold + cut ∈ Ioo fold 0 := ⟨lt_add_of_pos_right _ size.1, by linarith [size.2, (lt_min_iff.mp less).2]⟩
  have below := (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) (Ioo_subset_Icc_self port) port.1).trans_eq shape.top
  obtain ⟨start, after, before⟩ := exists_between (max_lt_iff.mpr ⟨shape.positive, below⟩)
  have ready := limits.strokes ⟨(max_lt_iff.mp after).1, before⟩ port (max_lt_iff.mp after).2
  have begin : Tendsto (fun sample => height + sample.delta ^ 2 * (-(boundary + 1)))
      (shallow fast slow fold height lower upper boundary) (𝓝 height) := by
    simpa using (((tendsto_nhdsWithin_iff.mp small).1.pow 2).mul_const (-(boundary + 1))).const_add height
  filter_upwards [limits.valid, shallow_condition, ready, begin.eventually_const_lt before,
    limits.first.eventually_const_lt (sub_lt_self fold size.1), test cut ⟨size.1, size.2.trans (lt_min_iff.mp less).1.le⟩]
    with sample valid no stroke early first step
  exact valid.exit_test shape control no stroke early.le (lt_add_one _) large first.le good.1 step

end LongestPeriod.Competitor

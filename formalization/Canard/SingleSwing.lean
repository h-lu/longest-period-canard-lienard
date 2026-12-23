module

public import Canard.AxisReturn

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

def SimpleTrace (horizontal vertical : ℝ → ℝ) (duration : ℝ) :=
  ∀ first ∈ Ico 0 duration, ∀ last ∈ Ico 0 duration, horizontal first = horizontal last →
    vertical first = vertical last → first = last

variable {horizontal vertical : ℝ → ℝ} {start stop first last duration : ℝ}

namespace SimpleTrace
variable (simple : SimpleTrace horizontal vertical duration)
include simple

theorem reflect : SimpleTrace (-horizontal) (-vertical) duration :=
  fun _ one _ two same equal => simple _ one _ two (neg_injective same) (neg_injective equal)

theorem distinct (one : first ∈ Ico 0 duration) (two : last ∈ Ico 0 duration) (ne : first ≠ last)
    (low : horizontal first = 0) (high : horizontal last = 0) : vertical first ≠ vertical last :=
  fun same => ne (simple first one last two (low.trans high.symm) same)

theorem no_interlace (arc : Arch horizontal vertical start stop) (other : Arch horizontal vertical first last)
    (one : Icc start stop ⊆ Icc 0 duration) (two : Icc first last ⊆ Icc 0 duration)
    (separate : Disjoint (Ioo start stop) (Ioo first last))
    (low : vertical start < vertical first) (middle : vertical first < vertical stop) :
    vertical last ≤ vertical stop := by
  by_contra! high
  obtain ⟨earlier, here, later, there, xeq, yeq⟩ := arc.interlace other low middle high
  have inside : earlier ∈ Ico 0 duration :=
    ⟨(one (Ioo_subset_Icc_self here)).1, here.2.trans_le (one (right_mem_Icc.mpr arc.order.le)).2⟩
  have beyond : later ∈ Ico 0 duration :=
    ⟨(two (Ioo_subset_Icc_self there)).1, there.2.trans_le (two (right_mem_Icc.mpr other.order.le)).2⟩
  exact Set.disjoint_left.mp separate here ((simple _ inside _ beyond xeq yeq).symm ▸ there)

end SimpleTrace

theorem AxisRule.single_swing (rule : AxisRule horizontal vertical) (simple : SimpleTrace horizontal vertical duration)
    (positive : 0 < duration) (begin : horizontal 0 = 0) (finish : horizontal duration = 0)
    (same : vertical duration = vertical 0) (below : vertical 0 < 0)
    (greatest : ∀ time ∈ Ioo 0 duration, horizontal time = 0 → vertical time < 0 → vertical time ≤ vertical 0) :
    ∃ peak ∈ Ioo 0 duration, Arch horizontal vertical 0 peak ∧ Arch (-horizontal) (-vertical) peak duration := by
  have endLow : vertical duration < 0 := same.trans_lt below
  obtain ⟨west, early, left⟩ := rule.next_arch positive begin finish below endLow
  obtain ⟨east, late, right⟩ := rule.reflect.previous_arch positive (neg_eq_zero.mpr begin) (neg_eq_zero.mpr finish)
    (neg_pos.mpr below) (neg_pos.mpr endLow)
  have hit := neg_eq_zero.mp right.first
  have high := (rule.ends left).2
  have top := neg_neg_iff_pos.mp (rule.reflect.ends right).1
  rcases lt_trichotomy west east with gap | eq | reverse
  · have strict (time : ℝ) (mem : time ∈ Ioo west east) (zero : horizontal time = 0) (negative : vertical time < 0) :
        vertical time < vertical 0 := by
      have inside : time ∈ Ioo 0 duration := ⟨early.1.trans mem.1, mem.2.trans late.2⟩
      exact (greatest time inside zero negative).lt_of_ne (simple.distinct (Ioo_subset_Ico_self inside)
        (left_mem_Ico.mpr positive) inside.1.ne' zero begin)
    have diff := simple.distinct (Ioo_subset_Ico_self early) (Ioo_subset_Ico_self late) gap.ne left.last hit
    rcases diff.lt_or_gt with lower | upper
    · obtain ⟨next, inside, arc⟩ := rule.reflect.next_arch gap (neg_eq_zero.mpr left.last) right.first
        (neg_neg_iff_pos.mpr high) (neg_neg_iff_pos.mpr top)
      have small := strict _ inside (neg_eq_zero.mp arc.last) (neg_pos.mp (rule.reflect.ends arc).2)
      have le := simple.reflect.no_interlace right arc (Icc_subset_Icc_left late.1.le)
        (Icc_subset_Icc early.1.le (inside.2.trans late.2).le)
        (Set.disjoint_left.mpr fun _ one two => (two.2.trans inside.2).not_ge one.1.le)
        (neg_lt_neg lower) (neg_lt_neg (endLow.trans high))
      exact (small.not_ge (same ▸ (neg_le_neg_iff.mp le))).elim
    obtain ⟨prev, inside, arc⟩ := rule.previous_arch gap left.last hit high top
    have small := strict _ inside arc.first (rule.ends arc).1
    have le := simple.no_interlace arc left (Icc_subset_Icc (early.1.trans inside.1).le late.2.le)
      (Icc_subset_Icc_right early.2.le)
      (Set.disjoint_left.mpr fun _ one two => (two.2.trans inside.1).not_ge one.1.le) small (below.trans top)
    exact (upper.not_ge le).elim
  · exact ⟨west, early, left, eq.symm ▸ right⟩
  exact ((left.side _ ⟨late.1, reverse⟩).ne hit).elim

end LongestPeriod.Competitor

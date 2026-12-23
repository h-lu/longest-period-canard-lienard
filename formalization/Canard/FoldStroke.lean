module

public import Canard.ObservedGraph

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

def Sample.cutTime (sample : Sample) (pos : ℝ) := timeAt (abscissa sample.path) sample.west sample.peak pos
def Sample.leave (sample : Sample) (pos : ℝ) := altitude sample.path (sample.cutTime pos)

structure FoldStroke (sample : Sample) (start pos : ℝ) : Prop where
  low : sample.bottom < start
  early : start < altitude sample.path sample.west
  first : sample.leftGraph start < pos
  late : sample.cutTime pos ∈ Ioo sample.west sample.peak
  hit : abscissa sample.path (sample.cutTime pos) = pos

variable {fast slow : ℝ → ℝ} {fold height lower upper start pos level : ℝ}
  {sample : Sample} {along : Filter Sample}

theorem Valid.cut (valid : Valid fast slow lower upper sample) (mem : pos ∈ Ioo sample.minimum sample.center) :
    sample.cutTime pos ∈ Ioo sample.west sample.peak ∧ abscissa sample.path (sample.cutTime pos) = pos := by
  have inside : pos ∈ Ioo (abscissa sample.path sample.west) (abscissa sample.path sample.peak) :=
    ⟨mem.1, mem.2.trans_eq valid.turns.crown.symm⟩
  have cont : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
  obtain ⟨here, eq⟩ := Function.invFunOn_pos (intermediate_value_Icc valid.turns.outward.inside.2.le
    cont.continuousOn (Ioo_subset_Icc_self inside))
  exact ⟨⟨here.1.lt_of_ne fun same => inside.1.ne ((congrArg _ same).trans eq),
    here.2.lt_of_ne fun same => inside.2.ne' ((congrArg _ same.symm).trans eq)⟩, eq⟩

namespace Valid
variable (valid : Valid fast slow lower upper sample) (stroke : FoldStroke sample start pos)
include valid stroke

theorem cut_levels : altitude sample.path sample.west < sample.leave pos ∧ sample.leave pos < sample.top := by
  have mid := valid.turns.outward.inside
  have here : sample.cutTime pos ∈ Icc 0 sample.peak := ⟨mid.1.le.trans stroke.late.1.le, stroke.late.2.le⟩
  exact ⟨valid.turns.rises (Ioo_subset_Icc_self mid) here stroke.late.1,
    valid.turns.rises here (right_mem_Icc.mpr valid.turns.inside.1.le) stroke.late.2⟩

theorem cut_last : sample.leftGraph (sample.leave pos) = pos := by
  have here : sample.cutTime pos ∈ Icc 0 sample.peak :=
    ⟨valid.turns.outward.inside.1.le.trans stroke.late.1.le, stroke.late.2.le⟩
  rw [Sample.leftGraph, Sample.leave, valid.left_direct here, stroke.hit]

theorem stroke_inside (mem : level ∈ Icc start (sample.leave pos)) : level ∈ Ioo sample.bottom sample.top :=
  ⟨stroke.low.trans_le mem.1, mem.2.trans_lt (valid.cut_levels stroke).2⟩

theorem stroke_below (mem : level ∈ Ico start (sample.leave pos)) : sample.leftGraph level < pos := by
  have mid := valid.turns.outward.inside
  obtain ⟨here, eq⟩ := valid.left_reading (Ioo_subset_Icc_self (valid.stroke_inside stroke (Ico_subset_Icc_self mem)))
  rcases le_total (sample.leftTime level) sample.west with early | late
  · obtain ⟨first, hit⟩ := valid.low_left ⟨stroke.low.le, stroke.early⟩
    have order := (valid.turns.rises.le_iff_le (show sample.leftTime start ∈ Icc 0 sample.peak from
      ⟨first.1, first.2.le.trans mid.2.le⟩) here).mp ((hit.trans_le mem.1).trans_eq eq.symm)
    exact (valid.turns.departing.antitoneOn (Ico_subset_Icc_self first) ⟨here.1, early⟩ order).trans_lt stroke.first
  have before := (valid.turns.rises.lt_iff_lt here (show sample.cutTime pos ∈ Icc 0 sample.peak from
    ⟨mid.1.le.trans stroke.late.1.le, stroke.late.2.le⟩)).mp (eq.trans_lt mem.2)
  have last := valid.turns.inward.inside.1.le
  exact (valid.turns.advancing ⟨late, here.2.trans last⟩ ⟨stroke.late.1.le, stroke.late.2.le.trans last⟩ before).trans_eq
    stroke.hit

end Valid

namespace Cluster
variable (limits : Cluster along fast slow fold height lower upper 0 fold (right fast height) height)
include limits

theorem entry_limit (inside : start ∈ Ioo 0 height) :
    Tendsto (fun sample => sample.leftGraph start) along (𝓝 (middle fast fold start)) := by
  rcases along.eq_or_neBot with rfl | good
  · exact tendsto_bot
  exact limits.middle_limit (levels := fun _ => start) tendsto_const_nhds (by rwa [limits.shape.top])

theorem strokes (inside : start ∈ Ioo 0 height) (port : pos ∈ Ioo fold 0) (high : fast pos < start) :
    ∀ᶠ sample in along, FoldStroke sample start pos := by
  obtain ⟨mem, hit⟩ := limits.shape.middle_spec (Ioo_subset_Icc_self inside)
  have before := (limits.shape.mid_anti.lt_iff_gt (Ioo_subset_Icc_self port) mem).mp (high.trans_eq hit.symm)
  have arrival := limits.west_level_limit
  rw [limits.shape.top] at arrival
  filter_upwards [limits.valid, limits.bottom_limit.eventually_lt_const inside.1,
    arrival.eventually_const_lt inside.2, (limits.entry_limit inside).eventually_lt_const before,
    limits.first.eventually_lt_const port.1, limits.root.eventually_const_lt port.2] with sample valid low early first after last
  exact ⟨low, early, first, (valid.cut ⟨after, last⟩).1, (valid.cut ⟨after, last⟩).2⟩

theorem leave_limit (port : pos ∈ Ioo fold 0) : Tendsto (fun sample => sample.leave pos) along (𝓝 height) := by
  have arrival := limits.west_level_limit
  rw [limits.shape.top] at arrival
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' arrival limits.peak ?_ (limits.valid.mono fun _ valid =>
    (valid.turns.levels _).2)
  filter_upwards [limits.valid, limits.first.eventually_lt_const port.1, limits.root.eventually_const_lt port.2]
    with sample valid after last
  have here := (valid.cut ⟨after, last⟩).1
  have mid := valid.turns.outward.inside
  exact (valid.turns.rises (Ioo_subset_Icc_self mid) ⟨mid.1.le.trans here.1.le, here.2.le⟩ here.1).le

end Cluster
end LongestPeriod.Competitor

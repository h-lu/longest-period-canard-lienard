module

public import Canard.ClusterTurns

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

def Sample.leftTime (sample : Sample) := timeAt (altitude sample.path) 0 sample.peak
def Sample.rightTime (sample : Sample) := timeAt (altitude sample.path) sample.peak sample.duration
def Sample.leftGraph (sample : Sample) (level : ℝ) := abscissa sample.path (sample.leftTime level)
def Sample.rightGraph (sample : Sample) (level : ℝ) := abscissa sample.path (sample.rightTime level)

namespace Valid
variable {fast slow : ℝ → ℝ} {lower upper level time : ℝ} {sample : Sample} (valid : Valid fast slow lower upper sample)
include valid

theorem left_reading (inside : level ∈ Icc sample.bottom sample.top) :
    sample.leftTime level ∈ Icc 0 sample.peak ∧ altitude sample.path (sample.leftTime level) = level :=
  Function.invFunOn_pos (intermediate_value_Icc valid.turns.inside.1.le
    (show Continuous (altitude sample.path) from valid.turns.sol.continuous.snd).continuousOn inside)

theorem right_reading (inside : level ∈ Icc sample.bottom sample.top) :
    sample.rightTime level ∈ Icc sample.peak sample.duration ∧ altitude sample.path (sample.rightTime level) = level :=
  Function.invFunOn_pos (intermediate_value_Icc' valid.turns.inside.2.le
    (show Continuous (altitude sample.path) from valid.turns.sol.continuous.snd).continuousOn
    ⟨valid.turns.bottom.trans_le inside.1, inside.2⟩)

theorem left_direct (mem : time ∈ Icc 0 sample.peak) : sample.leftTime (altitude sample.path time) = time :=
  valid.turns.rises.injOn.leftInvOn_invFunOn mem

theorem right_direct (mem : time ∈ Icc sample.peak sample.duration) : sample.rightTime (altitude sample.path time) = time :=
  valid.turns.falls.injOn.leftInvOn_invFunOn mem

theorem left_continuous : ContinuousOn sample.leftGraph (Icc sample.bottom sample.top) := by
  have vert : Continuous (altitude sample.path) := valid.turns.sol.continuous.snd
  have horiz : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
  exact horiz.comp_continuousOn (continuous_branch isCompact_Icc vert valid.turns.rises.injOn
    (fun _ mem => (valid.left_reading mem).1) (fun _ mem => (valid.left_reading mem).2))

theorem right_continuous : ContinuousOn sample.rightGraph (Icc sample.bottom sample.top) := by
  have vert : Continuous (altitude sample.path) := valid.turns.sol.continuous.snd
  have horiz : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
  exact horiz.comp_continuousOn (continuous_branch isCompact_Icc vert valid.turns.falls.injOn
    (fun _ mem => (valid.right_reading mem).1) (fun _ mem => (valid.right_reading mem).2))

theorem low_left (inside : level ∈ Ico sample.bottom (altitude sample.path sample.west)) :
    sample.leftTime level ∈ Ico 0 sample.west ∧ altitude sample.path (sample.leftTime level) = level := by
  have west := valid.turns.outward.inside
  obtain ⟨mem, eq⟩ := valid.left_reading ⟨inside.1, inside.2.le.trans (valid.turns.levels _).2⟩
  exact ⟨⟨mem.1, (valid.turns.rises.lt_iff_lt mem (Ioo_subset_Icc_self west)).mp (eq.trans_lt inside.2)⟩, eq⟩

theorem high_left (inside : level ∈ Ioc (altitude sample.path sample.west) sample.top) :
    sample.leftTime level ∈ Ioc sample.west sample.peak ∧ altitude sample.path (sample.leftTime level) = level := by
  have west := valid.turns.outward.inside
  obtain ⟨mem, eq⟩ := valid.left_reading ⟨(valid.turns.levels _).1.trans inside.1.le, inside.2⟩
  exact ⟨⟨(valid.turns.rises.lt_iff_lt (Ioo_subset_Icc_self west) mem).mp (inside.1.trans_eq eq.symm), mem.2⟩, eq⟩

theorem low_right (inside : level ∈ Ico sample.bottom (altitude sample.path sample.east)) :
    sample.rightTime level ∈ Ioc sample.east sample.duration ∧ altitude sample.path (sample.rightTime level) = level := by
  have east := valid.turns.inward.inside
  obtain ⟨mem, eq⟩ := valid.right_reading ⟨inside.1, inside.2.le.trans (valid.turns.levels _).2⟩
  exact ⟨⟨(valid.turns.falls.lt_iff_gt mem (Ioo_subset_Icc_self east)).mp (eq.trans_lt inside.2), mem.2⟩, eq⟩

end Valid
end LongestPeriod.Competitor

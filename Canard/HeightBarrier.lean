module

public import Canard.FastExcursion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor.Turns

variable {fast slow : ℝ → ℝ} {eps bias center size low high duration peak west east level : ℝ}
  {path : ℝ → Plane} (turns : Turns fast slow eps bias center duration peak west east path)
  (cage : Cage fast slow eps bias center size low high path)
include turns

theorem left_segment {time : ℝ} (inside : time ∈ Icc west peak) :
    abscissa path time ∈ Icc (abscissa path west) center :=
  ⟨(turns.positions time).1, (turns.advancing.monotoneOn ⟨inside.1, inside.2.trans turns.inward.inside.1.le⟩
    ⟨turns.outward.inside.2.le, turns.inward.inside.1.le⟩ inside.2).trans_eq turns.crown⟩

theorem right_segment {time : ℝ} (inside : time ∈ Icc peak east) :
    abscissa path time ∈ Icc center (abscissa path east) :=
  ⟨turns.crown.symm.trans_le (turns.advancing.monotoneOn ⟨turns.outward.inside.2.le, turns.inward.inside.1.le⟩
    ⟨turns.outward.inside.2.le.trans inside.1, inside.2⟩ inside.1), (turns.positions time).2⟩

include cage

theorem upper_left (cap : ∀ pos ∈ Icc (abscissa path west) center, fast pos ≤ level) :
    altitude path peak ≤ level + overshoot size high eps := by
  have small := turns.west_level.trans_le (cap _ (left_mem_Icc.mpr turns.first.le))
  unfold overshoot
  rcases le_or_gt (altitude path peak) (level + √eps) with low | big
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc turns.outward.inside.2.le cont.continuousOn
    ⟨small.trans (le_add_of_nonneg_right (Real.sqrt_nonneg eps)), big.le⟩
  have cost := cage.forward_bound turns.sol mid.2 (by
    intro time mem
    have high := turns.rises.monotoneOn ⟨turns.outward.inside.1.le.trans mid.1, mid.2⟩
      ⟨turns.outward.inside.1.le.trans (mid.1.trans mem.1.le), mem.2.le⟩ mem.1.le
    change √eps ≤ altitude path time - fast (abscissa path time)
    linarith [cap _ (turns.left_segment ⟨mid.1.trans mem.1.le, mem.2.le⟩)])
  linarith [(abs_le.mp cost).2]

theorem upper_right (cap : ∀ pos ∈ Icc center (abscissa path east), fast pos ≤ level) :
    altitude path peak ≤ level + overshoot size high eps := by
  have small := turns.east_level.trans_le (cap _ (right_mem_Icc.mpr turns.last.le))
  unfold overshoot
  rcases le_or_gt (altitude path peak) (level + √eps) with low | big
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc' turns.inward.inside.1.le cont.continuousOn
    ⟨small.trans (le_add_of_nonneg_right (Real.sqrt_nonneg eps)), big.le⟩
  have cost := cage.forward_bound turns.sol mid.1 (by
    intro time mem
    have high := turns.falls.antitoneOn ⟨mem.1.le, mem.2.le.trans (mid.2.trans turns.inward.inside.2.le)⟩
      ⟨mid.1, mid.2.trans turns.inward.inside.2.le⟩ mem.2.le
    change √eps ≤ altitude path time - fast (abscissa path time)
    linarith [cap _ (turns.right_segment ⟨mem.1.le, mem.2.le.trans mid.2⟩)])
  linarith [(abs_le.mp cost).1]

theorem lower_right (floorBound : ∀ pos ∈ Icc center (abscissa path east), level ≤ fast pos) :
    level - overshoot size high eps ≤ altitude path 0 := by
  have small := (floorBound _ (right_mem_Icc.mpr turns.last.le)).trans_eq turns.east_level.symm
  rw [← turns.bottom]
  unfold overshoot
  rcases le_or_gt (level - √eps) (altitude path duration) with high | below
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc' turns.inward.inside.2.le cont.continuousOn
    ⟨below.le, (sub_le_self _ (Real.sqrt_nonneg eps)).trans small⟩
  have cost := cage.backward_bound turns.sol mid.2 (by
    intro time mem
    have late := turns.inward.inside.1.trans_le (mid.1.trans mem.1.le)
    have low := turns.falls.antitoneOn ⟨turns.inward.inside.1.le.trans mid.1, mid.2⟩ ⟨late.le, mem.2.le⟩ mem.1.le
    change altitude path time - fast (abscissa path time) ≤ -√eps
    linarith [floorBound _ ⟨(turns.right time ⟨late, mem.2⟩).le, (turns.positions time).2⟩])
  linarith

end LongestPeriod.Competitor.Turns

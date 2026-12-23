module

public import Canard.LegBounds

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor.Cluster

variable {fast slow : ℝ → ℝ} {fold height lower upper center west east top : ℝ} {along : Filter Sample} [along.NeBot]
  (limits : Cluster along fast slow fold height lower upper center west east top)
include limits

theorem nonnegative : 0 ≤ top := limits.west_height.1.trans limits.west_height.2

theorem bias_mem : slow center ∈ Icc lower 0 := by
  have member := isClosed_Icc.mem_of_tendsto limits.bias_limit (limits.valid.mono fun _ ok => ok.member)
  refine ⟨member.1, ?_⟩
  rcases limits.center_location.2.eq_or_lt with same | before
  · exact (same ▸ limits.control.zero : slow center = 0).le
  exact ((limits.control.sign limits.control.zero_in limits.control.zero _).1 before).le

theorem west_zero (negative : center < 0) : fast west = 0 := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have error := (overshoot_limit size high).comp limits.small
  have bound : ∀ᶠ sample in along, min (fast sample.minimum) (fast sample.center) ≤
      sample.bottom + overshoot size high sample.eps := by
    filter_upwards [limits.valid, ready, limits.root.eventually_lt_const negative] with sample ok data early
    have turns := ok.turns
    have estimate := turns.head_floor data.1 limits.shape (left_mem_Icc.mpr turns.outward.inside.1.le)
      (turns.base.trans_le early.le)
    rw [turns.base] at estimate
    exact estimate
  have le := le_of_tendsto_of_tendsto (((limits.shape.smooth.continuous.tendsto _).comp limits.first).min
    ((limits.shape.smooth.continuous.tendsto _).comp limits.root)) (limits.bottom_limit.add error) bound
  rw [add_zero] at le
  have pos := limits.shape.bottom.symm.trans_lt (limits.shape.mid_anti
    ⟨limits.center_location.1.le, negative.le⟩ (right_mem_Icc.mpr limits.shape.negative.le) negative)
  exact le_antisymm ((min_le_iff.mp le).resolve_right pos.not_ge) limits.west_height.1

theorem relaxation_turn (negative : center < 0) : west < fold ∧ west = left fast fold 0 ∧ top = height := by
  have zero := limits.west_zero negative
  have before : west < fold := by
    by_contra! bad
    have early := limits.location.1.trans_lt negative
    have lt := limits.shape.mid_anti ⟨bad, early.le⟩ (right_mem_Icc.mpr limits.shape.negative.le) early
    exact lt.ne (limits.shape.bottom.trans zero.symm)
  exact ⟨before, zero ▸ (limits.shape.left_inverse before.le).symm,
    limits.peak_height.trans (ite_eq_left before)⟩

theorem right_height : fast east = top := by
  rcases limits.center_location.2.eq_or_lt with same | negative
  · have eq := limits.upper_height
    rw [same, limits.shape.bottom, max_eq_right (limits.shape.after_fold
      (limits.shape.negative.le.trans limits.location.2.1))] at eq
    exact eq.symm
  have high := (limits.relaxation_turn negative).2.2
  have small : fast center < top := (limits.shape.mid_anti (left_mem_Icc.mpr limits.shape.negative.le)
    ⟨limits.center_location.1.le, negative.le⟩ limits.center_location.1).trans_eq (limits.shape.top.trans high.symm)
  have eq := limits.upper_height
  rcases le_total (fast center) (fast east) with enough | bad
  · exact (eq.trans (max_eq_right enough)).symm
  exact (small.ne (eq.trans (max_eq_left bad)).symm).elim

theorem right_turn : east = right fast top := by
  rw [← limits.right_height]
  exact (limits.shape.right_inverse limits.location.2.1).symm

theorem full_height (before : west ≤ fold) : top = height := by
  rcases before.eq_or_lt with same | early
  · exact le_antisymm limits.location.2.2.2 (limits.shape.top.symm.trans_le (same ▸ limits.west_height.2 : fast fold ≤ top))
  exact limits.peak_height.trans (ite_eq_left early)

theorem east_level_limit : Tendsto (fun sample => altitude sample.path sample.east) along (𝓝 top) := by
  have level := (limits.shape.smooth.continuous.tendsto _).comp limits.last
  rw [limits.right_height] at level
  exact level.congr' (limits.valid.mono fun _ ok => ok.turns.east_level.symm)

omit [along.NeBot] in
theorem west_level_limit : Tendsto (fun sample => altitude sample.path sample.west) along (𝓝 (fast west)) :=
  ((limits.shape.smooth.continuous.tendsto _).comp limits.first).congr'
    (limits.valid.mono fun _ ok => ok.turns.west_level.symm)

end LongestPeriod.Competitor.Cluster

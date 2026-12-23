module

public import Canard.BranchSelection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper center west east top level : ℝ} {along : Filter Sample}
  {levels : Sample → ℝ}

theorem inverse_limit {domain : Set ℝ} {read : Sample → ℝ} {inverse : ℝ → ℝ}
    (continuous : ContinuousOn inverse (Icc 0 height)) (cancel : ∀ pos ∈ domain, inverse (fast pos) = pos)
    (inside : level ∈ Ioo 0 height) (valid : ∀ᶠ sample in along, read sample ∈ domain)
    (limit : Tendsto (fun sample => fast (read sample)) along (𝓝 level)) :
    Tendsto read along (𝓝 (inverse level)) := by
  have atPoint := (continuous level (Ioo_subset_Icc_self inside)).continuousAt (Icc_mem_nhds inside.1 inside.2)
  exact (atPoint.tendsto.comp limit).congr' (valid.mono fun _ mem => cancel _ mem)

namespace Cluster
variable [along.NeBot] (limits : Cluster along fast slow fold height lower upper center west east top)
include limits

theorem middle_limit (sampled : Tendsto levels along (𝓝 level)) (inside : level ∈ Ioo 0 (fast west)) :
    Tendsto (fun sample => sample.leftGraph (levels sample)) along (𝓝 (middle fast fold level)) := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have error := (overshoot_limit size high).comp limits.small
  have upperLimit : Tendsto (fun sample => levels sample + overshoot size high sample.eps) along (𝓝 level) := by
    simpa only [add_zero, Function.comp_apply] using sampled.add error
  have chosen : ∀ᶠ sample in along, sample.leftGraph (levels sample) ∈ Icc fold 0 ∧
      fast (sample.leftGraph (levels sample)) ∈ Icc (levels sample) (levels sample + overshoot size high sample.eps) := by
    filter_upwards [ready, limits.valid, limits.bottom_limit.eventually_lt sampled inside.1,
      sampled.eventually_lt limits.west_level_limit inside.2, error.eventually_lt sampled inside.1,
      upperLimit.eventually_lt ((limits.shape.smooth.continuous.tendsto _).comp limits.first) inside.2]
      with sample data ok lowerBound upperBound positive small
    exact ok.middle_selected limits.shape data.1 data.2 ⟨lowerBound.le, upperBound⟩ positive small
  exact inverse_limit limits.shape.mid_continuous (fun _ mem => limits.shape.mid_inverse mem)
    ⟨inside.1, inside.2.trans_le (limits.west_height.2.trans limits.location.2.2.2)⟩ (chosen.mono fun _ ok => ok.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' sampled upperLimit (chosen.mono fun _ ok => ok.2.1)
      (chosen.mono fun _ ok => ok.2.2))

theorem right_limit (sampled : Tendsto levels along (𝓝 level)) (inside : level ∈ Ioo 0 top) :
    Tendsto (fun sample => sample.rightGraph (levels sample)) along (𝓝 (right fast level)) := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have error := (overshoot_limit size high).comp limits.small
  have upperLimit : Tendsto (fun sample => levels sample + overshoot size high sample.eps) along (𝓝 level) := by
    simpa only [add_zero, Function.comp_apply] using sampled.add error
  have chosen : ∀ᶠ sample in along, sample.rightGraph (levels sample) ∈ Ici 0 ∧
      fast (sample.rightGraph (levels sample)) ∈ Icc (levels sample) (levels sample + overshoot size high sample.eps) := by
    filter_upwards [ready, limits.valid, limits.bottom_limit.eventually_lt sampled inside.1,
      sampled.eventually_lt limits.east_level_limit inside.2, sampled.eventually_const_lt inside.1]
      with sample data ok lowerBound upperBound positive
    exact ok.right_selected limits.shape data.1 data.2 ⟨lowerBound.le, upperBound⟩ positive
  exact inverse_limit limits.shape.right_continuous (fun _ mem => limits.shape.right_inverse mem)
    ⟨inside.1, inside.2.trans_le limits.location.2.2.2⟩ (chosen.mono fun _ ok => ok.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' sampled upperLimit (chosen.mono fun _ ok => ok.2.1)
      (chosen.mono fun _ ok => ok.2.2))

theorem left_limit (sampled : Tendsto levels along (𝓝 level)) (inside : level ∈ Ioo (fast west) top) :
    Tendsto (fun sample => sample.leftGraph (levels sample)) along (𝓝 (left fast fold level)) := by
  have before : west < fold := by
    by_contra! bad
    exact (inside.1.trans inside.2).ne (limits.peak_height.trans (ite_eq_right bad.not_gt)).symm
  have member := inside.2.trans_le limits.location.2.2.2
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have error := (overshoot_limit size high).comp limits.small
  have lowerLimit : Tendsto (fun sample => levels sample - overshoot size high sample.eps) along (𝓝 level) := by
    simpa only [sub_zero, Function.comp_apply] using sampled.sub error
  have chosen : ∀ᶠ sample in along, sample.leftGraph (levels sample) ∈ Iic fold ∧
      fast (sample.leftGraph (levels sample)) ∈ Icc (levels sample - overshoot size high sample.eps) (levels sample) := by
    filter_upwards [ready, limits.valid, limits.west_level_limit.eventually_lt sampled inside.1,
      sampled.eventually_lt limits.peak inside.2, sampled.eventually_lt_const member, limits.first.eventually_lt_const before]
      with sample data ok lowerBound upperBound small early
    exact ok.left_selected limits.shape data.1 ⟨lowerBound, upperBound.le⟩ small early
  exact inverse_limit limits.shape.left_continuous (fun _ mem => limits.shape.left_inverse mem)
    ⟨limits.west_height.1.trans_lt inside.1, member⟩ (chosen.mono fun _ ok => ok.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLimit sampled (chosen.mono fun _ ok => ok.2.1)
      (chosen.mono fun _ ok => ok.2.2))

end Cluster
end LongestPeriod.Competitor

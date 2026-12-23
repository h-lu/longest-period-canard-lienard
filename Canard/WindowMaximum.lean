module

public import Canard.CriticalWindow
public import Canard.PeakFamily

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

theorem open_maximum {first last left right : ℝ} {period : ℝ → ℝ}
    (before : first < left) (ordered : left < right) (after : right < last)
    (regular : ∀ point ∈ Ioo first last, DifferentiableAt ℝ period point)
    (rise : ∀ point ∈ Ioo first last, point ≤ left → 0 < deriv period point)
    (fall : ∀ point ∈ Ioo first last, right ≤ point → deriv period point < 0) :
    ∃ point ∈ Ioo first last, IsMaxOn period (Ioo first last) point := by
  have west : left ∈ Ioo first last := ⟨before, ordered.trans after⟩
  have east : right ∈ Ioo first last := ⟨before.trans ordered, after⟩
  have between : Icc left right ⊆ Ioo first last := fun _ mem => ⟨before.trans_le mem.1, mem.2.trans_lt after⟩
  obtain ⟨best, here, peak⟩ := interior_peak ordered (fun _ mem => regular _ (between mem)) (rise _ west le_rfl)
    (fall _ east le_rfl)
  have diff : DifferentiableOn ℝ period (Ioo first last) := fun _ mem => (regular _ mem).differentiableWithinAt
  refine ⟨best, between (Ioo_subset_Icc_self here), ?_⟩
  intro point inside
  rcases lt_or_ge point left with early | low
  · have sub : Icc point left ⊆ Ioo first last := fun _ mem => ⟨inside.1.trans_le mem.1, mem.2.trans_lt west.2⟩
    obtain ⟨arg, mem, eq⟩ := exists_deriv_eq_slope _ early (diff.mono sub).continuousOn
      (diff.mono (Ioo_subset_Icc_self.trans sub))
    have sign := rise arg (sub (Ioo_subset_Icc_self mem)) mem.2.le
    rw [eq, lt_div_iff₀ (sub_pos.mpr early), zero_mul] at sign
    exact (sub_pos.mp sign).le.trans (peak (left_mem_Icc.mpr ordered.le))
  rcases le_or_gt point right with high | late
  · exact peak ⟨low, high⟩
  have sub : Icc right point ⊆ Ioo first last := fun _ mem => ⟨east.1.trans_le mem.1, mem.2.trans_lt inside.2⟩
  obtain ⟨arg, mem, eq⟩ := exists_deriv_eq_slope _ late (diff.mono sub).continuousOn
    (diff.mono (Ioo_subset_Icc_self.trans sub))
  have sign := fall arg (sub (Ioo_subset_Icc_self mem)) mem.1.le
  rw [eq, div_lt_iff₀ (sub_pos.mpr late), zero_mul] at sign
  exact (sub_neg.mp sign).le.trans (peak (right_mem_Icc.mpr ordered.le))

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff depth threshold size cost : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def LongestLabel (route : Route fast slow fold height) (laps : Plane → Lap) (threshold depth eps label : ℝ) :=
  label ∈ labelSet threshold depth (cubeRoot eps) ∧
    IsMaxOn (route.periodAt laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) label

theorem LongestLabel.local_max {eps label : ℝ} (best : LongestLabel route laps threshold depth eps label) :
    IsLocalMax (route.periodAt laps (cubeRoot eps)) label := best.2.isLocalMax (Ioo_mem_nhds best.1.1 best.1.2)

namespace CriticalWindow
variable (window : CriticalWindow route laps lower upper order threshold depth size cost)
include window

theorem maxima : ∀ᶠ eps in 𝓝[>] 0, ∃ label, LongestLabel route laps threshold depth eps label := by
  have bound := (cubeRoot_limit.mono_right nhdsWithin_le_nhds).const_mul size
  rw [mul_zero] at bound
  have deep := half_pos window.deep
  filter_upwards [window.works, self_mem_nhdsWithin,
    cubeRoot_limit.eventually (low_scale.shallow.eventually_lt_const deep),
    cubeRoot_limit.eventually (low_scale.recedes.eventually_gt_atTop threshold),
    bound.eventually_lt_const (pow_pos deep (order + 1))] with eps works pos near big tiny
  have square : 0 < cubeRoot eps ^ 2 := pow_pos (Real.rpow_pos_of_pos pos _) 2
  have ordered : lowMark (cubeRoot eps) < depth / 2 / cubeRoot eps ^ 2 := (lt_div_iff₀' square).mpr near
  have after := div_lt_div_of_pos_right (half_lt_self window.deep) square
  apply open_maximum big ordered after (fun _ mem => (works _ mem).1.derivative.2.2.differentiableAt (by simp))
    (fun _ mem => (works _ mem).2.1)
  intro point inside late
  apply (works point inside).2.2.1
  exact tiny.trans_le (pow_le_pow_left₀ deep.le ((div_le_iff₀' square).mp late) _)

theorem choose_maximum : ∃ labels : ℝ → ℝ, ∀ᶠ eps in 𝓝[>] 0,
    LongestLabel route laps threshold depth eps (labels eps) :=
  ⟨fun eps => Classical.epsilon (LongestLabel route laps threshold depth eps),
    window.maxima.mono fun _ available => Classical.epsilon_spec available⟩

theorem maximum_peaks (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∀ᶠ eps in 𝓝[>] 0, ∀ label, LongestLabel route laps threshold depth eps label →
      BiasPeak fast slow eps (biasAt laps (cubeRoot eps) label) (route.traceAt laps (cubeRoot eps) label)
        (route.periodAt laps (cubeRoot eps) label) (mark fold height (cubeRoot eps) label) := by
  filter_upwards [window.works, self_mem_nhdsWithin] with eps works pos
  intro label best
  exact (works label best.1).1.peak inputs.shape inputs.bias (Real.rpow_pos_of_pos pos _)
    (window.high.trans best.1.1) best.local_max

end CriticalWindow
end LongestPeriod.Passage

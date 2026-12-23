module

public import Canard.PeakBracket

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

theorem PeriodChange.maximum {period coord curve : ℝ → ℝ} {point : ℝ}
    (change : PeriodChange period coord curve point) : IsLocalMax curve point ↔ IsLocalMax period (coord point) := by
  have reg := change.regular.self_of_nhds
  have maps := (reg.hasStrictDerivAt (reg.differentiableAt (by simp)).hasDerivAt (by simp)).map_nhds_eq change.nonzero
  rw [change.same.isLocalMax_iff]
  unfold IsLocalMax IsMaxFilter
  rw [← maps, eventually_map]
  rfl

namespace Passage

theorem interior_peak {first last : ℝ} {period : ℝ → ℝ} (order : first < last)
    (regular : ∀ point ∈ Icc first last, DifferentiableAt ℝ period point) (left : 0 < deriv period first)
    (right : deriv period last < 0) : ∃ label ∈ Ioo first last, IsMaxOn period (Icc first last) label := by
  obtain ⟨label, inside, best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order.le)
    (show ContinuousOn period (Icc first last) from fun _ mem => (regular _ mem).continuousAt.continuousWithinAt)
  refine ⟨label, ⟨inside.1.lt_of_ne ?_, inside.2.lt_of_ne ?_⟩, best⟩
  · rintro rfl
    have toward := (regular _ inside).hasDerivAt.tendsto_slope.eventually (lt_mem_nhds left)
    obtain ⟨point, slope, mem⟩ := ((toward.filter_mono (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT order)).exists
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr mem.1), zero_mul] at slope
    exact (sub_pos.mp slope).not_ge (best (Ioo_subset_Icc_self mem))
  rintro rfl
  have toward := (regular _ inside).hasDerivAt.tendsto_slope.eventually (gt_mem_nhds right)
  obtain ⟨point, slope, mem⟩ := ((toward.filter_mono (nhdsLT_le_nhdsNE _)).and (Ioo_mem_nhdsLT order)).exists
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr mem.2), zero_mul] at slope
  exact (sub_pos.mp slope).not_ge (best (Ioo_subset_Icc_self mem))

structure WindowPeak (period : ℝ → ℝ) (delta label : ℝ) : Prop where
  inside : label ∈ Ioo (lowMark delta) (highMark delta)
  best : IsMaxOn period (Icc (lowMark delta) (highMark delta)) label

theorem WindowPeak.local_max {period : ℝ → ℝ} {delta label : ℝ} (peak : WindowPeak period delta label) :
    IsLocalMax period label := peak.best.isLocalMax (Icc_mem_nhds peak.inside.1 peak.inside.2)

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem window_peaks : ∃ labels : ℝ → ℝ, ∀ᶠ delta in 𝓝[>] 0,
    WindowPeak (route.periodAt laps delta) delta (labels delta) := by
  have peaks : ∀ᶠ delta in 𝓝[>] 0, ∃ label, WindowPeak (route.periodAt laps delta) delta label := by
    have signs := built.peak_signs localData
    filter_upwards [bracket_order, escape_bracket (built.projection localData.shape localData.bias localData.units),
      low_scale.toward.eventually signs, high_scale.toward.eventually signs] with delta order regular low high
    obtain ⟨label, mem, best⟩ := interior_peak order.2.1
      (fun point inside => (regular point inside).derivative.2.2.differentiableAt (by simp))
      (low.1 order.2.2.1.le) (high.2 order.2.2.2.ge)
    exact ⟨label, mem, best⟩
  exact ⟨fun delta => Classical.epsilon (WindowPeak (route.periodAt laps delta) delta),
    peaks.mono fun _ available => Classical.epsilon_spec available⟩

theorem peak_dominates {labels : ℝ → ℝ}
    (peaks : ∀ᶠ delta in 𝓝[>] 0, WindowPeak (route.periodAt laps delta) delta (labels delta)) :
    ∀ᶠ data in escaping, route.periodAt laps data.1 data.2 ≤ route.periodAt laps data.1 (labels data.1) := by
  have regular := built.projection localData.shape localData.bias localData.units
  obtain ⟨bounds, good, works⟩ := escaping_basis.eventually_iff.mp (regular.and (built.peak_signs localData))
  have width : Tendsto (Prod.fst : Plane → ℝ) escaping (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨universal_scale.small, universal_scale.positive⟩
  have current : ∀ᶠ data in escaping, data ∈ wedge bounds.1 bounds.2.1 bounds.2.2 :=
    escaping_basis.eventually_iff.mpr ⟨bounds, good, fun _ mem => mem⟩
  filter_upwards [current, width.eventually (low_scale.toward.eventually current),
    width.eventually (high_scale.toward.eventually current), width.eventually peaks, width.eventually bracket_order]
    with data inside left right peak order
  let domain := fun label => (data.1, label) ∈ wedge bounds.1 bounds.2.1 bounds.2.2
  have between {first last : ℝ} (one : domain first) (two : domain last) {label : ℝ} (mem : label ∈ Icc first last) :
      domain label := by
    have above : bounds.2.1 < label := lt_of_lt_of_le one.2.1 mem.1
    exact ⟨inside.1, above, mul_pos (pow_pos inside.1.1 2) (good.2.1.trans above),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left mem.2 (sq_nonneg _)) two.2.2.2⟩
  have reg {first last : ℝ} (one : domain first) (two : domain last) :
      DifferentiableOn ℝ (route.periodAt laps data.1) (Icc first last) := fun _ mem =>
    ((works (between one two mem)).1.derivative.2.2.differentiableAt (by simp)).differentiableWithinAt
  have endpoints := order.2.1.le
  change domain data.2 at inside
  change domain (lowMark data.1) at left
  change domain (highMark data.1) at right
  by_cases before : data.2 < lowMark data.1
  · have diff := reg inside left
    obtain ⟨point, mem, eq⟩ := exists_deriv_eq_slope _ before diff.continuousOn (diff.mono Ioo_subset_Icc_self)
    have below := (action_strict (lt_trans (good.2.1.trans inside.2.1) mem.1) mem.2).le.trans order.2.2.1.le
    have slope := (works (between inside left (Ioo_subset_Icc_self mem))).2.1 below
    rw [eq, lt_div_iff₀ (sub_pos.mpr before), zero_mul] at slope
    exact (sub_pos.mp slope).le.trans (peak.best (left_mem_Icc.mpr endpoints))
  by_cases after : highMark data.1 < data.2
  · have diff := reg right inside
    obtain ⟨point, mem, eq⟩ := exists_deriv_eq_slope _ after diff.continuousOn (diff.mono Ioo_subset_Icc_self)
    have above := order.2.2.2.ge.trans (action_strict (order.1.trans order.2.1) mem.1).le
    have slope := (works (between right inside (Ioo_subset_Icc_self mem))).2.2 above
    rw [eq, div_lt_iff₀ (sub_pos.mpr after), zero_mul] at slope
    exact (sub_neg.mp slope).le.trans (peak.best (right_mem_Icc.mpr endpoints))
  exact peak.best ⟨le_of_not_gt before, le_of_not_gt after⟩

end Assembled
end Passage
end LongestPeriod

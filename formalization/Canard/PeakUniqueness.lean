module

public import Canard.TurnPeriod
public import Canard.PeakFamily
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section
noncomputable section
open Filter Set Topology
namespace LongestPeriod

variable {period : ℝ → ℝ} {first last point : ℝ}

theorem NegativeCurvature.simple (neg : NegativeCurvature period point) : CriticalOrder period point 1 := by
  refine ⟨zero_lt_one, ?_, by rw [iteratedDeriv_one]; exact neg.2.ne⟩
  intro degree lt
  rw [show degree = 0 by omega, iteratedDeriv_zero]
  exact neg.1

theorem NegativeCurvature.not_minimum (neg : NegativeCurvature period point) (order : first < last)
    (inside : point ∈ Icc first last) (cont : ContinuousOn period (Icc first last)) :
    ¬ IsMinOn period (Icc first last) point := by
  have signs := (eventually_nhdsWithin_sign_eq_of_deriv_neg neg.2 neg.1).filter_mono
    (nhdsWithin_le_nhds (s := {point}ᶜ))
  intro minimum
  rcases inside.2.eq_or_lt with rfl | before
  · obtain ⟨edge, below, positive⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (deriv_pos_left_of_sign_deriv signs)
    let left := max first edge
    have short : left < point := max_lt order below
    have sub : Icc left point ⊆ Icc first point := Icc_subset_Icc_left (le_max_left ..)
    have mono := strictMonoOn_of_deriv_pos (convex_Icc left point) (cont.mono sub) (by
      rw [interior_Icc]
      exact fun _ mem => positive ⟨lt_of_le_of_lt (le_max_right ..) mem.1, mem.2⟩)
    exact (mono (left_mem_Icc.mpr short.le) (right_mem_Icc.mpr short.le) short).not_ge
      (minimum (sub (left_mem_Icc.mpr short.le)))
  obtain ⟨edge, above, negative⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (deriv_neg_right_of_sign_deriv signs)
  let right := min last edge
  have short : point < right := lt_min before above
  have sub : Icc point right ⊆ Icc first last := Icc_subset_Icc inside.1 (min_le_left ..)
  have mono := strictAntiOn_of_deriv_neg (convex_Icc point right) (cont.mono sub) (by
    rw [interior_Icc]
    exact fun _ mem => negative ⟨mem.1, lt_of_lt_of_le mem.2 (min_le_right ..)⟩)
  exact (mono (left_mem_Icc.mpr short.le) (right_mem_Icc.mpr short.le) short).not_ge
    (minimum (sub (right_mem_Icc.mpr short.le)))

theorem single_peak (order : first ≤ last) (cont : ContinuousOn period (Icc first last))
    (left : deriv period first = 0) (right : deriv period last = 0)
    (curved : ∀ point ∈ Icc first last, deriv period point = 0 → deriv (deriv period) point < 0) : first = last := by
  by_contra diff
  obtain ⟨point, inside, minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr order) cont
  have flat : deriv period point = 0 := by
    rcases inside.1.eq_or_lt with rfl | after
    · exact left
    rcases inside.2.eq_or_lt with rfl | before
    · exact right
    exact (minimum.isLocalMin (Icc_mem_nhds after before)).deriv_eq_zero
  exact NegativeCurvature.not_minimum ⟨flat, curved _ inside flat⟩ (order.lt_of_ne diff) inside cont minimum

namespace Passage

theorem wedge_interval {width threshold depth delta : ℝ} (positive : 0 < threshold)
    (left : (delta, first) ∈ wedge width threshold depth) (right : (delta, last) ∈ wedge width threshold depth)
    (mem : point ∈ Icc first last) : (delta, point) ∈ wedge width threshold depth := by
  have above : threshold < point := lt_of_lt_of_le left.2.1 mem.1
  exact ⟨left.1, above, mul_pos (pow_pos left.1.1 2) (positive.trans above),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left mem.2 (sq_nonneg _)) right.2.2.2⟩

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {labels : ℝ → ℝ}

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
  (peaks : ∀ᶠ delta in 𝓝[>] 0, WindowPeak (route.periodAt laps delta) delta (labels delta))
include built localData peaks

theorem peak_only : ∀ᶠ data in escaping,
    deriv (route.periodAt laps data.1) data.2 = 0 ↔ data.2 = labels data.1 := by
  have reg := built.projection localData.shape localData.bias localData.units
  obtain ⟨bounds, good, works⟩ := escaping_basis.eventually_iff.mp (reg.and (built.stationary_negative localData))
  have current : ∀ᶠ data in escaping, data ∈ wedge bounds.1 bounds.2.1 bounds.2.2 :=
    escaping_basis.eventually_iff.mpr ⟨bounds, good, fun _ mem => mem⟩
  have width : Tendsto (Prod.fst : Plane → ℝ) escaping (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨universal_scale.small, universal_scale.positive⟩
  have selected := bracketed_scale (peaks.mono fun _ peak => Ioo_subset_Icc_self peak.inside)
  filter_upwards [current, width.eventually (selected.toward.eventually current), width.eventually peaks]
    with data inside chosen peak
  have unique {left right : ℝ} (one : (data.1, left) ∈ wedge bounds.1 bounds.2.1 bounds.2.2)
      (two : (data.1, right) ∈ wedge bounds.1 bounds.2.1 bounds.2.2)
      (order : left ≤ right) (start : deriv (route.periodAt laps data.1) left = 0)
      (stop : deriv (route.periodAt laps data.1) right = 0) : left = right := by
    have near := fun point (mem : point ∈ Icc left right) => works (wedge_interval good.2.1 one two mem)
    exact single_peak order (fun point mem => (near point mem).1.derivative.2.2.continuousAt.continuousWithinAt)
      start stop (fun point mem => (near point mem).2)
  have zero := peak.local_max.deriv_eq_zero
  refine ⟨fun fixed => ?_, fun eq => eq.symm ▸ zero⟩
  rcases le_total data.2 (labels data.1) with before | after
  · exact unique inside chosen before fixed zero
  exact (unique chosen inside after zero fixed).symm

theorem peak_strict : ∀ᶠ data in escaping, data.2 ≠ labels data.1 →
    route.periodAt laps data.1 data.2 < route.periodAt laps data.1 (labels data.1) := by
  have dominates := built.peak_dominates localData peaks
  filter_upwards [dominates, escape_near dominates, built.peak_only localData peaks] with data best near only
  intro diff
  apply best.lt_of_ne
  intro eq
  have maximum : IsLocalMax (route.periodAt laps data.1) data.2 := near.mono fun _ bound => bound.trans_eq eq.symm
  exact diff (only.mp maximum.deriv_eq_zero)

end Assembled
end Passage
end LongestPeriod

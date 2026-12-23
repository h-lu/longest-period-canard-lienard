module

public import Canard.LeadingVariation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod.Passage

structure StripFamily (cap : ℝ) (value change : ℝ → ℝ → ℝ) : Prop where
  regular : ∀ label ∈ Ioo 0 cap, ContinuousOn (value label) (Icc (-cap) 0)
  variation : ∀ label ∈ Ioo 0 cap, ContinuousOn (change label) (Icc (-cap) 0)
  diff : ∀ label ∈ Ioo 0 cap, ∀ level ∈ Icc (-cap) 0,
    HasDerivAt (fun point => value point level) (change label level) label
  bound : ∃ large, ∀ label ∈ Ioo 0 cap, ∀ level ∈ Icc (-cap) 0, ‖change label level‖ ≤ large

namespace StripFamily
variable {value change : ℝ → ℝ → ℝ} {cap base first last : ℝ}
  (family : StripFamily cap value change) (valid : base ∈ Ioo 0 cap)
include family valid

theorem fixed (left : first ∈ Icc (-cap) 0) (right : last ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => ∫ level in first..last, value label level)
      (∫ level in first..last, change base level) base := by
  obtain ⟨large, bound⟩ := family.bound
  have sub := uIcc_subset_Icc left right
  have inside := uIoc_subset_uIcc.trans sub
  have near := Ioo_mem_nhds valid.1 valid.2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := value) (F' := change)
    (bound := fun _ => large) near ?_ ((family.regular _ valid).mono sub).intervalIntegrable
    (((family.variation _ valid).mono inside).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun _ mem _ here => bound _ here _ (inside mem)) intervalIntegrable_const
    (Eventually.of_forall fun _ mem _ here => family.diff _ here _ (inside mem))).2
  filter_upwards [near] with label here
  exact ((family.regular label here).mono inside).aestronglyMeasurable measurableSet_uIoc

theorem remainder : HasDerivAt (fun label => ∫ level in (-label)..(-base), value label level - value base level)
    0 base := by
  obtain ⟨large, bound⟩ := family.bound
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro coeff pos
  have small : Tendsto (fun label => large * ‖label - base‖) (𝓝 base) (𝓝 0) := by
    simpa using ((continuousAt_id (x := base)).tendsto.sub_const base).norm.const_mul large
  filter_upwards [Ioo_mem_nhds valid.1 valid.2, small.eventually (gt_mem_nhds pos)] with label here short
  simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
  have left : -label ∈ Icc (-cap) 0 := ⟨neg_le_neg here.2.le, neg_nonpos.mpr here.1.le⟩
  have right : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := large * ‖label - base‖) ?_).trans ?_
  · intro level mem
    have inside := uIcc_subset_Icc left right (uIoc_subset_uIcc mem)
    refine (convex_Ioo (0 : ℝ) cap).norm_image_sub_le_of_norm_deriv_le (f := fun point => value point level)
      (fun _ member => (family.diff _ member level inside).differentiableAt) ?_ valid here
    intro point member
    rw [(family.diff _ member level inside).deriv]
    exact bound _ member level inside
  · rw [neg_sub_neg, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_lt short) (norm_nonneg _)

theorem moving : HasDerivAt (fun label => ∫ level in (-label)..0, value label level)
    (value base (-base) + ∫ level in (-base)..0, change base level) base := by
  have middle : -base ∈ Ioo (-cap) 0 := ⟨neg_lt_neg valid.2, neg_neg_of_pos valid.1⟩
  have center := Ioo_subset_Icc_self middle
  have stop : (0 : ℝ) ∈ Icc (-cap) 0 := right_mem_Icc.mpr (center.1.trans center.2)
  have cont := family.regular base valid
  have boundary := intervalIntegral.integral_hasDerivAt_left
    (cont.mono (uIcc_subset_Icc center center)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cont.mono Ioo_subset_Icc_self) _ middle)
    (cont.continuousAt (Icc_mem_nhds middle.1 middle.2))
  have diff := (family.remainder valid).add ((boundary.comp base (hasDerivAt_id' base).neg).add
    (family.fixed valid center stop))
  apply (diff.congr_deriv (by simp)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label here
  have left : -label ∈ Icc (-cap) 0 := ⟨neg_le_neg here.2.le, neg_nonpos.mpr here.1.le⟩
  have reg := family.regular label here
  have sub := uIcc_subset_Icc left center
  have first := (reg.mono sub).intervalIntegrable (μ := volume)
  simp only [Pi.add_apply, Function.comp_apply]
  rw [intervalIntegral.integral_sub first (cont.mono sub).intervalIntegrable, ← add_assoc, sub_add_cancel,
    intervalIntegral.integral_add_adjacent_intervals first (reg.mono (uIcc_subset_Icc center stop)).intervalIntegrable]

end StripFamily
end LongestPeriod.Passage

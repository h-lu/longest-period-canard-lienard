module

public import Canard.CompetitorFamily

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Stiffness (fast : ℝ → ℝ) (edge size slope limit : ℝ) : Prop where
  negative : edge < 0
  positive : 0 < size
  lower : 0 < slope
  upper : 0 < limit
  gentle : ∀ pos, |pos| ≤ size → |deriv fast pos| ≤ limit * |pos|
  restores : ∀ pos ∈ Icc edge size, slope ≤ dslope (deriv fast) 0 pos

variable {fast slow : ℝ → ℝ} {fold height lower upper edge size slope limit pos center : ℝ}

theorem origin_chord (shape : H1 fast fold height) (point : ℝ) :
    deriv fast point = point * dslope (deriv fast) 0 point := by
  simpa only [sub_zero, (shape.stationary 0).mpr (Or.inr rfl)] using (chord_mul (deriv fast) 0 point).symm

theorem origin_restores (shape : H1 fast fold height) (after : fold < pos) : 0 < dslope (deriv fast) 0 pos := by
  rcases lt_trichotomy pos 0 with before | same | beyond
  · exact pos_of_mul_neg_right (by rw [← origin_chord shape]; exact shape.mid_sign ⟨after, before⟩) before.le
  · rw [same, dslope_same]; exact shape.convex
  exact pos_of_mul_pos_right (by rw [← origin_chord shape]; exact shape.right_sign beyond) beyond.le

theorem stiffness_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < size) :
    ∃ edge < equilibrium slow lower, ∃ slope limit, Stiffness fast edge size slope limit := by
  have anchor := anchor_inside control
  obtain ⟨edge, after, before⟩ := exists_between anchor.1
  have negative := before.trans anchor.2
  have cont := (smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 0).continuous
  obtain ⟨point, mem, least⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc edge size).Nonempty from ⟨0, negative.le, positive.le⟩) cont.continuousOn
  obtain ⟨limit, bound⟩ := (isCompact_Icc (a := -size) (b := size)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨edge, before, _, max 1 limit, negative, positive, origin_restores shape (after.trans_le mem.1),
    zero_lt_one.trans_le (le_max_left _ _), ?_, fun _ inside => least inside⟩
  intro value small
  rw [origin_chord shape, abs_mul, mul_comm, ← Real.norm_eq_abs (dslope _ _ _)]
  exact mul_le_mul_of_nonneg_right ((bound _ (abs_le.mp small)).trans (le_max_right _ _)) (abs_nonneg _)

namespace Stiffness
variable (bounds : Stiffness fast edge size slope limit) (shape : H1 fast fold height)
include bounds shape

theorem growth {scale : ℝ} (nonneg : 0 ≤ scale)
    (inside : center ∈ Icc edge size) (endPoint : (1 + scale) * center ∈ Icc edge size) :
    slope * scale * center ^ 2 ≤ fast ((1 + scale) * center) - fast center := by
  let price := fun point : ℝ => fast (point * center) - slope * point * center ^ 2
  have diff (point : ℝ) : HasDerivAt price (deriv fast (point * center) * center - slope * center ^ 2) point := by
    have scaleMap : HasDerivAt (fun param => param * center) center point := by
      simpa using (hasDerivAt_id' point).mul_const center
    exact ((shape.diff _).hasDerivAt.comp point scaleMap).sub
      (by simpa using (((hasDerivAt_id' point).const_mul slope).mul_const (center ^ 2)))
  have order : 1 ≤ 1 + scale := le_add_of_nonneg_right nonneg
  have inc : MonotoneOn price (Icc 1 (1 + scale)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_iff_continuousAt.mpr fun point => (diff point).continuousAt).continuousOn
      (fun point _ => (diff point).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro point mem
    have here : point * center ∈ Icc edge size := by
      rcases le_total 0 center with pos | neg
      · exact ⟨inside.1.trans (le_mul_of_one_le_left pos mem.1.le), (mul_le_mul_of_nonneg_right mem.2.le pos).trans endPoint.2⟩
      exact ⟨endPoint.1.trans (mul_le_mul_of_nonpos_right mem.2.le neg),
        (mul_le_mul_of_nonpos_right mem.1.le neg).trans (by simpa using inside.2)⟩
    have cmp := mul_le_mul mem.1.le (bounds.restores _ here) bounds.lower.le (by linarith [mem.1])
    rw [origin_chord shape]
    nlinarith [mul_le_mul_of_nonneg_right cmp (sq_nonneg center)]
  have le := inc (left_mem_Icc.mpr order) (right_mem_Icc.mpr order) order
  simp only [price, one_mul] at le
  linarith

theorem quadratic (inside : center ∈ Icc edge size) : slope / 2 * center ^ 2 ≤ fast center := by
  let price := fun point : ℝ => fast (point * center) - slope / 2 * (point * center) ^ 2
  have diff (point : ℝ) : HasDerivAt price
      (deriv fast (point * center) * center - slope * (point * center) * center) point := by
    have scaleMap : HasDerivAt (fun param => param * center) center point := by
      simpa using (hasDerivAt_id' point).mul_const center
    apply (((shape.diff _).hasDerivAt.comp point scaleMap).sub ((scaleMap.fun_pow 2).const_mul (slope / 2))).congr_deriv
    norm_num
    ring
  have inc : MonotoneOn price (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_iff_continuousAt.mpr fun point => (diff point).continuousAt).continuousOn
      (fun point _ => (diff point).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro point mem
    have here : point * center ∈ Icc edge size := by
      rcases le_total 0 center with pos | neg
      · exact ⟨bounds.negative.le.trans (mul_nonneg mem.1.le pos),
          (mul_le_of_le_one_left pos mem.2.le).trans inside.2⟩
      exact ⟨inside.1.trans ((show center = 1 * center by ring).trans_le (mul_le_mul_of_nonpos_right mem.2.le neg)),
        (mul_nonpos_of_nonneg_of_nonpos mem.1.le neg).trans bounds.positive.le⟩
    rw [origin_chord shape]
    nlinarith [mul_le_mul_of_nonneg_right (bounds.restores _ here) (mul_nonneg mem.1.le (sq_nonneg center))]
  have le := inc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [price, zero_mul, one_mul, shape.bottom] at le
  linarith

end Stiffness
end LongestPeriod.Competitor

module

public import Canard.CompetitorMark
public import Canard.FoldTaylor

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

def equilibrium (slow : ℝ → ℝ) := Function.invFun slow

variable {fast slow : ℝ → ℝ} {fold height lower upper bias center size : ℝ}

namespace H2
variable (control : H2 slow fold lower upper)
include control

theorem equilibrium_at (member : bias ∈ Icc lower upper) : slow (equilibrium slow bias) = bias := by
  obtain ⟨point, _, _, unique⟩ := control.root bias member
  exact Function.invFun_eq ⟨point, (unique _).mpr rfl⟩

theorem equilibrium_zero : equilibrium slow 0 = 0 :=
  (control.identify control.zero_in control.zero _).mp (control.equilibrium_at control.zero_in)

theorem center_range (member : bias ∈ Icc lower upper) (root : slow center = bias) :
    center ∈ Icc (equilibrium slow lower) (equilibrium slow upper) := by
  have order := control.lowerNeg.trans control.upperPos
  have lo := control.equilibrium_at (left_mem_Icc.mpr order.le)
  have hi := control.equilibrium_at (right_mem_Icc.mpr order.le)
  constructor
  · by_contra! bad
    exact ((control.sign member root _).2 bad).not_ge (lo.trans_le member.1)
  by_contra! bad
  exact ((control.sign member root _).1 bad).not_ge (member.2.trans_eq hi.symm)

theorem centers_compact : IsCompact (slow ⁻¹' Icc lower upper) :=
  isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage control.smooth.continuous)
    fun _ mem => control.center_range mem rfl

theorem equilibrium_continuous : ContinuousOn (equilibrium slow) (Icc lower upper) := by
  apply continuous_branch (fast := slow) control.centers_compact control.smooth.continuous
  · exact fun _ mem _ _ eq => ((control.identify mem rfl _).mp eq.symm).symm
  · intro value mem
    exact show slow (equilibrium slow value) ∈ Icc lower upper from (control.equilibrium_at mem).symm ▸ mem
  exact fun _ mem => control.equilibrium_at mem

theorem chord_positive (member : bias ∈ Icc lower upper) (root : slow center = bias) (pos : ℝ) :
    0 < dslope slow center pos := by
  by_cases same : pos = center
  · rw [same, dslope_same]; exact (control.center_properties member root).2
  rw [dslope_of_ne _ same, slope_def_field, root]
  rcases lt_or_gt_of_ne same with west | east
  · exact div_pos_of_neg_of_neg (sub_neg.mpr ((control.sign member root _).1 west)) (sub_neg.mpr west)
  exact div_pos (sub_pos.mpr ((control.sign member root _).2 east)) (sub_pos.mpr east)

theorem chord_bounds (positive : 0 < size) : ∃ low > 0, ∃ high > 0, ∀ base, slow base ∈ Icc lower upper →
    ∀ pos, |pos| ≤ size → dslope slow base pos ∈ Icc low high := by
  have compact := control.centers_compact.prod (isCompact_Icc (a := -size) (b := size))
  have existsPoint : ((slow ⁻¹' Icc lower upper) ×ˢ Icc (-size) size).Nonempty :=
    ⟨(0, 0), show slow 0 ∈ _ from control.zero.symm ▸ control.zero_in, neg_nonpos.mpr positive.le, positive.le⟩
  obtain ⟨one, mem, low⟩ := compact.exists_isMinOn existsPoint (smooth_chord control.smooth).continuous.continuousOn
  obtain ⟨two, valid, high⟩ := compact.exists_isMaxOn existsPoint (smooth_chord control.smooth).continuous.continuousOn
  exact ⟨_, control.chord_positive mem.1 rfl one.2, _, control.chord_positive valid.1 rfl two.2,
    fun base here pos small => ⟨low (a := (base, pos)) ⟨here, abs_le.mp small⟩,
      high (a := (base, pos)) ⟨here, abs_le.mp small⟩⟩⟩

end H2

namespace Competitor

theorem far_fast (shape : H1 fast fold height) (level : ℝ) :
    ∃ radius > 0, ∀ pos, (pos ≤ -radius → fast pos < -level) ∧ (radius ≤ pos → level < fast pos) := by
  obtain ⟨left, lo⟩ := eventually_atBot.mp (shape.leftEnd.eventually (eventually_lt_atBot (-level)))
  obtain ⟨right, hi⟩ := eventually_atTop.mp (shape.rightEnd.eventually (eventually_gt_atTop level))
  refine ⟨max 1 (max (-left) right), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro pos
  exact ⟨fun small => lo pos (small.trans (neg_le.mp ((le_max_left _ _).trans (le_max_right _ _)))),
    fun large => hi pos (((le_max_right _ _).trans (le_max_right _ _)).trans large)⟩

theorem far_field (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ radius > 0, ∀ base, slow base ∈ Icc lower upper → |base| < radius ∧
      ∀ pos, radius ≤ |pos| → ∀ offset, |offset| < 1 → (slow base - slow pos) * (fast pos - offset) < 0 := by
  obtain ⟨size, positive, bound⟩ := far_fast shape 1
  obtain ⟨cap, all⟩ := control.centers_compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let radius := max size (cap + 1)
  have high : size ≤ radius := le_max_left _ _
  refine ⟨radius, positive.trans_le high, ?_⟩
  intro base mem
  have small : |base| < radius := by
    have le : |base| ≤ cap := by simpa using all base mem
    exact (le.trans_lt (lt_add_one cap)).trans_le (le_max_right _ _)
  refine ⟨small, ?_⟩
  intro pos far offset tiny
  rcases le_abs.mp far with right | left
  · have after := (abs_lt.mp small).2.trans_le right
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((control.sign mem rfl _).2 after))
      (sub_pos.mpr ((abs_lt.mp tiny).2.trans ((bound pos).2 (high.trans right))))
  have before := (le_neg.mp left).trans_lt (abs_lt.mp small).1
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ((control.sign mem rfl _).1 before))
    (sub_neg.mpr (((bound pos).1 ((le_neg.mp left).trans (neg_le_neg high))).trans (abs_lt.mp tiny).1))

end Competitor
end LongestPeriod

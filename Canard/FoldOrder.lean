module

public import Canard.FoldIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def approachRate (fast slow : ℝ → ℝ) (eps bias : ℝ) (curve : ℝ → ℝ) (level : ℝ) :=
  (level - fast (curve level)) / (eps * (bias - slow (curve level)))

structure Approach (fast slow : ℝ → ℝ) (fold height start eps bias cut : ℝ) (curve : ℝ → ℝ) : Prop where
  inside : start ∈ Ioo 0 height
  positive : 0 < eps
  atCut : cut ∈ Icc start height
  crosses : curve cut = fold
  equation : ∀ level ∈ Icc start height, HasDerivAt curve (approachRate fast slow eps bias curve level) level
  drift : ∀ level ∈ Icc start height, bias - slow (curve level) ∈ Icc (1/2) (3/2)
  first : ∀ level ∈ Icc start cut, fold ≤ curve level
  last : ∀ level ∈ Icc cut height, curve level ≤ fold

variable {Index : Type*} {along : Filter Index} {fast slow curve : ℝ → ℝ}
  {fold height lower upper eta start eps bias cut level : ℝ} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Entrance.approach (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) :
    ∀ᶠ idx in along, Approach fast slow fold height (height - eta) (deltas idx ^ 3) (biases idx)
      (height - deltas idx ^ 2 * bases idx) (atHeight fold height (deltas idx) (paths idx)) := by
  filter_upwards [entrance.depths, entrance.depth, entrance.boxes, entrance.solutions, entrance.escape.positive]
    with idx depths depth box sol pos
  have square := pow_pos pos 2
  have whereAt : height - deltas idx ^ 2 * bases idx ∈ Icc (height - eta) height :=
    ⟨sub_le_sub_left ((mul_le_mul_of_nonneg_left sol.whereAt.2 square.le).trans_eq depth) _,
      sub_le_self _ (mul_nonneg square.le sol.whereAt.1)⟩
  have crosses : atHeight fold height (deltas idx) (paths idx) (height - deltas idx ^ 2 * bases idx) = fold := by
    simp only [atHeight, sub_sub_cancel, mul_div_cancel_left₀ _ square.ne', sol.initial, mul_zero, add_zero]
  refine ⟨⟨sub_pos.mpr entrance.inside.2, sub_lt_self _ entrance.inside.1⟩, pow_pos pos 3,
    whereAt, crosses, ?_, ?_, ?_, ?_⟩
  · intro point mem
    have valid := depths point mem
    have diff := (sol.equation _ ⟨neg_le_neg valid.2, neg_nonpos.mpr valid.1⟩).comp point
      (((hasDerivAt_id' point).const_sub height).div_const (deltas idx ^ 2)).neg
    apply ((diff.const_mul (deltas idx)).const_add fold).congr_deriv
    have den := sol.regular box ⟨neg_le_neg valid.2, neg_nonpos.mpr valid.1⟩
    simp only [approachRate, atHeight, shape.fold_expand, slope, numerator, inner, speed] at den ⊢
    field_simp
    ring
  · intro point mem
    exact box.drift _ ((sol.above _ (depths point mem)).trans (wall_mono (depths point mem).2))
  · intro point mem
    rcases mem.2.eq_or_lt with rfl | earlier
    · exact crosses.ge
    have valid := depths point ⟨mem.1, earlier.le.trans whereAt.2⟩
    have before : bases idx < (height - point) / deltas idx ^ 2 := (lt_div_iff₀ square).mpr (by linarith)
    exact le_add_of_nonneg_right (mul_nonneg pos.le (sol.positive _ valid before).le)
  · intro point mem
    have valid := depths point ⟨whereAt.1.trans mem.1, mem.2⟩
    have after : (height - point) / deltas idx ^ 2 ≤ bases idx := (div_le_iff₀ square).mpr (by linarith [mem.1])
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (sol.nonpositive _ ⟨valid.1, after⟩))

namespace Approach

variable (arc : Approach fast slow fold height start eps bias cut curve)
include arc

theorem denom (mem : level ∈ Icc start height) : 0 < eps * (bias - slow (curve level)) :=
  mul_pos arc.positive (lt_of_lt_of_le (by norm_num) (arc.drift _ mem).1)

theorem rate_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (approachRate fast slow eps bias curve) (Icc start height) := by
  have cont := HasDerivAt.continuousOn arc.equation
  exact (continuousOn_id.sub (shape.smooth.continuous.comp_continuousOn cont)).div
    (continuousOn_const.mul (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)))
    (fun _ mem => (arc.denom mem).ne')

theorem gap_nonneg (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc start cut) : level ≤ fast (curve level) := by
  let coeff := fun point => -deriv fast (curve point) / (eps * (bias - slow (curve point)))
  let residual := fun point => fast (curve point) - point
  have sub : Icc level cut ⊆ Icc start height := Icc_subset_Icc mem.1 arc.atCut.2
  have cont := (HasDerivAt.continuousOn arc.equation).mono sub
  have regular : ContinuousOn coeff (Icc level cut) :=
    (((contDiff_infty_iff_deriv.mp shape.smooth).2.continuous.comp_continuousOn cont).neg).div
      (continuousOn_const.mul (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)))
      (fun _ here => (arc.denom (sub here)).ne')
  have smooth : ContinuousOn residual (Icc level cut) :=
    (shape.smooth.continuous.comp_continuousOn cont).sub continuousOn_id
  have equation (point : ℝ) (here : point ∈ Ico level cut) :
      HasDerivWithinAt residual (coeff point * residual point + -1) (Ici point) point := by
    have diff := ((shape.diff _).hasDerivAt.comp point (arc.equation _ (sub (Ico_subset_Icc_self here)))).sub
      (hasDerivAt_id' point)
    apply (diff.congr_deriv _).hasDerivWithinAt
    unfold coeff residual approachRate
    ring
  have balance := I41.ode_integrating_factor mem.2 regular continuousOn_const smooth equation cut (right_mem_Icc.mpr mem.2)
  have final : 0 ≤ residual cut := by simpa [residual, arc.crosses, shape.top] using sub_nonneg.mpr arc.atCut.2
  have sign := nonneg_of_mul_nonneg_right (final.trans_eq balance) (Real.exp_pos _)
  have forced : (∫ point in level..cut, Real.exp (-(∫ time in level..point, coeff time)) * (-1)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le mem.2]
    exact integral_nonpos fun _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by norm_num)
  exact sub_nonneg.mp (sign.trans (add_le_of_nonpos_right forced))

theorem ordered (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc start cut) : curve level ≤ middle fast fold level := by
  have neg : curve level < 0 := by
    by_contra! above
    have cont := (HasDerivAt.continuousOn arc.equation).mono (Icc_subset_Icc mem.1 arc.atCut.2)
    obtain ⟨point, here, zero⟩ := intermediate_value_Icc' mem.2 cont (show (0 : ℝ) ∈ Icc (curve cut) (curve level)
      from ⟨arc.crosses.trans_le shape.negative.le, above⟩)
    have sign := arc.gap_nonneg shape control ⟨mem.1.trans here.1, here.2⟩
    rw [zero, shape.bottom] at sign
    exact (arc.inside.1.trans_le (mem.1.trans here.1)).not_ge sign
  obtain ⟨valid, eq⟩ := shape.middle_spec ⟨arc.inside.1.le.trans mem.1, mem.2.trans arc.atCut.2⟩
  exact (shape.mid_anti.le_iff_ge valid ⟨arc.first _ mem, neg.le⟩).mp (eq.trans_le (arc.gap_nonneg shape control mem))

end Approach
end LongestPeriod.Passage

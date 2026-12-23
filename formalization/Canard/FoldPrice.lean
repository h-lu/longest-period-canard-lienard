module

public import Canard.FoldOrder

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow price : ℝ → ℝ} {fold height lower upper root pos bias : ℝ}

theorem weighted_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContDiffOn ℝ ∞ (weighted slow (deriv fast) 0) (Iio 0) := by
  have den (point : ℝ) (neg : point < 0) : 0 - slow point ≠ 0 :=
    (sub_pos.mpr ((control.sign control.zero_in control.zero _).1 neg)).ne'
  exact (contDiff_infty_iff_deriv.mp shape.smooth).2.contDiffOn.mul
    ((contDiffOn_const.sub control.smooth.contDiffOn).inv den)

theorem weighted_falls (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    deriv (weighted slow (deriv fast) 0) fold < 0 := by
  have den : 0 < 0 - slow fold := sub_pos.mpr ((control.sign control.zero_in control.zero _).1 shape.negative)
  have first := ((contDiff_infty_iff_deriv.mp shape.smooth).2.differentiable (by simp) fold).hasDerivAt
  have second := (((control.smooth.differentiable (by simp) fold).hasDerivAt.const_sub 0).inv den.ne')
  have diff : HasDerivAt (weighted slow (deriv fast) 0) _ fold := first.mul second
  rw [diff.deriv, (shape.stationary _).mpr (Or.inl rfl), zero_mul, add_zero]
  exact mul_neg_of_neg_of_pos shape.concave (inv_pos.mpr den)

theorem compensated_price (shape : H1 fast fold height) (neg : root < 0)
    (regular : ContDiffOn ℝ ∞ price (Iio 0)) (fall : deriv price fold < 0) :
    ∃ coeff ≥ 0, AntitoneOn (fun point => price point + coeff * fast point) (Icc fold root) := by
  have derivCont := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp regular).2.continuousOn
  have near := (derivCont.continuousAt (Iio_mem_nhds shape.negative)).eventually (gt_mem_nhds fall)
  obtain ⟨edge, greater, front⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds near)
  have sub : Icc edge root ⊆ Iio 0 := fun _ mem => mem.2.trans_lt neg
  have falls (point : ℝ) (mem : point ∈ Icc edge root) : 0 < -deriv fast point :=
    neg_pos.mpr (shape.mid_sign ⟨greater.trans_le mem.1, sub mem⟩)
  have ratio : ContinuousOn (fun point => deriv price point / -deriv fast point) (Icc edge root) :=
    (derivCont.mono sub).div (contDiff_infty_iff_deriv.mp shape.smooth).2.continuous.neg.continuousOn
      (fun _ mem => (falls _ mem).ne')
  obtain ⟨size, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn ratio
  let coeff := |size| + 1
  have positive : 0 < coeff := by unfold coeff; positivity
  have less : size < coeff := (le_abs_self _).trans_lt (lt_add_one _)
  have full : Icc fold root ⊆ Iio 0 := fun _ mem => mem.2.trans_lt neg
  refine ⟨coeff, positive.le, StrictAntiOn.antitoneOn (strictAntiOn_of_deriv_neg (convex_Icc ..)
    ((regular.continuousOn.mono full).add (continuousOn_const.mul shape.smooth.continuous.continuousOn)) ?_)⟩
  rw [interior_Icc]
  intro point mem
  have valid := mem.2.trans neg
  have diff := (regular.contDiffAt (Iio_mem_nhds valid)).differentiableAt (by simp)
  erw [(diff.hasDerivAt.add ((shape.diff point).hasDerivAt.const_mul coeff)).deriv]
  rcases le_total point edge with early | late
  · have low : deriv price point < 0 := front ⟨mem.1.le, early⟩
    linarith [mul_neg_of_pos_of_neg positive (shape.mid_sign ⟨mem.1, valid⟩)]
  · have here : point ∈ Icc edge root := ⟨late, mem.2.le⟩
    have gap := (div_lt_iff₀ (falls _ here)).mp (((le_abs_self _).trans (bound _ here)).trans_lt less)
    linarith

theorem weighted_shift (slow price : ℝ → ℝ) (safe : 0 < 0 - slow pos) (drift : 1/2 ≤ bias - slow pos) :
    weighted slow price 0 pos ≤ weighted slow price bias pos + 2 * |weighted slow price 0 pos| * |bias| := by
  have good : 0 < bias - slow pos := by linarith
  have diff : weighted slow price 0 pos - weighted slow price bias pos =
      weighted slow price 0 pos * bias / (bias - slow pos) := by
    unfold weighted density
    field_simp
    ring
  apply sub_le_iff_le_add'.mp
  rw [diff]
  apply (div_le_iff₀ good).mpr
  calc
    _ ≤ |weighted slow price 0 pos * bias| := le_abs_self _
    _ = 2 * |weighted slow price 0 pos| * |bias| * (1/2) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left drift (by positivity)

theorem price_estimate (shape : H1 fast fold height) (control : H2 slow fold lower upper) (neg : root < 0) :
    ∃ coeff ≥ 0, ∃ size ≥ 0, ∀ first ∈ Icc fold root, ∀ second ∈ Icc first root, ∀ parameter : ℝ,
      1/2 ≤ parameter - slow first → weighted slow (deriv fast) 0 second ≤
        weighted slow (deriv fast) parameter first + size * |parameter| + coeff * (fast first - fast second) := by
  have smooth := weighted_smooth shape control
  obtain ⟨coeff, nonneg, order⟩ := compensated_price shape neg smooth (weighted_falls shape control)
  have sub : Icc fold root ⊆ Iio 0 := fun _ mem => mem.2.trans_lt neg
  obtain ⟨size, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn (smooth.continuousOn.mono sub)
  refine ⟨coeff, nonneg, 2 * |size|, by positivity, ?_⟩
  intro first mem second here parameter drift
  have safe := sub_pos.mpr ((control.sign control.zero_in control.zero _).1 (sub mem))
  have close := weighted_shift slow (deriv fast) safe drift
  have small : |weighted slow (deriv fast) 0 first| ≤ |size| := (bound _ mem).trans (le_abs_self _)
  have comp := order mem ⟨mem.1.trans here.1, here.2⟩ here.1
  dsimp only at comp
  linarith [mul_le_mul_of_nonneg_right small (abs_nonneg parameter)]

end LongestPeriod.Passage

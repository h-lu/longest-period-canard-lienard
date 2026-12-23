module

public import Canard.TransmissionBounds

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace LongestPeriod
namespace Equator

def bell (clock : ℝ) := 1 / Real.cosh (clock / √2) ^ 2

theorem crossing_continuous : Continuous crossing := continuous_iff_continuousAt.mpr
  fun clock => (crossing_equation clock).continuousAt

theorem bell_pos (clock : ℝ) : 0 < bell clock := one_div_pos.mpr (pow_pos (Real.cosh_pos _) 2)

theorem bell_eq (clock : ℝ) : bell clock = 1 - crossing clock ^ 2 / 2 := by
  have pos := Real.cosh_pos (clock / √2)
  rw [bell, crossing, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [Real.cosh_sq_sub_sinh_sq (clock / √2)]

theorem bell_continuous : Continuous bell := by
  simp_rw [funext bell_eq]
  have := crossing_continuous
  fun_prop

theorem crossing_integral (clock : ℝ) : Real.exp (∫ point in (0 : ℝ)..clock, crossing point) = bell clock := by
  let primitive := fun point => -(2 * Real.log (Real.cosh (point / √2)))
  have diff (point : ℝ) : HasDerivAt primitive (crossing point) point := by
    have step := (Real.hasDerivAt_cosh (point / √2)).comp point ((hasDerivAt_id' point).div_const (√2))
    apply (((step.log (Real.cosh_pos _).ne').const_mul 2).neg).congr_deriv
    rw [crossing, Real.tanh_eq_sinh_div_cosh]
    simp only [Function.comp_apply]
    have pos := Real.cosh_pos (point / √2)
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun point _ => diff point)
    (crossing_continuous.intervalIntegrable _ _)]
  simp only [primitive, zero_div, Real.cosh_zero, Real.log_one, add_zero, neg_zero, sub_zero,
    Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (Real.cosh_pos _), bell, one_div, sq]

theorem bell_integral (first last : ℝ) : (∫ point in first..last, bell point) = crossing first - crossing last := by
  have diff (point : ℝ) : HasDerivAt (-crossing) (bell point) point :=
    (crossing_equation point).neg.congr_deriv (by rw [bell_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun point _ => diff point)
    (bell_continuous.intervalIntegrable _ _)]
  simp only [Pi.neg_apply, neg_sub_neg]

end Equator

variable {Index : Type*} {along : Filter Index} {rates : Index → ℝ → ℝ} {rate : ℝ → ℝ}
  {radius : ℝ}

theorem primitive_uniform (pos : 0 < radius) (continuous : Continuous rate)
    (regular : ∀ᶠ idx in along, ContinuousOn (rates idx) (Icc (-radius) radius))
    (uniform : TendstoUniformlyOn rates rate along (Icc (-radius) radius)) :
    TendstoUniformlyOn (fun idx clock => ∫ point in (0 : ℝ)..clock, rates idx point)
      (fun clock => ∫ point in (0 : ℝ)..clock, rate point) along (Icc (-radius) radius) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro tolerance positive
  have small := div_pos (half_pos positive) pos
  filter_upwards [regular, Metric.tendstoUniformlyOn_iff.mp uniform _ small] with idx cont close
  intro clock mem
  have sub := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-radius) radius from ⟨neg_nonpos.mpr pos.le, pos.le⟩) mem
  rw [dist_eq_norm_sub, ← intervalIntegral.integral_sub (continuous.intervalIntegrable _ _)
    (cont.mono sub).intervalIntegrable]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := clock)
    (f := fun point => rate point - rates idx point) (C := tolerance / 2 / radius)
    (fun point inside => by rw [← dist_eq_norm_sub]; exact (close _ (sub (uIoc_subset_uIcc inside))).le)
  rw [sub_zero] at bound
  exact bound.trans_lt ((mul_le_mul_of_nonneg_left (abs_le.mpr mem) small.le).trans_lt
    ((div_mul_cancel₀ _ pos.ne').trans_lt (half_lt_self positive)))

end LongestPeriod

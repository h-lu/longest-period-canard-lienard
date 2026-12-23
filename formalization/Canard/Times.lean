module

public import Canard.Geometry
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

variable {fast slow weight : ℝ → ℝ} {fold height lower upper bias : ℝ}

def clockRate (fast slow : ℝ → ℝ) (pos : ℝ) :=
  dslope (deriv fast) 0 pos / dslope slow 0 pos

def weightedTime (fast slow weight : ℝ → ℝ) (fold height : ℝ) :=
  ∫ level in (0 : ℝ)..height,
    weight (middle fast fold level) * density slow 0 (middle fast fold level) -
    weight (right fast level) * density slow 0 (right fast level)

theorem H2.zero_slope (control : H2 slow fold lower upper) : 0 < deriv slow 0 := by
  obtain ⟨root, _, positive, unique⟩ := control.root 0 control.zero_in
  rwa [← (unique 0).mp control.zero] at positive

theorem H2.divided_pos (control : H2 slow fold lower upper) (pos : ℝ) :
    0 < dslope slow 0 pos := by
  by_cases eq : pos = 0
  · rw [eq, dslope_same]; exact control.zero_slope
  rw [dslope_of_ne _ eq, slope_def_field, control.zero, sub_zero, sub_zero]
  have sign := control.sign control.zero_in control.zero pos
  rcases lt_or_gt_of_ne eq with neg | positive
  · exact div_pos_of_neg_of_neg (sign.1 neg) neg
  · exact div_pos (sign.2 positive) positive

theorem continuous_dslope {func : ℝ → ℝ} (diff : Differentiable ℝ func) (center : ℝ) :
    Continuous (dslope func center) :=
  continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
    ⟨diff.continuous.continuousOn, diff center⟩)

theorem clock_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Continuous (clockRate fast slow) := by
  have diff := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp shape.smooth).2).1
  exact (continuous_dslope diff 0).div
    (continuous_dslope (contDiff_infty_iff_deriv.mp control.smooth).1 0)
    (fun pos => (control.divided_pos pos).ne')

theorem density_mul_slope (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {pos : ℝ} (nonzero : pos ≠ 0) :
    density slow 0 pos * deriv fast pos = -clockRate fast slow pos := by
  have stationary := (shape.stationary 0).mpr (Or.inr rfl)
  simp only [density, clockRate, dslope_of_ne _ nonzero, slope_def_field, control.zero,
    stationary, sub_zero, zero_sub, inv_neg]
  rw [div_div_div_cancel_right₀ nonzero]
  ring

theorem mid_substitution (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (continuous : Continuous weight) :
    IntervalIntegrable (fun level => weight (middle fast fold level) *
      density slow 0 (middle fast fold level)) volume 0 height ∧
    (∫ level in (0 : ℝ)..height, weight (middle fast fold level) *
      density slow 0 (middle fast fold level)) =
      ∫ pos in fold..(0 : ℝ), weight pos * clockRate fast slow pos := by
  let integrand := fun level => weight (middle fast fold level) * density slow 0 (middle fast fold level)
  let pulled := fun pos => (integrand ∘ fast) pos * deriv fast pos
  have bound : ∀ pos ∈ Ioo (min fold 0) (max fold 0), deriv fast pos ≤ 0 := by
    rw [min_eq_left shape.negative.le, max_eq_right shape.negative.le]
    exact fun _ member => (shape.mid_sign member).le
  have change : EqOn (fun pos => -(weight pos * clockRate fast slow pos)) pulled (uIoo fold 0) := by
    rw [uIoo_of_le shape.negative.le]
    intro pos member
    simp only [pulled, Function.comp_apply, integrand, shape.mid_inverse (Ioo_subset_Icc_self member),
      mul_assoc, density_mul_slope shape control member.2.ne, mul_neg]
  have smooth := (continuous.mul (clock_continuous shape control)).neg
  have changeInt := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := integrand) shape.smooth.continuous.continuousOn
    (fun pos _ => (shape.diff pos).hasDerivAt) bound
  have changeValue := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := integrand) shape.smooth.continuous.continuousOn
    (fun pos _ => (shape.diff pos).hasDerivAt) bound
  rw [shape.top, shape.bottom] at changeInt changeValue
  refine ⟨(changeInt.mp ((smooth.intervalIntegrable _ _).congr_uIoo change)).symm, ?_⟩
  have value := (intervalIntegral.integral_congr_uIoo (μ := volume) change).trans changeValue
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 height] at value
  exact (neg_injective value).symm

theorem right_substitution (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (continuous : Continuous weight) :
    IntervalIntegrable (fun level => weight (right fast level) *
      density slow 0 (right fast level)) volume 0 height ∧
    (∫ level in (0 : ℝ)..height, weight (right fast level) *
      density slow 0 (right fast level)) =
      -(∫ pos in (0 : ℝ)..right fast height, weight pos * clockRate fast slow pos) := by
  let integrand := fun level => weight (right fast level) * density slow 0 (right fast level)
  let pulled := fun pos => (integrand ∘ fast) pos * deriv fast pos
  have bound : ∀ pos ∈ Ioo (min 0 (right fast height)) (max 0 (right fast height)),
      0 ≤ deriv fast pos := by
    rw [min_eq_left shape.right_pos.le, max_eq_right shape.right_pos.le]
    exact fun _ member => (shape.right_sign member.1).le
  have change : EqOn (fun pos => -(weight pos * clockRate fast slow pos)) pulled
      (uIoo 0 (right fast height)) := by
    rw [uIoo_of_le shape.right_pos.le]
    intro pos member
    simp only [pulled, Function.comp_apply, integrand, shape.right_inverse member.1.le,
      mul_assoc, density_mul_slope shape control member.1.ne', mul_neg]
  have smooth := (continuous.mul (clock_continuous shape control)).neg
  have changeInt := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := integrand) shape.smooth.continuous.continuousOn
    (fun pos _ => (shape.diff pos).hasDerivAt) bound
  have changeValue := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := integrand) shape.smooth.continuous.continuousOn
    (fun pos _ => (shape.diff pos).hasDerivAt) bound
  have top := (shape.right_spec (right_mem_Icc.mpr shape.positive.le)).2
  rw [top, shape.bottom] at changeInt changeValue
  refine ⟨changeInt.mp ((smooth.intervalIntegrable _ _).congr_uIoo change), ?_⟩
  have value := (intervalIntegral.integral_congr_uIoo (μ := volume) change).trans changeValue
  rw [intervalIntegral.integral_neg] at value
  exact value.symm

theorem weightedTime_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (continuous : Continuous weight) :
    weightedTime fast slow weight fold height =
      ∫ pos in fold..right fast height, weight pos * clockRate fast slow pos := by
  obtain ⟨midInt, midValue⟩ := mid_substitution shape control continuous
  obtain ⟨rightInt, rightValue⟩ := right_substitution shape control continuous
  have regular := continuous.mul (clock_continuous shape control)
  rw [weightedTime, intervalIntegral.integral_sub midInt rightInt, midValue, rightValue, sub_neg_eq_add]
  exact intervalIntegral.integral_add_adjacent_intervals
    (regular.intervalIntegrable _ _) (regular.intervalIntegrable _ _)

theorem slowTime_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    slowTime fast slow fold height = ∫ pos in fold..right fast height, clockRate fast slow pos := by
  simpa only [weightedTime, slowTime, one_mul] using
    weightedTime_eq shape control (continuous_const (y := (1 : ℝ)))

end LongestPeriod

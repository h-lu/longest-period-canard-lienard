module

public import Canard.LeadingVariation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {func weight path : ℝ → ℝ} {left right origin clock size : ℝ}

theorem primitive_regular (cont : ContinuousOn func (Icc left right)) (inside : origin ∈ Icc left right) :
    ContinuousOn (fun point => ∫ time in origin..point, func time) (Icc left right) := by
  have order := inside.1.trans inside.2
  have result := intervalIntegral.continuousOn_primitive_interval' (cont.intervalIntegrable_of_Icc (μ := volume) order)
    (a := origin) (by rw [uIcc_of_le order]; exact inside)
  rwa [uIcc_of_le order] at result

theorem primitive_square (cont : ContinuousOn func (Icc left right)) (inside : origin ∈ Icc left right) :
    (∫ time in left..right, func time * (∫ point in origin..time, func point)) =
      ((∫ point in origin..right, func point) ^ 2 - (∫ point in left..origin, func point) ^ 2) / 2 := by
  have order := inside.1.trans inside.2
  have reg := primitive_regular cont inside
  rw [intervalIntegral.integral_symm (a := origin) (b := left), neg_sq, sub_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le order ((reg.pow 2).div_const 2) ?_
    ((cont.fun_mul reg).intervalIntegrable_of_Icc order)
  intro time mem
  have diff := intervalIntegral.integral_hasDerivAt_right
    (cont.mono (uIcc_subset_Icc inside (Ioo_subset_Icc_self mem))).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cont.mono Ioo_subset_Icc_self) _ mem)
    (cont.continuousAt (Icc_mem_nhds mem.1 mem.2))
  apply ((diff.fun_pow 2).div_const 2).congr_deriv
  norm_num
  ring

theorem partial_mass (inside : origin ∈ Icc left right) (mem : clock ∈ Icc left right)
    (reg : ContinuousOn path (Icc left right)) (cont : ContinuousOn weight (Icc left right))
    (positive : ∀ time ∈ Icc left right, 0 ≤ path time) (bound : ∀ time ∈ Icc left right, |weight time| ≤ size) :
    |∫ time in origin..clock, weight time * path time| ≤ size * ∫ time in left..right, path time := by
  have order := inside.1.trans inside.2
  have nonneg := (abs_nonneg _).trans (bound _ inside)
  have estimate {first last : ℝ} (one : first ∈ Icc left right) (two : last ∈ Icc left right) (before : first ≤ last) :
      |∫ time in first..last, weight time * path time| ≤ size * ∫ time in left..right, path time := by
    have sub := Icc_subset_Icc one.1 two.2
    have mono := intervalIntegral.integral_mono_interval one.1 before two.2
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ here => positive _ (Ioc_subset_Icc_self here)))
      (reg.intervalIntegrable_of_Icc (μ := volume) order)
    refine (intervalIntegral.abs_integral_le_integral_abs before).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left mono nonneg))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on before
      (((cont.fun_mul reg).abs.mono sub).intervalIntegrable_of_Icc before)
      ((continuousOn_const.mul (reg.mono sub)).intervalIntegrable_of_Icc before) ?_
    intro time here
    rw [abs_mul, abs_of_nonneg (positive _ (sub here))]
    exact mul_le_mul_of_nonneg_right (bound _ (sub here)) (positive _ (sub here))
  rcases le_total origin clock with earlier | later
  · exact estimate inside mem earlier
  rw [intervalIntegral.integral_symm, abs_neg]
  exact estimate mem inside later

theorem partial_size (inside : origin ∈ Icc left right) (mem : clock ∈ Icc left right)
    (bound : ∀ time ∈ Icc left right, ‖func time‖ ≤ size) :
    |∫ time in origin..clock, func time| ≤ size * (right - left) := by
  have nonneg := (norm_nonneg _).trans (bound _ inside)
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ here =>
    bound _ (uIcc_subset_Icc inside mem (uIoc_subset_uIcc here)))).trans
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [inside.2, mem.1], by linarith [inside.1, mem.2]⟩) nonneg

end LongestPeriod.Passage

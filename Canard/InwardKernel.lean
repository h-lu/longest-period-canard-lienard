module

public import Canard.RKResponseAdapted
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Inward
open RKResponseAdapted

def kernel (rate : ℝ → ℝ) (start stop : ℝ) := Real.exp (-(∫ time in start..stop, rate time))

variable {path rate source : ℝ → ℝ} {start stop bound error factor loss : ℝ}

theorem kernel_pos (rate : ℝ → ℝ) (start stop : ℝ) : 0 < kernel rate start stop := Real.exp_pos _

theorem kernel_continuous (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop)) :
    ContinuousOn (kernel rate start) (Icc start stop) := by
  have integrable : IntegrableOn rate (uIcc start stop) volume := by
    rw [uIcc_of_le order]
    exact regular.integrableOn_compact isCompact_Icc
  have primitive := intervalIntegral.continuousOn_primitive_interval integrable
  rw [uIcc_of_le order] at primitive
  exact Real.continuous_exp.comp_continuousOn primitive.neg

theorem recover (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop))
    (forcing : ContinuousOn source (Icc start stop))
    (ode : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time) :
    path start = kernel rate start stop * path stop - ∫ time in start..stop, kernel rate start time * source time := by
  let shift := fun time => start + time
  have nonneg := sub_nonneg.mpr order
  have smooth : ContinuousOn shift (Icc 0 (stop - start)) := by unfold shift; fun_prop
  have maps : MapsTo shift (Icc 0 (stop - start)) (Icc start stop) := fun _ mem =>
    ⟨le_add_of_nonneg_right mem.1, by unfold shift; linarith [mem.2]⟩
  have variation (time : ℝ) (mem : time ∈ Icc 0 (stop - start)) :
      HasDerivWithinAt (path ∘ shift) ((rate ∘ shift) time * (path ∘ shift) time + (source ∘ shift) time)
        (Icc 0 (stop - start)) time := by
    have diff : HasDerivAt shift 1 time := (hasDerivAt_id' time).const_add start
    exact ((ode _ (maps mem)).comp time diff).hasDerivWithinAt.congr_deriv (mul_one _)
  have same := inward_response nonneg (regular.comp smooth maps) (forcing.comp smooth maps)
    ((HasDerivAt.continuousOn ode).comp smooth maps) variation (right_mem_Icc.mpr nonneg)
  have translate : responseKernel (rate ∘ shift) = kernel rate start ∘ shift := by
    ext time
    simp only [responseKernel, kernel, Function.comp_apply, shift, intervalIntegral.integral_comp_add_left, add_zero]
  rw [translate] at same
  have integral := intervalIntegral.integral_comp_add_left (a := 0) (b := stop - start)
    (fun time => kernel rate start time * source time) start
  simpa only [Function.comp_apply, shift, integral, add_zero, add_sub_cancel] using same

theorem affine_primitive (factor loss start stop : ℝ) :
    (∫ time in start..stop, 2 * factor * time + loss) = factor * (stop ^ 2 - start ^ 2) + loss * (stop - start) := by
  have diff (time : ℝ) : HasDerivAt (fun arg => factor * arg ^ 2 + loss * arg) (2 * factor * time + loss) time := by
    apply ((((hasDerivAt_id' time).pow 2).const_mul factor).add ((hasDerivAt_id' time).const_mul loss)).congr_deriv
    ring
  have cont : Continuous (fun time : ℝ => 2 * factor * time + loss) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun time _ => diff time) (cont.intervalIntegrable _ _)]
  ring

theorem kernel_upper (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop))
    (lower : ∀ time ∈ Icc start stop, 2 * factor * time - loss ≤ rate time) :
    kernel rate start stop ≤ Real.exp (loss * (stop - start)) * Real.exp (-(factor * (stop ^ 2 - start ^ 2))) := by
  have cont : Continuous (fun time : ℝ => 2 * factor * time + -loss) := by fun_prop
  have bound := intervalIntegral.integral_mono_on order (cont.intervalIntegrable _ _)
    (regular.intervalIntegrable_of_Icc (μ := volume) order) lower
  rw [affine_primitive] at bound
  rw [kernel, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem kernel_lower (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop))
    (upper : ∀ time ∈ Icc start stop, rate time ≤ 2 * factor * time + loss) :
    Real.exp (-(factor * (stop ^ 2 - start ^ 2) + loss * (stop - start))) ≤ kernel rate start stop := by
  have cont : Continuous (fun time : ℝ => 2 * factor * time + loss) := by fun_prop
  have bound := intervalIntegral.integral_mono_on order (regular.intervalIntegrable_of_Icc (μ := volume) order)
    (cont.intervalIntegrable _ _) upper
  rw [affine_primitive] at bound
  exact Real.exp_le_exp.mpr (neg_le_neg bound)

theorem gaussian_kernel_error (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop))
    (approx : ∀ time ∈ Icc start stop, |rate time - 2 * factor * time| ≤ error)
    (actual : kernel rate start stop ≤ bound) (model : Real.exp (-(factor * (stop ^ 2 - start ^ 2))) ≤ bound) :
    |kernel rate start stop - Real.exp (-(factor * (stop ^ 2 - start ^ 2)))| ≤ bound * error * (stop - start) := by
  have cont : Continuous (fun time : ℝ => 2 * factor * time + 0) := by fun_prop
  have small := intervalIntegral.norm_integral_le_of_norm_le_const (a := start) (b := stop)
    (f := fun time => rate time - (2 * factor * time + 0)) (C := error) (fun time mem => by
      rw [uIoc_of_le order] at mem
      simpa only [Real.norm_eq_abs, add_zero] using approx time (Ioc_subset_Icc_self mem))
  rw [intervalIntegral.integral_sub (regular.intervalIntegrable_of_Icc order) (cont.intervalIntegrable _ _),
    affine_primitive, zero_mul, add_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr order)] at small
  apply (exp_endpoint_difference actual model).trans
  rw [neg_sub_neg, abs_sub_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left small ((kernel_pos _ _ _).le.trans actual)

end LongestPeriod.Inward

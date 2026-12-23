module

public import Canard.InwardKernel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Inward

structure RateControl (rate : ℝ → ℝ) (eps start stop cap decay growth loss : ℝ) : Prop where
  positive : 0 < eps
  lower : 0 ≤ start
  order : start ≤ stop
  upper : stop ≤ cap
  contracts : 0 < decay
  grows : 0 ≤ growth
  shift : 0 ≤ loss
  regular : ContinuousOn rate (Icc start stop)
  below : ∀ time ∈ Icc start stop, 2 * (decay / eps) * time - loss ≤ rate time
  above : ∀ time ∈ Icc start stop, rate time ≤ 2 * (growth / eps) * time + loss

def massBound (decay loss cap : ℝ) := Real.exp (loss * cap + decay) / decay

def floorBound (growth loss cap : ℝ) := Real.exp (-(growth + loss * cap))

variable {rate path source : ℝ → ℝ} {eps start stop cap decay growth loss time error : ℝ}

theorem exponential_integral (positive : 0 < decay) (start stop : ℝ) :
    (∫ time in start..stop, Real.exp (-(decay * (time - start)))) ≤ decay⁻¹ := by
  let integrand := fun time => Real.exp (-(decay * (time - start)))
  have cont : Continuous integrand := by unfold integrand; fun_prop
  have diff (time : ℝ) : HasDerivAt (fun arg => -decay⁻¹ * integrand arg) (integrand time) time := by
    apply (((((hasDerivAt_id' time).sub_const start).const_mul decay).neg.exp).const_mul (-decay⁻¹)).congr_deriv
    simp only [Pi.neg_apply, integrand]
    field_simp
  change (∫ time in start..stop, integrand time) ≤ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun time _ => diff time) (cont.intervalIntegrable _ _),
    show integrand start = 1 by simp [integrand], mul_one]
  linarith [mul_pos (inv_pos.mpr positive) (show 0 < integrand stop from Real.exp_pos _)]

theorem RateControl.peak (ctrl : RateControl rate eps start stop cap decay growth loss)
    (inside : time ∈ Icc start stop) :
    kernel rate start time ≤ Real.exp (loss * cap) * Real.exp (-(decay / eps * (time ^ 2 - start ^ 2))) := by
  have sub := Icc_subset_Icc_right (b := start) inside.2
  apply (kernel_upper inside.1 (ctrl.regular.mono sub) (fun _ mem => ctrl.below _ (sub mem))).trans
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [ctrl.lower, ctrl.upper, inside.2]) ctrl.shift)) (Real.exp_pos _).le

theorem RateControl.envelope (ctrl : RateControl rate eps start stop cap decay growth loss)
    (inside : time ∈ Icc start stop) : kernel rate start time ≤ Real.exp (loss * cap + decay) *
      Real.exp (-(decay * (start + √eps) / eps * (time - start))) := by
  apply (ctrl.peak inside).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have square : (start + √eps) * (time - start) ≤ time ^ 2 - start ^ 2 + eps := by
    nlinarith [Real.sq_sqrt ctrl.positive.le, sq_nonneg (time - start - √eps),
      mul_nonneg ctrl.lower (sub_nonneg.mpr inside.1), mul_nonneg (Real.sqrt_nonneg eps) (sub_nonneg.mpr inside.1)]
  have pos := ctrl.positive
  have bound := mul_le_mul_of_nonneg_left square ctrl.contracts.le
  field_simp
  linarith

theorem RateControl.mass_upper (ctrl : RateControl rate eps start stop cap decay growth loss) :
    (∫ time in start..stop, kernel rate start time) ≤ massBound decay loss cap * (eps / (start + √eps)) := by
  let slope := decay * (start + √eps) / eps
  have pos := ctrl.positive
  have small := ctrl.contracts
  have nonneg := ctrl.lower
  have large : 0 < slope := by unfold slope; positivity
  have cont : Continuous (fun time => Real.exp (loss * cap + decay) * Real.exp (-(slope * (time - start)))) := by
    fun_prop
  apply (intervalIntegral.integral_mono_on ctrl.order
    ((kernel_continuous ctrl.order ctrl.regular).intervalIntegrable_of_Icc ctrl.order)
    (cont.intervalIntegrable _ _) (fun _ mem => ctrl.envelope mem)).trans
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (exponential_integral large start stop) (Real.exp_pos _).le).trans_eq
  unfold massBound slope
  rw [inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem RateControl.core (ctrl : RateControl rate eps 0 stop cap decay growth loss)
    (inside : time ∈ Icc 0 stop) (small : time ≤ √eps) : floorBound growth loss cap ≤ kernel rate 0 time := by
  have sub := Icc_subset_Icc_right (b := (0 : ℝ)) inside.2
  apply le_trans _ (kernel_lower inside.1 (ctrl.regular.mono sub) (fun _ mem => ctrl.above _ (sub mem)))
  apply Real.exp_le_exp.mpr
  have sq := pow_le_pow_left₀ inside.1 small 2
  rw [Real.sq_sqrt ctrl.positive.le] at sq
  have first := mul_le_mul_of_nonneg_left sq (div_nonneg ctrl.grows ctrl.positive.le)
  rw [div_mul_cancel₀ _ ctrl.positive.ne'] at first
  simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left (inside.2.trans ctrl.upper) ctrl.shift]

theorem RateControl.mass_lower (ctrl : RateControl rate eps 0 stop cap decay growth loss) (long : √eps ≤ stop) :
    floorBound growth loss cap * √eps ≤ ∫ time in (0 : ℝ)..stop, kernel rate 0 time := by
  have cont := kernel_continuous ctrl.order ctrl.regular
  have order := Real.sqrt_nonneg eps
  have first := (cont.mono (Icc_subset_Icc_right long)).intervalIntegrable_of_Icc (μ := volume) order
  have last := (cont.mono (Icc_subset_Icc_left order)).intervalIntegrable_of_Icc (μ := volume) long
  have low := intervalIntegral.integral_mono_on order (intervalIntegrable_const (c := floorBound growth loss cap))
    first (fun _ mem => ctrl.core ⟨mem.1, mem.2.trans long⟩ mem.2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at low
  rw [← intervalIntegral.integral_add_adjacent_intervals first last]
  exact low.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg long (fun _ _ => (kernel_pos _ _ _).le)))

theorem RateControl.weighted (ctrl : RateControl rate eps start stop cap decay growth loss)
    (forcing : ContinuousOn source (Icc start stop)) (small : ∀ time ∈ Icc start stop, |source time| ≤ error) :
    |∫ time in start..stop, kernel rate start time * source time| ≤
      (∫ time in start..stop, kernel rate start time) * error := by
  have cont := kernel_continuous ctrl.order ctrl.regular
  rw [← intervalIntegral.integral_mul_const]
  apply (intervalIntegral.abs_integral_le_integral_abs ctrl.order).trans
  refine intervalIntegral.integral_mono_on ctrl.order ((cont.mul forcing).abs.intervalIntegrable_of_Icc ctrl.order)
    ((cont.mul continuousOn_const).intervalIntegrable_of_Icc ctrl.order) ?_
  intro time inside
  rw [abs_mul, abs_of_pos (kernel_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (small _ inside) (kernel_pos _ _ _).le

theorem RateControl.gaussian (ctrl : RateControl rate eps start stop cap decay growth loss)
    (forcing : ContinuousOn source (Icc start stop)) (small : ∀ time ∈ Icc start stop, |source time| ≤ error)
    (ode : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time) :
    |path start| ≤ Real.exp (loss * cap) * Real.exp (-(decay / eps * (stop ^ 2 - start ^ 2))) * |path stop| +
      massBound decay loss cap * (eps / (start + √eps)) * error := by
  rw [recover ctrl.order ctrl.regular forcing ode]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (kernel_pos _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (ctrl.peak (right_mem_Icc.mpr ctrl.order)) (abs_nonneg _))
    ((ctrl.weighted forcing small).trans (mul_le_mul_of_nonneg_right ctrl.mass_upper
      ((abs_nonneg _).trans (small _ (left_mem_Icc.mpr ctrl.order)))))

end LongestPeriod.Inward

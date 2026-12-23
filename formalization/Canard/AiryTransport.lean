module

public import Canard.KernelMoment
public import Canard.ActionRemainder

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Airy Inward

def trailLoss (size eta : ℝ) := 196 * size + 72 * size * √eta + 188 + kappa

def backwards (path : ℝ → ℝ) (depth : ℝ) := -trail path depth

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth eta size stop decay : ℝ}

theorem airy_trail (nonneg : 0 ≤ depth) :
    HasDerivAt (trail airyX) (depth - trail airyX depth ^ 2 / 2) depth := by
  have step := attracting_branch.2.1 (-depth) ((neg_nonpos.mpr nonneg).trans_lt attracting_branch.1)
  apply (step.comp depth (hasDerivAt_id' depth).neg).congr_deriv
  unfold trail
  ring

theorem airy_trail_cont (stop : ℝ) : ContinuousOn (trail airyX) (Icc 0 stop) :=
  HasDerivAt.continuousOn fun _ mem => airy_trail mem.1

theorem airy_trail_size : ∀ᶠ depth in atTop, |trail airyX depth| ≤ 3 * √depth := by
  have limit := attracting_branch.2.2.1.comp tendsto_neg_atTop_atBot
  have gt : -3 < -√2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  filter_upwards [limit.eventually_const_lt gt, eventually_gt_atTop 0] with depth ratio positive
  simp only [Function.comp_apply, neg_neg] at ratio
  rw [lt_div_iff₀ (Real.sqrt_pos_of_pos positive)] at ratio
  rw [trail, abs_of_neg (negative_on_left (neg_nonpos.mpr positive.le))]
  linarith

theorem airy_kernel (uniform : ∀ level ≤ 0, airyX level ≤ -(2 * decay)) (nonneg : 0 ≤ depth) :
    kernel (backwards airyX) 0 depth ≤ Real.exp (0 - 2 * decay * depth) := by
  have cont : ContinuousOn (backwards airyX) (Icc 0 depth) := (airy_trail_cont depth).neg
  have lower := intervalIntegral.integral_mono_on nonneg (intervalIntegrable_const (c := 2 * decay))
    (cont.intervalIntegrable_of_Icc (μ := volume) nonneg) (fun point mem => le_neg.mpr (uniform _ (neg_nonpos.mpr mem.1)))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at lower
  rw [kernel, Real.exp_le_exp, zero_sub]
  exact neg_le_neg lower

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include test shape control

theorem trail_kernel_sharp (big : 1 ≤ depth) (early : depth ≤ base) (short : delta * depth ^ 2 ≤ 1) :
    kernel (backwards path) 0 depth ≤ Real.exp (trailLoss size eta - action depth - Real.log √depth) := by
  have limit := (abs_le.mp (test.left_remainder shape control big early)).2
  have bound := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 196) test.size_pos.le) short
  unfold backwards
  rw [kernel, Real.exp_le_exp, intervalIntegral.integral_neg, neg_neg, trailLoss]
  linarith only [bound, limit, kappa_pos]

theorem trail_kernel (early : stop ≤ base) (short : delta * stop ^ 2 ≤ 1) (mem : depth ∈ Icc 0 stop) :
    kernel (backwards path) 0 depth ≤ Real.exp (trailLoss size eta - kappa * depth) := by
  rcases le_total 1 depth with big | tiny
  · have near := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mem.1 mem.2 2) test.strip.pos.le).trans short
    apply (test.trail_kernel_sharp shape control big (mem.2.trans early) near).trans
    have root := Real.one_le_sqrt.mpr big
    have main : kappa * depth ≤ action depth :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right mem.1 root) kappa_pos.le
    exact Real.exp_le_exp.mpr (by linarith only [main, Real.log_nonneg root])
  have pos := test.size_pos
  have bound : 0 ≤ ∫ point in (0 : ℝ)..depth, backwards path point :=
    intervalIntegral.integral_nonneg mem.1 fun _ here => neg_nonneg.mpr
      (test.arc.nonpositive _ ⟨here.1, here.2.trans (mem.2.trans early)⟩)
  rw [kernel, Real.exp_le_exp, trailLoss]
  have fee : 0 ≤ 72 * size * √eta := by positivity
  linarith only [bound, mul_le_of_le_one_right kappa_pos.le tiny, fee, pos]

theorem trail_terminal (big : 1 ≤ stop) (early : stop ≤ base) (short : delta * stop ^ 2 ≤ 1)
    (airy : |trail airyX stop| ≤ 3 * √stop) :
    kernel (backwards path) 0 stop * (trail path stop - trail airyX stop) ≤
      9 * Real.exp (trailLoss size eta) * Real.exp (-action stop) := by
  have root := Real.sqrt_pos_of_pos (zero_lt_one.trans_le big)
  have bound : trail path stop - trail airyX stop ≤ 9 * √stop := by
    apply (le_abs_self _).trans
    apply (abs_sub _ _).trans
    linarith only [airy, test.arc.trail_bound big (early.trans test.arc.whereAt.2)]
  apply (mul_le_mul_of_nonneg_left bound (kernel_pos _ _ _).le).trans
  apply (mul_le_mul_of_nonneg_right (test.trail_kernel_sharp shape control big early short) (by positivity : 0 ≤ 9 * √stop)).trans_eq
  rw [Real.exp_sub, Real.exp_log root, sub_eq_add_neg, Real.exp_add]
  field_simp

end GaugeControl
end LongestPeriod.Passage

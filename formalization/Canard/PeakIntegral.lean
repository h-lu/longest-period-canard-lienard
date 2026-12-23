module

public import Canard.FourthOrder

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod

theorem peak_integral {param : ℝ} (nonneg : 0 ≤ param) :
    (∫ depth in (0 : ℝ)..√param, √depth * (depth ^ 2 - 1) * (depth ^ 2 - param)) =
      8 * param ^ (7/4 : ℝ) / 231 * (11 - 3 * param) := by
  let edge := fun depth : ℝ => √depth * (depth ^ 2 - 1) * (depth ^ 2 - param)
  let endpoint := √(√param)
  have square : endpoint ^ 2 = √param := Real.sq_sqrt (Real.sqrt_nonneg _)
  have fourth : endpoint ^ 4 = param := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, square, Real.sq_sqrt nonneg]
  have power : endpoint ^ 7 = param ^ (7/4 : ℝ) := by
    unfold endpoint
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul nonneg, ← Real.rpow_mul_natCast nonneg]
    norm_num
  have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := endpoint)
    (f := fun arg : ℝ => arg ^ 2) (f' := fun arg => 2 * arg) (g := edge)
    (fun arg _ => by simpa using (hasDerivAt_id' arg).fun_pow 2) (by fun_prop) (by unfold edge; fun_prop)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), square] at sub
  refine sub.symm.trans ?_
  refine (intervalIntegral.integral_congr
    (g := fun arg => 2 * (arg ^ 10 - (1 + param) * arg ^ 6 + param * arg ^ 2)) ?_).trans ?_
  · intro arg inside
    rw [uIcc_of_le (Real.sqrt_nonneg _)] at inside
    simp only [Function.comp_apply, edge, Real.sqrt_sq inside.1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun arg => 2 * (arg ^ 11 / 11 - (1 + param) * arg ^ 7 / 7 + param * arg ^ 3 / 3))]
  · rw [← power, ← fourth]
    ring
  · intro arg _
    have diff := hasDerivAt_id' arg
    apply (((((diff.fun_pow 11).div_const 11).sub (((diff.fun_pow 7).const_mul (1 + param)).div_const 7)).add
      (((diff.fun_pow 3).const_mul param).div_const 3)).const_mul 2).congr_deriv
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

namespace Example

def edge (param depth : ℝ) := (depth ^ 2 - 1) * (depth ^ 2 - param)

def leadingDifference (param : ℝ) := -2 * √2 * ∫ depth in (0 : ℝ)..√param, √depth * edge param depth

def periodPolynomial (param eps depth : ℝ) := depth ^ 4 - (1 + param) * eps * depth ^ 2 + param * eps ^ 2

theorem polynomial_scale (param depth : ℝ) {eps : ℝ} (nonneg : 0 ≤ eps) :
    periodPolynomial param eps (√eps * depth) = eps ^ 2 * edge param depth := by
  unfold periodPolynomial edge
  rw [mul_pow, mul_pow, show √eps ^ 4 = eps ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt nonneg], Real.sq_sqrt nonneg]
  ring

theorem positive_roots {param depth : ℝ} (valid : param ∈ Icc 3 4) (positive : 0 < depth) :
    edge param depth = 0 ↔ depth = 1 ∨ depth = √param := by
  have nonneg : 0 ≤ param := by linarith [valid.1]
  rw [edge, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (first | second)
    · left; nlinarith
    · right; rw [← second, Real.sqrt_sq positive.le]
  · rintro (rfl | rfl)
    · left; norm_num
    · right; exact Real.sq_sqrt nonneg

theorem root_slopes {param : ℝ} (valid : param ∈ Icc 3 4) :
    deriv (edge param) 1 < 0 ∧ 0 < deriv (edge param) (√param) := by
  have slope (pos : ℝ) : deriv (edge param) pos = 2 * pos * (2 * pos ^ 2 - (1 + param)) := by
    have diff := (hasDerivAt_id' pos).fun_pow 2
    exact (((diff.sub_const 1).mul (diff.sub_const param)).congr_deriv (by dsimp; ring)).deriv
  have gt : 0 < param := by linarith [valid.1]
  rw [slope, slope, Real.sq_sqrt gt.le]
  exact ⟨by linarith [valid.1], mul_pos (by positivity) (by linarith [valid.1])⟩

theorem leading_formula {param : ℝ} (valid : param ∈ Icc 3 4) :
    leadingDifference param = 2 * √2 * (8 * param ^ (7/4 : ℝ) / 231) * (3 * param - 11) := by
  have nonneg : 0 ≤ param := by linarith [valid.1]
  simp only [leadingDifference, edge, ← mul_assoc, peak_integral nonneg]
  ring

theorem leading_sign {param : ℝ} (valid : param ∈ Icc 3 4) :
    (leadingDifference param < 0 ↔ param < 11/3) ∧
    (leadingDifference param = 0 ↔ param = 11/3) ∧
    (0 < leadingDifference param ↔ 11/3 < param) := by
  have gt : 0 < param := by linarith [valid.1]
  have factor : 0 < 2 * √2 * (8 * param ^ (7/4 : ℝ) / 231) := by positivity
  rw [leading_formula valid]
  generalize 2 * √2 * (8 * param ^ (7/4 : ℝ) / 231) = scale at factor ⊢
  simp only [mul_neg_iff, mul_eq_zero, mul_pos_iff, factor, factor.not_gt, factor.ne',
    true_and, false_and, or_false, false_or]
  exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith⟩

end Example
end LongestPeriod

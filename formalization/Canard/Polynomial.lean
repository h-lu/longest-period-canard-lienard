module

public import Canard.Example
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Polynomial
open scoped ContDiff
namespace LongestPeriod.Example

variable {param pos : ℝ}

def polyDrop : ℝ[X] := C (1/6) - (C (1/2) * X ^ 2 + C (1/3) * X ^ 3)

def polynomial (param : ℝ) : ℝ[X] :=
  (C (-1) + C (√param) * polyDrop - C param * polyDrop ^ 2 +
    C (param * √param) * polyDrop ^ 3 - C (high param) * polyDrop ^ 4 + C (1/16) * (X + 1) ^ 9) +
  (X + 1) ^ 11 * (C (base param) - C (linear param) * X + C (quadratic param) * X ^ 2)

theorem eval_polynomial (param pos : ℝ) : (polynomial param).eval pos = restoring param pos := by
  simp only [polynomial, polyDrop, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one,
    restoring, cubic, phi, wing, tail]
  ring

theorem degree_thirteen (valid : param ∈ Icc 3 4) : (polynomial param).natDegree = 13 := by
  have nonzero := (coeff_bounds valid).2.2.1.ne'
  unfold polynomial polyDrop
  compute_degree!

def wingRest (initial slope pos : ℝ) :=
  (11 * slope / 2 + 286 * initial - 387/8) +
  (55 * slope / 2 + 2145 * initial - 2467/8) * pos +
  (165 * slope / 2 + 7722 * initial - 16209/16) * pos ^ 2 +
  (165 * slope + 17160 * initial - 8493/4) * pos ^ 3 +
  (231 * slope + 25740 * initial - 6117/2) * pos ^ 4 +
  (231 * slope + 27027 * initial - 49887/16) * pos ^ 5 +
  (165 * slope + 20020 * initial - 18067/8) * pos ^ 6 +
  (165 * slope / 2 + 10296 * initial - 4565/4) * pos ^ 7 +
  (55 * slope / 2 + 3510 * initial - 3069/8) * pos ^ 8 +
  (11 * slope / 2 + 715 * initial - 309/4) * pos ^ 9 +
  (slope / 2 + 66 * initial - 113/16) * pos ^ 10

theorem wing_expand (param pos : ℝ) :
    wing param (pos + 1) = -phi param (1/6) + pos + slopePhi param (1/6) * pos ^ 2 / 2 +
      pos ^ 3 * wingRest (base param) (slopePhi param (1/6)) pos := by
  unfold wing tail linear quadratic wingRest
  rw [show -phi param (1/6) = base param + 1/16 by unfold base; ring]
  ring

def second (param : ℝ) := -param + param * √param / 2 - high param / 6

def third (param : ℝ) := -param * √param + 2 * high param / 3

theorem phi_expand (param arg : ℝ) :
    phi param (1/6 - arg) = phi param (1/6) - slopePhi param (1/6) * arg +
      second param * arg ^ 2 + third param * arg ^ 3 - high param * arg ^ 4 := by
  unfold phi slopePhi second third
  ring

def remainder (param pos : ℝ) :=
  wingRest (base param) (slopePhi param (1/6)) pos - slopePhi param (1/6) / 3 +
    second param * pos * (1/2 + pos/3) ^ 2 + third param * pos ^ 3 * (1/2 + pos/3) ^ 3 -
      high param * pos ^ 5 * (1/2 + pos/3) ^ 4

theorem expansion (param pos : ℝ) : restoring param pos = pos + pos ^ 3 * remainder param pos := by
  rw [restoring, phi_expand, wing_expand]
  unfold remainder cubic
  ring

theorem remainder_smooth (param : ℝ) : ContDiff ℝ ∞ (remainder param) := by
  unfold remainder wingRest
  fun_prop

theorem order_three (param : ℝ) :
    (fun pos => restoring param pos - pos) =O[𝓝 (0 : ℝ)] (fun pos => pos ^ 3) := by
  have bound := ((remainder_smooth param).continuous.tendsto 0).isBigO_one ℝ
  simpa only [expansion, add_sub_cancel_left, mul_one] using
    (isBigO_refl (fun pos : ℝ => pos ^ 3) (𝓝 0)).mul bound

theorem slope_zero (param : ℝ) : deriv (restoring param) 0 = 1 := by
  have diff := (remainder_smooth param).differentiable (by simp) 0
  have leading := hasDerivAt_id' (0 : ℝ)
  have result := (leading.add ((leading.fun_pow 3).mul diff.hasDerivAt)).congr_of_eventuallyEq
    (f₁ := restoring param) (Eventually.of_forall (expansion param))
  simpa using result.deriv

theorem remainder_lower {initial slope : ℝ} (init : 29/48 ≤ initial)
    (der : 0 ≤ slope) (nonneg : 0 ≤ pos) :
    100 ≤ wingRest initial slope pos - slope / 3 - 7 * pos * (1/2 + pos/3) ^ 2 -
      8 * pos ^ 3 * (1/2 + pos/3) ^ 3 - 18 * pos ^ 5 * (1/2 + pos/3) ^ 4 := by
  obtain ⟨extra, extraNN, eq⟩ := exists_nonneg_add_of_le init
  rw [← eq, ← sub_nonneg]
  unfold wingRest
  ring_nf
  positivity

theorem right_lower (valid : param ∈ Icc 3 4) (nonneg : 0 ≤ pos) :
    pos + 100 * pos ^ 3 ≤ restoring param pos := by
  have slope := (slope_bounds valid (right_mem_Icc.mpr (by norm_num))).1
  obtain ⟨_, product, top⟩ := param_bounds valid
  have secondLe : -7 ≤ second param := by unfold second; linarith [valid.2, product.1, top.2]
  have thirdLe : -8 ≤ third param := by unfold third; linarith [product.2, top.1]
  have bound : 100 ≤ remainder param pos := by
    apply (remainder_lower (coeff_bounds valid).1 slope.le nonneg).trans
    unfold remainder
    linarith only [mul_le_mul_of_nonneg_right secondLe (show 0 ≤ pos * (1/2 + pos/3) ^ 2 by positivity),
      mul_le_mul_of_nonneg_right thirdLe (show 0 ≤ pos ^ 3 * (1/2 + pos/3) ^ 3 by positivity),
      mul_le_mul_of_nonneg_right top.2 (show 0 ≤ pos ^ 5 * (1/2 + pos/3) ^ 4 by positivity)]
  rw [expansion, mul_comm 100]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity))

theorem negative (valid : param ∈ Icc 3 4) (neg : pos < 0) : restoring param pos < 0 := by
  rcases lt_or_ge pos (-1) with below | above
  · exact (left_negative valid below).trans (div_neg_of_neg_of_pos
      ((show Odd 9 by decide).pow_neg (by linarith)) (by norm_num))
  · exact (middle_bound valid ⟨above, neg⟩).2

theorem positive (valid : param ∈ Icc 3 4) (posGt : 0 < pos) : 0 < restoring param pos :=
  lt_of_lt_of_le (by positivity) (right_lower valid posGt.le)

theorem sign (valid : param ∈ Icc 3 4) (nonzero : pos ≠ 0) : 0 < pos * restoring param pos := by
  rcases lt_or_gt_of_ne nonzero with neg | posGt
  · exact mul_pos_of_neg_of_neg neg (negative valid neg)
  · exact mul_pos posGt (positive valid posGt)

theorem right_end (valid : param ∈ Icc 3 4) : Tendsto (restoring param) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id (α := ℝ))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with pos nonneg
  exact (le_add_of_nonneg_right (show 0 ≤ 100 * pos ^ 3 by positivity)).trans (right_lower valid nonneg)

theorem left_end (valid : param ∈ Icc 3 4) : Tendsto (restoring param) atBot atBot := by
  have tends : Tendsto (fun pos : ℝ => pos + 1) atBot atBot :=
    tendsto_atBot_add_const_right _ 1 tendsto_id
  have square := tends.atBot_mul_atBot₀ tends
  have fourth := square.atTop_mul_atTop₀ square
  have ninth := tends.atBot_mul_atTop₀ (fourth.atTop_mul_atTop₀ fourth)
  refine tendsto_atBot_mono' _ ?_ (ninth.atBot_div_const (by norm_num : (0 : ℝ) < 16))
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with pos neg
  apply (left_negative valid neg).le.trans_eq
  ring

theorem ordered (valid : param ∈ Icc 3 4) (level : ℝ) (inside : level ∈ Ioo 0 (1/6)) :
    restoring param (left cubic (-1) level) < restoring param (middle cubic (-1) level) := by
  obtain ⟨leftLt, midIn, _⟩ := cubic_shape.interior inside
  have leftNeg : left cubic (-1) level + 1 < 0 := by linarith
  have midPos : 0 < middle cubic (-1) level + 1 := by linarith [midIn.1]
  have leftWing := (wing_negative valid leftNeg).trans
    (div_neg_of_neg_of_pos ((show Odd 9 by decide).pow_neg leftNeg) (by norm_num))
  have midWing : 0 < wing param (middle cubic (-1) level + 1) := by
    have tailGt := tail_pos valid (off := middle cubic (-1) level + 1) (by linarith [midIn.2])
    unfold wing
    positivity
  simp only [restoring, (cubic_shape.left_spec (Ioo_subset_Icc_self inside)).2,
    (cubic_shape.middle_spec (Ioo_subset_Icc_self inside)).2]
  exact add_lt_add_right (leftWing.trans midWing) _

end LongestPeriod.Example

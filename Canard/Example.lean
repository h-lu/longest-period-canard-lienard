module

public import Canard.VanDerPol

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Example

def correction (param : ℝ) := (1 + param) / (58/15)

def high (param : ℝ) := param ^ 2 + correction param

def phi (param drop : ℝ) := -1 + √param * drop - param * drop ^ 2 +
  param * √param * drop ^ 3 - high param * drop ^ 4

def slopePhi (param drop : ℝ) := √param - 2 * param * drop +
  3 * param * √param * drop ^ 2 - 4 * high param * drop ^ 3

def base (param : ℝ) := -phi param (1/6) - 1/16

def linear (param : ℝ) := 11 * base param - 7/16

def quadratic (param : ℝ) := 66 * base param - 113/16 + slopePhi param (1/6) / 2

def tail (param off : ℝ) := base param + linear param * (1 - off) + quadratic param * (1 - off) ^ 2

def wing (param off : ℝ) := off ^ 9 / 16 + off ^ 11 * tail param off

def restoring (param pos : ℝ) := phi param (1/6 - cubic pos) + wing param (pos + 1)

variable {param pos off drop : ℝ}

theorem phi_diff (param drop : ℝ) : HasDerivAt (phi param) (slopePhi param drop) drop := by
  have diff := hasDerivAt_id' drop
  apply (((((diff.const_mul (√param)).const_add (-1)).sub ((diff.fun_pow 2).const_mul param)).add
    ((diff.fun_pow 3).const_mul (param * √param))).sub ((diff.fun_pow 4).const_mul (high param))).congr_deriv
  unfold slopePhi
  ring

theorem smooth (param : ℝ) : ContDiff ℝ ∞ (restoring param) := by
  unfold restoring phi wing tail cubic
  fun_prop

theorem zero (param : ℝ) : restoring param 0 = 0 := by
  simp [restoring, wing, tail, base, cubic]

theorem fold (param : ℝ) : restoring param (-1) = -1 := by
  norm_num [restoring, phi, wing, cubic]

theorem units (param : ℝ) : Normalized cubic (restoring param) (-1) := by
  norm_num [Normalized, fold, second_cubic]

theorem param_bounds (valid : param ∈ Icc 3 4) :
    √param ∈ Icc (3/2) 2 ∧ param * √param ∈ Icc 0 8 ∧ high param ∈ Icc 0 18 := by
  obtain ⟨lo, hi⟩ := valid
  have nonneg : 0 ≤ param := by linarith
  have small : √param ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  refine ⟨⟨(Real.le_sqrt (by norm_num) nonneg).mpr (by linarith), small⟩,
    ⟨by positivity, by nlinarith⟩, ?_⟩
  unfold high correction
  constructor <;> nlinarith

theorem phi_neg (valid : param ∈ Icc 3 4) (nonneg : 0 ≤ drop) : phi param drop < 0 := by
  have positive : 0 < param := by linarith [valid.1]
  have scale : 0 < 1 + √param * drop := by positivity
  have identity : (1 + √param * drop) * phi param drop =
      -(1 + (√param * drop) ^ 5 + (1 + √param * drop) * correction param * drop ^ 4) := by
    unfold phi high
    linear_combination (drop ^ 2 + param * drop ^ 4 +
      √param * drop ^ 5 * ((√param) ^ 2 + param)) * Real.sq_sqrt positive.le
  apply neg_of_mul_neg_right _ scale.le
  rw [identity]
  unfold correction
  exact neg_neg_of_pos (by positivity)

theorem slope_bounds (valid : param ∈ Icc 3 4) (inside : drop ∈ Icc 0 (1/6)) :
    slopePhi param drop ∈ Ioo 0 3 := by
  obtain ⟨root, product, top⟩ := param_bounds valid
  obtain ⟨lo, hi⟩ := inside
  have square := pow_le_pow_left₀ lo hi 2
  have cube := pow_le_pow_left₀ lo hi 3
  have large : 0 ≤ param := by linarith [valid.1]
  have mix : param ≤ 2 * √param := by
    nlinarith [Real.sq_sqrt large, mul_le_mul_of_nonneg_right root.2 (Real.sqrt_nonneg param)]
  have smallTerm := mul_le_mul product.2 square (sq_nonneg drop) (by norm_num)
  have lastTerm := mul_le_mul top.2 cube (pow_nonneg lo _) (by norm_num)
  unfold slopePhi
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right mix lo,
      mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg param), root.1,
      mul_nonneg product.1 (sq_nonneg drop), lastTerm]
  · nlinarith only [root.2, mul_nonneg large lo, smallTerm, mul_nonneg top.1 (pow_nonneg lo 3)]

theorem phi_mono (valid : param ∈ Icc 3 4) : StrictMonoOn (phi param) (Icc 0 (1/6)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (continuous_iff_continuousAt.mpr fun point => (phi_diff param point).continuousAt).continuousOn
  intro point member
  rw [(phi_diff param point).deriv]
  exact (slope_bounds valid (interior_subset member)).1

theorem coeff_bounds (valid : param ∈ Icc 3 4) :
    29/48 ≤ base param ∧ linear param ∈ Ioo 0 (11 * base param) ∧
    quadratic param ∈ Ioo 0 (66 * base param) := by
  obtain ⟨root, _, top⟩ := param_bounds valid
  have slope := slope_bounds valid (right_mem_Icc.mpr (by norm_num))
  have first : 29/48 ≤ base param := by
    unfold base phi
    nlinarith only [root.2, top.1, mul_le_mul_of_nonneg_left root.2
      (show 0 ≤ param by linarith [valid.1]), valid.1]
  unfold linear quadratic
  exact ⟨first, ⟨by linarith, by linarith⟩,
    ⟨by linarith [slope.1], by linarith [slope.2]⟩⟩

theorem tail_pos (valid : param ∈ Icc 3 4) (bound : off ≤ 1) : 0 < tail param off := by
  obtain ⟨lo, mid, hi⟩ := coeff_bounds valid
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg mid.1.le (sub_nonneg.mpr bound)))
    (mul_nonneg hi.1.le (sq_nonneg _))

theorem wing_negative (valid : param ∈ Icc 3 4) (negative : off < 0) :
    wing param off < off ^ 9 / 16 := by
  have odd : Odd 11 := by decide
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (odd.pow_neg negative)
    (tail_pos valid (by linarith)))

theorem left_negative (valid : param ∈ Icc 3 4) (negative : pos < -1) :
    restoring param pos < (pos + 1) ^ 9 / 16 := by
  have bound : cubic pos ≤ 1/6 := cubic_shape.left_mono.monotoneOn
    (mem_Iic.mpr negative.le) (mem_Iic.mpr le_rfl) negative.le |>.trans_eq cubic_shape.top
  exact (add_lt_of_neg_left _ (phi_neg valid (sub_nonneg.mpr bound))).trans
    (wing_negative valid (off := pos + 1) (by linarith))

theorem wing_envelope (inside : off ∈ Icc 0 1) :
    off ^ 11 * (1 + 11 * (1 - off) + 66 * (1 - off) ^ 2) ≤ 1 := by
  let envelope := fun point : ℝ => point ^ 11 * (1 + 11 * (1 - point) + 66 * (1 - point) ^ 2)
  have diff (point : ℝ) : HasDerivAt envelope (858 * point ^ 10 * (1 - point) ^ 2) point := by
    have baseDiff := hasDerivAt_id' point
    have reverseDiff := baseDiff.const_sub 1
    apply ((baseDiff.fun_pow 11).mul (((reverseDiff.const_mul 11).const_add 1).add
      ((reverseDiff.fun_pow 2).const_mul 66))).congr_deriv
    simp only [Pi.add_apply]
    ring
  have mono : Monotone envelope := monotone_of_hasDerivAt_nonneg diff (fun point => by positivity)
  exact (mono inside.2).trans_eq (by norm_num [envelope])

theorem wing_bound (valid : param ∈ Icc 3 4) (inside : off ∈ Ico 0 1) :
    wing param off < -phi param (1/6) := by
  obtain ⟨lo, mid, hi⟩ := coeff_bounds valid
  have product : off ^ 11 * tail param off ≤ base param := by
    have estimate : tail param off ≤ base param * (1 + 11 * (1 - off) + 66 * (1 - off) ^ 2) := by
      unfold tail
      nlinarith only [mul_le_mul_of_nonneg_right mid.2.le (sub_nonneg.mpr inside.2.le),
        mul_le_mul_of_nonneg_right hi.2.le (sq_nonneg (1 - off))]
    apply (mul_le_mul_of_nonneg_left estimate (pow_nonneg inside.1 11)).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by linarith) (wing_envelope (Ico_subset_Icc_self inside))
  unfold base at product
  unfold wing
  linarith [pow_lt_one₀ inside.1 inside.2 (by decide : (9 : ℕ) ≠ 0)]

theorem middle_bound (valid : param ∈ Icc 3 4) (inside : pos ∈ Ico (-1) 0) :
    restoring param pos ∈ Ico (-1) 0 := by
  have bounds := Ico_subset_Icc_self inside
  have leftLe := cubic_shape.mid_anti.antitoneOn (left_mem_Icc.mpr (by norm_num)) bounds inside.1
  have rightLe := cubic_shape.mid_anti.antitoneOn bounds (right_mem_Icc.mpr (by norm_num)) inside.2.le
  have dropIn : 1/6 - cubic pos ∈ Icc 0 (1/6) := by
    norm_num [cubic] at leftLe rightLe ⊢
    constructor <;> linarith
  have offIn : pos + 1 ∈ Ico 0 1 := ⟨by linarith [inside.1], by linarith [inside.2]⟩
  have inc := (phi_mono valid).monotoneOn
  have low := inc (left_mem_Icc.mpr (by norm_num)) dropIn dropIn.1
  have highLe := inc dropIn (right_mem_Icc.mpr (by norm_num)) dropIn.2
  have wingNN : 0 ≤ wing param (pos + 1) := by
    have nonneg := offIn.1
    have positive := tail_pos valid offIn.2.le
    unfold wing
    positivity
  have start : phi param 0 = -1 := by simp [phi]
  unfold restoring
  exact ⟨by linarith, by linarith [wing_bound valid offIn]⟩

end LongestPeriod.Example

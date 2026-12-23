module

public import Canard.Riccati
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Equator

def crossing (clock : ℝ) := -√2 * Real.tanh (clock / √2)

def Equation (path : ℝ → ℝ) : Prop :=
  ∀ clock, HasDerivAt path (-1 + path clock ^ 2 / 2) clock

theorem root_gt : 1 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem crossing_zero : crossing 0 = 0 := by simp [crossing]

theorem tanh_diff (arg : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh arg ^ 2) arg := by
  have pos := Real.cosh_pos arg
  have result := (Real.hasDerivAt_sinh arg).div (Real.hasDerivAt_cosh arg) pos.ne'
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  apply result.congr_deriv
  simp only [Pi.div_apply]
  field_simp

theorem crossing_equation : Equation crossing := by
  intro clock
  have diff := (hasDerivAt_id' clock).div_const (√2)
  apply (((tanh_diff _).comp clock diff).const_mul (-√2)).congr_deriv
  simp only [crossing, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

theorem crossing_bounds (clock : ℝ) : crossing clock ∈ Ioo (-√2) (√2) := by
  have pos : 0 < √2 := by positivity
  unfold crossing
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left (Real.tanh_lt_one (clock / √2)) pos]
  · nlinarith only [mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh (clock / √2)) pos]

theorem crossing_range : range crossing = Ioo (-√2) (√2) := by
  apply Subset.antisymm (range_subset_iff.mpr crossing_bounds)
  intro coord inside
  have pos : 0 < √2 := by positivity
  have normalized : -coord / √2 ∈ Ioo (-1) 1 := by
    rw [mem_Ioo, lt_div_iff₀ pos, div_lt_iff₀ pos]
    constructor <;> linarith [inside.1, inside.2]
  refine ⟨Real.artanh (-coord / √2) * √2, ?_⟩
  rw [crossing, mul_div_cancel_right₀ _ pos.ne', Real.tanh_artanh normalized]
  field_simp

theorem crossing_anti : StrictAnti crossing := by
  apply strictAnti_of_deriv_neg
  intro clock
  obtain ⟨lo, hi⟩ := crossing_bounds clock
  rw [(crossing_equation clock).deriv]
  nlinarith only [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem crossing_end : Tendsto crossing atTop (𝓝 (-√2)) := by
  refine tendsto_order.mpr ⟨fun _ below => Eventually.of_forall fun clock =>
    below.trans (crossing_bounds clock).1, ?_⟩
  intro upper after
  obtain ⟨coord, lo, hi⟩ := exists_between (lt_min after (show -√2 < √2 by linarith [root_gt]))
  obtain ⟨clock, eq⟩ : coord ∈ range crossing := by rw [crossing_range]; exact ⟨lo, (lt_min_iff.mp hi).2⟩
  filter_upwards [eventually_gt_atTop clock] with arg greater
  exact (crossing_anti greater).trans (eq.trans_lt (lt_min_iff.mp hi).1)

theorem crossing_start : Tendsto crossing atBot (𝓝 (√2)) := by
  have limit := (crossing_end.comp tendsto_neg_atBot_atTop).neg
  unfold crossing
  simpa [Function.comp_def, crossing, neg_div, Real.tanh_neg] using limit

variable {path : ℝ → ℝ}

theorem crossing_unique (eq : Equation path) (initial : path 0 = 0) : path = crossing := by
  ext point
  rcases le_total point 0 with nonpos | nonneg
  · have result := forced_separation nonpos (fun _ => -1) (fun arg _ => eq arg)
      (fun arg _ => crossing_equation arg) 0 (right_mem_Icc.mpr nonpos)
    rw [initial, crossing_zero, sub_self, eq_comm, mul_eq_zero] at result
    exact sub_eq_zero.mp (result.resolve_left (Real.exp_pos _).ne')
  · have result := forced_separation nonneg (fun _ => -1) (fun arg _ => eq arg)
      (fun arg _ => crossing_equation arg) point (right_mem_Icc.mpr nonneg)
    exact sub_eq_zero.mp (by simpa [initial, crossing_zero] using result)

theorem bounded_nonnegative (eq : Equation path) (nonneg : ∀ point, 0 ≤ path point)
    {bound : ℝ} (upper : ∀ point, path point ≤ bound) : ∀ point, path point = √2 := by
  let gap := fun point => Real.exp (-point) * (path point - √2) ^ 2
  have diff (point : ℝ) : HasDerivAt gap ((path point + √2 - 1) * gap point) point := by
    apply (((hasDerivAt_id' point).fun_neg.exp).mul (((eq point).sub_const (√2)).fun_pow 2)).congr_deriv
    unfold gap
    linear_combination Real.exp (-point) * (path point - √2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have mono := monotone_of_hasDerivAt_nonneg diff (fun point =>
    mul_nonneg (by linarith [nonneg point, root_gt]) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  intro point
  have estimate : gap point ≤ 0 := by
    have limit := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((bound + √2) ^ 2)
    rw [zero_mul] at limit
    apply ge_of_tendsto limit
    filter_upwards [eventually_ge_atTop point] with later greater
    refine (mono greater).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ bound + √2 by linarith [nonneg later, upper later, root_gt]), abs_le]
    constructor <;> linarith [nonneg later, upper later, root_gt]
  have zero := le_antisymm estimate (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (Real.exp_pos _).ne'))

theorem bounded_nonpositive (eq : Equation path) (nonpos : ∀ point, path point ≤ 0)
    {bound : ℝ} (lower : ∀ point, bound ≤ path point) : ∀ point, path point = -√2 := by
  have reverse : Equation (fun point => -path (-point)) := by
    intro point
    apply ((eq (-point)).comp point (hasDerivAt_id' point).fun_neg).fun_neg.congr_deriv
    ring
  intro point
  have result := bounded_nonnegative reverse (fun arg => neg_nonneg.mpr (nonpos (-arg)))
    (fun arg => neg_le_neg (lower (-arg))) (-point)
  rw [neg_neg] at result
  exact neg_eq_iff_eq_neg.mp result

end LongestPeriod.Equator

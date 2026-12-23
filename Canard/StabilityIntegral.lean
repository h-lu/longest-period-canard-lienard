module

public import Canard.BiasWindow

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LongestPeriod.Example

variable {param lower upper pos : ℝ}

def weightRate (param pos : ℝ) := deriv cubic pos * clockRate cubic (restoring param) pos

def envelope (pos : ℝ) := pos / (1 + 100 * pos ^ 2) + 1/40

theorem weight_eq (control : H2 (restoring param) (-1) lower upper) (nonzero : pos ≠ 0) :
    weightRate param pos = (pos + pos ^ 2) ^ 2 / restoring param pos := by
  have eq := density_mul_slope cubic_shape control nonzero
  simp only [deriv_cubic, density, zero_sub, inv_neg, neg_mul, neg_inj] at eq
  rw [weightRate, ← eq, deriv_cubic]
  ring

theorem weight_west (valid : param ∈ Icc 3 4) (control : H2 (restoring param) (-1) lower upper)
    (inside : pos ∈ Ioo (-1) 0) : weightRate param pos ≤ -(pos + pos ^ 2) ^ 2 := by
  obtain ⟨bound, neg⟩ := middle_bound valid (Ioo_subset_Ico_self inside)
  rw [weight_eq control inside.2.ne, div_le_iff_of_neg neg]
  nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg (pos + pos ^ 2))]

theorem weight_east (valid : param ∈ Icc 3 4) (control : H2 (restoring param) (-1) lower upper)
    (inside : pos ∈ Ioo 0 (1/2)) : weightRate param pos ≤ envelope pos := by
  obtain ⟨lo, hi⟩ := inside
  rw [weight_eq control lo.ne']
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (right_lower valid lo.le)).trans
  rw [show pos + 100 * pos ^ 3 = pos * (1 + 100 * pos ^ 2) by ring,
    show pos + pos ^ 2 = pos * (1 + pos) by ring, envelope]
  field_simp
  nlinarith only [mul_nonneg (pow_nonneg lo.le 2) (sub_nonneg.mpr hi.le)]

theorem integral_west : (∫ pos in (-1 : ℝ)..0, -(pos + pos ^ 2) ^ 2) = -1/30 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun pos => -(pos ^ 3 / 3 + pos ^ 4 / 2 + pos ^ 5 / 5))]
  · norm_num
  · intro pos _
    have diff := hasDerivAt_id' pos
    convert ((((diff.fun_pow 3).div_const 3).add ((diff.fun_pow 4).div_const 2)).add
      ((diff.fun_pow 5).div_const 5)).neg using 1
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem envelope_continuous : Continuous envelope := by
  unfold envelope
  exact (continuous_id'.div₀ (by fun_prop) (by intro point; positivity)).add continuous_const

theorem integral_east : (∫ pos in (0 : ℝ)..(1/2), envelope pos) = Real.log 26 / 200 + 1/80 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun pos => Real.log (1 + 100 * pos ^ 2) / 200 + pos / 40) _
    (envelope_continuous.intervalIntegrable ..)]
  · norm_num
  intro pos _
  have diff := hasDerivAt_id' pos
  have denom := ((diff.fun_pow 2).const_mul 100).const_add 1
  apply (((denom.log (by dsimp; positivity)).div_const 200).add (diff.div_const 40)).congr_deriv
  unfold envelope
  ring

theorem log_bound : Real.log 26 < 4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 26)).mpr
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight_negative (valid : param ∈ Icc 3 4) (control : H2 (restoring param) (-1) lower upper) :
    weightedTime cubic (restoring param) (deriv cubic) (-1) (1/6) < 0 := by
  have fastCont : Continuous (deriv cubic) := by rw [deriv_cubic]; fun_prop
  have continuous : Continuous (weightRate param) := fastCont.mul (clock_continuous cubic_shape control)
  have west := continuous.intervalIntegrable (μ := volume) (-1) 0
  have east := continuous.intervalIntegrable (μ := volume) 0 (1/2)
  have leftLe := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) west
    (Continuous.intervalIntegrable (u := fun pos : ℝ => -(pos + pos ^ 2) ^ 2) (by fun_prop) _ _)
    (fun _ => weight_west valid control)
  have rightLe := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) east
    (envelope_continuous.intervalIntegrable ..) (fun _ => weight_east valid control)
  rw [integral_west] at leftLe
  rw [integral_east] at rightLe
  rw [weightedTime_eq cubic_shape control fastCont, cubic_right]
  change (∫ pos in (-1 : ℝ)..(1/2), weightRate param pos) < 0
  rw [← intervalIntegral.integral_add_adjacent_intervals west east]
  linarith [log_bound]

end LongestPeriod.Example

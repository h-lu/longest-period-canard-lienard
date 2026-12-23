module

public import Canard.Cubic
public import Canard.Gaps

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LongestPeriod

theorem vdp_rate : clockRate cubic id = fun pos => 1 + pos := by
  ext pos
  by_cases zero : pos = 0
  · simp [clockRate, zero, dslope_same, second_cubic]
  simp only [clockRate, dslope_of_ne _ zero, slope_def_field, deriv_cubic, id_eq, sub_zero]
  field_simp
  ring

theorem vdp_integral (endpoint : ℝ) :
    (∫ pos in (-1 : ℝ)..endpoint, clockRate cubic id pos) = endpoint + endpoint ^ 2 / 2 + 1/2 := by
  rw [vdp_rate, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun pos => pos + pos ^ 2 / 2)]
  · ring
  · intro pos _
    convert (hasDerivAt_id' pos).add (((hasDerivAt_id' pos).fun_pow 2).div_const 2) using 1
    ring
  · exact (continuous_const.add continuous_id').intervalIntegrable ..

theorem vdp_slowTime : slowTime cubic id (-1) (1/6) = 9/8 := by
  rw [slowTime_eq cubic_shape vdp_bias, cubic_right, vdp_integral]
  norm_num

theorem vdp_mid_time :
    (∫ level in (0 : ℝ)..(1/6), density id 0 (middle cubic (-1) level)) = 1/2 := by
  have value := (mid_substitution cubic_shape vdp_bias (continuous_const (y := (1 : ℝ)))).2
  simp only [one_mul, vdp_integral] at value
  norm_num at value
  exact value

theorem vdp_weightedTime : weightedTime cubic id (deriv cubic) (-1) (1/6) = 9/64 := by
  have continuous : Continuous (deriv cubic) := by rw [deriv_cubic]; fun_prop
  rw [weightedTime_eq cubic_shape vdp_bias continuous, cubic_right, vdp_rate, deriv_cubic,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun pos => pos ^ 2 / 2 + 2 * pos ^ 3 / 3 + pos ^ 4 / 4)]
  · norm_num
  · intro pos _
    have diff := hasDerivAt_id' pos
    convert (((diff.fun_pow 2).div_const 2).add (((diff.fun_pow 3).const_mul 2).div_const 3)).add
      ((diff.fun_pow 4).div_const 4) using 1
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem vdp_gaps : Gaps cubic id (-1) (1/6) (-1/2) := by
  refine ⟨fun _ member => loss_pos cubic_shape vdp_bias (fun _ bounds =>
    (cubic_shape.interior bounds).1.trans (cubic_shape.interior bounds).2.1.1) member, ?_⟩
  have lo := left_integrable cubic_shape vdp_bias (left_mem_Icc.mpr vdp_bias.lowerNeg.le)
  have hi := right_integrable cubic_shape vdp_bias vdp_bias.lowerNeg.le
  have base := right_integrable cubic_shape vdp_bias le_rfl
  have bound : (∫ level in (0 : ℝ)..(1/6), density id (-1/2) (left cubic (-1) level)) ≤ 1/3 := by
    have comp := intervalIntegral.integral_mono_on_of_le_Ioo cubic_shape.positive.le lo
      (intervalIntegrable_const (c := (2 : ℝ))) (by
        intro level inside
        have leftLe := (cubic_shape.left_spec (Ioo_subset_Icc_self inside)).1
        simp only [density, id_eq, inv_eq_one_div]
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < -1/2 - left cubic (-1) level)]
        linarith)
    norm_num [intervalIntegral.integral_const, smul_eq_mul] at comp
    simpa only [neg_div] using comp
  have descend := intervalIntegral.integral_mono_on_of_le_Ioo cubic_shape.positive.le base hi (by
    intro level inside
    have positive := right_above cubic_shape vdp_bias inside
    exact (inv_le_inv_of_neg (sub_neg.mpr positive)
      (sub_neg.mpr (vdp_bias.lowerNeg.trans positive))).mpr (sub_le_sub vdp_bias.lowerNeg.le le_rfl))
  rw [relaxation, slowTime, intervalIntegral.integral_sub lo hi,
    intervalIntegral.integral_sub (mid_integrable cubic_shape vdp_bias) base, vdp_mid_time]
  linarith

def jumpTime (fast slow : ℝ → ℝ) (fold height : ℝ) :=
  density slow 0 fold - density slow 0 (right fast height)

def foldCorrection (fast slow : ℝ → ℝ) (fold : ℝ) :=
  2 * (deriv (deriv (deriv fast)) fold / 3 - deriv slow fold)

theorem vdp_coefficients : deriv (density id 0) (-1) = 1 ∧
    jumpTime cubic id (-1) (1/6) = 3 ∧ foldCorrection cubic id (-1) = -2/3 := by
  have diff := ((hasDerivAt_id' (-1 : ℝ)).const_sub 0).inv (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · change deriv (fun pos : ℝ => 0 - pos)⁻¹ (-1) = 1
    rw [diff.deriv]
    norm_num
  · norm_num [jumpTime, density, cubic_right]
  · norm_num [foldCorrection, third_cubic]

def vdpSlope (pos : ℝ) := (1 + pos)⁻¹

def vdpSlopeFirst (pos : ℝ) := (pos ^ 2 + 3 * pos + 3) / (1 + pos) ^ 4

theorem vdpSlope_diff {pos : ℝ} (regular : 1 + pos ≠ 0) :
    HasDerivAt vdpSlope (-1 / (1 + pos) ^ 2) pos :=
  ((hasDerivAt_id' pos).const_add 1).inv regular

theorem vdpSlope_ratio {pos : ℝ} (nonzero : pos ≠ 0) :
    vdpSlope pos = id pos / deriv cubic pos := by
  simp only [deriv_cubic, id_eq]
  rw [show pos + pos ^ 2 = pos * (1 + pos) by ring,
    ← div_div, div_self nonzero, one_div]
  rfl

theorem vdpSlope_recurrence {pos : ℝ} (regular : 1 + pos ≠ 0) :
    vdpSlope pos * deriv vdpSlope pos - (-1) = deriv cubic pos * vdpSlopeFirst pos := by
  rw [(vdpSlope_diff regular).deriv, vdpSlope, deriv_cubic, vdpSlopeFirst]
  field_simp
  ring

theorem vdp_bias_coefficients : vdpSlope 0 * deriv vdpSlope 0 = -1 ∧
    vdpSlope 0 * deriv vdpSlopeFirst 0 + vdpSlopeFirst 0 * deriv vdpSlope 0 = -12 := by
  have diff := hasDerivAt_id' (0 : ℝ)
  have numerator := ((diff.fun_pow 2).add (diff.const_mul 3)).add_const 3
  have first : HasDerivAt vdpSlopeFirst (-9) 0 := by
    convert numerator.div ((diff.const_add 1).fun_pow 4) (by norm_num) using 1 <;> first | rfl | norm_num
  rw [first.deriv, (vdpSlope_diff (pos := 0) (by norm_num)).deriv]
  norm_num [vdpSlope, vdpSlopeFirst]

end LongestPeriod

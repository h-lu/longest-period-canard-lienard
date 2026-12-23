module

public import Canard.AiryZero

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Airy

def scale : ℝ := 2 ^ (1/3 : ℝ)

def argument (height : ℝ) := -height / scale

def exitHeight (value : ℝ → ℝ) := -scale * root value

def profile (value rate : ℝ → ℝ) (height : ℝ) :=
  scale ^ 2 * (rate (argument height) / value (argument height))

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem scale_cube : scale ^ 3 = 2 := by
  rw [scale, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem scale_factor : scale ^ 2 / √scale = √2 := by
  have positive := scale_pos
  symm
  rw [← Real.sqrt_sq (show 0 ≤ scale ^ 2 / √scale by positivity), div_pow,
    Real.sq_sqrt positive.le, ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_succ,
    scale_cube, mul_div_cancel_right₀ _ positive.ne']

theorem argument_in {height : ℝ} {value : ℝ → ℝ} :
    root value < argument height ↔ height < exitHeight value := by
  rw [argument, exitHeight, lt_div_iff₀ scale_pos]
  constructor <;> intro <;> linarith

theorem argument_at (value : ℝ → ℝ) : argument (exitHeight value) = root value := by
  have positive := scale_pos
  unfold argument exitHeight
  field_simp

theorem explicit_profile (value rate : ℝ → ℝ) (height : ℝ) :
    profile value rate height = 2 ^ (2/3 : ℝ) * rate (-(2 ^ (-(1/3) : ℝ)) * height) /
      value (-(2 ^ (-(1/3) : ℝ)) * height) := by
  have scaleEq : scale ^ 2 = 2 ^ (2/3 : ℝ) := by
    rw [scale, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have argEq : argument height = -(2 ^ (-(1/3) : ℝ)) * height := by
    rw [argument, scale, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [profile, scaleEq, argEq, mul_div_assoc]

variable {value rate : ℝ → ℝ} {height : ℝ}

theorem Equation.profile_diff (eq : Equation value rate) (regular : value (argument height) ≠ 0) :
    HasDerivAt (profile value rate) (height + profile value rate height ^ 2 / 2) height := by
  have positive := scale_pos
  have argDiff : HasDerivAt argument (-1 / scale) height := (hasDerivAt_id' height).neg.div_const scale
  apply ((((eq.second _).div (eq.first _) regular).comp height argDiff).const_mul (scale ^ 2)).congr_deriv
  rw [profile, mul_pow, ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_succ scale 3, scale_cube]
  generalize value (argument height) = denominator at regular ⊢
  generalize rate (argument height) = numerator
  rw [argument]
  field_simp
  ring

theorem Equation.exit_pos (eq : Equation value rate) (unit : value 0 = 1) : 0 < exitHeight value :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos scale_pos) (eq.root_neg unit)

theorem Equation.pole (eq : Equation value rate) (unit : value 0 = 1) :
    Tendsto (profile value rate) (𝓝[<] (exitHeight value)) atTop := by
  have continuous : Continuous argument := by unfold argument; fun_prop
  have reversed : Tendsto argument (𝓝[<] (exitHeight value)) (𝓝[>] (root value)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [argument_at] using (continuous.tendsto (exitHeight value)).mono_left
        (nhdsWithin_le_nhds (s := Iio (exitHeight value)))
    · filter_upwards [self_mem_nhdsWithin] with arg below using argument_in.mpr below
  exact ((eq.log_slope_pole unit).comp reversed).const_mul_atTop (sq_pos_of_pos scale_pos)

theorem Equation.regular_segment (eq : Equation value rate) (unit : value 0 = 1)
    (member : height ∈ Ico 0 (exitHeight value)) :
    HasDerivAt (profile value rate) (height + profile value rate height ^ 2 / 2) height :=
  eq.profile_diff (eq.after_root unit ⟨argument_in.mpr member.2,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr member.1) scale_pos.le⟩).ne'

theorem exists_riccati_exit (initial : ℝ) : ∃ path : ℝ → ℝ, ∃ stop > 0, path 0 = initial ∧
    (∀ height ∈ Ico 0 stop, HasDerivAt path (height + path height ^ 2 / 2) height) ∧
    Tendsto path (𝓝[<] stop) atTop := by
  obtain ⟨value, rate, eq, unit, slope⟩ := exists_solution 1 (initial / scale ^ 2)
  refine ⟨_, _, eq.exit_pos unit, ?_, fun _ => eq.regular_segment unit, eq.pole unit⟩
  have positive := scale_pos
  simp only [profile, argument, neg_zero, zero_div, slope, unit, div_one]
  field_simp

namespace Principal
variable (sol : Principal)

theorem profile_diff (below : height < exitHeight sol.value) :
    HasDerivAt (profile sol.value sol.slope) (height + profile sol.value sol.slope height ^ 2 / 2) height :=
  sol.equation.profile_diff (sol.positive_above (argument_in.mpr below)).ne'

theorem rate_asymptotic :
    Tendsto (fun point => (-sol.slope point / sol.value point) / √point) atTop (𝓝 1) := by
  have upper : Tendsto (fun point : ℝ => √(point + 1) / √point) atTop (𝓝 1) := by
    have bound := ((tendsto_id.const_div_atTop (1 : ℝ)).const_add 1).sqrt
    simp only [id_eq, add_zero, Real.sqrt_one] at bound
    apply bound.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with point positive
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with point positive
    exact (one_le_div (Real.sqrt_pos_of_pos positive)).mpr (sol.rate_lower positive.le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with point greater
    exact div_le_div_of_nonneg_right (sol.rate_upper greater) (Real.sqrt_nonneg _)

theorem tracks : Tendsto (fun height => profile sol.value sol.slope height / √(-height))
    atBot (𝓝 (-√2)) := by
  have reverse : Tendsto argument atBot atTop := tendsto_neg_atBot_atTop.atTop_div_const scale_pos
  have result := (sol.rate_asymptotic.comp reverse).const_mul (-√2)
  rw [mul_one] at result
  apply result.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with point negative
  have positive := scale_pos
  simp only [Function.comp_apply, profile, ← scale_factor]
  rw [show √(argument point) = √(-point) / √scale from Real.sqrt_div (neg_nonneg.mpr negative.le) _]
  have sqpos := Real.sqrt_pos_of_pos positive
  rw [div_div_eq_mul_div, neg_div]
  field_simp

end Principal
end LongestPeriod.Airy

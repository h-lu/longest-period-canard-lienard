module

public import Canard.Exclusion
public import Canard.Times

@[expose] public section
noncomputable section
open Filter Topology Set Asymptotics MeasureTheory
open scoped ContDiff
namespace LongestPeriod

theorem deriv_cubic : deriv cubic = fun pos => pos + pos ^ 2 :=
  funext fun pos => (cubic_derivative pos).deriv

theorem second_cubic : deriv (deriv cubic) = fun pos => 1 + 2 * pos := by
  rw [deriv_cubic]
  ext pos
  simp

theorem third_cubic : deriv (deriv (deriv cubic)) = fun _ => 2 := by
  rw [second_cubic]
  ext pos
  simp

theorem cubic_shape : H1 cubic (-1) (1/6) := by
  have factor : cubic = fun pos => (pos * (1/3) + 1/2) * (pos * pos) := by
    ext pos; unfold cubic; ring
  refine ⟨smooth_cubic, by norm_num, by norm_num, by norm_num [cubic], by norm_num [cubic],
    ?_, by rw [second_cubic]; norm_num, by rw [second_cubic]; norm_num, ?_, ?_⟩
  · intro pos
    rw [deriv_cubic]
    change pos + pos ^ 2 = 0 ↔ _
    rw [show pos + pos ^ 2 = (pos + 1) * pos by ring, mul_eq_zero]
    simp [eq_neg_iff_add_eq_zero]
  · rw [factor]
    have limit : Tendsto (fun pos : ℝ => pos) atBot atBot := tendsto_id
    exact (tendsto_atBot_add_const_right _ _ (limit.atBot_mul_const (by norm_num : (0 : ℝ) < 1/3)))
      |>.atBot_mul_atTop₀ (limit.atBot_mul_atBot₀ limit)
  · rw [factor]
    have limit : Tendsto (fun pos : ℝ => pos) atTop atTop := tendsto_id
    exact (tendsto_atTop_add_const_right _ _ (limit.atTop_mul_const (by norm_num : (0 : ℝ) < 1/3)))
      |>.atTop_mul_atTop₀ (limit.atTop_mul_atTop₀ limit)

theorem cubic_left : left cubic (-1) 0 = -3/2 := by
  have found := cubic_shape.left_inverse (pos := -3/2) (by norm_num)
  rwa [show cubic (-3/2) = 0 by norm_num [cubic]] at found

theorem cubic_right : right cubic (1/6) = 1/2 := by
  have found := cubic_shape.right_inverse (pos := 1/2) (by norm_num)
  rwa [show cubic (1/2) = 1/6 by norm_num [cubic]] at found

theorem vdp_bias : H2 id (-1) (-1/2) (1/2) := by
  refine ⟨contDiff_id, by norm_num, by norm_num, rfl, ?_⟩
  intro bias member
  exact ⟨bias, by linarith [member.1], by simp, fun _ => Iff.rfl⟩

theorem vdp_units : Normalized cubic id (-1) := by
  norm_num [Normalized, second_cubic]

theorem cubic_drop (offset : ℝ) :
    cubic (offset - 1) = 1/6 - (offset ^ 2 / 2 - offset ^ 3 / 3) := by
  unfold cubic; ring

theorem cubic_root_bounds {drop rise fall : ℝ}
    (risePos : 0 < rise) (riseLt : rise < 1) (fallPos : 0 < fall)
    (first : cubic (rise - 1) = 1/6 - drop)
    (second : cubic (-fall - 1) = 1/6 - drop) :
    rise ^ 2 ≤ 6 * drop ∧ fall ^ 2 ≤ 2 * drop ∧
      rise - fall = 2/3 * (rise ^ 2 - rise * fall + fall ^ 2) := by
  rw [cubic_drop] at first second
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sq_nonneg rise) (sub_nonneg.mpr riseLt.le)]
  · nlinarith [pow_pos fallPos 3]
  · apply mul_left_cancel₀ (show rise + fall ≠ 0 by positivity)
    nlinarith

theorem cubic_inverse_bounds {drop : ℝ} (small : drop ∈ Ioo 0 (1/6)) :
    let rise := middle cubic (-1) (1/6 - drop) + 1
    let fall := -(left cubic (-1) (1/6 - drop) + 1)
    0 < rise ∧ rise < 1 ∧ 0 < fall ∧ rise ^ 2 ≤ 6 * drop ∧ fall ^ 2 ≤ 2 * drop ∧
      rise - fall = 2/3 * (rise ^ 2 - rise * fall + fall ^ 2) := by
  have inside : 1/6 - drop ∈ Ioo 0 (1/6) :=
    ⟨sub_pos.mpr small.2, sub_lt_self _ small.1⟩
  obtain ⟨before, between, _⟩ := cubic_shape.interior inside
  have first := (cubic_shape.middle_spec (Ioo_subset_Icc_self inside)).2
  have second := (cubic_shape.left_spec (Ioo_subset_Icc_self inside)).2
  dsimp only
  refine ⟨by linarith [between.1], by linarith [between.2], by linarith, ?_⟩
  apply cubic_root_bounds (by linarith [between.1]) (by linarith [between.2]) (by linarith)
  · simpa using first
  · simpa using second

theorem vdp_finite : FiniteOrder cubic id (-1) (1/6) 0 1 := by
  refine ⟨one_ne_zero, isBigO_iff.mpr ⟨24, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/24 by norm_num)] with drop small
  obtain ⟨risePos, _, fallPos, riseBound, fallBound, difference⟩ :=
    cubic_inverse_bounds (show drop ∈ Ioo 0 (1/6) from ⟨small.1, by linarith [small.2]⟩)
  let rise := middle cubic (-1) (1/6 - drop) + 1
  let fall := -(left cubic (-1) (1/6 - drop) + 1)
  change 0 < rise at risePos
  change 0 < fall at fallPos
  change rise ^ 2 ≤ 6 * drop at riseBound
  change fall ^ 2 ≤ 2 * drop at fallBound
  change rise - fall = 2/3 * (rise ^ 2 - rise * fall + fall ^ 2) at difference
  have smallRise : rise < 1/2 := by nlinarith [small.2]
  have den : 1/2 ≤ (1 - rise) * (1 + fall) := by nlinarith
  have denPos : 0 < (1 - rise) * (1 + fall) := by linarith
  have error : |1 - (1 - rise) * (1 + fall)| ≤ 12 * drop := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (rise - fall), mul_pos risePos fallPos, small.1]
  have identity : divided cubic id (-1) (1/6) drop - 1 =
      (1 - (1 - rise) * (1 + fall)) / ((1 - rise) * (1 + fall)) := by
    have first : middle cubic (-1) (1/6 - drop) = rise - 1 := by simp [rise]
    have second : left cubic (-1) (1/6 - drop) = -fall - 1 := by simp [fall]
    simp only [divided, density, id_eq, first, second]
    have mid : 0 - (rise - 1) ≠ 0 := by linarith
    have outer : 0 - (-fall - 1) ≠ 0 := by linarith
    have distinct : rise - 1 - (-fall - 1) ≠ 0 := by linarith
    have leftPos : 0 < 1 - rise := by linarith
    have rightPos : 0 < 1 + fall := by linarith
    field_simp
    ring
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one, Real.norm_eq_abs, identity, abs_div,
    abs_of_pos denPos, abs_of_pos small.1]
  exact (div_le_iff₀ denPos).mpr (error.trans (by nlinarith [mul_le_mul_of_nonneg_left den small.1.le]))

theorem vdp_local : LocalData cubic id (-1) (1/6) (-1/2) (1/2) 0 1 :=
  ⟨cubic_shape, vdp_bias, vdp_units, vdp_finite, one_pos⟩

end LongestPeriod

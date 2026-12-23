module

public import Canard.ActionCoordinate

@[expose] public section
noncomputable section
open Filter Set Topology
namespace LongestPeriod.Passage

theorem root_before {base : ℝ} (big : 1 < base) : √base < base :=
  (Real.sqrt_lt' (zero_lt_one.trans big)).mpr (by nlinarith)

theorem action_strict {first last : ℝ} (positive : 0 < first) (order : first < last) : action first < action last := by
  apply mul_lt_mul_of_pos_left _ kappa_pos
  exact (mul_lt_mul_of_pos_right order (Real.sqrt_pos_of_pos positive)).trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt order.le) (positive.trans order).le)

theorem escape_slice {prop : Plane → Prop} (event : ∀ᶠ data in escaping, prop data) :
    ∀ᶠ data in escaping, ∀ label ∈ Icc (√data.2) data.2, prop (data.1, label) := by
  obtain ⟨bounds, positive, works⟩ := escaping_basis.eventually_iff.mp event
  have root := Real.tendsto_sqrt_atTop.comp universal_scale.recedes
  filter_upwards [universal_scale.positive, universal_scale.small.eventually_lt_const positive.1,
    root.eventually_gt_atTop bounds.2.1, universal_scale.shallow.eventually_lt_const positive.2.2]
    with data pos short large near
  intro label mem
  have first : bounds.2.1 < label := large.trans_le mem.1
  exact works ⟨⟨pos, short⟩, first, mul_pos (pow_pos pos 2) (positive.2.1.trans first),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left mem.2 (sq_nonneg _)) near⟩

theorem root_action_small :
    Tendsto (fun data : Plane => action (√data.2) / action data.2) escaping (𝓝 0) := by
  have root := (Real.tendsto_sqrt_atTop.comp universal_scale.recedes).inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ root
  filter_upwards [universal_scale.recedes.eventually_gt_atTop 1] with data big
  have pos := zero_lt_one.trans big
  have small := Real.sqrt_pos_of_pos pos
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (action_pos small) (action_pos pos)), action, action,
    mul_div_mul_left _ _ kappa_pos.ne', depthPower, depthPower]
  change _ ≤ (√data.2)⁻¹
  rw [div_le_iff₀ (mul_pos pos small), inv_mul_eq_div, mul_div_cancel_right₀ _ small.ne']
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (root_before big).le) small.le).trans_eq
    (Real.mul_self_sqrt pos.le)

variable {func : ℝ → ℝ → ℝ} {value : ℝ}

theorem action_secant (reg : ∀ᶠ data in escaping, DifferentiableAt ℝ (func data.1) data.2)
    (limit : Tendsto (fun data : Plane => deriv (func data.1) data.2 / √(2 * data.2)) escaping (𝓝 value)) :
    Tendsto (fun data : Plane => (func data.1 data.2 - func data.1 (√data.2)) /
      (action data.2 - action (√data.2))) escaping (𝓝 value) := by
  apply tendsto_def.mpr
  intro region near
  have close := limit.eventually (eventually_mem_set.mpr near)
  filter_upwards [escape_slice reg, escape_slice close, universal_scale.recedes.eventually_gt_atTop 1]
    with data smooth inside big
  have order := root_before big
  have pos := Real.sqrt_pos_of_pos (zero_lt_one.trans big)
  have regA (arg : ℝ) (mem : arg ∈ Icc (√data.2) data.2) := action_diff (pos.trans_le mem.1)
  obtain ⟨point, mem, eq⟩ := exists_ratio_deriv_eq_ratio_slope (func data.1) order
    (fun arg here => (smooth arg here).continuousAt.continuousWithinAt)
    (fun arg here => (smooth arg (Ioo_subset_Icc_self here)).differentiableWithinAt) action
    (fun arg here => (regA arg here).continuousAt.continuousWithinAt)
    (fun arg here => (regA arg (Ioo_subset_Icc_self here)).differentiableAt.differentiableWithinAt)
  rw [(regA point (Ioo_subset_Icc_self mem)).deriv, mul_comm (action _ - action _)] at eq
  have positive := pos.trans mem.1
  have same := (div_eq_div_iff (by positivity : √(2 * point) ≠ 0)
    (sub_pos.mpr (action_strict pos order)).ne').mpr eq
  simp only [mem_preimage, ← same]
  exact inside point (Ioo_subset_Icc_self mem)

theorem action_average (reg : ∀ᶠ data in escaping, DifferentiableAt ℝ (func data.1) data.2)
    (limit : Tendsto (fun data : Plane => deriv (func data.1) data.2 / √(2 * data.2)) escaping (𝓝 value))
    (bound : ∃ size, ∀ᶠ data in escaping, |func data.1 data.2| ≤ size * action data.2) :
    Tendsto (fun data : Plane => func data.1 data.2 / action data.2) escaping (𝓝 value) := by
  obtain ⟨size, large⟩ := bound
  have low : Tendsto (fun data : Plane => func data.1 (√data.2) / action data.2) escaping (𝓝 0) := by
    have small := root_action_small.const_mul size
    rw [mul_zero] at small
    refine squeeze_zero_norm' ?_ small
    filter_upwards [escape_slice large, universal_scale.recedes.eventually_gt_atTop 1] with data slice big
    have pos := action_pos (zero_lt_one.trans big)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (slice _ (left_mem_Icc.mpr (root_before big).le)) pos.le
  have result := ((action_secant reg limit).mul (root_action_small.const_sub 1)).add low
  rw [sub_zero, mul_one, add_zero] at result
  refine result.congr' ?_
  filter_upwards [universal_scale.recedes.eventually_gt_atTop 1] with data big
  have positive := zero_lt_one.trans big
  have first := action_pos positive
  have diff := sub_pos.mpr (action_strict (Real.sqrt_pos_of_pos positive) (root_before big))
  rw [show 1 - action (√data.2) / action data.2 = (action data.2 - action (√data.2)) / action data.2 by
    rw [sub_div, div_self first.ne']]
  field_simp
  ring

end LongestPeriod.Passage

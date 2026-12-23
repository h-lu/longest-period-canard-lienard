module

public import Canard.BiasCoordinate

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Route.gain_reserve (route : Route fast slow fold height) (size : ℝ) :
    ∃ rate > 0, Tendsto (fun eps => route.gain eps * Real.exp (rate / eps)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ eps : ℝ in 𝓝[>] 0, route.gain eps * Real.exp (rate / eps) * (size / eps) ≤ Real.exp (-(rate / eps)) := by
  obtain ⟨full, pos, limit⟩ := route.attenuated
  let rate := full / 3
  have frac : 0 < rate := by unfold rate; positivity
  refine ⟨rate, frac, squeeze_zero' ?_ ?_ limit, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with eps small
    exact mul_nonneg (route.gain_pos small).le (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with eps small
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (show rate ≤ full by unfold rate; linarith) (le_of_lt small))) (route.gain_pos small).le
  have bound := (limit.mul (Central.exp_flat frac 1)).mul_const size
  simp only [zero_mul, pow_one] at bound
  filter_upwards [bound.eventually_le_const zero_lt_one] with eps small
  apply le_trans _ (show _ ≤ Real.exp (-(rate / eps)) from
    (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le).trans_eq (one_mul _))
  have same : Real.exp (rate / eps) = Real.exp (full / eps) * Real.exp (-(rate / eps)) * Real.exp (-(rate / eps)) := by
    rw [← Real.exp_add, ← Real.exp_add]; unfold rate; congr 1; ring
  rw [same]
  exact le_of_eq (by ring)

theorem Assembled.flat_change (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ rate > 0, ∀ᶠ data in escaping, ∀ᶠ label in 𝓝 data.2,
      |biasAt laps data.1 label - biasAt laps data.1 data.2| ≤ Real.exp (-(rate / data.1 ^ 3)) * |label - data.2| := by
  obtain ⟨box⟩ := height_control shape control route.departure
  let size := (3 + 4 * (-fold)) * 2 * max (2 * height) box.span
  obtain ⟨rate, pos, limit, reserve⟩ := route.gain_reserve size
  have valid := built.controlled shape control units box pos limit
  refine ⟨rate, pos, ?_⟩
  filter_upwards [valid, escape_near valid, built.scale.cube.eventually reserve,
    built.scale.small.eventually_le_const zero_lt_one, built.scale.positive] with data here near small short positive
  filter_upwards [near] with label nearby
  have estimate := (nearby.shift_response here.toAnchor shape control pos here.tiny).2
  have same : height - data.1 ^ 2 * label - (height - data.1 ^ 2 * data.2) = -(data.1 ^ 2 * (label - data.2)) := by ring
  rw [same, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg data.1)] at estimate
  apply estimate.trans
  have square : data.1 ^ 2 ≤ 1 := pow_le_one₀ positive.le short
  apply le_trans _ (mul_le_mul (le_refl (Real.exp (-(rate / data.1 ^ 3))))
    (mul_le_of_le_one_left (abs_nonneg (label - data.2)) square)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  unfold size
  exact le_of_eq (by ring)

theorem Assembled.flat_derivative (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ rate > 0, ∀ᶠ data in escaping, 0 < |deriv (biasAt laps data.1) data.2| ∧
      |deriv (biasAt laps data.1) data.2| ≤ Real.exp (-(rate / data.1 ^ 3)) := by
  obtain ⟨rate, pos, change⟩ := built.flat_change shape control units
  refine ⟨rate, pos, ?_⟩
  filter_upwards [change, built.projection shape control units] with data nearby projection
  have regular := projection.derivative
  have diff := (regular.1.differentiableAt (by simp)).hasDerivAt
  refine ⟨abs_pos.mpr regular.2.1, le_of_tendsto diff.tendsto_slope.abs ?_⟩
  filter_upwards [nearby.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with label estimate other
  rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr other))]
  exact estimate

end LongestPeriod.Passage

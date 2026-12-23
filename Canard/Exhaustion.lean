module

public import Canard.MovingPulse

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {family : Index → ℝ → ℝ} {limit curve : ℝ → ℝ}
  {decay size start stop value : ℝ} {ends : Index → ℝ}

theorem exponential_tail (pos : 0 < decay) (nonneg : 0 ≤ size) (le : start ≤ stop)
    (cont : ContinuousOn curve (Icc start stop))
    (small : ∀ point ∈ Icc start stop, |curve point| ≤ size * Real.exp (-(decay * point))) :
    |∫ point in start..stop, curve point| ≤ size * Real.exp (-(decay * start)) * decay⁻¹ := by
  have reg : Continuous (fun point => size * Real.exp (-(decay * start)) * Real.exp (-(decay * (point - start)))) := by
    fun_prop
  apply (intervalIntegral.abs_integral_le_integral_abs le).trans
  apply (intervalIntegral.integral_mono_on le (cont.abs.intervalIntegrable_of_Icc le) (reg.intervalIntegrable _ _)
    (fun point mem => (small point mem).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring))).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Inward.exponential_integral pos start stop) (by positivity)

theorem integral_exhaustion (grows : Tendsto ends along atTop)
    (pos : 0 < decay) (nonneg : 0 ≤ size) (cont : Continuous limit)
    (regular : ∀ᶠ idx in along, ContinuousOn (family idx) (Icc 0 (ends idx)))
    (small : ∀ᶠ idx in along, ∀ point ∈ Icc 0 (ends idx), |family idx point| ≤ size * Real.exp (-(decay * point)))
    (uniform : ∀ radius > 0, TendstoUniformlyOn family limit along (Icc 0 radius))
    (target : Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, limit point) atTop (𝓝 value)) :
    Tendsto (fun idx => ∫ point in (0 : ℝ)..ends idx, family idx point) along (𝓝 value) := by
  have tail := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pos)).const_mul size).mul_const
    decay⁻¹
  rw [mul_zero, zero_mul] at tail
  apply Metric.tendsto_nhds.mpr
  intro tolerance positive
  have third : 0 < tolerance / 3 := by positivity
  obtain ⟨radius, large, late, close⟩ := ((eventually_gt_atTop 0).and ((tail.eventually_lt_const third).and
    (Metric.tendsto_nhds.mp target _ third))).exists
  have regularHere : ∀ᶠ idx in along, ContinuousOn (family idx) (Icc 0 radius) := by
    filter_upwards [regular, grows.eventually_ge_atTop radius] with idx good long
    exact good.mono (Icc_subset_Icc_right long)
  have nearby := uniform_integral large cont.continuousOn regularHere (uniform radius large)
  filter_upwards [regular, grows.eventually_ge_atTop radius, small, Metric.tendsto_nhds.mp nearby _ third]
    with idx good long bound short
  have sub := Icc_subset_Icc large.le (le_refl (ends idx))
  have rest := (exponential_tail pos nonneg long (good.mono sub) (fun _ mem => bound _ (sub mem))).trans_lt late
  have here := (good.mono (Icc_subset_Icc_right long)).intervalIntegrable_of_Icc (μ := volume) large.le
  have after := (good.mono sub).intervalIntegrable_of_Icc (μ := volume) long
  rw [← intervalIntegral.integral_add_adjacent_intervals here after, Real.dist_eq]
  rw [Real.dist_eq] at close short
  obtain ⟨one, two⟩ := abs_lt.mp close
  obtain ⟨three, four⟩ := abs_lt.mp short
  obtain ⟨five, six⟩ := abs_lt.mp rest
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem right_bell_limit (value : ℝ) :
    Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, value * Equator.bell point) atTop (𝓝 (value * √2)) := by
  simpa only [intervalIntegral.integral_const_mul, Equator.bell_integral, Equator.crossing_zero, zero_sub, neg_neg]
    using Equator.crossing_end.neg.const_mul value

theorem left_bell_limit (value : ℝ) :
    Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, value * Equator.bell (-point)) atTop (𝓝 (value * √2)) := by
  have result := (Equator.crossing_start.comp tendsto_neg_atTop_atBot).const_mul value
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, Equator.bell_integral,
    neg_zero, Equator.crossing_zero, sub_zero, Function.comp_apply, Pi.neg_apply] using result

end LongestPeriod

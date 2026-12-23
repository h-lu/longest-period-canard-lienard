module

public import Canard.BiasResidual
public import Canard.VanDerPol

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Central

variable {fast slow : ℝ → ℝ} {cap low high room scale : ℝ} {terms : ℕ → ℝ → ℝ}

theorem Series.approximation (series : Series fast slow cap terms)
    (corridor : Corridor fast slow cap low high room) (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0,
      Approximation fast slow eps (partialBias terms order eps) cap low high (bound * eps ^ (order + 1))
        (partialSlope terms order eps) := by
  obtain ⟨bound, pos, tail⟩ := uniform_bound (series.tail_continuous order) cap
  obtain ⟨size, large, head⟩ := uniform_bound (series.correction_continuous order) cap
  refine ⟨bound, pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos corridor.margin large))] with eps mem small short
  have positive : 0 < eps := mem
  have unit : eps ∈ Icc (0 : ℝ) 1 := ⟨positive.le, le_of_lt small⟩
  refine ⟨?_, fun pos _ => (contDiff_infty_iff_deriv.mp (series.partialSlope_smooth order eps)).1 pos, ?_, ?_⟩
  · intro pos inside
    apply Ioo_subset_Icc_self
    apply corridor.contains inside
    rw [series.correction_eq _ _ inside, abs_mul, abs_of_pos positive]
    exact (mul_le_mul_of_nonneg_left (head eps unit pos inside) positive.le).trans_lt ((lt_div_iff₀ large).mp short)
  · have cont := (series.tail_continuous order).uncurry_left eps
    exact (continuous_const.mul cont).continuousOn.congr (fun _ inside => series.residual_eq order eps inside)
  · intro pos inside
    rw [series.residual_eq _ _ inside, abs_mul, abs_neg, abs_of_pos (pow_pos positive _), mul_comm]
    exact mul_le_mul_of_nonneg_right (tail _ unit _ inside) (pow_pos positive _).le

def Matches (fast slow : ℝ → ℝ) (eps bias cap low high : ℝ) :=
  ∃ left right, Pair fast slow eps bias cap low high left right ∧ left 0 = right 0

theorem Series.matched_bias (series : Series fast slow cap terms)
    (corridor : Corridor fast slow cap low high room) (scale : ℝ) (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
      Matches fast slow eps bias cap low high →
      |bias - partialBias terms order eps| ≤ bound * eps ^ (order + 1) := by
  obtain ⟨bound, pos, approx⟩ := series.approximation corridor order
  refine ⟨bound + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, corridor.toBand.long, approx,
    corridor.toBand.cost_small scale high (order + 1)] with eps mem long test cost
  rintro bias small ⟨left, right, pair, eq⟩
  apply (pair.bias_bound eq test corridor.toBand mem small long).trans
  rw [add_mul, one_mul]
  exact add_le_add le_rfl cost.le

theorem Series.expansion (series : Series fast slow cap terms)
    (corridor : Corridor fast slow cap low high room) {Index : Type*} {along : Filter Index}
    {eps bias : Index → ℝ} (limit : Tendsto eps along (𝓝[>] 0))
    (small : ∀ᶠ idx in along, |bias idx| ≤ scale * eps idx)
    (matched : ∀ᶠ idx in along, Matches fast slow (eps idx) (bias idx) cap low high) (order : ℕ) :
    (fun idx => bias idx - partialBias terms order (eps idx)) =O[along] (fun idx => eps idx ^ (order + 1)) := by
  obtain ⟨bound, pos, uniform⟩ := series.matched_bias corridor scale order
  refine IsBigO.of_bound bound ?_
  filter_upwards [limit.eventually uniform, small, matched] with idx estimate good pair
  simp only [Real.norm_eq_abs]
  exact (estimate _ good pair).trans (mul_le_mul_of_nonneg_left (le_abs_self _) pos.le)

theorem Series.vdp_first (series : Series cubic id cap terms) (length : 0 < cap) :
    terms 0 =ᶠ[𝓝 (0 : ℝ)] vdpSlope ∧ terms 1 =ᶠ[𝓝 (0 : ℝ)] vdpSlopeFirst := by
  have interval : Icc (-cap) cap ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_of_pos length) length
  have base : terms 0 =ᶠ[𝓝 (0 : ℝ)] vdpSlope := by
    filter_upwards [interval] with pos mem
    rw [series.initial mem, principal, vdp_rate]; rfl
  have step : terms 1 =ᶠ[𝓝[≠] (0 : ℝ)] vdpSlopeFirst := by
    have near : ∀ᶠ pos in 𝓝 (0 : ℝ), pos ≠ 0 → terms 1 pos = vdpSlopeFirst pos := by
      filter_upwards [interval, base, base.deriv, lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with pos mem one two regular
      intro nonzero
      have ne : deriv cubic pos ≠ 0 := mt (cubic_shape.stationary pos).mp (not_or.mpr ⟨ne_of_gt regular, nonzero⟩)
      have eq := series.equation 0 pos mem
      simp only [convolution, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, one, two,
        base.eq_of_nhds, base.deriv_eq, vdp_bias_coefficients.1] at eq
      apply mul_left_cancel₀ ne
      rw [← vdpSlope_recurrence (by linarith : 1 + pos ≠ 0)]
      linarith
    exact eventually_nhdsWithin_iff.mpr near
  have cont : ContinuousAt vdpSlopeFirst 0 := by unfold vdpSlopeFirst; fun_prop (disch := norm_num)
  have equal := tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds
    ((series.smooth 1).continuous.tendsto 0)) ((tendsto_nhdsWithin_of_tendsto_nhds cont.tendsto).congr' step.symm)
  refine ⟨base, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp step] with pos mem
  by_cases zero : pos = 0
  · rwa [zero]
  exact mem zero

theorem Series.vdp_second (series : Series cubic id cap terms) (length : 0 < cap) (eps : ℝ) :
    partialBias terms 2 eps = -eps - 12 * eps ^ 2 := by
  obtain ⟨base, first⟩ := series.vdp_first length
  have start : convolution terms 0 0 = -1 := by
    simpa [convolution, base.eq_of_nhds, base.deriv_eq] using vdp_bias_coefficients.1
  have next : convolution terms 1 0 = -12 := by
    simpa [convolution, Finset.sum_range_succ, base.eq_of_nhds, base.deriv_eq, first.eq_of_nhds,
      first.deriv_eq] using vdp_bias_coefficients.2
  simp only [partialBias, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, start, next]
  ring

theorem vdp_matched_bias (corridor : Corridor cubic id cap low high room) (short : cap < 1) (scale : ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
      Matches cubic id eps bias cap low high → |bias - (-eps - 12 * eps ^ 2)| ≤ bound * eps ^ 3 := by
  obtain ⟨terms, series⟩ := series_exists cubic_shape vdp_bias corridor.length (by linarith : (-1 : ℝ) < -cap)
  simpa only [series.vdp_second corridor.length] using series.matched_bias corridor scale 2

end LongestPeriod.Central

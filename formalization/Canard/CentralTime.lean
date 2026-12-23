module

public import Canard.CentralLayer

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Central

variable {fast slow path base weight : ℝ → ℝ} {fold height lower upper cap low high room scale eps bias : ℝ}

theorem reciprocal_bound {one two value size : ℝ} (positive : 0 < low) (first : low ≤ one)
    (second : low ≤ two) (bound : |value| ≤ size) :
    |value / one - value / two| ≤ size / low ^ 2 * |one - two| := by
  have pos := positive.trans_le first
  have other := positive.trans_le second
  have close := div_le_div₀ ((abs_nonneg _).trans bound) bound (pow_pos positive 2)
    (show low ^ 2 ≤ one * two by rw [sq]; exact mul_le_mul first second positive.le pos.le)
  rw [div_sub_div _ _ pos.ne' other.ne', mul_comm one value, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (mul_pos pos other), abs_sub_comm two, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right close (abs_nonneg _)

theorem slowIntegral_bound (positive : 0 < low) (length : 0 < cap)
    (cont : ContinuousOn weight (Icc (-cap) cap)) (main : ContinuousOn path (Icc (-cap) cap))
    (ref : ContinuousOn base (Icc (-cap) cap)) (pathPos : ∀ pos ∈ Icc (-cap) cap, low ≤ path pos)
    (basePos : ∀ pos ∈ Icc (-cap) cap, low ≤ base pos) {size : ℝ}
    (bound : ∀ pos ∈ Icc (-cap) cap, |weight pos| ≤ size) :
    |slowIntegral weight cap path - slowIntegral weight cap base| ≤
      size / low ^ 2 * ∫ pos in (-cap)..cap, |path pos - base pos| := by
  have order : -cap ≤ cap := by linarith
  have regular := cont.div₀ main (fun _ mem => (positive.trans_le (pathPos _ mem)).ne')
  have reference := cont.div₀ ref (fun _ mem => (positive.trans_le (basePos _ mem)).ne')
  rw [slowIntegral, slowIntegral, ← intervalIntegral.integral_sub (regular.intervalIntegrable_of_Icc order)
    (reference.intervalIntegrable_of_Icc order), ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs order).trans
  exact intervalIntegral.integral_mono_on order ((regular.fun_sub reference).abs.intervalIntegrable_of_Icc order)
    ((continuousOn_const.mul (main.fun_sub ref).abs).intervalIntegrable_of_Icc order)
    fun pos mem => reciprocal_bound positive (pathPos _ mem) (basePos _ mem) (bound _ mem)

theorem layer_error {decay size bound : ℝ} (positive : 0 < eps) (length : 0 < cap) (rate : 0 < decay)
    (amp : 0 ≤ size) (main : ContinuousOn path (Icc (-cap) cap)) (ref : ContinuousOn base (Icc (-cap) cap))
    (estimate : ∀ pos ∈ Icc (-cap) cap, |path pos - base pos| ≤ size * layer decay eps cap pos + bound * eps) :
    (∫ pos in (-cap)..cap, |path pos - base pos|) ≤ (size * (2 / decay) + 2 * cap * bound) * eps := by
  have order : -cap ≤ cap := by linarith
  have cont : Continuous (fun pos => size * layer decay eps cap pos) := by unfold layer; fun_prop
  have integrable := cont.intervalIntegrable (μ := volume) (-cap) cap
  apply (intervalIntegral.integral_mono_on order ((main.fun_sub ref).abs.intervalIntegrable_of_Icc order)
    (integrable.add intervalIntegrable_const) estimate).trans
  rw [intervalIntegral.integral_add integrable intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (layer_integral positive rate length) amp) _).trans_eq
  ring

theorem Corridor.slow_time (corridor : Corridor fast slow cap low high room) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : fold < -cap) (scale : ℝ)
    (cont : ContinuousOn weight (Icc (-cap) cap)) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
      ∀ path, Segment fast slow eps bias cap low high path →
      |slowIntegral weight cap path - (∫ pos in (-cap)..cap, weight pos * clockRate fast slow pos)| ≤
        bound * eps := by
  obtain ⟨terms, series⟩ := series_exists shape control corridor.length inside
  obtain ⟨bound, good, uniform⟩ := corridor.layer_bound series scale
  have ref : ContinuousOn (principal fast slow) (Icc (-cap) cap) := fun _ mem =>
    (principal_smooth shape control (inside.trans_le mem.1)).continuousAt.continuousWithinAt
  obtain ⟨size, all⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have big : 0 < max size 1 := lt_max_of_lt_right zero_lt_one
  have rate := corridor.toBand.layer_pos
  have amp := corridor.toBand.layer_size_pos scale
  have length := corridor.length
  have pos := corridor.positive
  refine ⟨max size 1 / low ^ 2 * (layerSize cap low high scale * (2 / layerRate cap low high) + 2 * cap * bound),
    by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, uniform] with eps mem estimate
  intro bias small path segment
  have limit : (∫ pos in (-cap)..cap, weight pos * clockRate fast slow pos) =
      slowIntegral weight cap (principal fast slow) := by simp [slowIntegral, principal]
  rw [limit, mul_assoc]
  apply (slowIntegral_bound pos length cont segment.continuous ref (fun _ member => (segment.bounded member).1)
    (fun _ member => le_trans (le_add_of_nonneg_right corridor.margin.le) (corridor.interior member).1)
    (size := max size 1) (fun coord member => by
      simpa only [Real.norm_eq_abs] using (all coord member).trans (le_max_left size 1))).trans
  exact mul_le_mul_of_nonneg_left (layer_error mem length rate amp.le segment.continuous ref
    (estimate _ small _ segment)) (by positivity)

theorem Corridor.physical_time (corridor : Corridor fast slow cap low high room) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : fold < -cap) (scale : ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
      ∀ path, Segment fast slow eps bias cap low high path →
      |time eps cap path - (∫ pos in (-cap)..cap, clockRate fast slow pos) / eps| ≤ bound := by
  obtain ⟨bound, pos, uniform⟩ := corridor.slow_time shape control inside scale (continuousOn_const (c := 1))
  refine ⟨bound, pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, uniform] with eps mem estimate
  intro bias small path segment
  have positive : 0 < eps := mem
  rw [time_eq, ← div_eq_inv_mul, ← sub_div, abs_div, abs_of_pos positive, div_le_iff₀ positive]
  simpa only [one_mul] using estimate _ small _ segment

end LongestPeriod.Central

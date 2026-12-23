module

public import Canard.WeightAverage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

namespace Equator

def bellMoment (order : ℕ) (value point : ℝ) := crossing point ^ (2 * order) * (value * bell point)

theorem moment_continuous (order : ℕ) (value : ℝ) : Continuous (bellMoment order value) :=
  (crossing_continuous.pow _).mul (continuous_const.mul bell_continuous)

theorem moment_integral (order : ℕ) (value start stop : ℝ) :
    (∫ point in start..stop, bellMoment order value point) =
      (crossing start ^ (2 * order + 1) - crossing stop ^ (2 * order + 1)) * value / ((2 * order + 1 : ℕ) : ℝ) := by
  let prim := fun point => crossing point ^ (2 * order + 1) * (-value) / ((2 * order + 1 : ℕ) : ℝ)
  have diff (point : ℝ) : HasDerivAt prim (bellMoment order value point) point := by
    apply ((((crossing_equation point).fun_pow (2 * order + 1)).mul_const (-value)).div_const _).congr_deriv
    rw [bellMoment, bell_eq, Nat.add_sub_cancel]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun point _ => diff point)
    ((moment_continuous order value).intervalIntegrable _ _)]
  unfold prim
  ring

theorem moment_right (order : ℕ) (value : ℝ) :
    Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, bellMoment order value point) atTop
      (𝓝 ((√2) ^ (2 * order + 1) * value / ((2 * order + 1 : ℕ) : ℝ))) := by
  have result := ((crossing_end.pow (2 * order + 1)).neg.mul_const value).div_const ((2 * order + 1 : ℕ) : ℝ)
  rw [(show Odd (2 * order + 1) from ⟨order, rfl⟩).neg_pow, neg_neg] at result
  simpa only [moment_integral, crossing_zero, zero_pow (Nat.succ_ne_zero _), zero_sub] using result

theorem moment_left (order : ℕ) (value : ℝ) :
    Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, bellMoment order value (-point)) atTop
      (𝓝 ((√2) ^ (2 * order + 1) * value / ((2 * order + 1 : ℕ) : ℝ))) := by
  have result := (((crossing_start.comp tendsto_neg_atTop_atBot).pow (2 * order + 1)).mul_const value).div_const
    ((2 * order + 1 : ℕ) : ℝ)
  simpa only [intervalIntegral.integral_comp_neg, neg_zero, moment_integral, crossing_zero,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Function.comp_apply, Pi.neg_apply] using result

end Equator
namespace Passage

variable {Index : Type*} {along : Filter Index} {family : Index → ℝ → ℝ} {limit : ℝ → ℝ}
  {bases caps : Index → ℝ} {size decay past future : ℝ}

theorem window_integral (left : Tendsto (fun idx => leftWidth (bases idx) (caps idx)) along atTop)
    (right : Tendsto (fun idx => depthPower (bases idx)) along atTop) (positive : 0 < decay) (nonneg : 0 ≤ size)
    (cont : Continuous limit) (regular : ∀ᶠ idx in along, ContinuousOn (family idx) (pulseWindow (bases idx) (caps idx)))
    (tail : ∀ᶠ idx in along, ∀ point ∈ pulseWindow (bases idx) (caps idx),
       |family idx point| ≤ size * Real.exp (-(decay * |point|)))
    (uniform : ∀ radius > 0, TendstoUniformlyOn family limit along (Icc (-radius) radius))
    (before : Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, limit (-point)) atTop (𝓝 past))
    (after : Tendsto (fun radius => ∫ point in (0 : ℝ)..radius, limit point) atTop (𝓝 future)) :
    Tendsto (fun idx => ∫ point in (-(leftWidth (bases idx) (caps idx)))..depthPower (bases idx), family idx point)
      along (𝓝 (past + future)) := by
  have sub : ∀ᶠ idx in along, MapsTo Neg.neg (Icc 0 (leftWidth (bases idx) (caps idx)))
      (pulseWindow (bases idx) (caps idx)) := by
    filter_upwards [right.eventually_ge_atTop 0] with idx le
    exact fun _ mem => ⟨neg_le_neg mem.2, (neg_nonpos.mpr mem.1).trans le⟩
  have first : Tendsto (fun idx => ∫ point in (0 : ℝ)..leftWidth (bases idx) (caps idx), family idx (-point))
      along (𝓝 past) := by
    apply integral_exhaustion left positive nonneg (cont.comp continuous_neg) _ _ _ before
    · exact (regular.and sub).mono fun _ facts => facts.1.comp continuous_neg.continuousOn facts.2
    · filter_upwards [tail, sub] with idx bound subset
      intro point mem
      simpa only [abs_neg, abs_of_nonneg mem.1] using bound _ (subset mem)
    · intro radius big
      apply ((uniform radius big).comp Neg.neg).mono
      exact fun _ mem => ⟨neg_le_neg mem.2, (neg_nonpos.mpr mem.1).trans big.le⟩
  have rest : ∀ᶠ idx in along, Icc 0 (depthPower (bases idx)) ⊆ pulseWindow (bases idx) (caps idx) :=
    (left.eventually_ge_atTop 0).mono fun _ le => Icc_subset_Icc_left (neg_nonpos.mpr le)
  have last : Tendsto (fun idx => ∫ point in (0 : ℝ)..depthPower (bases idx), family idx point) along (𝓝 future) := by
    apply integral_exhaustion right positive nonneg cont _ _ _ after
    · exact (regular.and rest).mono fun _ facts => facts.1.mono facts.2
    · filter_upwards [tail, rest] with idx bound subset
      intro point mem
      simpa only [abs_of_nonneg mem.1] using bound point (subset mem)
    · exact fun radius big => (uniform radius big).mono (Icc_subset_Icc_left (neg_nonpos.mpr big.le))
  refine (first.add last).congr' ?_
  filter_upwards [regular, left.eventually_ge_atTop 0, right.eventually_ge_atTop 0] with idx reg low high
  have order := neg_nonpos.mpr low
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((reg.mono (Icc_subset_Icc_right high)).intervalIntegrable_of_Icc order)
    ((reg.mono (Icc_subset_Icc_left order)).intervalIntegrable_of_Icc high)

end Passage
end LongestPeriod

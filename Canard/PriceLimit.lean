module

public import Canard.TimeDecomposition

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

def reducedSum (fast slow : ℝ → ℝ) (fold center west top width : ℝ) :=
  part slow width (slow center) (middle fast fold) 0 (fast west) +
  part slow width (slow center) (left fast fold) (fast west) top -
  part slow width (slow center) (right fast) 0 top

def itinerary (fast slow : ℝ → ℝ) (fold center west top : ℝ) :=
  (∫ level in (0 : ℝ)..fast west, density slow (slow center) (middle fast fold level)) +
  (∫ level in fast west..top, density slow (slow center) (left fast fold level)) -
  (∫ level in (0 : ℝ)..top, density slow (slow center) (right fast level))

variable {fast slow : ℝ → ℝ} {fold height lower upper center west east top width : ℝ} {along : Filter Sample}

namespace Cluster
variable [along.NeBot] (limits : Cluster along fast slow fold height lower upper center west east top)
include limits

theorem subtotal_limit [along.IsCountablyGenerated] (positive : 0 < width) :
    Tendsto (subtotal slow width) along (𝓝 (reducedSum fast slow fold center west top width)) := by
  have cont := limits.control.smooth.continuous
  have first := moving_part (reads := Sample.leftGraph) (graph := middle fast fold) positive cont limits.bias_limit
    limits.bottom_limit limits.west_level_limit limits.west_height.1 (by
      filter_upwards [limits.valid] with sample ok
      exact ⟨(ok.turns.levels _).1, ok.left_continuous.mono (Icc_subset_Icc_right (ok.turns.levels _).2)⟩)
    (fun _ inside _ read => limits.middle_limit read inside)
  have second := moving_part (reads := Sample.leftGraph) (graph := left fast fold) positive cont limits.bias_limit
    limits.west_level_limit limits.peak limits.west_height.2 (by
      filter_upwards [limits.valid] with sample ok
      exact ⟨(ok.turns.levels _).2, ok.left_continuous.mono (Icc_subset_Icc_left (ok.turns.levels _).1)⟩)
    (fun _ inside _ read => limits.left_limit read inside)
  have third := moving_part (reads := Sample.rightGraph) (graph := right fast) positive cont limits.bias_limit
    limits.bottom_limit limits.peak limits.nonnegative (by
      filter_upwards [limits.valid] with sample ok
      exact ⟨(ok.turns.levels 0).2, ok.right_continuous⟩)
    (fun _ inside _ read => limits.right_limit read inside)
  exact (first.add second).sub third

theorem uncapped : Tendsto (reducedSum fast slow fold center west top) (𝓝[>] 0)
    (𝓝 (itinerary fast slow fold center west top)) := by
  have cont := limits.control.smooth.continuous
  have lowerBound := limits.west_height.1
  have mid := limits.west_height.2
  have high := limits.location.2.2.2
  have bound : Icc 0 top ⊆ Icc 0 height := Icc_subset_Icc_right high
  have early : Icc 0 (fast west) ⊆ Icc 0 height := Icc_subset_Icc_right (mid.trans high)
  have late : Icc (fast west) top ⊆ Icc 0 height := Icc_subset_Icc lowerBound high
  have reg : IntervalIntegrable (fun level => density slow (slow center) (middle fast fold level)) volume 0 (fast west) := by
    rcases limits.center_location.2.eq_or_lt with same | negative
    · rw [same, limits.control.zero]
      apply (mid_integrable limits.shape limits.control).mono_set
      rw [uIcc_of_le lowerBound, uIcc_of_le limits.shape.positive.le]
      exact early
    rw [limits.west_zero negative]
  have first := part_limit cont lowerBound (limits.shape.mid_continuous.mono early) reg
  have second := part_limit (bias := slow center) cont mid (limits.shape.left_continuous.mono late) (by
    apply (left_integrable limits.shape limits.control limits.bias_mem).mono_set
    rw [uIcc_of_le mid, uIcc_of_le limits.shape.positive.le]
    exact late)
  have third := part_limit (bias := slow center) cont limits.nonnegative (limits.shape.right_continuous.mono bound) (by
    apply (right_integrable limits.shape limits.control limits.bias_mem.2).mono_set
    rw [uIcc_of_le limits.nonnegative, uIcc_of_le limits.shape.positive.le]
    exact bound)
  exact (first.add second).sub third

end Cluster

theorem Family.price_error (family : Family along fast slow fold height lower upper) :
    ∃ size > 0, ∃ low > 0, ∀ᶠ sample in along, ∀ width > 0,
      |sample.period - subtotal slow width sample| ≤ size * (width / low + √sample.eps) := by
  obtain ⟨_, _, low, pos, _, _, cageBounds⟩ := family.bounds
  obtain ⟨size, big, all⟩ := strip_time family.shape family.control
  refine ⟨size, big, low, pos, ?_⟩
  filter_upwards [family.valid, family.small.eventually all, cageBounds] with sample valid ready data
  intro width positive
  have smooth : ContDiff ℝ 1 (field fast slow sample.eps sample.bias) :=
    (smooth_field family.shape.smooth family.control.smooth sample.eps sample.bias).of_le (by simp)
  have estimate := ready sample.bias valid.member _ valid.turns.root _ _ valid.turns.cycle (width / low) (div_pos positive pos)
  rw [valid.turns.cycle.integral_eq smooth _ valid.turns.sol rfl] at estimate
  have reg := valid.spent_continuous positive family.control.smooth.continuous
  have int := reg.intervalIntegrable (μ := volume) 0 sample.duration
  have order := valid.turns.least.1.1.le
  have zero := intervalIntegral.integral_nonneg (μ := volume) order (f := fun time => sample.eps - spent slow width sample time)
    (fun time _ => (valid.spending_gap positive data.1 time).1)
  have small := intervalIntegral.integral_mono_on order (intervalIntegrable_const.sub int)
    (strip_integrable valid.turns.sol.continuous sample.eps sample.center (width / low) 0 sample.duration)
    (fun time _ => (valid.spending_gap positive data.1 time).2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const int, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_comm sample.duration, valid.decomposition positive family.control.smooth.continuous] at zero small
  rw [Sample.period, abs_of_nonneg zero]
  exact small.trans estimate

end LongestPeriod.Competitor

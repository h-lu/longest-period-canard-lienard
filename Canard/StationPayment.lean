module

public import Canard.StationDrift

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

variable {Index : Type*} {along : Filter Index} {delta step : Index → ℝ} {source result : Sample Index}
  {curve speed weight : ℝ → ℝ} {cut root level gain : ℝ} {station : Station curve speed cut root level}

def Sample.read (sample : Sample Index) (curve : ℝ → ℝ) (cut : ℝ) (delta : Index → ℝ) (idx : Index) :=
  datum curve (delta idx ^ 3) (sample.entry idx) cut (sample.stop idx)

def Sample.pay (sample : Sample Index) (speed weight : ℝ → ℝ) (idx : Index) :=
  integral speed weight (sample.bias idx) (sample.stop idx) (sample.path idx)

namespace Paired
variable (runs : Paired along station delta step source result gain)
include runs

theorem endpoint : Drift along step (source.read curve cut delta) (result.read curve cut delta) 0 := by
  have limit := runs.narrow.div_const (moves station.small station.large)
  rw [zero_div] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [runs.matched] with idx pair
  rw [Real.norm_eq_abs, Sample.read, Sample.read, datum, datum, ← sub_div,
    show curve cut - (result.entry idx - result.stop idx) - (curve cut - (source.entry idx - source.stop idx)) =
      result.stop idx - (source.stop idx + (result.entry idx - source.entry idx)) by ring,
    abs_div, abs_div, abs_of_pos pair.pos]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right pair.stop_bound pair.pos.le)
    (abs_nonneg _)).trans_eq ?_
  unfold Station.narrow Station.broad
  ring

theorem payment (regular : ContDiff ℝ 1 weight) :
    Drift along step (source.pay speed weight) (result.pay speed weight) (gain * integrand speed weight 0 root) := by
  obtain ⟨size, lip, fare⟩ := station.fare regular
  have small := runs.small.mono_right nhdsWithin_le_nhds
  have eps := (cube_pos_limit runs.small).mono_right nhdsWithin_le_nhds
  have tail : Tendsto (fun idx => station.narrow delta source result idx / |step idx|) along (𝓝 0) := by
    have prod := runs.narrow.mul eps
    rw [zero_mul] at prod
    refine prod.congr' ?_
    filter_upwards [runs.matched] with idx pair
    exact div_mul_cancel₀ _ pair.pos.ne'
  have bias := runs.bias.abs
  have early := ((bias.add runs.wide).const_mul lip).mul (small.const_mul 2)
  have edge := ((runs.tiny.abs.add runs.edge).const_mul lip).mul runs.entry.abs
  have late := ((bias.add tail).const_mul lip).mul_const station.length
  have endAt := (tail.div_const (moves station.small station.large)).const_mul size
  have limit := ((early.add edge).add late).add endAt
  simp only [abs_zero, zero_mul, mul_zero, zero_div, add_zero] at limit
  let remainder := fun idx => (result.pay speed weight idx - source.pay speed weight idx -
    (result.entry idx - source.entry idx) * integrand speed weight 0 root) / step idx
  have error : Tendsto remainder along (𝓝 0) := by
    refine squeeze_zero_norm' ?_ limit
    filter_upwards [runs.matched] with idx pair
    unfold remainder
    rw [Real.norm_eq_abs, abs_div]
    apply (div_le_div_of_nonneg_right (pair.integral_bound fare) (abs_nonneg _)).trans_eq
    dsimp only [Station.narrow, Station.broad]
    ring
  have main := Tendsto.mul_const (integrand speed weight 0 root) runs.entry
  have total := error.add main
  rw [zero_add] at total
  exact total.congr fun idx => by dsimp only [remainder]; ring

end Paired
end LongestPeriod.Branch

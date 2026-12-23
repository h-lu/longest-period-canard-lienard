module

public import Canard.StrokeCost

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary start cut radius size limit scale error : ℝ}

theorem priced_strokes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (prices : LocalPrices fast slow fold height radius size)
    (pos : 0 < boundary) (inside : start ∈ Ioo 0 height) (port : fold + cut ∈ Ioo fold 0)
    (high : fast (fold + cut) < start) (width : cut ≤ radius) :
    ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      Priced fast slow fold height lower upper boundary start cut radius size sample := by
  have limits := shallow_cluster shape control boundary
  have good : 0 < cut := by linarith [port.1]
  have drift := limits.bias_limit.abs
  rw [control.zero, abs_zero] at drift
  have tiny := limits.delta.mono_right nhdsWithin_le_nhds
  have near : Tendsto (fun sample => sample.pin height boundary) (shallow fast slow fold height lower upper boundary)
      (𝓝 height) := by simpa [Sample.pin] using (((tiny.pow 2).const_mul (boundary + 1)).const_sub height)
  filter_upwards [limits.valid, limits.strokes inside port high, shallow_condition, drift.eventually_lt_const good,
    limits.first.eventually_const_lt (sub_lt_self _ good), near.eventually_const_lt inside.2]
    with sample valid stroke no small left fits
  exact ⟨shape, control, units, prices, valid, stroke, inside, port, high, width, pos, no, small.le, left.le, fits.le⟩

theorem shallow_period (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < boundary) :
    ∃ gain < jumpTime fast slow fold height * Airy.airyPole,
      ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
        sample.period ≤ slowTime fast slow fold height + gain * sample.delta ^ 2 := by
  obtain ⟨room, fits, limit, good, early⟩ := shallow_exit shape control units pos
  have price := (control.sign control.zero_in control.zero _).2 shape.right_pos
  have total : jumpTime fast slow fold height = 1 + 1 / slow (right fast height) := foldGain_eq units height
  have jump : 0 < jumpTime fast slow fold height := by rw [total]; positivity
  have better := mul_lt_mul_of_pos_left good.2 jump
  let error := (jumpTime fast slow fold height * Airy.airyPole - jumpTime fast slow fold height * limit) / 4
  have tol : 0 < error := by unfold error; linarith
  refine ⟨jumpTime fast slow fold height * limit + 3 * error, by unfold error; linarith, ?_⟩
  obtain ⟨radius, size, prices⟩ := local_prices shape control units
  have factor : 0 < size * (35 + 3 * boundary + 2 * limit) := by
    have := prices.positive
    have := good.1
    positivity
  obtain ⟨cut, positive, less⟩ := exists_between (lt_min fits.1 (lt_min prices.wide (div_pos tol factor)))
  obtain ⟨left, rightIn⟩ := lt_min_iff.mp less
  obtain ⟨width, bound⟩ := lt_min_iff.mp rightIn
  have small := (lt_div_iff₀' factor).mp bound
  have port : fold + cut ∈ Ioo fold 0 := ⟨by linarith, by linarith [fits.2]⟩
  have below := (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) (Ioo_subset_Icc_self port) port.1).trans_eq shape.top
  obtain ⟨start, high, low⟩ := exists_between (max_lt_iff.mpr ⟨shape.positive, below⟩)
  have inside : start ∈ Ioo 0 height := ⟨(max_lt_iff.mp high).1, low⟩
  have ready := (max_lt_iff.mp high).2
  have limits := shallow_cluster shape control boundary
  obtain ⟨scale, _, capture⟩ := captures shape control
  have stroke := priced_strokes shape control units prices pos inside port ready width.le
  have soon := early cut ⟨positive, left.le⟩
  have regular := limits.rest_upper inside port ready soon tol
  have tiny : Tendsto (fun sample => size * height * scale * sample.delta)
      (shallow fast slow fold height lower upper boundary) (𝓝 0) := by
    simpa using (limits.delta.mono_right nhdsWithin_le_nhds).const_mul (size * height * scale)
  filter_upwards [stroke, soon, regular, capture limits, tiny.eventually_lt_const tol]
    with sample data exit rest bias negligible
  have foldCost := data.fold_cost good.1 exit
  have coefficient := mul_le_mul_of_nonneg_right small.le (sq_nonneg sample.delta)
  have lowerOrder := mul_le_mul_of_nonneg_right negligible.le (sq_nonneg sample.delta)
  rw [← data.valid.delta_cube] at bias
  have charge := mul_le_mul_of_nonneg_left bias.le (mul_pos prices.positive shape.positive).le
  rw [total]
  linarith only [rest, foldCost, coefficient, lowerOrder, charge]

end LongestPeriod.Competitor

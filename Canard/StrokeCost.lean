module

public import Canard.StrokePrice

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor
open Passage

def Sample.charge (sample : Sample) (slow : ℝ → ℝ) (level : ℝ) :=
  density slow sample.bias (sample.leftGraph level)

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary start cut radius size stop limit : ℝ} {sample : Sample}

theorem ref_integral (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : start ∈ Ioo 0 height) :
    (∫ level in start..height, refPrice fast slow fold level) + remainderTime fast slow fold height start =
      slowTime fast slow fold height := by
  have eq := reference_integral shape control (continuous_const (y := (1 : ℝ))) inside
  simp only [reference, weighted, one_mul] at eq
  have cont := clock_continuous shape control
  unfold refPrice
  rw [slowTime_eq shape control, remainderTime, eq]
  exact intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)

namespace Priced
variable (data : Priced fast slow fold height lower upper boundary start cut radius size sample)
include data

theorem reference_cont : ContinuousOn (refPrice fast slow fold) (Icc start height) := by
  have cont := reference_continuous data.shape data.control (continuous_const (y := (1 : ℝ)))
  unfold reference weighted at cont
  simp only [one_mul] at cont
  exact cont.mono fun _ mem => ⟨data.inside.1.trans_le mem.1, mem.2⟩

theorem first_cost (mem : stop ∈ Icc start (sample.leave (fold + cut))) (before : stop ≤ sample.pin height boundary) :
    (∫ level in start..stop, sample.charge slow level) ≤
      (∫ level in start..sample.pin height boundary, refPrice fast slow fold level) +
        size * height * |sample.bias| + 32 * size * cut * sample.delta ^ 2 := by
  have part : Icc start stop ⊆ Icc start (sample.leave (fold + cut)) := Icc_subset_Icc le_rfl mem.2
  have sub : Icc start stop ⊆ Icc start height := Icc_subset_Icc le_rfl (before.trans data.ordered)
  have left := ((data.valid.stroke_density data.stroke data.control).mono part).intervalIntegrable_of_Icc (μ := volume) mem.1
  have ref := (data.reference_cont.mono sub).intervalIntegrable_of_Icc (μ := volume) mem.1
  have shift := intervalIntegrable_const (μ := volume) (a := start) (b := stop) (c := size * |sample.bias|)
  have change := ((data.valid.motion_continuous data.stroke data.shape data.control).abs.mono part).intervalIntegrable_of_Icc
    (μ := volume) mem.1
  have cost := change.const_mul (8 * size * sample.delta ^ 2)
  have estimate := intervalIntegral.integral_mono_on mem.1 left ((ref.add shift).add cost)
    (fun level here => data.first_estimate (part here) (here.2.trans before))
  rw [intervalIntegral.integral_add (ref.add shift) cost, intervalIntegral.integral_add ref shift,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at estimate
  have nonneg : ∀ level ∈ Ioc start (sample.pin height boundary), 0 ≤ refPrice fast slow fold level :=
    fun _ here => inv_nonneg.mpr (middle_drift data.shape data.control
      ⟨data.inside.1.trans here.1, here.2.trans data.ordered⟩).le
  have longer := intervalIntegral.integral_mono_interval le_rfl mem.1 before
    (ae_restrict_of_forall_mem measurableSet_Ioc nonneg)
    ((data.reference_cont.mono (Icc_subset_Icc le_rfl data.ordered)).intervalIntegrable_of_Icc (μ := volume) data.fits)
  have variation := data.valid.partial_variation data.stroke data.shape data.control mem
    (cut := cut) (by linarith [data.left])
  have large := data.prices.positive
  have loss := mul_le_mul_of_nonneg_left variation (show 0 ≤ 8 * size * sample.delta ^ 2 by positivity)
  have charge := mul_le_mul_of_nonneg_right
    (show stop - start ≤ height by linarith [data.inside.1, data.ordered])
    (show 0 ≤ size * |sample.bias| by positivity)
  unfold Sample.charge
  linarith only [estimate, longer, loss, charge]

theorem last_cost (positive : 0 < limit) (early : sample.leave (fold + cut) ≤ height + sample.delta ^ 2 * limit) :
    (∫ level in min (sample.pin height boundary) (sample.leave (fold + cut))..sample.leave (fold + cut),
      sample.charge slow level) ≤ (boundary + 1 + limit) * sample.delta ^ 2 * (1 + 2 * size * cut) := by
  have order := data.stroke.early.trans (data.valid.cut_levels data.stroke).1
  have before := min_le_right (sample.pin height boundary) (sample.leave (fold + cut))
  have sub := Icc_subset_Icc (le_min data.fits order.le) (le_refl (sample.leave (fold + cut)))
  have compare := intervalIntegral.integral_mono_on before
    (((data.valid.stroke_density data.stroke data.control).mono sub).intervalIntegrable_of_Icc (μ := volume) before)
    (intervalIntegrable_const (c := 1 + 2 * size * cut)) (fun _ here => data.last_estimate (sub here))
  rw [intervalIntegral.integral_const, smul_eq_mul] at compare
  apply compare.trans
  have first := data.cut_pos
  have second := data.prices.positive
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add, add_min, le_min_iff, Sample.pin]
  have third := data.positive
  exact ⟨by linarith, le_add_of_nonneg_left (by positivity)⟩

theorem reference_tail :
    (boundary + 1) * sample.delta ^ 2 * (1 - size * cut) ≤
      ∫ level in sample.pin height boundary..height, refPrice fast slow fold level := by
  have sub := Icc_subset_Icc data.fits (le_refl height)
  have estimate := intervalIntegral.integral_mono_on data.ordered
    (intervalIntegrable_const (c := 1 - size * cut))
    ((data.reference_cont.mono sub).intervalIntegrable_of_Icc (μ := volume) data.ordered)
    (fun _ mem => data.reference_estimate (sub mem))
  rwa [intervalIntegral.integral_const, smul_eq_mul, Sample.pin, sub_sub_cancel] at estimate

theorem fold_cost (positive : 0 < limit) (early : sample.leave (fold + cut) ≤ height + sample.delta ^ 2 * limit) :
    sample.foldCost slow start (fold + cut) + remainderTime fast slow fold height start ≤
      slowTime fast slow fold height + size * height * |sample.bias| +
        (limit + size * (35 + 3 * boundary + 2 * limit) * cut) * sample.delta ^ 2 := by
  have order := data.stroke.early.trans (data.valid.cut_levels data.stroke).1
  have low := le_min data.fits order.le
  have high := min_le_right (sample.pin height boundary) (sample.leave (fold + cut))
  have cont : ContinuousOn (sample.charge slow) (Icc start (sample.leave (fold + cut))) :=
    data.valid.stroke_density data.stroke data.control
  have actual := intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc le_rfl high)).intervalIntegrable_of_Icc (μ := volume) low)
    ((cont.mono (Icc_subset_Icc low le_rfl)).intervalIntegrable_of_Icc high)
  have ref := intervalIntegral.integral_add_adjacent_intervals
    ((data.reference_cont.mono (Icc_subset_Icc le_rfl data.ordered)).intervalIntegrable_of_Icc (μ := volume) data.fits)
    ((data.reference_cont.mono (Icc_subset_Icc data.fits le_rfl)).intervalIntegrable_of_Icc data.ordered)
  change (∫ level in start..sample.leave (fold + cut), sample.charge slow level) + _ ≤ _
  linarith only [actual, ref, ref_integral data.shape data.control data.inside, data.first_cost ⟨low, high⟩ (min_le_left ..),
    data.last_cost positive early, data.reference_tail]

end Priced
end LongestPeriod.Competitor

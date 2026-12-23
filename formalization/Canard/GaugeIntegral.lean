module

public import Canard.GaugeCharge

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth eta size side start stop : ℝ}

theorem StripData.sqrt_bound (strip : StripData fast slow fold eta delta bias cap) (high : stop ≤ cap) :
    delta * √stop ≤ √eta := by
  rw [← strip.depth, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq strip.pos.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt high) strip.pos.le

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include test shape control

theorem dust_integral (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap)
    (wing : ∀ point ∈ Icc start stop, SameWing side (trail path) point) :
    |∫ point in start..stop, dust side (trail path) point| ≤ 72 * size * √eta + 144 := by
  have sub := Icc_subset_Icc (zero_le_one.trans big) high
  have cont := dust_continuous (pos := trail path) (test.arc.depth_continuous.mono sub) big wing
  have regular := (test.arc.pace_continuous test.strip.box shape control).mono sub
  have thin : ContinuousOn (fun point => thinWeight point * |pace fast slow fold delta bias path point|)
      (Icc start stop) := (thin_cont big).mul regular.abs
  have left := ((root_cont big).intervalIntegrable_of_Icc (μ := volume) order).const_mul (36 * size * delta)
  have right := (thin.intervalIntegrable_of_Icc (μ := volume) order).const_mul (3 : ℝ)
  apply (intervalIntegral.abs_integral_le_integral_abs order).trans
  apply (intervalIntegral.integral_mono_on order (cont.abs.intervalIntegrable_of_Icc order) (left.add right)
    (fun _ mem => test.dust_bound (sub mem) (big.trans mem.1) (wing _ mem))).trans
  rw [intervalIntegral.integral_add left right, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have pos := test.size_pos
  have width := test.strip.pos
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (root_integral big order) (by positivity : 0 ≤ 36 * size * delta)).trans
    rw [show 36 * size * delta * (2 * √stop) = 72 * size * (delta * √stop) by ring]
    exact mul_le_mul_of_nonneg_left (test.strip.sqrt_bound high) (by positivity)
  exact (mul_le_mul_of_nonneg_left (test.arc.trail_weighted test.strip.box shape control big order high)
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)

theorem swing_integral (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap)
    (wing : ∀ point ∈ Icc start stop, SameWing side (trail path) point) :
    |(∫ point in start..stop, swing side (trail path) (pace fast slow fold delta bias path) point) +
      Real.log √stop - Real.log √start| ≤ 72 * size * √eta + 180 := by
  have sub := Icc_subset_Icc (zero_le_one.trans big) high
  have smooth : ContinuousOn (trail path) (Icc start stop) := test.arc.depth_continuous.mono sub
  have regular := (test.arc.pace_continuous test.strip.box shape control).mono sub
  have left := (swing_continuous smooth regular big wing).intervalIntegrable_of_Icc (μ := volume) order
  have right := (dust_continuous smooth big wing).intervalIntegrable_of_Icc (μ := volume) order
  have prim : ∀ point ∈ uIcc start stop, HasDerivAt (depthGauge side (trail path))
      (swing side (trail path) (pace fast slow fold delta bias path) point + dust side (trail path) point) point := by
    rw [uIcc_of_le order]
    intro point mem
    exact (wing _ mem).gauge_diff (zero_lt_one.trans_le (big.trans mem.1)) (test.arc.trail_diff (sub mem))
  have sum := intervalIntegral.integral_eq_sub_of_hasDerivAt prim (left.add right)
  rw [intervalIntegral.integral_add left right] at sum
  have first := abs_le.mp ((wing _ (left_mem_Icc.mpr order)).endpoint (zero_lt_one.trans_le big)
    (test.arc.trail_bound big (order.trans high)))
  have last := abs_le.mp ((wing _ (right_mem_Icc.mpr order)).endpoint (zero_lt_one.trans_le (big.trans order))
    (test.arc.trail_bound (big.trans order) high))
  have fee := abs_le.mp (test.dust_integral shape control big order high wing)
  exact abs_le.mpr (by constructor <;> linarith only [first, last, fee, sum])

end GaugeControl
end LongestPeriod.Passage

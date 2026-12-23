module

public import Canard.GaugeControl

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {fold delta bias cap base depth top eta size side : ℝ}

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
include test

theorem size_pos : 0 < size := zero_lt_one.trans_le test.large

theorem trail_sq (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) :
    trail path depth ^ 2 ≤ 36 * top := by
  have bound := pow_le_pow_left₀ (abs_nonneg _) (test.arc.trail_size mem big high) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (zero_le_one.trans big)] at bound
  norm_num at bound
  exact bound

theorem pace_bound (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) :
    |pace fast slow fold delta bias path depth| ≤ 80 * top := by
  have pos := zero_lt_one.trans_le big
  have curve := test.strip.box.curve _ ((test.arc.above depth mem).trans (wall_mono mem.2))
  have bound : |phi fast fold (delta * trail path depth)| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by norm_num) curve.1, curve.2.trans (by norm_num)⟩
  have drift := test.arc.drift_bounds test.strip.box mem
  rw [pace, abs_div, abs_of_pos (test.arc.drift_pos test.strip.box mem),
    div_le_iff₀ (test.arc.drift_pos test.strip.box mem), lag, balance]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg mem.1, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (add_le_add high (mul_le_mul (test.trail_sq mem big high) bound (abs_nonneg _) (by positivity))).trans
  nlinarith only [pos, drift.1]

theorem rate_bound (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) :
    |responseRate fast slow fold delta bias path depth - trail path depth| ≤ 24 * size * delta * top := by
  have pos := test.strip.pos
  have large := test.size_pos
  have nonneg := zero_le_one.trans big
  have drift := test.arc.drift_pos test.strip.box mem
  have lower := (test.arc.drift_bounds test.strip.box mem).1
  obtain ⟨_, curve, slowRate⟩ := test.uniform depth mem top big high
  have diff : |bend fast fold (fold + delta * trail path depth) - driftAt slow fold delta bias path depth| ≤
      2 * (size * delta * √top) := by
    rw [← sub_sub_sub_cancel_right _ _ 1, two_mul]
    exact (abs_sub _ _).trans (add_le_add curve slowRate)
  rw [show responseRate fast slow fold delta bias path depth - trail path depth =
    trail path depth * (bend fast fold (fold + delta * trail path depth) - driftAt slow fold delta bias path depth) /
      driftAt slow fold delta bias path depth by unfold responseRate trail; field_simp,
    abs_div, abs_of_pos drift, div_le_iff₀ drift, abs_mul]
  apply (mul_le_mul (test.arc.trail_size mem big high) diff (abs_nonneg _) (by positivity)).trans
  rw [show 6 * √top * (2 * (size * delta * √top)) = 24 * size * delta * top * (1 / 2) by
    linear_combination 12 * size * delta * Real.sq_sqrt nonneg]
  exact mul_le_mul_of_nonneg_left lower (by positivity)

theorem energy_identity (mem : depth ∈ Icc 0 cap) :
    trail path depth ^ 2 - 2 * depth = trail path depth ^ 2 * (1 - 2 * phi fast fold (delta * trail path depth)) -
      2 * pace fast slow fold delta bias path depth * driftAt slow fold delta bias path depth := by
  have drift := test.arc.drift_pos test.strip.box mem
  unfold pace lag balance
  field_simp
  ring

theorem curve_fee (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) :
    |trail path depth ^ 2 * (1 - 2 * phi fast fold (delta * trail path depth))| ≤
      36 * top * (size * delta * √top) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (test.trail_sq mem big high) (test.uniform depth mem top big high).1 (abs_nonneg _)
    (mul_nonneg (by norm_num) (zero_le_one.trans big))

theorem energy_gap (mem : depth ∈ Icc 0 cap) (big : 1 ≤ depth) :
    |trail path depth ^ 2 - 2 * depth| ≤ 36 * depth * (size * delta * √depth) +
      3 * |pace fast slow fold delta bias path depth| := by
  have drift := test.arc.drift_pos test.strip.box mem
  rw [test.energy_identity mem]
  apply (abs_sub _ _).trans
  apply add_le_add (test.curve_fee mem big le_rfl)
  rw [abs_mul, abs_mul, abs_of_pos drift, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (test.arc.drift_bounds test.strip.box mem).2
    (mul_nonneg (by norm_num) (abs_nonneg _))).trans_eq (by ring)

theorem scaled_gap (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) :
    |trail path depth ^ 2 - 2 * depth + 2 * pace fast slow fold delta bias path depth| ≤
      196 * top * (size * delta * √top) := by
  rw [test.energy_identity mem, sub_add, ← mul_sub_one]
  apply (abs_sub _ _).trans
  rw [abs_mul (2 * _), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have bound := mul_le_mul (mul_le_mul_of_nonneg_left (test.pace_bound mem big high) (by norm_num : (0 : ℝ) ≤ 2))
    (test.uniform depth mem top big high).2.2 (abs_nonneg _) (by have := zero_lt_one.trans_le big; positivity)
  exact (add_le_add (test.curve_fee mem big high) bound).trans_eq (by ring)

end GaugeControl
end LongestPeriod.Passage

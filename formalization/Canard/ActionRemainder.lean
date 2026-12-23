module

public import Canard.GaugeIntegral
public import Canard.ActionCoordinate

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow path func : ℝ → ℝ} {fold height lower upper delta bias cap base depth eta size start stop : ℝ}

theorem abs_uniform_integral (order : start ≤ stop) (bound : ∀ point ∈ Icc start stop, |func point| ≤ size) :
    |∫ point in start..stop, func point| ≤ size * (stop - start) := by
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (f := func) (a := start) (b := stop) (C := size)
    (fun _ mem => by rw [Real.norm_eq_abs]; exact bound _ (uIcc_subset_Icc (left_mem_Icc.mpr order)
      (right_mem_Icc.mpr order) (uIoc_subset_uIcc mem)))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr order)] at estimate

theorem rim_integral (side : ℝ) (nonneg : 0 ≤ start) (order : start ≤ stop) :
    (∫ point in start..stop, rim side point) = side * action stop - side * action start := by
  have cont : Continuous (fun arg => side * action arg) := continuous_const.mul (continuous_const.mul depthPower_cont)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le order cont.continuousOn _
    ((rim_continuous side).intervalIntegrable _ _)
  exact fun _ mem => (action_diff (nonneg.trans_lt mem.1)).const_mul side

theorem Crossing.left_wing (arc : Crossing fast slow fold delta bias cap base path) (mem : depth ∈ Icc 0 base) :
    SameWing (-1) (trail path) depth := Or.inr ⟨arc.nonpositive _ mem, rfl⟩

theorem Crossing.middle_wing (arc : Crossing fast slow fold delta bias cap base path) (mem : depth ∈ Icc base cap) :
    SameWing 1 (trail path) depth := by
  refine Or.inl ⟨?_, rfl⟩
  rcases mem.1.eq_or_lt with rfl | late
  · exact arc.initial.ge
  exact (arc.positive _ ⟨arc.whereAt.1.trans mem.1, mem.2⟩ late).le

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include test shape control

theorem left_charge (big : 1 ≤ stop) (early : stop ≤ base) :
    |(∫ point in (1 : ℝ)..stop, trail path point) + action stop - action 1 -
      (∫ point in (1 : ℝ)..stop, swing (-1) (trail path) (pace fast slow fold delta bias path) point)| ≤
      196 * size * delta * stop ^ 2 := by
  have sub := Icc_subset_Icc zero_le_one (early.trans test.arc.whereAt.2)
  have wing := fun point (mem : point ∈ Icc 1 stop) => test.arc.left_wing (Icc_subset_Icc zero_le_one early mem)
  have cont : ContinuousOn (trail path) (Icc 1 stop) := test.arc.depth_continuous.mono sub
  have reg := (test.arc.pace_continuous test.strip.box shape control).mono sub
  have fee := swing_continuous cont reg le_rfl wing
  have pos := test.size_pos
  have width := test.strip.pos
  have large := zero_lt_one.trans_le big
  have integral := abs_uniform_integral (func := fun depth => trail path depth - rim (-1) depth -
    swing (-1) (trail path) (pace fast slow fold delta bias path) depth) big
    (size := 196 * size * delta * stop) (fun _ mem => (test.swing_bound (sub mem) mem.1 (wing _ mem)).trans
      (mul_le_mul_of_nonneg_left mem.2 (by positivity)))
  have first := cont.intervalIntegrable_of_Icc (μ := volume) big
  have second := (rim_continuous (-1)).intervalIntegrable (μ := volume) 1 stop
  rw [intervalIntegral.integral_sub (first.sub second) (fee.intervalIntegrable_of_Icc big),
    intervalIntegral.integral_sub first second, rim_integral _ zero_le_one big,
    show -1 * action stop - -1 * action 1 = -action stop + action 1 by ring, sub_add_eq_sub_sub, sub_neg_eq_add] at integral
  exact integral.trans ((mul_le_mul_of_nonneg_left (sub_le_self stop zero_le_one)
    (by positivity : 0 ≤ 196 * size * delta * stop)).trans_eq (by ring))

theorem left_remainder (big : 1 ≤ stop) (early : stop ≤ base) :
    |(∫ point in (0 : ℝ)..stop, trail path point) + action stop + Real.log √stop| ≤
      196 * size * delta * stop ^ 2 + 72 * size * √eta + 188 := by
  have cont : ContinuousOn (trail path) (Icc 0 cap) := test.arc.depth_continuous
  have high := (early.trans test.arc.whereAt.2)
  have small := abs_uniform_integral (func := trail path) (size := 6) zero_le_one fun _ mem => by
    simpa using test.arc.trail_size (Icc_subset_Icc_right (big.trans high) mem) le_rfl mem.2
  have wing := fun point (mem : point ∈ Icc 1 stop) => test.arc.left_wing (Icc_subset_Icc zero_le_one early mem)
  have correction := test.swing_integral shape control le_rfl big high wing
  rw [Real.sqrt_one, Real.log_one, sub_zero] at correction
  have first : |action 1| ≤ 2 := by
    rw [abs_of_pos (action_pos zero_lt_one), action, kappa, depthPower, Real.sqrt_one]
    linarith [show √(2 : ℝ) ≤ 2 by rw [Real.sqrt_le_iff]; norm_num]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc_right (big.trans high))).intervalIntegrable_of_Icc zero_le_one)
    ((cont.mono (Icc_subset_Icc zero_le_one high)).intervalIntegrable_of_Icc big)]
  have charge := abs_le.mp (test.left_charge shape control big early)
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp small, abs_le.mp first, abs_le.mp correction, charge])

theorem response_remainder (big : 1 ≤ base) :
    |(∫ point in (0 : ℝ)..base, responseRate fast slow fold delta bias path point) + action base + Real.log √base| ≤
      220 * size * delta * base ^ 2 + 72 * size * √eta + 188 := by
  have sub : Icc 0 base ⊆ Icc 0 cap := Icc_subset_Icc_right test.arc.whereAt.2
  have cont : ContinuousOn (trail path) (Icc 0 base) := test.arc.depth_continuous.mono sub
  have reg := (test.arc.response_continuous test.strip.box shape control).mono sub
  have nonneg := test.arc.whereAt.1
  have estimate := abs_uniform_integral nonneg fun _ mem => test.rate_bound (sub mem) big mem.2
  rw [intervalIntegral.integral_sub (reg.intervalIntegrable_of_Icc nonneg) (cont.intervalIntegrable_of_Icc nonneg),
    sub_zero] at estimate
  have rest := test.left_remainder shape control big le_rfl
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp estimate, abs_le.mp rest])

end GaugeControl
end LongestPeriod.Passage

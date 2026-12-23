module

public import Canard.DepthSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow path rate weight : ℝ → ℝ} {fold height lower upper delta bias cap base start stop bound : ℝ}

theorem one_change_bound (order : start ≤ stop) (regular : ContinuousOn rate (Icc start stop))
    (cont : ContinuousOn weight (Icc start stop))
    (signs : ∀ first ∈ Icc start stop, ∀ last ∈ Icc start stop, first ≤ last →
      (0 ≤ rate first → 0 ≤ rate last) ∧ (rate last ≤ 0 → rate first ≤ 0))
    (cost : ∀ first ∈ Icc start stop, ∀ last ∈ Icc start stop, first ≤ last →
      |∫ time in first..last, weight time * rate time| ≤ bound) :
    (∫ time in start..stop, weight time * |rate time|) ≤ 2 * bound := by
  have one := left_mem_Icc.mpr order
  have two := right_mem_Icc.mpr order
  have cheap {first last : ℝ} (left : first ∈ Icc start stop) (right : last ∈ Icc start stop)
      (le : first ≤ last) (side : (∀ point ∈ Icc first last, rate point ≤ 0) ∨
        (∀ point ∈ Icc first last, 0 ≤ rate point)) : (∫ time in first..last, weight time * |rate time|) ≤ bound := by
    have fee := cost first left last right le
    rcases side with negative | positive
    · apply le_trans _ (neg_le_abs _ |>.trans fee)
      rw [← intervalIntegral.integral_neg]
      exact le_of_eq (intervalIntegral.integral_congr fun point mem => by
        rw [uIcc_of_le le] at mem
        rw [abs_of_nonpos (negative point mem), mul_neg])
    apply le_trans _ (abs_le.mp fee).2
    exact le_of_eq (intervalIntegral.integral_congr fun point mem => by
      rw [uIcc_of_le le] at mem
      rw [abs_of_nonneg (positive point mem)])
  have nonneg := (abs_nonneg _).trans (cost start one stop two order)
  rcases le_total 0 (rate start) with positive | negative
  · exact (cheap one two order (Or.inr fun _ mem => (signs _ one _ mem mem.1).1 positive)).trans (by linarith)
  rcases le_total (rate stop) 0 with before | after
  · exact (cheap one two order (Or.inl fun _ mem => (signs _ mem _ two mem.2).2 before)).trans (by linarith)
  obtain ⟨turn, mem, zero⟩ := intermediate_value_Icc order regular (show (0 : ℝ) ∈ Icc (rate start) (rate stop) from
    ⟨negative, after⟩)
  have sub : Icc start turn ⊆ Icc start stop := Icc_subset_Icc_right mem.2
  have rest : Icc turn stop ⊆ Icc start stop := Icc_subset_Icc_left mem.1
  have all : ContinuousOn (fun point => weight point * |rate point|) (Icc start stop) := cont.mul regular.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals ((all.mono sub).intervalIntegrable_of_Icc mem.1)
    ((all.mono rest).intervalIntegrable_of_Icc mem.2), two_mul]
  exact add_le_add (cheap one mem mem.1 (Or.inl fun _ here => (signs _ (sub here) _ mem here.2).2 zero.le))
    (cheap mem two mem.2 (Or.inr fun _ here => (signs _ mem _ (rest here) here.1).1 zero.ge))

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include arc

theorem trail_bound {depth : ℝ} (big : 1 ≤ depth) (high : depth ≤ cap) : |trail path depth| ≤ 6 * √depth :=
  (arc.above _ ⟨zero_le_one.trans big, high⟩).trans (wall_ratio big)

include box shape control

theorem trail_variation (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap) :
    (∫ depth in start..stop, |pace fast slow fold delta bias path depth|) ≤ 24 * √stop := by
  have sub := Icc_subset_Icc (zero_le_one.trans big) high
  have cont := (arc.pace_continuous box shape control).mono sub
  have bound := one_change_bound (weight := fun _ => 1) (bound := 12 * √stop) order cont continuousOn_const
    (fun _ first _ last le => arc.pace_sign box shape control (sub first) (sub last) le)
  simp only [one_mul, show (2 : ℝ) * (12 * √stop) = 24 * √stop by ring] at bound
  apply bound
  intro first left last right le
  have part := Icc_subset_Icc left.1 right.2
  have derivs : ∀ point ∈ uIcc first last, HasDerivAt (trail path) (pace fast slow fold delta bias path point) point := by
    rw [uIcc_of_le le]
    exact fun _ mem => arc.trail_diff (sub (part mem))
  have size (point : ℝ) (mem : point ∈ Icc start stop) : |trail path point| ≤ 6 * √stop :=
    (arc.trail_bound (big.trans mem.1) (mem.2.trans high)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mem.2) (by norm_num))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivs ((cont.mono part).intervalIntegrable_of_Icc le)]
  exact (abs_sub _ _).trans (by linarith only [size last right, size first left])

end Crossing
end LongestPeriod.Passage

module

public import Canard.TurnPayment

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Central

def halfPath (first last : ℝ → ℝ) (point : ℝ) := (first point + last point) / 2

def avgCost (low bound : ℝ) := (1 / low + bound / low ^ 2) / 4

variable {fast slow first last : ℝ → ℝ} {eps bias target cap low high point bound radius : ℝ}

theorem half_inside {one two : ℝ} (left : one ∈ Icc low high) (right : two ∈ Icc low high) :
    (one + two) / 2 ∈ Icc low high :=
  ⟨by linarith [left.1, right.1], by linarith [left.2, right.2]⟩

theorem quotient_gap {one two source other : ℝ} (pos : 0 < low) (left : low ≤ one) (right : low ≤ two)
    (small : |other| ≤ bound) (close : |one - two| ≤ radius) (tiny : |source - other| ≤ radius) :
    |source / one - other / two| ≤ (1 / low + bound / low ^ 2) * radius := by
  have nonneg := (abs_nonneg _).trans small
  apply (abs_sub_le _ (other / one) _).trans
  rw [← sub_div, abs_div, abs_of_pos (pos.trans_le left), add_mul, one_div, inv_mul_eq_div]
  exact add_le_add (div_le_div₀ ((abs_nonneg _).trans tiny) tiny pos left)
    ((reciprocal_bound pos left right small).trans (mul_le_mul_of_nonneg_left close (by positivity)))

namespace Segment
variable (one : Segment fast slow eps bias cap low high first)
  (two : Segment fast slow eps target cap low high last)
include one two

theorem half_residual (positive : 0 < eps) (pos : 0 < low) (mem : point ∈ Icc (-cap) cap) :
    residual fast slow eps ((bias + target) / 2) (halfPath first last) point =
      (first point - last point) * ((bias - slow point) / first point - (target - slow point) / last point) / 4 := by
  have left := pos.trans_le (one.bounded mem).1
  have right := pos.trans_le (two.bounded mem).1
  have rate := (((one.equation _ mem).fun_add (two.equation _ mem)).div_const 2).deriv
  rw [residual, show deriv (halfPath first last) point = _ from rate]
  unfold halfPath vector
  field_simp
  ring

theorem average (band : Band slow cap low high) (positive : 0 < eps)
    (small : ∀ point ∈ Icc (-cap) cap, |target - slow point| ≤ bound)
    (close : ∀ point ∈ Icc (-cap) cap, |first point - last point| ≤ radius) (tiny : |bias - target| ≤ radius) :
    Approximation fast slow eps ((bias + target) / 2) cap low high (avgCost low bound * radius ^ 2)
      (halfPath first last) := by
  have diff : ContinuousOn (fun point => (bias - slow point) / first point - (target - slow point) / last point)
      (Icc (-cap) cap) :=
    ((continuousOn_const.sub band.smooth.continuousOn).div₀ one.continuous
      (fun _ mem => (band.positive.trans_le (one.bounded mem).1).ne')).sub
    ((continuousOn_const.sub band.smooth.continuousOn).div₀ two.continuous
      (fun _ mem => (band.positive.trans_le (two.bounded mem).1).ne'))
  refine ⟨fun _ mem => half_inside (one.bounded mem) (two.bounded mem), fun _ mem =>
    (((one.equation _ mem).fun_add (two.equation _ mem)).div_const 2).differentiableAt,
    (((one.continuous.sub two.continuous).mul diff).div_const 4).congr
      (fun _ mem => one.half_residual two positive band.positive mem), ?_⟩
  intro point mem
  have near := quotient_gap band.positive (one.bounded mem).1 (two.bounded mem).1 (small point mem)
    (close point mem) (source := bias - slow point) (by rwa [sub_sub_sub_cancel_right])
  rw [one.half_residual two positive band.positive mem, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul (close point mem) near (abs_nonneg _)
    ((abs_nonneg _).trans tiny)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by unfold avgCost; ring)

end Segment

theorem reciprocal_half {one two center span : ℝ} (pos : 0 < low) (left : low ≤ one) (right : low ≤ two)
    (base : low ≤ center) (close : |one - two| ≤ radius) (near : |center - (one + two) / 2| ≤ span) :
    |(1 / one - 1 / center) + (1 / two - 1 / center)| ≤
      1 / (2 * low ^ 3) * radius ^ 2 + 2 / low ^ 2 * span := by
  have middle : low ≤ (one + two) / 2 := by linarith
  have rightPos := pos.trans_le right
  have leftPos := pos.trans_le left
  have gap := reciprocal_bound pos middle base (by norm_num : |(2 : ℝ)| ≤ 2)
  rw [abs_sub_comm center] at near
  have eq : (1 / one - 1 / center) + (1 / two - 1 / center) =
      (one - two) ^ 2 / (one * two * (one + two)) + (2 / ((one + two) / 2) - 2 / center) := by
    have sum := add_pos leftPos rightPos
    field_simp
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (gap.trans (mul_le_mul_of_nonneg_left near (by positivity)))
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div, ← sq_abs]
  apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) close _) (by positivity)
  rw [show 2 * low ^ 3 = low * low * (low + low) by ring]
  gcongr

end LongestPeriod.Central

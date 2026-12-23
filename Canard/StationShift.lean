module

public import Canard.StationBounds

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod
open Passage Passage.BentProbe

variable {curve speed path : ℝ → ℝ} {cut root level lo hi small large eps bias entry length : ℝ}
  {station : Branch.Station curve speed cut root level} {start stop clock radius : ℝ}

theorem scalar_first_error {func rate : ℝ → ℝ} {slope error : ℝ}
    (diff : ∀ time ∈ uIcc start stop, HasDerivAt func (rate time) time)
    (bounded : ∀ time ∈ uIcc start stop, |rate time - slope| ≤ error) :
    |func stop - func start - slope * (stop - start)| ≤ error * |stop - start| := by
  have ready (time : ℝ) (mem : time ∈ uIcc start stop) :
      HasDerivAt (fun arg => func arg - slope * arg) (rate time - slope) time := by
    simpa only [mul_one] using (diff time mem).fun_sub ((hasDerivAt_id' time).const_mul slope)
  have result := (convex_uIcc start stop).norm_image_sub_le_of_norm_deriv_le
    (fun _ mem => (ready _ mem).differentiableAt) (C := error)
    (fun time mem => by rw [(ready time mem).deriv, Real.norm_eq_abs]; exact bounded _ mem)
    left_mem_uIcc right_mem_uIcc
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_sub_comm, ← mul_sub] at result

namespace Branch

theorem Box.curve_lip (box : Box curve speed lo hi small large) {first last : ℝ} (one : first ∈ Icc lo hi)
    (two : last ∈ Icc lo hi) : |curve last - curve first| ≤ large * |last - first| := by
  apply (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le (fun point _ => box.toStrip.diff point) _ one two
  intro point mem
  rw [Real.norm_eq_abs, abs_of_pos (box.rises point mem)]
  exact (box.slopes _ mem).2

theorem Station.span_nonneg (station : Station curve speed cut root level) : 0 ≤ station.span :=
  sub_nonneg.mpr (station.box.toStrip.mono (left_mem_Icc.mpr station.box.order.le)
    (right_mem_Icc.mpr station.box.order.le) station.box.order).le

def Station.travelCost (station : Station curve speed cut root level) :=
  station.large * (station.span / station.small + 1) + 2

theorem Station.travel_pos (station : Station curve speed cut root level) : 0 < station.travelCost := by
  have first := station.box.positive
  have last := station.box.large_pos
  have span := station.span_nonneg
  unfold travelCost
  positivity

theorem Track.shift_error (track : Track curve speed eps bias entry station.length station.lo station.hi path)
    (pos : 0 < eps) (short : eps ≤ 1) (tiny : |bias| ≤ station.small)
    (left : start ∈ Icc 0 station.length) (right : stop ∈ Icc 0 station.length)
    {point target : ℝ} (inside : point ∈ Icc station.lo station.hi) (distance : |path start - point| ≤ radius)
    (height : |(entry - start) - target| ≤ radius) (move : |stop - start| ≤ radius) :
    |potential speed cut bias (path stop) - potential speed cut bias (path start) -
      (curve point - target) / eps * (stop - start)| ≤ station.travelCost * (radius / eps) ^ 2 := by
  have good := (abs_nonneg _).trans move
  have span := div_nonneg station.span_nonneg station.box.positive.le
  have high := station.box.large_pos
  have bigger : radius ≤ radius / eps := (le_div_iff₀ pos).mpr (mul_le_of_le_one_right good short)
  have sub := uIcc_subset_Icc left right
  have result := scalar_first_error (start := start) (stop := stop) (slope := (curve point - target) / eps)
    (error := station.travelCost * (radius / eps) / eps)
    (fun time mem => track.potential_rate station.box tiny (sub mem) cut)
  refine (result ?_).trans ?_
  · intro time mem
    have here := sub mem
    have near := (abs_sub_left_of_mem_uIcc mem).trans move
    have length : |path time - point| ≤ (station.span / station.small + 1) * (radius / eps) := by
      apply (abs_sub_le _ (path start) _).trans
      rw [add_mul, one_mul]
      refine add_le_add ((track.travel station.box pos tiny left here).trans ?_) (distance.trans bigger)
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left near span) pos.le
    have change : |(entry - time) - target| ≤ 2 * (radius / eps) := by
      apply (abs_sub_le _ (entry - start) _).trans
      rw [sub_sub_sub_cancel_left, abs_sub_comm, two_mul]
      exact add_le_add (near.trans bigger) (height.trans bigger)
    rw [slope, gap, ← sub_div, abs_div, abs_of_pos pos, sub_sub_sub_comm]
    apply div_le_div_of_nonneg_right _ pos.le
    rw [Station.travelCost, add_mul, mul_assoc]
    exact (abs_sub _ _).trans (add_le_add ((station.box.curve_lip inside (track.bounded here)).trans
      (mul_le_mul_of_nonneg_left length high.le)) change)
  · rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc, sq]
    have nonneg := station.travel_pos
    gcongr

end Branch
end LongestPeriod

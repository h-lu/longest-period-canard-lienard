module

public import Canard.CentralAverage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Central

variable {fast slow path approx first last : ℝ → ℝ}
  {eps bias target cap low high point error edge scale left right radius span : ℝ}

def edgeGap (cap : ℝ) (path approx : ℝ → ℝ) :=
  |path (-cap) - approx (-cap)| + |path cap - approx cap|

theorem wing_edge {side : ℝ} (unit : |side| = 1) (cap : ℝ) (path approx : ℝ → ℝ) :
    |wing path side cap - wing approx side cap| ≤ edgeGap cap path approx := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp unit with rfl | rfl
  · rw [wing, wing, one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)
  rw [wing, wing, neg_one_mul]; exact le_add_of_nonneg_right (abs_nonneg _)

namespace Segment
variable (actual : Segment fast slow eps bias cap low high path)
  (test : Approximation fast slow eps target cap low high error approx)
  (band : Band slow cap low high) (positive : 0 < eps) (tiny : |bias| ≤ scale * eps)
include actual test band positive tiny

theorem defect_bias (long : √eps ≤ cap) :
    |bias - target| ≤ error + cost eps cap low high scale * edgeGap cap path approx := by
  obtain ⟨sign, direction, eq⟩ := choose_sign (bias - target)
  rw [← eq]
  by_contra! margin
  have inward {side : ℝ} (unit : |side| = 1) :
      sign * signedGap eps side (wing path side) (wing approx side) 0 < 0 := by
    apply (actual.wing_graph unit).sign_of_margin (test.trial unit band.positive positive) band unit positive tiny
      long (error := error) (fun _ mem => test.accuracy _ (wing_mem unit mem)) direction
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (wing_edge unit _ _ _)
      (band.cost_pos positive scale).le) _).trans_lt margin
  have first := inward (side := -1) (by norm_num)
  have last := inward abs_one
  simp only [signedGap, wing, mul_zero] at first last
  linarith only [first, last]

theorem defect_position (mem : point ∈ Icc (-cap) cap) : |path point - approx point| ≤
    comparisonBound eps cap low high scale ((|bias - target| + error) / eps) (edgeGap cap path approx) := by
  have compare {side time : ℝ} (unit : |side| = 1) (inside : time ∈ Icc 0 cap) :
      |wing path side time - wing approx side time| ≤
        comparisonBound eps cap low high scale ((|bias - target| + error) / eps) (edgeGap cap path approx) := by
    have trial := test.trial unit band.positive positive
    refine (((actual.wing_graph unit).restrict inside.1).estimate (trial.restrict inside.1) band unit positive tiny
      inside (error := (|bias - target| + error) / eps) ?_).trans ?_
    · intro time here
      rw [mul_div_cancel₀ _ positive.ne']
      exact (abs_add_le _ _).trans (add_le_add le_rfl (test.accuracy _ (wing_mem unit (Icc_subset_Icc_left inside.1 here))))
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (wing_edge unit _ _ _)
        (show 0 ≤ amplitude cap low scale from (Real.exp_pos _).le)) _
  rcases le_total point 0 with neg | pos
  · simpa only [wing, neg_one_mul, neg_neg] using compare (side := -1) (by norm_num)
      (show -point ∈ Icc 0 cap from ⟨neg_nonneg.mpr neg, neg_le.mp mem.1⟩)
  simpa only [wing, one_mul] using compare abs_one (show point ∈ Icc 0 cap from ⟨pos, mem.2⟩)

omit test positive tiny in
theorem average_payment (one : Segment fast slow eps left cap low high first)
    (two : Segment fast slow eps right cap low high last)
    (close : ∀ point ∈ Icc (-cap) cap, |first point - last point| ≤ radius)
    (near : ∀ point ∈ Icc (-cap) cap, |path point - halfPath first last point| ≤ span) :
    |Passage.secondStep (slowIntegral (fun _ => 1) cap path) (slowIntegral (fun _ => 1) cap first)
      (slowIntegral (fun _ => 1) cap last)| ≤
      (1 / (2 * low ^ 3) * radius ^ 2 + 2 / low ^ 2 * span) * (cap - -cap) := by
  have cont {bias : ℝ} {path : ℝ → ℝ} (segment : Segment fast slow eps bias cap low high path) :
      ContinuousOn (fun point => 1 / path point) (Icc (-cap) cap) :=
    continuousOn_const.div₀ segment.continuous fun _ mem => (band.positive.trans_le (segment.bounded mem).1).ne'
  have integral := integral_pair_error (neg_le_self band.length.le) (cont one) (cont two) (cont actual) (cont actual)
    (fun _ mem => reciprocal_half band.positive (one.bounded mem).1 (two.bounded mem).1
      (actual.bounded mem).1 (close _ mem) (near _ mem))
  rw [← Stencil.total_centered, slowIntegral, slowIntegral, slowIntegral]
  exact integral

end Segment
end LongestPeriod.Central

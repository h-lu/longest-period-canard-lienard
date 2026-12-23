module

public import Canard.StationPayment

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {first last start stop step : Index → ℝ} {gain : ℝ}

theorem Drift.congr (change : Drift along step first last gain) (one : first =ᶠ[along] start)
    (two : last =ᶠ[along] stop) : Drift along step start stop gain := by
  exact Tendsto.congr' ((one.and two).mono fun _ here => by rw [here.1, here.2]) change

namespace Central

variable {fast slow path other weight : ℝ → ℝ} {cap low high scale eps bias target size : ℝ}

theorem Segment.comparison (one : Segment fast slow eps bias cap low high path)
    (two : Segment fast slow eps target cap low high other) (band : Band slow cap low high)
    (pos : 0 < eps) (tiny : |bias| ≤ scale * eps) {point : ℝ} (mem : point ∈ Icc (-cap) cap) :
    |path point - other point| ≤ comparisonBound eps cap low high scale (|bias - target| / eps)
      (|path (-cap) - other (-cap)| + |path cap - other cap|) := by
  have compare {side time : ℝ} (unit : |side| = 1) (inside : time ∈ Icc 0 cap)
      (bound : |path (side * cap) - other (side * cap)| ≤ |path (-cap) - other (-cap)| + |path cap - other cap|) :=
    ((one.wing_graph unit).difference (two.wing_graph unit) band unit pos tiny inside).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left bound (show 0 ≤ amplitude cap low scale from (Real.exp_pos _).le)) _)
  rcases le_total point 0 with neg | positive
  · simpa only [wing, neg_one_mul, neg_neg, comparisonBound] using compare (side := -1) (by norm_num)
      (show -point ∈ Icc 0 cap from ⟨neg_nonneg.mpr neg, neg_le.mp mem.1⟩)
      (by rw [neg_one_mul]; exact le_add_of_nonneg_right (abs_nonneg _))
  simpa only [wing, one_mul, comparisonBound] using compare abs_one (show point ∈ Icc 0 cap from ⟨positive, mem.2⟩)
    (by rw [one_mul]; exact le_add_of_nonneg_left (abs_nonneg _))

theorem Segment.payment (one : Segment fast slow eps bias cap low high path)
    (two : Segment fast slow eps target cap low high other) (band : Band slow cap low high)
    (pos : 0 < eps) (tiny : |bias| ≤ scale * eps) (cont : ContinuousOn weight (Icc (-cap) cap))
    (bound : ∀ point ∈ Icc (-cap) cap, |weight point| ≤ size) :
    |slowIntegral weight cap path - slowIntegral weight cap other| ≤ size / low ^ 2 *
      comparisonBound eps cap low high scale (|bias - target| / eps)
        (|path (-cap) - other (-cap)| + |path cap - other cap|) * |cap - -cap| := by
  have order : -cap ≤ cap := by linarith [band.length]
  have nonneg := (abs_nonneg _).trans (bound _ (left_mem_Icc.mpr order))
  refine Branch.cost_change ?_ ?_ ?_
  · rw [uIcc_of_le order]
    exact cont.div₀ one.continuous fun _ mem => (band.positive.trans_le (one.bounded mem).1).ne'
  · rw [uIcc_of_le order]
    exact cont.div₀ two.continuous fun _ mem => (band.positive.trans_le (two.bounded mem).1).ne'
  rw [uIcc_of_le order]
  exact fun _ mem => (reciprocal_bound band.positive (one.bounded mem).1 (two.bounded mem).1 (bound _ mem)).trans
    (mul_le_mul_of_nonneg_left (one.comparison two band pos tiny mem) (div_nonneg nonneg (sq_nonneg _)))

variable {widths biases targets : Index → ℝ} {paths others : Index → ℝ → ℝ}

theorem payment_drift (band : Band slow cap low high) (cont : ContinuousOn weight (Icc (-cap) cap))
    (small : Tendsto widths along (𝓝[>] 0)) (tiny : ∀ᶠ idx in along, |targets idx| ≤ scale * widths idx)
    (valid : ∀ᶠ idx in along, Segment fast slow (widths idx) (biases idx) cap low high (paths idx))
    (next : ∀ᶠ idx in along, Segment fast slow (widths idx) (targets idx) cap low high (others idx))
    (param : Drift along (fun idx => step idx * widths idx) biases targets 0)
    (left : Drift along step (fun idx => paths idx (-cap)) (fun idx => others idx (-cap)) 0)
    (right : Drift along step (fun idx => paths idx cap) (fun idx => others idx cap) 0) :
    Drift along step (fun idx => slowIntegral weight cap (paths idx)) (fun idx => slowIntegral weight cap (others idx)) 0 := by
  obtain ⟨size, upper⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have edge := (left.abs.add right.abs).const_mul (amplitude cap low scale)
  have error := (((small.mono_right nhdsWithin_le_nhds).sqrt).const_mul (massCeiling cap low high scale)).mul
    (param.abs.div_const low)
  have total := ((edge.add error).const_mul (size / low ^ 2)).mul_const |cap - -cap|
  simp only [abs_zero, zero_div, zero_add, mul_zero, zero_mul] at total
  refine squeeze_zero_norm' ?_ total
  filter_upwards [small.eventually self_mem_nhdsWithin, tiny, valid, next] with idx mem near one two
  have pos : 0 < widths idx := mem
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos pos]
  apply (div_le_div_of_nonneg_right (two.payment one band pos near cont upper) (abs_nonneg _)).trans_eq
  unfold comparisonBound
  ring

end Central
end LongestPeriod

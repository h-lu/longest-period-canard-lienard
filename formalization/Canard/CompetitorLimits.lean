module

public import Canard.PriceLimit

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor.Cluster

variable {fast slow : ℝ → ℝ} {fold height lower upper center west east top : ℝ}
  {along : Filter Sample} [along.NeBot] (limits : Cluster along fast slow fold height lower upper center west east top)
include limits

theorem period_limit [along.IsCountablyGenerated] :
    Tendsto Sample.period along (𝓝 (itinerary fast slow fold center west top)) := by
  obtain ⟨size, _, low, pos, ready⟩ := limits.price_error
  have error : Tendsto (fun width => size * (width / low + 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have tiny := tendsto_id'.mpr (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [id_eq, zero_div, add_zero, mul_zero] using (tiny.div_const low).const_mul size
  have base := limits.small.mono_right nhdsWithin_le_nhds
  have fixed (width : ℝ) : Tendsto (fun sample => size * (width / low + √sample.eps)) along
      (𝓝 (size * (width / low + 0))) := by
    simpa only [Real.sqrt_zero] using (base.sqrt.const_add (width / low)).const_mul size
  apply tendsto_order.mpr
  constructor
  · intro price small
    obtain ⟨width, positive, high⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((limits.uncapped.sub error).eventually_const_lt (small.trans_eq (sub_zero _).symm))).exists
    filter_upwards [ready, ((limits.subtotal_limit positive).sub (fixed width)).eventually_const_lt high]
      with sample bound large
    linarith [(abs_le.mp (bound width positive)).1]
  intro price large
  obtain ⟨width, positive, lowBound⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((limits.uncapped.add error).eventually_lt_const ((add_zero _).trans_lt large))).exists
  filter_upwards [ready, ((limits.subtotal_limit positive).add (fixed width)).eventually_lt_const lowBound]
    with sample bound small
  linarith [(abs_le.mp (bound width positive)).2]

theorem relaxation_value (negative : center < 0) :
    itinerary fast slow fold center west top = relaxation fast slow fold height (slow center) := by
  rw [itinerary, limits.west_zero negative, intervalIntegral.integral_same, zero_add,
    (limits.relaxation_turn negative).2.2, relaxation, intervalIntegral.integral_sub
      (left_integrable limits.shape limits.control limits.bias_mem)
      (right_integrable limits.shape limits.control limits.bias_mem.2)]

theorem headless_value (zero : center = 0) (inside : fold ≤ west) :
    itinerary fast slow fold center west top = slowTime fast slow fold top := by
  have same := limits.peak_height.trans (ite_eq_right inside.not_gt)
  have subset : uIcc 0 top ⊆ uIcc 0 height := by
    rw [uIcc_of_le limits.nonnegative, uIcc_of_le limits.shape.positive.le]
    exact Icc_subset_Icc_right limits.location.2.2.2
  rw [itinerary, ← same, zero, limits.control.zero, intervalIntegral.integral_same, add_zero, slowTime,
    intervalIntegral.integral_sub ((mid_integrable limits.shape limits.control).mono_set subset)
      ((right_integrable limits.shape limits.control le_rfl).mono_set subset)]

theorem headed_value (zero : center = 0) (before : west < fold) :
    itinerary fast slow fold center west top = slowTime fast slow fold height - loss fast slow fold height (fast west) := by
  have left := left_integrable limits.shape limits.control (right_mem_Icc.mpr limits.control.lowerNeg.le)
  have mid := mid_integrable limits.shape limits.control
  have right := right_integrable limits.shape limits.control le_rfl
  have low := limits.west_height.1
  have high := limits.west_height.2.trans limits.location.2.2.2
  have first : uIcc 0 (fast west) ⊆ uIcc 0 height := by
    rw [uIcc_of_le low, uIcc_of_le limits.shape.positive.le]
    exact Icc_subset_Icc_right high
  have last : uIcc (fast west) height ⊆ uIcc 0 height := by
    rw [uIcc_of_le high, uIcc_of_le limits.shape.positive.le]
    exact Icc_subset_Icc_left low
  rw [itinerary, limits.full_height before.le, zero, limits.control.zero, slowTime, loss,
    intervalIntegral.integral_sub mid right, intervalIntegral.integral_sub (mid.mono_set last) (left.mono_set last),
    ← intervalIntegral.integral_add_adjacent_intervals (mid.mono_set first) (mid.mono_set last)]
  ring

theorem winning_turns (gaps : Gaps fast slow fold height lower)
    (long : slowTime fast slow fold height ≤ itinerary fast slow fold center west top) :
    center = 0 ∧ west = fold ∧ east = right fast height ∧ top = height := by
  have zero : center = 0 := by
    apply limits.center_location.2.eq_of_not_lt
    intro negative
    rw [limits.relaxation_value negative] at long
    exact (relaxation_gap limits.shape limits.control gaps limits.bias_mem).not_ge long
  have inside : fold ≤ west := by
    by_contra! before
    have less := (limits.shape.left_mono before.le le_rfl before).trans_eq limits.shape.top
    rw [limits.headed_value zero before] at long
    exact (sub_lt_self _ (gaps.1 _ ⟨limits.west_height.1, less⟩)).not_ge long
  have full : top = height := by
    apply limits.location.2.2.2.eq_of_not_lt
    intro small
    rw [limits.headless_value zero inside] at long
    exact (headless_gap limits.shape limits.control ⟨limits.nonnegative, small⟩).not_ge long
  have same := limits.peak_height.trans (ite_eq_right inside.not_gt)
  have nonpos := limits.location.1.trans_eq zero
  have hit := limits.shape.mid_anti.injOn (show west ∈ Icc fold 0 from ⟨inside, nonpos⟩)
    (left_mem_Icc.mpr limits.shape.negative.le) (same.symm.trans (full.trans limits.shape.top.symm))
  exact ⟨zero, hit, limits.right_turn.trans (congrArg (right fast) full), full⟩

end LongestPeriod.Competitor.Cluster

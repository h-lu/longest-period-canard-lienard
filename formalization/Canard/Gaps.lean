module

public import Canard.Times

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper bias start : ℝ}

theorem mid_integrable (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    IntervalIntegrable (fun level => density slow 0 (middle fast fold level)) volume 0 height := by
  simpa only [one_mul] using (mid_substitution shape control (continuous_const (y := (1 : ℝ)))).1

theorem left_below (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : bias ∈ Icc lower 0) {level : ℝ} (inside : level ∈ Icc 0 height) :
    slow (left fast fold level) < bias := by
  have biasIn : bias ∈ Icc lower upper := ⟨member.1, member.2.trans control.upperPos.le⟩
  obtain ⟨center, greater, _, unique⟩ := control.root bias biasIn
  exact (control.sign biasIn ((unique center).mpr rfl) _).1
    ((shape.left_spec inside).1.trans_lt greater)

theorem left_integrable (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : bias ∈ Icc lower 0) :
    IntervalIntegrable (fun level => density slow bias (left fast fold level)) volume 0 height := by
  apply ContinuousOn.intervalIntegrable_of_Icc shape.positive.le
  exact (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
    shape.left_continuous)).inv₀ (fun _ inside => (sub_pos.mpr (left_below shape control member inside)).ne')

theorem right_above (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {level : ℝ} (inside : level ∈ Ioo 0 height) : 0 < slow (right fast level) :=
  (control.sign control.zero_in control.zero _).2 (shape.interior inside).2.2

theorem right_integrable (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (nonpos : bias ≤ 0) :
    IntervalIntegrable (fun level => density slow bias (right fast level)) volume 0 height := by
  rcases nonpos.eq_or_lt with rfl | negative
  · simpa only [one_mul] using (right_substitution shape control (continuous_const (y := (1 : ℝ)))).1
  · apply ContinuousOn.intervalIntegrable_of_Icc shape.positive.le
    refine (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
      shape.right_continuous)).inv₀ ?_
    intro level inside
    have positive : 0 ≤ slow (right fast level) := by
      rcases (shape.right_spec inside).1.eq_or_lt with eq | gt
      · rw [← eq, control.zero]
      · exact ((control.sign control.zero_in control.zero _).2 gt).le
    exact (sub_neg.mpr (negative.trans_le positive)).ne

theorem headless_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : start ∈ Ico 0 height) : slowTime fast slow fold start < slowTime fast slow fold height := by
  have total := (mid_integrable shape control).sub (right_integrable shape control le_rfl)
  have first := total.mono_set (c := 0) (d := start) (by
    rw [uIcc_of_le member.1, uIcc_of_le shape.positive.le]
    exact Icc_subset_Icc_right member.2.le)
  have last := total.mono_set (c := start) (d := height) (by
    rw [uIcc_of_le member.2.le, uIcc_of_le shape.positive.le]
    exact Icc_subset_Icc_left member.1)
  unfold slowTime
  rw [← intervalIntegral.integral_add_adjacent_intervals first last]
  apply lt_add_of_pos_right
  apply intervalIntegral.intervalIntegral_pos_of_pos_on last _ member.2
  intro level inside
  have bounds : level ∈ Ioo 0 height := ⟨member.1.trans_lt inside.1, inside.2⟩
  have negative := (control.sign control.zero_in control.zero _).1 (shape.interior bounds).2.1.2
  have positive := right_above shape control bounds
  exact sub_pos.mpr ((inv_neg''.mpr (sub_neg.mpr positive)).trans (inv_pos.mpr (sub_pos.mpr negative)))

theorem slowTime_pos (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    0 < slowTime fast slow fold height := by
  simpa only [slowTime, intervalIntegral.integral_same] using
    headless_gap shape control (left_mem_Ico.mpr shape.positive)

theorem loss_pos (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (ordered : ∀ level ∈ Ioo 0 height, slow (left fast fold level) < slow (middle fast fold level))
    (member : start ∈ Ico 0 height) : 0 < loss fast slow fold height start := by
  have total := (mid_integrable shape control).sub
    (left_integrable shape control (right_mem_Icc.mpr control.lowerNeg.le))
  have tail := total.mono_set (c := start) (d := height) (by
    rw [uIcc_of_le member.2.le, uIcc_of_le shape.positive.le]
    exact Icc_subset_Icc_left member.1)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on tail ?_ member.2
  intro level inside
  have bounds : level ∈ Ioo 0 height := ⟨member.1.trans_lt inside.1, inside.2⟩
  have negative := (control.sign control.zero_in control.zero _).1 (shape.interior bounds).2.1.2
  have inequality := ordered level bounds
  exact sub_pos.mpr ((inv_lt_inv₀ (sub_pos.mpr (inequality.trans negative))
    (sub_pos.mpr negative)).mpr (sub_lt_sub_left inequality _))

theorem relaxation_zero (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    relaxation fast slow fold height 0 = slowTime fast slow fold height - loss fast slow fold height 0 := by
  have outer := left_integrable shape control (right_mem_Icc.mpr control.lowerNeg.le)
  have mid := mid_integrable shape control
  have descent := right_integrable shape control le_rfl
  rw [relaxation, slowTime, loss, intervalIntegral.integral_sub outer descent,
    intervalIntegral.integral_sub mid descent, intervalIntegral.integral_sub mid outer]
  ring

theorem reciprocal_convex {first second alpha beta : ℝ} (firstPos : 0 < first)
    (secondPos : 0 < second) (alphaNN : 0 ≤ alpha) (betaNN : 0 ≤ beta) (sum : alpha + beta = 1) :
    (alpha * first + beta * second)⁻¹ ≤ alpha * first⁻¹ + beta * second⁻¹ := by
  have denom : 0 < alpha * first + beta * second := by
    rcases alphaNN.eq_or_lt with eq | positive
    · have : beta = 1 := by linarith
      simpa [← eq, this] using secondPos
    · positivity
  have delta := mul_nonneg (mul_nonneg alphaNN betaNN) (sq_nonneg (first - second))
  rw [inv_eq_one_div, div_le_iff₀ denom]
  field_simp
  nlinarith only [delta, show (alpha + beta) ^ 2 * first * second = first * second by rw [sum]; ring]

def relRate (fast slow : ℝ → ℝ) (fold bias level : ℝ) :=
  density slow bias (left fast fold level) - density slow bias (right fast level)

theorem relaxation_convex (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ConvexOn ℝ (Icc lower 0) (relaxation fast slow fold height) := by
  have rateInt : ∀ bias ∈ Icc lower 0,
      IntervalIntegrable (relRate fast slow fold bias) volume 0 height :=
    fun _ member => (left_integrable shape control member).sub (right_integrable shape control member.2)
  refine ⟨convex_Icc .., ?_⟩
  intro first firstIn second secondIn alpha beta alphaNN betaNN sum
  have mixIn := (convex_Icc (𝕜 := ℝ) lower 0) firstIn secondIn alphaNN betaNN sum
  have part := (rateInt first firstIn).const_mul alpha
  have rest := (rateInt second secondIn).const_mul beta
  change (∫ level in (0 : ℝ)..height, relRate fast slow fold (alpha • first + beta • second) level)
    ≤ alpha * (∫ level in (0 : ℝ)..height, relRate fast slow fold first level) +
      beta * (∫ level in (0 : ℝ)..height, relRate fast slow fold second level)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add part rest]
  refine intervalIntegral.integral_mono_on_of_le_Ioo shape.positive.le (rateInt _ mixIn)
    (part.add rest) ?_
  intro level bounds
  let lo := slow (left fast fold level)
  let hi := slow (right fast level)
  have ascend := reciprocal_convex
    (sub_pos.mpr (left_below shape control firstIn (Ioo_subset_Icc_self bounds)))
    (sub_pos.mpr (left_below shape control secondIn (Ioo_subset_Icc_self bounds))) alphaNN betaNN sum
  have descend := reciprocal_convex
    (sub_pos.mpr (firstIn.2.trans_lt (right_above shape control bounds)))
    (sub_pos.mpr (secondIn.2.trans_lt (right_above shape control bounds))) alphaNN betaNN sum
  have affine (point : ℝ) : alpha * (first - point) + beta * (second - point) =
      alpha * first + beta * second - point := by linear_combination -point * sum
  have rev (point : ℝ) : alpha * (point - first) + beta * (point - second) =
      -(alpha * first + beta * second - point) := by linear_combination point * sum
  rw [affine lo] at ascend
  rw [rev hi, inv_neg, ← neg_sub first hi, ← neg_sub second hi, inv_neg, inv_neg] at descend
  simp only [relRate, density, smul_eq_mul]
  dsimp [lo, hi] at ascend descend
  linarith

theorem relaxation_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (gaps : Gaps fast slow fold height lower) (member : bias ∈ Icc lower 0) :
    relaxation fast slow fold height bias < slowTime fast slow fold height := by
  have bound := (relaxation_convex shape control).le_max_of_mem_Icc
    (left_mem_Icc.mpr control.lowerNeg.le) (right_mem_Icc.mpr control.lowerNeg.le) member
  refine bound.trans_lt (max_lt gaps.2 ?_)
  rw [relaxation_zero shape control]
  exact sub_lt_self _ (gaps.1 0 (left_mem_Ico.mpr shape.positive))

end LongestPeriod

module

public import Canard.BranchVariation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

def response (small large span eps clock startError entryError biasError : ℝ) :=
  (large * startError * Real.exp (-(decay small large / eps * clock)) +
    (entryError + biasError * (span / small)) / decay small large) / small

variable {curve speed path other : ℝ → ℝ} {eps bias target entry level length lo hi small large clock delay : ℝ}

theorem Track.input_bound (second : Track curve speed eps target level length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (near : |target| ≤ small)
    (mem : clock ∈ Icc 0 length) (bias entry : ℝ) :
    |input curve speed eps bias target entry level other clock| ≤
      (|entry - level| + |bias - target| * ((curve hi - curve lo) / small)) / eps := by
  have span := second.gap_bound box.toStrip mem
  have velocityBound : |velocity curve speed eps target level clock (other clock)| ≤
      ((curve hi - curve lo) / small) / eps := by
    rw [velocity_eq, slope, abs_neg, abs_div, abs_div, abs_of_pos positive,
      abs_of_pos (box.speed_pos near (second.bounded mem)), div_div, div_div, mul_comm small]
    exact div_le_div₀ ((abs_nonneg _).trans span) span (mul_pos positive box.positive)
      (mul_le_mul_of_nonneg_left (box.rates _ near _ (second.bounded mem)).1 positive.le)
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos positive, abs_mul, add_div, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left velocityBound (abs_nonneg _))

theorem Track.stability (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps target level length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (near : |target| ≤ small) (mem : clock ∈ Icc 0 length) :
    |path clock - other clock| ≤ response small large (curve hi - curve lo) eps clock
      |path 0 - other 0| |entry - level| |bias - target| := by
  have start := left_mem_Icc.mpr track.length_nonneg
  have bound := linear_decay track.length_nonneg (div_pos box.decay_pos positive)
    (box.variation_bounds tiny (track.bounded start) (second.bounded start)).2
    (track.multiplier_continuous second box tiny) (fun _ inside => track.variation_diff second box positive tiny near inside)
    (fun _ inside => track.multiplier_le second box positive tiny inside)
    (fun _ inside => second.input_bound box positive near inside bias entry) _ mem
  rw [response, le_div_iff₀' box.positive]
  apply (box.variation_bounds tiny (track.bounded mem) (second.bounded mem)).1.trans
  simpa only [envelope, sub_zero, div_div_div_cancel_right₀ positive.ne'] using bound

theorem Track.contraction_initial (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps bias entry length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) :
    |path clock - other clock| ≤ large / small * |path 0 - other 0| * Real.exp (-(decay small large / eps * clock)) := by
  apply (track.stability second box positive tiny tiny mem).trans_eq
  simp only [response, sub_self, abs_zero, zero_mul, zero_div, add_zero]
  ring

theorem response_mono {span startError entryError biasError : ℝ} (positive : 0 < eps)
    (first : 0 < small) (last : 0 < large) (size : 0 ≤ startError) (after : delay ≤ clock) :
    response small large span eps clock startError entryError biasError ≤
      response small large span eps delay startError entryError biasError := by
  have good : 0 < decay small large := div_pos first last
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left after (div_pos good positive).le)))
    (mul_nonneg last.le size)) _) first.le

theorem variation_continuous (small large span eps clock : ℝ) :
    Continuous (fun data : ℝ × ℝ × ℝ => response small large span eps clock |data.1| |data.2.1| |data.2.2|) := by
  unfold response
  fun_prop

theorem secant_lower {func : ℝ → ℝ} (diff : Differentiable ℝ func)
    (bound : ∀ pos ∈ Icc lo hi, deriv func pos ∈ Icc small large)
    {start stop : ℝ} (first : start ∈ Icc lo hi) (last : stop ∈ Icc lo hi) :
    small * |stop - start| ≤ |func stop - func start| := by
  rw [← chord_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((secant_bounds diff bound first last).1.trans (le_abs_self _)) (abs_nonneg _)

theorem descent_bound {func : ℝ → ℝ} {start stop step : ℝ}
    (diff : ∀ time ∈ Icc delay length, DifferentiableAt ℝ func time)
    (negative : ∀ time ∈ Icc delay length, deriv func time ≤ -step)
    (one : start ∈ Icc delay length) (two : stop ∈ Icc delay length) :
    step * |start - stop| ≤ |func start - func stop| := by
  have half {start stop : ℝ} (first : start ∈ Icc delay length) (last : stop ∈ Icc delay length)
      (order : start < stop) : step * |stop - start| ≤ |func stop - func start| := by
    have subset := Icc_subset_Icc first.1 last.2
    obtain ⟨coord, inside, eq⟩ := exists_deriv_eq_slope func order
      (fun _ mem => (diff _ (subset mem)).continuousAt.continuousWithinAt)
      (fun _ mem => (diff _ (subset (Ioo_subset_Icc_self mem))).differentiableWithinAt)
    have small := negative coord (subset (Ioo_subset_Icc_self inside))
    rw [eq, div_le_iff₀ (sub_pos.mpr order)] at small
    rw [abs_of_pos (sub_pos.mpr order)]
    exact le_trans (by linarith : _ ≤ -(func stop - func start)) (neg_le_abs _)
  rcases lt_trichotomy start stop with earlier | rfl | later
  · rw [abs_sub_comm start stop, abs_sub_comm (func start)]
    exact half one two earlier
  · simp
  exact half two one later

end LongestPeriod.Branch

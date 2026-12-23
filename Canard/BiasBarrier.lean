module

public import Canard.PeriodGap
public import Canard.CentralMatch

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Competitor
open Central

theorem stays_negative {func : ℝ → ℝ} {start stop : ℝ} (order : start ≤ stop)
    (cont : ContinuousOn func (Icc start stop)) (low : func start < 0)
    (down : ∀ time ∈ Icc start stop, func time = 0 → deriv func time < 0) : func stop < 0 := by
  by_contra! high
  obtain ⟨point, mem, hit⟩ := intermediate_value_Icc order cont ⟨low.le, high⟩
  have closed := isClosed_Icc.isClosed_eq cont (continuousOn_const (c := (0 : ℝ)))
  have compact := isCompact_Icc.of_isClosed_subset closed (fun _ here => here.1)
  obtain ⟨time, ⟨here, zero⟩, least⟩ := compact.exists_isLeast ⟨point, mem, hit⟩
  have late := here.1.lt_of_ne fun eq => low.ne ((congrArg func eq).trans zero)
  have sign := eventually_nhdsWithin_sign_eq_of_deriv_neg (down _ here zero) zero
  obtain ⟨before, ne, inside⟩ := ((sign.filter_mono (nhdsWithin_le_nhds (s := Iio time))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT late))).exists
  have large := sign_eq_one_iff.mp (ne.trans (sign_pos (sub_pos.mpr inside.2)))
  obtain ⟨early, bounds, same⟩ := intermediate_value_Icc inside.1.le
    (cont.mono (Icc_subset_Icc_right (inside.2.le.trans here.2))) ⟨low.le, large.le⟩
  exact (bounds.2.trans_lt inside.2).not_ge (least ⟨⟨bounds.1, bounds.2.trans (inside.2.le.trans here.2)⟩, same⟩)

def restoring (fast : ℝ → ℝ) (pos : ℝ) := dslope (deriv fast) 0 pos - 3 * |pos|
def correction (profile : ℝ → ℝ) (pos : ℝ) := pos * deriv profile pos + 3 * profile pos
def ceiling (slope bound : ℝ) := bound + bound ^ 2 / slope + 1

structure Barrier (fast slow : ℝ → ℝ) (cap slope bound : ℝ) : Prop where
  width : 0 < cap
  positive : 0 < slope
  large : 0 < bound
  lower : ∀ pos ∈ Icc (-cap) cap, slope ≤ restoring fast pos
  drift : ∀ pos ∈ Icc (-cap) cap, |correction (principal fast slow) pos| ≤ bound
  cost : ∀ pos ∈ Icc (-cap) cap, |principal fast slow pos * deriv (principal fast slow) pos| ≤ bound

variable {fast slow : ℝ → ℝ} {fold height lower upper cap slope bound eps bias sign pos : ℝ}

theorem barrier_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ cap slope bound, Barrier fast slow cap slope bound ∧ fold < -cap ∧ cap < right fast height := by
  let profile := principal fast slow
  let slope := deriv (deriv fast) 0 / 2
  let bound := |correction profile 0| + |profile 0 * deriv profile 0| + 1
  have positive : 0 < slope := half_pos shape.convex
  have large : 0 < bound := by unfold bound; positivity
  have smooth : ContDiffAt ℝ ∞ profile 0 := principal_smooth shape control shape.negative
  have rate : ContDiffAt ℝ ∞ (deriv profile) 0 := smooth.derivWithin (by simp)
  have stable : Continuous (restoring fast) :=
    (smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 0).continuous.sub
      (continuous_const.mul continuous_id.abs)
  have first : slope < restoring fast 0 := by
    simp only [slope, restoring, abs_zero, mul_zero, sub_zero, dslope_same]
    exact half_lt_self shape.convex
  have drift : ContinuousAt (correction profile) 0 :=
    (continuousAt_id.mul rate.continuousAt).add (continuousAt_const.mul smooth.continuousAt)
  have room : ∀ᶠ pos in 𝓝 (0 : ℝ), slope < restoring fast pos ∧
      |correction profile pos| < bound ∧ |profile pos * deriv profile pos| < bound := by
    refine ((stable.tendsto 0).eventually_const_lt first).and ((drift.abs.tendsto.eventually_lt_const ?_).and
      ((smooth.continuousAt.mul rate.continuousAt).abs.tendsto.eventually_lt_const ?_))
    · unfold bound; linarith [abs_nonneg (profile 0 * deriv profile 0)]
    simp only [bound, Pi.mul_apply]; linarith [abs_nonneg (correction profile 0)]
  obtain ⟨radius, wide, fits⟩ := Metric.mem_nhds_iff.mp room
  obtain ⟨cap, width, small⟩ := exists_between (lt_min wide (lt_min (neg_pos.mpr shape.negative) shape.right_pos))
  obtain ⟨tiny, rest⟩ := lt_min_iff.mp small
  obtain ⟨left, right⟩ := lt_min_iff.mp rest
  have covered (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) := fits (show pos ∈ ball (0 : ℝ) radius by
    rw [mem_ball, Real.dist_eq, sub_zero]; exact (abs_le.mpr mem).trans_lt tiny)
  exact ⟨cap, slope, bound, ⟨width, positive, large, fun _ mem => (covered _ mem).1.le,
    fun _ mem => (covered _ mem).2.1.le, fun _ mem => (covered _ mem).2.2.le⟩, by linarith, right⟩

theorem ceiling_pos (positive : 0 < slope) (large : 0 < bound) : 0 < ceiling slope bound := by
  unfold ceiling; positivity

theorem barrier_decay {stiffness drift cost : ℝ} (positive : 0 < slope) (small : 0 < eps)
    (stable : slope ≤ stiffness) (bounded : drift ≤ bound) (limited : cost ≤ bound)
    (high : ceiling slope bound * eps ≤ bias) (pos : ℝ) :
    -stiffness * pos ^ 4 + eps * pos ^ 2 * drift + eps ^ 2 * cost - eps * bias < 0 := by
  have square : eps * pos ^ 2 * bound ≤ slope * pos ^ 4 + eps ^ 2 * (bound ^ 2 / slope) := by
    apply le_of_mul_le_mul_left _ positive
    rw [mul_add, mul_left_comm slope (eps ^ 2), mul_div_cancel₀ _ positive.ne']
    linarith only [sq_nonneg (slope * pos ^ 2 - eps * bound), sq_nonneg (slope * pos ^ 2 + eps * bound)]
  unfold ceiling at high
  linarith only [square, mul_le_mul_of_nonneg_right stable (show 0 ≤ pos ^ 4 by positivity),
    mul_le_mul_of_nonneg_left bounded (show 0 ≤ eps * pos ^ 2 by positivity),
    mul_le_mul_of_nonneg_left limited (sq_nonneg eps), mul_le_mul_of_nonneg_left high small.le, pow_pos small 2]

end LongestPeriod.Competitor

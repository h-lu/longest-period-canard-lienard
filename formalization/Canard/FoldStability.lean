module

public import Canard.FlowStability
public import Canard.JumpTransfer

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff NNReal
namespace LongestPeriod.Passage

def fanField (fast slow : ℝ → ℝ) (fold delta : ℝ) (state : ℝ × Plane) : ℝ × Plane :=
  (0, rhs fast slow fold (inner delta state.1, state.2))

def fanRegion (cap bound earlyMax biasMax : ℝ) :=
  Icc (-biasMax) biasMax ×ˢ Icc (-cap) earlyMax ×ˢ Icc (-(max (wall cap) bound)) (max (wall cap) bound)

def fanPath (bias : ℝ) (path : ℝ → ℝ) (level : ℝ) := (bias, graph path level)

structure Fan (fast slow : ℝ → ℝ) (fold delta cap base bound earlyMin earlyMax biasMax : ℝ)
    (paths : ℝ → ℝ → ℝ) (stops : ℝ → ℝ) : Prop where
  positive : 0 < earlyMin
  entrance : ∀ bias ∈ Icc (-biasMax) biasMax, FoldBox fast slow fold delta bias cap
  departure : ∀ bias ∈ Icc (-biasMax) biasMax, ExitBox fast slow fold delta bias bound
  crossing : ∀ bias ∈ Icc (-biasMax) biasMax, Crossing fast slow fold delta bias cap base (paths bias)
  exit : ∀ bias ∈ Icc (-biasMax) biasMax, Departure fast slow fold delta bias bound
    (paths bias 0) (stops bias) (paths bias)
  range : MapsTo stops (Icc (-biasMax) biasMax) (Icc earlyMin earlyMax)

variable {fast slow stops : ℝ → ℝ} {paths : ℝ → ℝ → ℝ}
  {fold height lower upper delta cap base bound earlyMin earlyMax biasMax bias target level : ℝ}

theorem Fan.lipschitz (fan : Fan fast slow fold delta cap base bound earlyMin earlyMax biasMax paths stops)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) : ∃ size : ℝ≥0,
    LipschitzOnWith size (fanField fast slow fold delta) (fanRegion cap bound earlyMax biasMax) := by
  let region := fanRegion cap bound earlyMax biasMax
  let input := fun state : ℝ × Plane => (inner delta state.1, state.2)
  have valid : MapsTo input region (domain slow fold) := by
    intro state mem
    have within := abs_le.mpr mem.2.2
    apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
    rcases le_max_iff.mp within with small | large
    · exact ((fan.entrance _ mem.1).drift _ small).1
    · exact ((fan.departure _ mem.1).drift _ large).1
  have smooth : ContDiffOn ℝ ∞ (fanField fast slow fold delta) region :=
    contDiffOn_const.prodMk ((rhs_smooth shape control).comp (by unfold inner; fun_prop) valid)
  exact smooth.exists_lipschitzOnWith (by simp) ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem Fan.valid (fan : Fan fast slow fold delta cap base bound earlyMin earlyMax biasMax paths stops)
    (mem : bias ∈ Icc (-biasMax) biasMax) (short : level ≤ stops bias) :
    Follows (fanField fast slow fold delta) (fanPath bias (paths bias)) (Icc (-cap) level) ∧
    MapsTo (fanPath bias (paths bias)) (Icc (-cap) level) (fanRegion cap bound earlyMax biasMax) := by
  have sub := Icc_subset_Icc_right (b := -cap) short
  have crossing := fan.crossing _ mem
  have exit := fan.exit _ mem
  have sol := (combined_equation crossing exit).follows
  refine ⟨fun time inside => (hasDerivAt_const time bias).prodMk (sol _ (sub inside)), ?_⟩
  intro time inside
  have fits := sub inside
  refine ⟨mem, ⟨fits.1, fits.2.trans (fan.range mem).2⟩, abs_le.mp ?_⟩
  change |paths bias time| ≤ _
  rcases le_total time 0 with early | later
  · have size : -time ∈ Icc 0 cap := ⟨neg_nonneg.mpr early, by linarith [fits.1]⟩
    have estimate := crossing.above _ size
    rw [neg_neg] at estimate
    exact le_max_of_le_left (estimate.trans (wall_mono size.2))
  · exact le_max_of_le_right (exit.bounded ⟨later, fits.2⟩)

theorem Fan.stability (fan : Fan fast slow fold delta cap base bound earlyMin earlyMax biasMax paths stops)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) : ∃ size > 0,
    ∀ bias ∈ Icc (-biasMax) biasMax, ∀ target ∈ Icc (-biasMax) biasMax,
    ∀ time ∈ Icc (-cap) (min (stops bias) (stops target)),
    |paths bias time - paths target time| ≤ |bias - target| * size := by
  obtain ⟨size, lip⟩ := fan.lipschitz shape control
  refine ⟨Real.exp (size * (cap + earlyMax)), Real.exp_pos _, ?_⟩
  intro bias one target two time mem
  obtain ⟨first, firstIn⟩ := fan.valid one (min_le_left (stops bias) (stops target))
  obtain ⟨last, lastIn⟩ := fan.valid two (min_le_right (stops bias) (stops target))
  have whereAt := (fan.crossing _ one).whereAt
  have before := neg_nonpos.mpr whereAt.1
  have shared := le_min (fan.exit _ one).pos.le (fan.exit _ two).pos.le
  have long := (fan.exit _ one).pos.trans_le (fan.range one).2
  have result := first.distance last lip firstIn lastIn ⟨neg_le_neg whereAt.2, before.trans shared⟩ mem
  simp only [fanPath, graph, Prod.dist_eq, dist_self, (fan.crossing _ one).initial, (fan.crossing _ two).initial,
    Real.dist_eq, max_eq_left (abs_nonneg (bias - target)), max_eq_right (abs_nonneg (paths bias time - paths target time))] at result
  refine ((le_max_right ..).trans result).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ size.coe_nonneg)) (abs_nonneg _))
  have high := mem.2.trans ((min_le_left ..).trans (fan.range one).2)
  exact abs_le.mpr ⟨by linarith [mem.1, whereAt.1], by linarith [whereAt.2]⟩

theorem Fan.time_lower (fan : Fan fast slow fold delta cap base bound earlyMin earlyMax biasMax paths stops)
    (one : bias ∈ Icc (-biasMax) biasMax) (two : target ∈ Icc (-biasMax) biasMax) :
    earlyMin / 2 * |stops bias - stops target| ≤
      |paths bias (min (stops bias) (stops target)) - paths target (min (stops bias) (stops target))| := by
  have lower {bias : ℝ} (mem : bias ∈ Icc (-biasMax) biasMax) {time : ℝ} (inside : time ∈ Icc earlyMin (stops bias)) :
      earlyMin / 2 * |stops bias - time| ≤ |paths bias (stops bias) - paths bias time| := by
    have sol := fan.exit _ mem
    have sub := Icc_subset_Icc_left (b := stops bias) fan.positive.le
    have diff := fun coord valid => (sol.equation coord (sub valid)).neg
    have negative (coord : ℝ) (valid : coord ∈ Icc earlyMin (stops bias)) :
        deriv (-paths bias) coord ≤ -(earlyMin / 2) := by
      rw [(diff _ valid).deriv, neg_le_neg_iff]
      linarith [(fan.departure _ mem).growth (sub valid).1 (sol.bounded (sub valid)), valid.1, sq_nonneg (paths bias coord)]
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (paths bias time)] using Branch.descent_bound
      (fun coord valid => (diff coord valid).differentiableAt) negative (right_mem_Icc.mpr (fan.range mem).1) inside
  rcases le_total (stops bias) (stops target) with earlier | later
  · rw [min_eq_left earlier, (fan.exit _ one).last, ← (fan.exit _ two).last,
      abs_sub_comm (stops bias)]
    exact lower two ⟨(fan.range one).1, earlier⟩
  · rw [min_eq_right later, (fan.exit _ two).last, ← (fan.exit _ one).last,
      abs_sub_comm (paths bias (stops target))]
    exact lower one ⟨(fan.range two).1, later⟩

theorem Fan.continuous (fan : Fan fast slow fold delta cap base bound earlyMin earlyMax biasMax paths stops)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (fun bias => paths bias (-cap)) (Icc (-biasMax) biasMax) ∧
    ContinuousOn stops (Icc (-biasMax) biasMax) := by
  obtain ⟨size, positive, bound⟩ := fan.stability shape control
  have valid {bias target : ℝ} (one : bias ∈ Icc (-biasMax) biasMax) (two : target ∈ Icc (-biasMax) biasMax) :=
    (neg_nonpos.mpr (fan.entrance _ one).nonneg).trans (le_min (fan.exit _ one).pos.le (fan.exit _ two).pos.le)
  constructor
  · apply LipschitzOnWith.continuousOn (K := ⟨size, positive.le⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro bias one target two
    rw [Real.dist_eq, Real.dist_eq, mul_comm]
    exact bound _ one _ two _ (left_mem_Icc.mpr (valid one two))
  · have pos := half_pos fan.positive
    apply LipschitzOnWith.continuousOn (K := ⟨size / (earlyMin / 2), (div_pos positive pos).le⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro bias one target two
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ size / (earlyMin / 2) * _
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀' pos]
    exact (fan.time_lower one two).trans (bound _ one _ two _ (right_mem_Icc.mpr (valid one two)))

end LongestPeriod.Passage

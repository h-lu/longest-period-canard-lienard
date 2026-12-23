module

public import Canard.Polynomial

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {slow fast : ℝ → ℝ} {fold lower upper height : ℝ}

theorem exists_bias_window (smooth : ContDiff ℝ ∞ slow) (origin : slow 0 = 0)
    (slope : 0 < deriv slow 0) (foldNeg : fold < 0)
    (neg : ∀ pos < 0, slow pos < 0) (pos : ∀ arg > 0, 0 < slow arg)
    (leftEnd : Tendsto slow atBot atBot) (rightEnd : Tendsto slow atTop atTop) :
    ∃ lower upper, H2 slow fold lower upper := by
  have derivPos : ∀ᶠ point in 𝓝 (0 : ℝ), 0 < deriv slow point :=
    ((smooth.continuous_deriv (by simp)).tendsto 0).eventually (lt_mem_nhds slope)
  have above : ∀ᶠ point in 𝓝 (0 : ℝ), fold < point := lt_mem_nhds foldNeg
  obtain ⟨radius, radiusPos, regular⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (derivPos.and above)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at regular
  have increasing : StrictMonoOn slow (Icc (-radius) radius) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) smooth.continuous.continuousOn
      (fun _ inside => (regular (interior_subset inside)).1)
  obtain ⟨west, beyondWest⟩ := eventually_atBot.mp
    ((eventually_le_atBot (-radius)).and (leftEnd.eventually_le_atBot (slow (-radius))))
  obtain ⟨east, beyondEast⟩ := eventually_atTop.mp
    ((eventually_ge_atTop radius).and (rightEnd.eventually_ge_atTop (slow radius)))
  have westLe := (beyondWest west le_rfl).1
  have eastGe := (beyondEast east le_rfl).1
  obtain ⟨highest, highIn, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr westLe)
    smooth.continuous.continuousOn
  obtain ⟨lowest, lowIn, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr eastGe)
    smooth.continuous.continuousOn
  have westBound (point : ℝ) (outside : point ≤ -radius) : slow point ≤ slow highest := by
    rcases le_total point west with far | near
    · exact (beyondWest point far).2.trans (high (right_mem_Icc.mpr westLe))
    · exact high ⟨near, outside⟩
  have eastBound (point : ℝ) (outside : radius ≤ point) : slow lowest ≤ slow point := by
    rcases le_total east point with far | near
    · exact (low (left_mem_Icc.mpr eastGe)).trans (beyondEast point far).2
    · exact low ⟨outside, near⟩
  have highNeg := neg highest (highIn.2.trans_lt (neg_neg_of_pos radiusPos))
  have lowPos := pos lowest (radiusPos.trans_le lowIn.1)
  refine ⟨slow highest / 2, slow lowest / 2, smooth, by linarith, by linarith, origin, ?_⟩
  intro bias member
  have fromWest : slow highest < bias := by linarith [member.1]
  have fromEast : bias < slow lowest := by linarith [member.2]
  have inside : bias ∈ Icc (slow (-radius)) (slow radius) :=
    ⟨(westBound _ le_rfl).trans fromWest.le, fromEast.le.trans (eastBound _ le_rfl)⟩
  obtain ⟨center, centerIn, root⟩ := intermediate_value_Icc (by linarith : -radius ≤ radius)
    smooth.continuous.continuousOn inside
  refine ⟨center, (regular centerIn).2, (regular centerIn).1, fun point => ⟨?_, fun eq => eq ▸ root⟩⟩
  intro same
  apply increasing.injOn _ centerIn (same.trans root.symm)
  constructor
  · exact le_of_not_gt fun outside => fromWest.not_ge (same ▸ westBound point outside.le)
  · exact le_of_not_gt fun outside => fromEast.not_ge (same ▸ eastBound point outside.le)

theorem H2.shrink (control : H2 slow fold lower upper) {endpoint : ℝ}
    (inside : endpoint ∈ Ico lower 0) : H2 slow fold endpoint upper :=
  ⟨control.smooth, inside.2, control.upperPos, control.zero,
    fun bias member => control.root bias (Icc_subset_Icc_left inside.1 member)⟩

theorem exists_gap_window (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (ordered : ∀ level ∈ Ioo 0 height, slow (left fast fold level) < slow (middle fast fold level)) :
    ∃ endpoint, H2 slow fold endpoint upper ∧ Gaps fast slow fold height endpoint := by
  let duration := relaxation fast slow fold height
  let total := slowTime fast slow fold height
  have losses := fun start member => loss_pos shape control ordered (start := start) member
  have startLt : duration 0 < total := by
    rw [show duration 0 = _ from relaxation_zero shape control]
    exact sub_lt_self _ (losses 0 (left_mem_Ico.mpr shape.positive))
  let chord := fun fraction : ℝ => fraction * duration lower + (1 - fraction) * duration 0
  have chordAt : chord 0 < total := by simpa [chord] using startLt
  have continuous : Continuous chord := by unfold chord; fun_prop
  have close := ((continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const chordAt
  obtain ⟨fraction, strict, small, positive⟩ := (close.and ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)
    |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < fraction at positive
  have inside : fraction * lower ∈ Ico lower 0 :=
    ⟨by nlinarith [control.lowerNeg], mul_neg_of_pos_of_neg positive control.lowerNeg⟩
  have bound := (relaxation_convex shape control).2 (left_mem_Icc.mpr control.lowerNeg.le)
    (right_mem_Icc.mpr control.lowerNeg.le) positive.le (sub_nonneg.mpr small.le)
      (by ring : fraction + (1 - fraction) = 1)
  refine ⟨_, control.shrink inside, losses, lt_of_le_of_lt ?_ strict⟩
  simpa only [smul_eq_mul, mul_zero, add_zero] using bound

theorem Example.window {param : ℝ} (valid : param ∈ Icc 3 4) :
    ∃ lower upper, H2 (Example.restoring param) (-1) lower upper ∧
      Gaps cubic (Example.restoring param) (-1) (1/6) lower := by
  obtain ⟨lower, upper, control⟩ := exists_bias_window (Example.smooth param) (Example.zero param)
    (by rw [Example.slope_zero]; norm_num) cubic_shape.negative (fun _ => Example.negative valid)
    (fun _ => Example.positive valid) (Example.left_end valid) (Example.right_end valid)
  obtain ⟨endpoint, smaller, tests⟩ := exists_gap_window cubic_shape control (Example.ordered valid)
  exact ⟨endpoint, upper, smaller, tests⟩

end LongestPeriod

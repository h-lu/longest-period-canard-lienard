module

public import Canard.BranchCost

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
namespace LongestPeriod.Branch

variable {curve speed weight value path : ℝ → ℝ} {lo hi small large eps bias entry length stop cut root level scale : ℝ}
  {size : ℝ≥0}

theorem interval_deviation (lip : LipschitzWith size value) (start finish : ℝ) :
    |(∫ pos in start..finish, value pos) - (finish - start) * value start| ≤ size * (finish - start) ^ 2 := by
  have estimate (pos : ℝ) (mem : pos ∈ uIoc start finish) : ‖value pos - value start‖ ≤ size * |finish - start| := by
    have bound := lip.dist_le_mul pos start
    rw [Real.dist_eq, Real.dist_eq] at bound
    rw [Real.norm_eq_abs]
    apply bound.trans (mul_le_mul_of_nonneg_left _ size.coe_nonneg)
    rcases mem_uIcc.mp (uIoc_subset_uIcc mem) with early | late
    · rw [abs_of_nonneg (sub_nonneg.mpr early.1)]
      exact (sub_le_sub early.2 le_rfl).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr late.2)]
      exact (neg_le_neg (sub_le_sub late.1 le_rfl)).trans (neg_le_abs _)
  have result := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun pos => value pos - value start) estimate
  rwa [Real.norm_eq_abs, intervalIntegral.integral_sub (lip.continuous.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← sq, sq_abs] at result

theorem interval_short (lip : LipschitzWith size value) {start finish bound : ℝ} (close : |finish - start| ≤ bound)
    (short : bound ≤ 1) : |∫ pos in start..finish, value pos| ≤ (size + |value start|) * bound := by
  have error := interval_deviation lip start finish
  have square : (finish - start) ^ 2 ≤ bound := by
    rw [← sq_abs, pow_two]
    exact (mul_le_of_le_one_right (abs_nonneg _) (close.trans short)).trans close
  have estimate := (abs_sub_le (∫ pos in start..finish, value pos) ((finish - start) * value start) 0)
  rw [sub_zero, sub_zero, abs_mul, mul_comm |finish - start|] at estimate
  rw [add_mul]
  exact estimate.trans (add_le_add (error.trans (mul_le_mul_of_nonneg_left square size.coe_nonneg))
    (mul_le_mul_of_nonneg_left close (abs_nonneg _)))

theorem Track.replacement (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (pos : 0 < eps) (tiny : |bias| ≤ small)
    (price : Price curve speed weight value lo hi small size) (regular : Continuous weight) :
    |integral speed weight bias length path - (∫ height in entry - length..entry, value height)| ≤
      size * (length * |bias| + (curve hi - curve lo + length) * (eps / decay small large)) := by
  have order := track.length_nonneg
  have integrable : ContinuousOn (fun clock => integrand speed weight bias (path clock)) (Icc 0 length) :=
    (regular.comp_continuousOn track.continuous).div₀
      ((box.regular.continuous.comp_continuousOn track.continuous).sub continuousOn_const)
      (fun _ mem => (box.speed_pos tiny (track.bounded mem)).ne')
  have cont : Continuous (fun clock => value (entry - clock)) :=
    price.regular.continuous.comp (continuous_const.sub continuous_id')
  have gapCont : ContinuousOn (gap curve entry path) (Icc 0 length) := by
    unfold gap
    exact (box.smooth.continuous.comp_continuousOn track.continuous).sub (continuousOn_const.sub continuousOn_id)
  have change := intervalIntegral.integral_comp_sub_left (a := 0) (b := length) value entry
  rw [sub_zero] at change
  have second := cont.intervalIntegrable (μ := volume) 0 length
  have remainder := gapCont.abs.intervalIntegrable_of_Icc (μ := volume) order
  have all := (intervalIntegrable_const (c := |bias|)).add remainder
  rw [integral, ← change, ← intervalIntegral.integral_sub (integrable.intervalIntegrable_of_Icc order) second]
  apply (intervalIntegral.abs_integral_le_integral_abs order).trans
  apply (intervalIntegral.integral_mono_on order
    ((integrable.fun_sub cont.continuousOn).abs.intervalIntegrable_of_Icc order) (all.const_mul (size : ℝ))
    (fun clock mem => price.error tiny (track.bounded mem) (entry - clock))).trans
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const remainder,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (track.gap_mass box pos tiny)) size.coe_nonneg

theorem interval_split (cont : Continuous value) (beginAt finish pivot ref : ℝ) :
    (∫ pos in beginAt..finish, value pos) = (∫ pos in pivot..ref, value pos) +
      (∫ pos in ref..finish, value pos) - (∫ pos in pivot..beginAt, value pos) := by
  rw [intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]

theorem Station.weighted (station : Station curve speed cut root level)
    (regular : ContDiff ℝ 1 weight) (positive : 0 < scale) :
    ∃ cost bend : ℝ, 0 ≤ cost ∧ 0 ≤ bend ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
    ∀ entry initial path stop, station.Run eps bias entry initial path stop →
      |integral speed weight bias stop path - reduced curve speed weight cut root -
        (entry - level) * integrand speed weight 0 root| ≤ cost * eps + bend * (entry - level) ^ 2 := by
  obtain ⟨value, size, price⟩ := station.box.price regular
  let span := curve station.hi - curve station.lo
  let rate := decay station.small station.large
  let bound := ceiling station.small station.large
  have spanPos : 0 < span := sub_pos.mpr (station.box.mono (left_mem_Icc.mpr station.box.order.le)
    (right_mem_Icc.mpr station.box.order.le) station.box.order)
  have lengthPos := station.window.long.trans station.window.order
  have ratePos : 0 < rate := station.box.decay_pos
  have boundPos : 0 < bound := station.box.ceiling_pos
  let cost := size * (station.length * scale + (span + station.length) / rate) +
    (size + |value (curve cut)|) * bound
  refine ⟨cost, size, by unfold cost; positivity, size.coe_nonneg, ?_⟩
  have small : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have narrow : Tendsto (fun eps : ℝ => scale * eps) (𝓝[>] 0) (𝓝 0) := by simpa using small.const_mul scale
  have tiny : Tendsto (fun eps : ℝ => bound * eps) (𝓝[>] 0) (𝓝 0) := by simpa using small.const_mul bound
  filter_upwards [self_mem_nhdsWithin, station.box.slope_bound station.window.long,
    narrow.eventually (ge_mem_nhds station.box.positive), tiny.eventually (ge_mem_nhds zero_lt_one)]
    with eps member slopeBound near short
  have pos : 0 < eps := member
  intro bias control entry initial path stop run
  have good := control.trans near
  have first := Ioo_subset_Icc_self station.window.inside
  have last : root ∈ Icc station.lo station.hi := ⟨first.1.trans station.inner.1.le, station.inner.2.le⟩
  have stopPos := station.window.long.trans run.inside.1
  have runShort := run.track.restrict ⟨stopPos.le, run.inside.2.le⟩
  have error := runShort.replacement station.box pos good price regular.continuous
  have costBound : size * (stop * |bias| + (span + stop) * (eps / rate)) ≤
      size * (station.length * scale + (span + station.length) / rate) * eps := by
    apply le_trans _ (le_of_eq (show size * (station.length * (scale * eps) + (span + station.length) * (eps / rate)) = _ by ring))
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul run.inside.2.le control (abs_nonneg _) lengthPos.le)
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl run.inside.2.le) (div_pos pos ratePos).le)) size.coe_nonneg
  have exit := slopeBound _ good _ _ _ run.track _ (Ioo_subset_Icc_self run.inside)
  rw [slope, gap, run.hit, abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_sub_comm] at exit
  have atCut := interval_short price.regular exit short
  have atEntry := interval_deviation price.regular level entry
  have identity := interval_split price.regular.continuous (entry - stop) entry (curve cut) level
  have rootEq := price.agrees root last
  rw [station.exactLevel] at rootEq
  rw [price.reduced_eq station.box.toStrip first last, station.exactLevel, ← rootEq]
  have total := error.trans costBound
  change |(∫ pos in curve cut..entry - stop, value pos)| ≤ (size + |value (curve cut)|) * (bound * eps) at atCut
  unfold cost
  rw [add_mul]
  apply abs_le.mpr
  constructor <;> linarith only [identity, (abs_le.mp total).1, (abs_le.mp total).2,
    (abs_le.mp atCut).1, (abs_le.mp atCut).2, (abs_le.mp atEntry).1, (abs_le.mp atEntry).2]

end LongestPeriod.Branch

module

public import Canard.CriticalBalance

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def logWidth (delta : ℝ) := Real.log delta⁻¹

def bracket (factor delta : ℝ) := fromAction (factor * logWidth delta)

def lowMark := bracket (1 / 2)

def highMark := bracket 2

theorem logWidth_grows : Tendsto logWidth (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0)).inv_tendsto_nhdsGT_zero

theorem bracket_scale {factor : ℝ} (positive : 0 < factor) : Scale (𝓝[>] 0) id (bracket factor) := by
  have large := logWidth_grows.const_mul_atTop positive
  have grow := large.const_mul_atTop (inv_pos.mpr kappa_pos)
  have high : Tendsto (bracket factor) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp grow).congr fun delta => by
      simp only [Function.comp_apply, bracket, fromAction, div_eq_inv_mul]
  refine ⟨eventually_mem_nhdsWithin, high, ?_⟩
  have small := (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have bound := (small.const_mul factor).div_const kappa
  rw [mul_zero, zero_div] at bound
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [self_mem_nhdsWithin, high.eventually_gt_atTop 1, large.eventually_gt_atTop 0]
    with delta mem big good
  have pos : 0 < delta := mem
  have depth := zero_lt_one.trans big
  have order : kappa * bracket factor delta ≤ factor * logWidth delta := by
    have le : 1 ≤ √(bracket factor delta) := Real.one_le_sqrt.mpr big.le
    have actual : action (bracket factor delta) = factor * logWidth delta := action_fromAction good
    apply le_trans _ actual.le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right depth.le le) kappa_pos.le
  rw [id_eq, Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos pos 2) depth), le_div_iff₀' kappa_pos]
  have basic : logWidth delta ≤ delta⁻¹ := Real.log_le_self (inv_nonneg.mpr pos.le)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (order.trans (mul_le_mul_of_nonneg_left basic positive.le)) (sq_nonneg _)).trans_eq
    (by field_simp)

theorem low_scale : Scale (𝓝[>] 0) id lowMark := bracket_scale (by norm_num)

theorem high_scale : Scale (𝓝[>] 0) id highMark := bracket_scale (by norm_num)

theorem bracket_order : ∀ᶠ delta in 𝓝[>] 0, 0 < lowMark delta ∧ lowMark delta < highMark delta ∧
    action (lowMark delta) = logWidth delta / 2 ∧ action (highMark delta) = 2 * logWidth delta := by
  filter_upwards [logWidth_grows.eventually_gt_atTop 0, low_scale.recedes.eventually_gt_atTop 0,
    high_scale.recedes.eventually_gt_atTop 0] with delta pos left right
  have one : action (lowMark delta) = logWidth delta / 2 :=
    (action_fromAction (by positivity : 0 < 1 / 2 * logWidth delta)).trans (by ring)
  have two : action (highMark delta) = 2 * logWidth delta := action_fromAction (by positivity)
  refine ⟨left, ?_, one, two⟩
  by_contra! contrary
  rcases contrary.eq_or_lt with same | earlier
  · rw [same] at two
    linarith
  linarith [action_strict right earlier]

theorem escape_bracket {prop : Plane → Prop} (event : ∀ᶠ data in escaping, prop data) :
    ∀ᶠ delta in 𝓝[>] 0, ∀ label ∈ Icc (lowMark delta) (highMark delta), prop (delta, label) := by
  obtain ⟨bounds, positive, works⟩ := escaping_basis.eventually_iff.mp event
  filter_upwards [self_mem_nhdsWithin, low_scale.small.eventually_lt_const positive.1,
    low_scale.recedes.eventually_gt_atTop bounds.2.1, high_scale.shallow.eventually_lt_const positive.2.2]
    with delta pos short big near
  intro label mem
  have first := big.trans_le mem.1
  exact works ⟨⟨pos, short⟩, first, mul_pos (pow_pos pos 2) (positive.2.1.trans first),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left mem.2 (sq_nonneg _)) near⟩

theorem bracketed_scale {labels : ℝ → ℝ} (inside : ∀ᶠ delta in 𝓝[>] 0,
    labels delta ∈ Icc (lowMark delta) (highMark delta)) : Scale (𝓝[>] 0) id labels := by
  have toward : Tendsto (fun delta => (delta, labels delta)) (𝓝[>] 0) escaping := by
    apply tendsto_def.mpr
    intro domain near
    filter_upwards [inside, escape_bracket (eventually_mem_set.mpr near)] with delta mem all
    exact all _ mem
  exact ⟨eventually_mem_nhdsWithin, universal_scale.recedes.comp toward, universal_scale.shallow.comp toward⟩

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Assembled.peak_signs (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff) :
    ∀ᶠ data in escaping,
      (action data.2 ≤ logWidth data.1 / 2 → 0 < deriv (route.periodAt laps data.1) data.2) ∧
      (2 * logWidth data.1 ≤ action data.2 → deriv (route.periodAt laps data.1) data.2 < 0) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have level := built.level_limit localData basis
  have good := div_pos localData.positive (returnGain_pos localData.shape localData.bias localData.units basis)
  have correction := (level.log good.ne').div_atTop action_grows
  have limit := (built.factor_order localData.shape localData.bias localData.units).sub correction
  rw [sub_zero] at limit
  filter_upwards [limit.eventually_const_lt (by norm_num : (-3 : ℝ) / 2 < -1),
    limit.eventually_lt_const (by norm_num : (-1 : ℝ) < -3 / 4), level.eventually_const_lt good,
    built.factor_pos localData.shape localData.bias, built.derivative_balance localData,
    built.scale.recedes.eventually_gt_atTop 0] with data low high positive pos balance big
  change 0 < route.bare laps data at pos
  change -3 / 2 < (Real.log (route.bare laps data) - logWidth data.1) / action data.2 -
    Real.log (route.balanceLevel laps data) / action data.2 at low
  change (Real.log (route.bare laps data) - logWidth data.1) / action data.2 -
    Real.log (route.balanceLevel laps data) / action data.2 < -3 / 4 at high
  have power := action_pos big
  rw [← sub_div, lt_div_iff₀ power] at low
  rw [← sub_div, div_lt_iff₀ power] at high
  rw [balance.2]
  exact ⟨fun bound => mul_pos balance.1 (sub_pos.mpr ((Real.log_lt_log_iff positive pos).mp (by linarith))),
    fun bound => mul_neg_of_pos_of_neg balance.1 (sub_neg.mpr ((Real.log_lt_log_iff pos positive).mp (by linarith)))⟩

end LongestPeriod.Passage

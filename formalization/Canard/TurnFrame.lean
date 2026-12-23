module

public import Canard.FoldMotion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper width sign : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem turn_small : Tendsto Probe.width (atTurns route laps) (𝓝[>] 0) :=
  (tendsto_nhdsWithin_iff.mpr ⟨universal_scale.small, universal_scale.positive⟩).comp turn_center

theorem turn_pos : ∀ᶠ test in atTurns route laps, 0 < test.1.1 := turn_center.eventually universal_scale.positive

theorem turn_root : Tendsto (fun data : Plane => √(2 * data.2)) (stationaryFilter route laps) atTop :=
  (Real.tendsto_sqrt_atTop.comp (universal_scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).mono_left
    stationary_finer

theorem turn_flat {values : Plane → ℝ → ℝ}
    (reg : ∀ᶠ data in escaping, DifferentiableAt ℝ (values data) data.2)
    (flat : FlatError (fun data => deriv (values data) data.2)) (sign : ℝ) (order : ℕ) :
    Drift (atTurns route laps) (fun test => test.2 * test.1.1 ^ order) (fun test => values test.1 test.1.2)
      (fun test => values test.1 (shift sign test).2) 0 := by
  apply (drift_iff (scale := fun data => data.1 ^ order) sign (reg.filter_mono stationary_finer)).mpr
  have result := (((flat.power order).mono_left stationary_finer).div_atTop
    (turn_root (route := route) (laps := laps))).mul_const sign
  rw [zero_mul] at result
  exact result.congr fun data => by ring

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control units

theorem turn_bias (sign : ℝ) (order : ℕ) : Drift (atTurns route laps) (fun test => test.2 * test.1.1 ^ order)
    (fun test => (laps test.1).bias) (fun test => (laps (shift sign test)).bias) 0 :=
  turn_flat (values := fun data => biasAt laps data.1) ((built.projection shape control units).mono
    fun _ projected => projected.derivative.1.differentiableAt (by simp)) (built.bias_flat shape control units) sign order

theorem fold_side (unit : |sign| = 1) : ∀ᶠ test in atTurns route laps,
    FoldSide fast slow fold route.eta test.1.1 (route.eta / test.1.1 ^ 2) (markAt laps test.1)
      (markAt laps (shift sign test)) (radius test) (tolerance test) := by
  have enter := built.passage.entrance
  let factor := 1 + 4 * (-fold)
  have neg := neg_pos.mpr shape.negative
  have cost : 1 ≤ factor := le_add_of_nonneg_right (by positivity)
  have pos := zero_lt_one.trans_le cost
  have small := (built.turn_bias shape control units sign 36).abs.const_mul factor
  rw [abs_zero, mul_zero] at small
  have target := turn_side (route := route) (laps := laps) sign
  have origin := turn_center (route := route) (laps := laps)
  filter_upwards [origin.eventually enter.strips, target.eventually enter.strips,
    origin.eventually enter.escape.interior, target.eventually enter.escape.interior,
    target.eventually (built.scale.recedes.eventually_gt_atTop 1), step_ne, label_bound unit,
    origin.eventually (enter.position_lip shape control), origin.eventually (built.scale.small.eventually_le_const zero_lt_one),
    small.eventually_le_const zero_lt_one] with test central shifted valid other big ne label lip short tiny
  let data := test.1
  let edge := shift sign test
  let cap := route.eta / data.1 ^ 2
  have positive : 0 < test.1.1 := central.pos
  have shiftSmall : factor * |(laps edge).bias - (laps data).bias| ≤ tolerance test := by
    rw [abs_mul, abs_of_pos (pow_pos positive 36), ← mul_div_assoc,
      div_le_iff₀ (mul_pos (abs_pos.mpr ne) (pow_pos positive 36)), one_mul, mul_comm |test.2|] at tiny
    exact tiny
  have shortStep : tolerance test ≤ |test.2| / test.1.1 ^ 2 := by
    rw [tolerance, le_div_iff₀ (pow_pos positive 2)]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ positive.le short)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ positive.le short))
  have move : |test.2| ≤ |test.2| / test.1.1 ^ 2 :=
    (le_div_iff₀ (pow_pos positive 2)).mpr (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ positive.le short))
  have span : radius test = |test.2| / test.1.1 ^ 2 + |test.2| / test.1.1 ^ 2 := by unfold radius; ring
  have wide : |test.2| / test.1.1 ^ 2 ≤ radius test := span.ge.trans' (le_add_of_nonneg_right (by positivity))
  refine ⟨central, shifted, valid, other, label.trans (move.trans wide),
    (le_mul_of_one_le_left (abs_nonneg _) cost).trans shiftSmall, shortStep.trans wide, ?_⟩
  intro point mem
  have fixed := (lip edge.2 ⟨big, other.2⟩ point mem).trans (div_le_div_of_nonneg_right label (sq_nonneg _))
  have actual := shifted.lateral_change (shot_spec shape control shifted.box (Ioo_subset_Icc_self other)) central
    (shot_spec shape control central.box (Ioo_subset_Icc_self other)) shape control mem
  have tinyPos : dist (positionAt fast slow fold test.1.1 cap (markAt laps edge) point)
      (positionAt fast slow fold test.1.1 cap (fixedParam (markAt laps data) (markAt laps edge)) point) ≤
      tolerance test := by
    rw [Real.dist_eq]
    exact actual.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans shiftSmall)
  exact ⟨(dist_triangle _ _ _).trans ((add_le_add (tinyPos.trans shortStep) fixed).trans_eq span.symm),
    fixed.trans wide, tinyPos⟩

theorem fold_pair (wide : 0 < width) : ∀ᶠ test in atTurns route laps,
    FoldPair fast slow fold route.eta test.1.1 (route.eta / test.1.1 ^ 2) (markAt laps test.1)
      (markAt laps (shift 1 test)) (markAt laps (shift (-1) test)) width (radius test) (tolerance test) := by
  filter_upwards [built.fold_side shape control units abs_one,
    built.fold_side shape control units (show |(-1 : ℝ)| = 1 by norm_num), rad_small.eventually_le_const wide]
    with test one two valid
  exact ⟨one, two, valid⟩

end Assembled
end LongestPeriod.Passage

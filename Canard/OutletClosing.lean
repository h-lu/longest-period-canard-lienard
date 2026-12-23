module

public import Canard.OutletRegular

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

variable {fast slow : ℝ → ℝ} {fold height delta step change time : ℝ}
  {route : Route fast slow fold height} {arc : Map} {parts : Plane → Pieces} {base data : Plane}
  {part other : Pieces} {curve : ℝ → Plane}

def influence (route : Route fast slow fold height) (delta : ℝ) :=
  2 * Central.weight (delta ^ 3) route.cut route.low route.high route.scale

theorem Raw.response (run : Raw route delta arc data part) (next : Raw route delta arc base other)
    (ready : route.Ready (delta ^ 3)) :
    influence route delta * (|data.2 - base.2| - route.gain (delta ^ 3) *
      (|data.2 - base.2| + |data.1 - base.1| + |inlet route arc data - inlet route arc base|)) ≤
      delta ^ 3 * |part.gap - other.gap| := by
  let edge := |data.2 - base.2| + |data.1 - base.1| + |inlet route arc data - inlet route arc base|
  have pos := ready.positive
  have nonneg : 0 ≤ edge := by unfold edge; positivity
  have param : |data.2 - base.2| ≤ 3 * edge := by
    unfold edge
    linarith [abs_nonneg (data.1 - base.1), abs_nonneg (inlet route arc data - inlet route arc base)]
  have fixed : ∀ value : ℝ, |value - value| ≤ 3 * edge := fun value => by simp [nonneg]
  have jump := run.jump.stability next.jump pos run.bounded next.bounded ready.short route.port
    (right_mem_Icc.mpr route.channel.order.le)
  have endGap : |part.jump route.port - other.jump route.port| ≤ 3 * edge := by
    unfold edge
    linarith [mul_le_mul_of_nonneg_right ready.short (abs_nonneg (data.2 - base.2)),
      abs_nonneg (inlet route arc data - inlet route arc base), abs_nonneg (data.1 - base.1), abs_nonneg (data.2 - base.2)]
  have beginGap : |-inlet route arc data - -inlet route arc base| ≤ 3 * edge := by
    rw [neg_sub_neg, abs_sub_comm]
    unfold edge
    linarith [abs_nonneg (data.1 - base.1), abs_nonneg (data.2 - base.2)]
  have negGap : |-data.2 - -base.2| ≤ 3 * edge := by rwa [neg_sub_neg, abs_sub_comm]
  have left := route.sections.middlePart.datum_bound ready.first pos run.legs.first next.legs.first
    (by rw [abs_neg]; exact run.tiny) (by rw [abs_neg]; exact next.tiny) negGap (fixed _) beginGap
  have right := route.sections.rightPart.datum_bound ready.last pos run.legs.last next.legs.last
    run.tiny next.tiny param endGap (fixed _)
  rw [← run.first, ← next.first] at left
  rw [← run.last, ← next.last] at right
  have one : route.sections.middlePart.factor * (3 * edge) ≤ route.factor * edge := by
    unfold Route.factor
    linarith only [mul_le_mul_of_nonneg_right (le_max_left route.sections.middlePart.factor
      route.sections.rightPart.factor) nonneg]
  have two : route.sections.rightPart.factor * (3 * edge) ≤ route.factor * edge := by
    unfold Route.factor
    linarith only [mul_le_mul_of_nonneg_right (le_max_right route.sections.middlePart.factor
      route.sections.rightPart.factor) nonneg]
  apply le_trans _ (run.pair.gap_bound next.pair route.corridor.toBand pos run.tiny ready.long
    (left.trans (div_le_div_of_nonneg_right one pos.le)) (right.trans (div_le_div_of_nonneg_right two pos.le)))
  exact le_of_eq (by unfold Route.gain influence edge; ring)

theorem kernel_bound (ready : route.Ready (delta ^ 3)) (runs : ∀ᶠ data in 𝓝 base, Raw route delta arc data (parts data))
    (smooth : ContDiffAt ℝ ∞ (inlet route arc) base) (diff : HasDerivAt curve (step, change) time)
    (center : curve time = base) (zero : HasDerivAt (fun param => discrepancy parts (curve param)) 0 time) :
    |change| ≤ route.gain (delta ^ 3) * (|change| + |step| + |fderiv ℝ (inlet route arc) base (step, change)|) := by
  subst base
  have enter := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt time diff
  have first := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time diff
  have last := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time diff
  have prices := last.tendsto_slope.abs.add first.tendsto_slope.abs |>.add enter.tendsto_slope.abs
  have lower := (last.tendsto_slope.abs.sub (prices.const_mul (route.gain (delta ^ 3)))).const_mul (influence route delta)
  have upper := zero.tendsto_slope.abs.const_mul (delta ^ 3)
  rw [abs_zero, mul_zero] at upper
  have positive := mul_pos (by norm_num : (0 : ℝ) < 2)
    (route.corridor.toBand.weight_pos ready.positive route.scale)
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ positive
  refine le_of_tendsto_of_tendsto lower upper ?_
  filter_upwards [self_mem_nhdsWithin, (diff.continuousAt.tendsto.eventually runs).filter_mono nhdsWithin_le_nhds]
    with param ne current
  have comparison := current.response runs.self_of_nhds ready
  have gap : 0 < |param - time| := abs_pos.mpr (sub_ne_zero.mpr ne)
  simp only [slope_def_field, abs_div, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, discrepancy, ← add_div, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right comparison gap.le

end LongestPeriod.Outlet

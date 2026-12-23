module

public import Canard.LevelArch

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure AxisRule (horizontal vertical : ℝ → ℝ) : Prop where
  west : Continuous horizontal
  level : Continuous vertical
  crosses : ∀ time, horizontal time = 0 → deriv horizontal time = vertical time ∧ vertical time ≠ 0
  upward : ∀ time, horizontal time < 0 → 0 < deriv vertical time
  downward : ∀ time, 0 < horizontal time → deriv vertical time < 0

variable {horizontal vertical : ℝ → ℝ} {start stop time : ℝ}

theorem negative_gap (cont : Continuous horizontal) (ordered : start < stop) (first : horizontal start = 0)
    (last : horizontal stop = 0) (direction : deriv horizontal start < 0) :
    ∃ endTime ∈ Ioc start stop, horizontal endTime = 0 ∧ ∀ point ∈ Ioo start endTime, horizontal point < 0 := by
  have near : ∀ᶠ point in 𝓝[>] start, horizontal point < 0 := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg direction first).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with point sign (after : start < point)
    exact sign_eq_neg_one_iff.mp (sign.trans (sign_neg (sub_neg.mpr after)))
  obtain ⟨radius, high, negative⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  obtain ⟨edge, after, before⟩ := exists_between (lt_min (show start < radius from high) ordered)
  obtain ⟨low, early⟩ := lt_min_iff.mp before
  have compact := (isCompact_Icc (a := edge) (b := stop)).inter_right (isClosed_eq cont (continuous_const (y := 0)))
  obtain ⟨endTime, ⟨bounds, hit⟩, least⟩ := compact.exists_isLeast ⟨stop, right_mem_Icc.mpr early.le, last⟩
  refine ⟨endTime, ⟨after.trans_le bounds.1, bounds.2⟩, hit, ?_⟩
  intro point mem
  rcases le_total point edge with below | above
  · exact negative ⟨mem.1, below.trans_lt low⟩
  by_contra! large
  have small : horizontal edge < 0 := negative ⟨after, low⟩
  obtain ⟨root, inside, zero⟩ := intermediate_value_Icc above cont.continuousOn ⟨small.le, large⟩
  exact (inside.2.trans_lt mem.2).not_ge (least ⟨⟨inside.1, inside.2.trans (mem.2.le.trans bounds.2)⟩, zero⟩)

namespace AxisRule
variable (rule : AxisRule horizontal vertical)
include rule

theorem reflect : AxisRule (-horizontal) (-vertical) := by
  refine ⟨rule.west.neg, rule.level.neg, ?_, ?_, ?_⟩
  · intro point hit
    have eq := rule.crosses point (neg_eq_zero.mp hit)
    exact ⟨deriv.neg.trans (congrArg Neg.neg eq.1), neg_ne_zero.mpr eq.2⟩
  · intro point small
    rw [deriv.neg, neg_pos]
    exact rule.downward point (neg_neg_iff_pos.mp small)
  intro point big
  rw [deriv.neg, neg_neg_iff_pos]
  exact rule.upward point (neg_pos.mp big)

theorem arch (ordered : start < stop) (first : horizontal start = 0) (last : horizontal stop = 0)
    (side : ∀ point ∈ Ioo start stop, horizontal point < 0) : Arch horizontal vertical start stop := by
  refine ⟨ordered, first, last, side, rule.west, rule.level, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) rule.level.continuousOn
  rw [interior_Icc]
  exact fun _ mem => rule.upward _ (side _ mem)

theorem ends (arc : Arch horizontal vertical start stop) : vertical start < 0 ∧ 0 < vertical stop := by
  have one := rule.crosses _ arc.first
  have two := rule.crosses _ arc.last
  constructor
  · by_contra! bad
    have sign := eventually_nhdsWithin_sign_eq_of_deriv_pos (one.1.trans_gt (bad.lt_of_ne one.2.symm)) arc.first
    obtain ⟨point, near, inside⟩ := ((sign.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT arc.order))).exists
    exact (arc.side _ inside).not_ge (sign_eq_one_iff.mp (near.trans (sign_pos (sub_pos.mpr inside.1)))).le
  by_contra! bad
  have sign := eventually_nhdsWithin_sign_eq_of_deriv_neg (two.1.trans_lt (bad.lt_of_ne two.2)) arc.last
  obtain ⟨point, near, inside⟩ := ((sign.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT arc.order))).exists
  exact (arc.side _ inside).not_ge (sign_eq_one_iff.mp (near.trans (sign_pos (sub_pos.mpr inside.2)))).le

theorem next_arch (ordered : start < stop) (first : horizontal start = 0) (last : horizontal stop = 0)
    (low : vertical start < 0) (lowLast : vertical stop < 0) :
    ∃ next ∈ Ioo start stop, Arch horizontal vertical start next := by
  obtain ⟨next, mem, hit, side⟩ := negative_gap rule.west ordered first last ((rule.crosses _ first).1.trans_lt low)
  have arc := rule.arch mem.1 first hit side
  exact ⟨next, ⟨mem.1, mem.2.lt_of_ne (fun eq => lowLast.not_ge (eq ▸ (rule.ends arc).2.le))⟩, arc⟩

theorem previous_arch (ordered : start < stop) (first : horizontal start = 0) (last : horizontal stop = 0)
    (high : 0 < vertical start) (highLast : 0 < vertical stop) :
    ∃ prev ∈ Ioo start stop, Arch horizontal vertical prev stop := by
  have neg : deriv (fun point => horizontal (-point)) (-stop) < 0 := by
    rw [deriv_comp_neg, neg_neg, (rule.crosses _ last).1, neg_neg_iff_pos]
    exact highLast
  obtain ⟨prev, mem, hit, side⟩ := negative_gap (rule.west.comp continuous_neg) (neg_lt_neg ordered)
    (by simpa using last) (by simpa using first) neg
  have before : -prev < stop := neg_lt.mp mem.1
  have arc := rule.arch before hit last (fun point here => by
    simpa using side (-point) ⟨neg_lt_neg here.2, neg_lt.mp here.1⟩)
  have after : start ≤ -prev := le_neg.mpr mem.2
  exact ⟨-prev, ⟨after.lt_of_ne (fun eq => high.not_ge (eq.symm ▸ (rule.ends arc).1.le)), before⟩, arc⟩

end AxisRule
end LongestPeriod.Competitor

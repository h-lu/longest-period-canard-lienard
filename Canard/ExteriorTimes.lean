module

public import Canard.CycleCluster

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod
open Competitor

def exteriorTimes {fast : ℝ → ℝ} {fold height : ℝ} (shape : H1 fast fold height) (slow : ℝ → ℝ)
    (eps radius low high : ℝ) (strand : Set PairSpace) : Set ℝ :=
  {time | time ∈ Icc low high ∧ ∃ pair : PairSpace, dist pair (transition shape) < radius ∧
    Cycle (field fast slow eps pair.1) pair.2 time ∧ pair ∉ strand}

structure Collar {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (eps radius low high : ℝ) (strand : Set PairSpace) : Prop where
  positive : 0 < eps
  narrow : radius < height / 2
  floor : 0 < low
  smooth : SmoothStrand fast slow lower upper eps strand
  component : ∃ anchor, strand = connectedComponentIn (regularPairs fast slow lower upper eps) anchor
  all : ∀ pair : PairSpace, dist pair (transition shape) < radius → ∀ time,
    Cycle (field fast slow eps pair.1) pair.2 time → pair.1 ∈ Ioo lower upper ∧ time ≤ high ∧
      (∃ curve, SectionChart fast slow eps pair.1 pair.2 time curve) ∧
      (pair ∉ strand → ¬ Critical fast slow eps pair.1 pair.2 time ∧
        (low ≤ time → dist pair (transition shape) < radius / 2))

variable {fast slow : ℝ → ℝ} {fold height lower upper eps radius low high : ℝ} {strand : Set PairSpace}
  {shape : H1 fast fold height} {control : H2 slow fold lower upper}

namespace Collar
variable (collar : Collar shape control eps radius low high strand)
include collar

theorem compact : IsCompact (exteriorTimes shape slow eps radius low high strand) := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro along member
  have good : ∀ᶠ time in (along : Filter ℝ), time ∈ exteriorTimes shape slow eps radius low high strand :=
    Ultrafilter.mem_coe.mpr member
  obtain ⟨duration, band, limit⟩ := compact_ultralimit (along := along) (values := id) isCompact_Icc
    (good.mono fun _ data => data.1)
  obtain ⟨pairs, actual⟩ := Passage.eventually_select (good.mono fun _ data => data.2)
  have cluster : ∀ᶠ time in (along : Filter ℝ), (pairs time).1 ∈ Icc lower upper ∧
      Cycle (field fast slow eps (pairs time).1) (pairs time).2 time ∧ dist (pairs time) (transition shape) < radius / 2 := by
    filter_upwards [actual, good] with time data ready
    have result := collar.all _ data.1 time data.2.1
    exact ⟨Ioo_subset_Icc_self result.1, data.2.1, (result.2.2.2 data.2.2).2 ready.1.1⟩
  have positive : 0 < radius := by
    obtain ⟨time, data⟩ := actual.exists
    exact dist_nonneg.trans_lt data.1
  obtain ⟨pair, near, small, least, cycle⟩ := cycle_cluster (along := along) (pairs := pairs) shape control
    ((half_lt_self positive).trans collar.narrow) (collar.floor.trans_le band.1) limit cluster
  have close := small.trans_lt (half_lt_self positive)
  obtain ⟨curve, chart⟩ := (collar.all pair close least cycle).2.2.1
  have same : duration = least := tendsto_nhds_unique limit
    (chart.period_limit (times := id) shape control near (actual.mono fun _ data => data.2.1))
  subst least
  refine ⟨duration, ⟨band, pair, close, cycle, ?_⟩, tendsto_id'.mp limit⟩
  intro included
  obtain ⟨time, data, inside⟩ := (actual.and (near.eventually (collar.smooth.near shape control included))).exists
  exact data.2.2 (inside time data.2.1)

theorem empty : exteriorTimes shape slow eps radius low high strand = ∅ := by
  by_contra nonempty
  obtain ⟨⟨band, pair, near, cycle, outside⟩, best⟩ := collar.compact.isGreatest_sSup (nonempty_iff_ne_empty.mpr nonempty)
  obtain ⟨inside, _, ⟨curve, chart⟩, excluded⟩ := collar.all pair near _ cycle
  have regular : pair ∈ regularPairs fast slow lower upper eps := ⟨inside, _, _, chart⟩
  have other := component_smooth shape control collar.positive regular
  have apart : ∀ candidate ∈ connectedComponentIn (regularPairs fast slow lower upper eps) pair, candidate ∉ strand := by
    intro candidate member included
    obtain ⟨anchor, same⟩ := collar.component
    rw [same] at included outside
    rw [connectedComponentIn_eq included, ← connectedComponentIn_eq member] at outside
    exact outside (mem_connectedComponentIn regular)
  have inBall := (chart.toRegularAt.pair_continuous shape control).tendsto
  rw [chart.toRegularAt.pair_eq] at inBall
  have maximum : IsLocalMax curve.periods curve.base := by
    filter_upwards [other.around (mem_connectedComponentIn regular) chart,
      (inBall.dist tendsto_const_nhds).eventually_lt_const near, chart.on_pairs inside] with param member close data
    rw [chart.period]
    rcases le_total low (curve.periods param) with long | short
    · have actual := data.2.toRegularAt.cycle
      have bound := (collar.all _ close _ actual).2.1
      exact best ⟨⟨long, bound⟩, _, close, actual, apart _ member⟩
    exact short.trans band.1
  exact (excluded outside).1 ⟨curve, chart.toRegularAt, maximum.deriv_eq_zero⟩

theorem contains {pair : PairSpace} {time : ℝ} (near : dist pair (transition shape) < radius)
    (cycle : Cycle (field fast slow eps pair.1) pair.2 time) (long : low ≤ time) : pair ∈ strand := by
  by_contra outside
  have member : time ∈ exteriorTimes shape slow eps radius low high strand :=
    ⟨⟨long, (collar.all _ near _ cycle).2.1⟩, pair, near, cycle, outside⟩
  rw [collar.empty] at member
  exact member

end Collar
end LongestPeriod

module

public import Canard.OutletImplicit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

structure ChartData where
  arc : Map
  parts : Plane → Pieces
  solve : ℝ → ℝ
  deriving Inhabited

variable {fast slow : ℝ → ℝ} {fold height lower upper delta exit bias : ℝ}
  {route : Route fast slow fold height} {info : ChartData}

def ChartData.atLevel (info : ChartData) (level : ℝ) := info.parts (track info.solve level)

def ChartData.duration (info : ChartData) (route : Route fast slow fold height) (delta level : ℝ) :=
  durationAt route delta info.arc (track info.solve level) (info.atLevel level)

def ChartData.orbit (info : ChartData) (route : Route fast slow fold height) (delta level : ℝ) :=
  trace route delta info.arc (track info.solve level) (info.atLevel level)

def ChartData.start (info : ChartData) (route : Route fast slow fold height) (level : ℝ) :=
  inlet route info.arc (track info.solve level)

def ChartData.cost (info : ChartData) (route : Route fast slow fold height) (level : ℝ) :=
  elapsed info.arc (height - route.eta) (track info.solve level)

abbrev Solved (route : Route fast slow fold height) (delta exit bias : ℝ) (info : ChartData) :=
  Local route delta exit bias info.arc info.parts info.solve

namespace Solved
variable (solution : Solved route delta exit bias info)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include solution

theorem segment : ∀ᶠ level in 𝓝 exit,
    Central.Segment fast slow (delta ^ 3) (info.solve level) route.cut route.low route.high (info.atLevel level).center ∧
    ContDiffAt ℝ ∞ info.solve level ∧
    ContDiffAt ℝ ∞ (fun input => (info.atLevel input).center route.cut) level := by
  filter_upwards [solution.follows] with level good
  refine ⟨good.1.raw.pair.segment (sub_eq_zero.mp good.2.1), good.2.2.snd, ?_⟩
  exact (good.1.edge.comp level good.2.2).congr_of_eventuallyEq (Eventually.of_forall fun input =>
    (info.atLevel input).finish route.sections.positive)

include shape control

theorem periods : ∀ᶠ level in 𝓝 exit, ContDiffAt ℝ ∞ (info.duration route delta) level := by
  let project := fun input : Plane => input.1
  have lift : Tendsto project (𝓝 (exit, bias)) (𝓝 exit) := continuousAt_fst
  have center := Central.Segment.regular_time (base := (exit, bias))
    (bias := fun input => info.solve input.1) (paths := fun input => (info.atLevel input.1).center)
    shape control route.corridor.toBand solution.ready.positive (by
      filter_upwards [lift.eventually solution.segment] with data good
      exact ⟨good.1, good.2.1.comp data (f := Prod.fst) contDiffAt_fst,
        good.2.2.comp data (f := Prod.fst) contDiffAt_fst⟩)
  have near : Tendsto (fun input => (input, bias)) (𝓝 exit) (𝓝 (exit, bias)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [near.eventually center, solution.follows] with level first good
  exact (first.comp level (f := fun input => (input, bias)) (by fun_prop)).add (good.1.outer.comp level good.2.2)

theorem cycles : ∀ᶠ level in 𝓝 exit, ContDiffAt ℝ ∞ info.solve level ∧
    ContDiffAt ℝ ∞ (info.duration route delta) level ∧
    Cycle (field fast slow (delta ^ 3) (info.solve level)) (info.orbit route delta level) (info.duration route delta level) ∧
    (fold + route.radius, level) ∈ info.orbit route delta level := by
  filter_upwards [solution.periods shape control, solution.follows] with level reg spec
  exact ⟨spec.2.2.snd, reg, spec.1.raw.complete shape control solution.positive solution.ready spec.2.1,
    Or.inr (Raw.hit route info.arc (track info.solve level) (info.atLevel level) spec.1.raw.valid)⟩

theorem complete : ∀ᶠ data in 𝓝 (exit, bias), data.2 ∈ Icc lower upper → ∀ orbit duration,
    (Cycle (field fast slow (delta ^ 3) data.2) orbit duration ∧ (fold + route.radius, data.1) ∈ orbit) ↔
      info.solve data.1 = data.2 ∧ orbit = info.orbit route delta data.1 ∧ duration = info.duration route delta data.1 := by
  filter_upwards [solution.recovers shape control, continuousAt_fst (solution.cycles shape control)]
    with data correct valid mem orbit duration
  constructor
  · rintro ⟨cycle, point⟩
    obtain ⟨same, one, two⟩ := correct mem orbit duration cycle point
    have eq : track info.solve data.1 = data := Prod.ext rfl same
    exact ⟨same, by unfold ChartData.orbit ChartData.atLevel; rw [eq]; exact one,
      by unfold ChartData.duration ChartData.atLevel; rw [eq]; exact two⟩
  rintro ⟨same, rfl, rfl⟩
  rw [← same]
  exact valid.2.2

end Solved
end LongestPeriod.Outlet

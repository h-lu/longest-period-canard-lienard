module

public import Canard.OutletAccess

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta exit bias : ℝ}
  {route : Route fast slow fold height} {arc : Map} {parts : Plane → Pieces} {base : Plane}

def unpaid (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (parts : Plane → Pieces) (data : Plane) :=
  Branch.outerTime slow (delta ^ 3) data.2 (parts data).first (parts data).last (parts data).before
    (parts data).after (travel route delta arc data (parts data))

def discrepancy (parts : Plane → Pieces) (data : Plane) := (parts data).gap

structure Regular (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (parts : Plane → Pieces)
    (data : Plane) : Prop where
  raw : Raw route delta arc data (parts data)
  entry : ContDiffAt ℝ ∞ (fun input => (parts input).jump route.port) data
  first : ContDiffAt ℝ ∞ (fun input => (parts input).first) data
  last : ContDiffAt ℝ ∞ (fun input => (parts input).last) data
  edge : ContDiffAt ℝ ∞ (fun input => (parts input).right route.cut) data
  outer : ContDiffAt ℝ ∞ (unpaid route delta arc parts) data
  smooth : ContDiffAt ℝ ∞ (discrepancy parts) data

theorem regular (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (ready : route.Ready (delta ^ 3))
    (chart : Chart fast slow (height - route.eta) (fold + route.radius) delta bias exit path arc)
    (runs : ∀ᶠ data in 𝓝 (exit, bias), Raw route delta arc data (parts data)) :
    ∀ᶠ data in 𝓝 (exit, bias), Regular route delta arc parts data := by
  have jump := Jump.Channel.regular_end (paths := fun input => (parts input).jump) (channel := route.channel)
    (eps := delta ^ 3) shape control (runs.mono fun _ raw => raw.jump)
  have one := Branch.Station.regular_end (bias := fun input : Plane => -input.2)
    (entries := fun _ => height - route.eta) (initial := fun input => -inlet route arc input)
    (paths := fun input => (parts input).before) (hits := fun input => (parts input).first) (base := (exit, bias))
    ready.first ready.positive (by
      filter_upwards [chart.smooth, runs] with data info raw
      exact ⟨raw.legs.first, by rw [abs_neg]; exact raw.tiny, contDiffAt_snd.neg, contDiffAt_const, info.1.neg⟩)
  have two := Branch.Station.regular_end (bias := Prod.snd) (entries := fun input => (parts input).jump route.port)
    (initial := fun _ => route.port) (paths := fun input => (parts input).after) (hits := fun input => (parts input).last)
    (base := (exit, bias)) ready.last ready.positive (by
      filter_upwards [jump, runs] with data info raw
      exact ⟨raw.legs.last, raw.tiny, contDiffAt_snd, info.1, contDiffAt_const⟩)
  have edges : ∀ᶠ data in 𝓝 (exit, bias),
      ContDiffAt ℝ ∞ (fun input => (parts input).left route.cut) data ∧
      ContDiffAt ℝ ∞ (fun input => (parts input).right route.cut) data := by
    filter_upwards [one, two, jump, runs.eventually_nhds] with data first last info near
    constructor
    · exact ((contDiffAt_const.sub (contDiffAt_const.sub first.1)).div_const (delta ^ 3)).congr_of_eventuallyEq
        (near.mono fun _ run => run.first)
    exact ((contDiffAt_const.sub (info.1.sub last.1)).div_const (delta ^ 3)).congr_of_eventuallyEq
      (near.mono fun _ run => run.last)
  have origin {side : ℝ} {curves : Plane → ℝ → ℝ}
      (given : ∀ᶠ data in 𝓝 (exit, bias), Central.Graph fast slow (delta ^ 3) data.2 side 0 route.cut route.low
        route.high (curves data) ∧ ContDiffAt ℝ ∞ (fun input => curves input route.cut) data) :
      ∀ᶠ data in 𝓝 (exit, bias), ContDiffAt ℝ ∞ (fun input => curves input 0) data :=
    (Central.Graph.regular_end (paths := curves) (side := side) (high := route.high) (bias := Prod.snd) shape control
      ready.positive route.corridor.positive route.sections.positive.le
      (given.mono fun _ spec => ⟨spec.1, contDiffAt_snd, spec.2⟩)).mono fun _ info => info.1
  have minus := origin (side := -1) (curves := fun input => (parts input).left)
    ((runs.and edges).mono fun _ spec => ⟨spec.1.pair.minus, spec.2.1⟩)
  have plus := origin (side := 1) (curves := fun input => (parts input).right)
    ((runs.and edges).mono fun _ spec => ⟨spec.1.pair.plus, spec.2.2⟩)
  filter_upwards [runs, jump, one, two, edges, chart.smooth, minus, plus] with data raw info first last edge smooth left right
  exact ⟨raw, info.1, first.1, last.1, edge.2,
    (first.2.add ((smooth.2.div_const (delta ^ 3)).add info.2)).add last.2, left.sub right⟩

end LongestPeriod.Outlet

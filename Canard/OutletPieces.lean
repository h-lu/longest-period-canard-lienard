module

public import Canard.RegularCenter

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

structure Pieces where
  jump : ℝ → ℝ
  first : ℝ
  last : ℝ
  before : ℝ → ℝ
  after : ℝ → ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  deriving Inhabited

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta duration : ℝ}
  {route : Route fast slow fold height} {arc : Map} {data : Plane} {part : Pieces} {orbit : Set Plane}

def inlet (route : Route fast slow fold height) (arc : Map) := incoming arc (height - route.eta)

def travel (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (data : Plane) (part : Pieces) :=
  elapsed arc (height - route.eta) data / delta ^ 3 + Jump.time fast part.jump (fold + route.radius) route.port

def bridge (route : Route fast slow fold height) (arc : Map) (data : Plane) (part : Pieces) :=
  image arc (height - route.eta) data ∪ graphPiece part.jump (fold + route.radius) route.port

def Pieces.gap (part : Pieces) := part.left 0 - part.right 0

def Pieces.center (part : Pieces) := splice (fun pos => part.left (-pos)) part.right 0

def outside (route : Route fast slow fold height) (arc : Map) (data : Plane) (part : Pieces) :=
  Branch.outerArc (height - route.eta) (part.jump route.port) part.first part.last part.before part.after
    (bridge route arc data part)

def trace (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (data : Plane) (part : Pieces) :=
  Central.trace fast (delta ^ 3) route.cut part.center ∪ outside route arc data part

def durationAt (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (data : Plane) (part : Pieces) :=
  Central.time (delta ^ 3) route.cut part.center + Branch.outerTime slow (delta ^ 3) data.2 part.first part.last
    part.before part.after (travel route delta arc data part)

structure Raw (route : Route fast slow fold height) (delta : ℝ) (arc : Map) (data : Plane) (part : Pieces) : Prop where
  tiny : |data.2| ≤ route.scale * delta ^ 3
  bounded : |data.2| ≤ 1
  valid : Valid fast slow (height - route.eta) (fold + route.radius) delta arc data
  jump : route.channel.Run (delta ^ 3) data.2 data.1 part.jump
  legs : route.sections.Legs (delta ^ 3) data.2 (inlet route arc data) (part.jump route.port)
    part.first part.last part.before part.after
  pair : Central.Pair fast slow (delta ^ 3) data.2 route.cut route.low route.high part.left part.right
  first : part.left route.cut = Branch.datum (Branch.mirror fast) (delta ^ 3) (height - route.eta) route.cut part.first
  last : part.right route.cut = Branch.datum fast (delta ^ 3) (part.jump route.port) route.cut part.last

theorem Pieces.start (part : Pieces) (length : 0 < route.cut) : part.center (-route.cut) = part.left route.cut := by
  rw [center, splice_early _ _ (neg_nonpos.mpr length.le), neg_neg]

theorem Pieces.finish (part : Pieces) (length : 0 < route.cut) : part.center route.cut = part.right route.cut := by
  simp [center, splice, not_le.mpr length]

namespace Raw
variable (run : Raw route delta arc data part)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta)
  (ready : route.Ready (delta ^ 3))

theorem hit (route : Route fast slow fold height) (arc : Map) (data : Plane) (part : Pieces)
    (valid : Valid fast slow (height - route.eta) (fold + route.radius) delta arc data) :
    (fold + route.radius, data.1) ∈ outside route arc data part := by
  exact Or.inl (Or.inr (Or.inl ⟨data.1, right_mem_Icc.mpr valid.order.le,
    by simp only [valid.terminal]⟩))

include run shape control pos

theorem top : Branch.Bridge fast slow (height - route.eta) route.port (delta ^ 3) data.2
    (inlet route arc data) (part.jump route.port) (bridge route arc data part) (travel route delta arc data part) :=
  run.valid.bridge shape control pos route.sections.high.1 run.jump

include ready

theorem physical : TraceSegment (field fast slow (delta ^ 3) data.2) (outside route arc data part)
    (Central.point fast (delta ^ 3) (-route.cut) (part.left route.cut))
    (Central.point fast (delta ^ 3) route.cut (part.right route.cut))
    (Branch.outerTime slow (delta ^ 3) data.2 part.first part.last part.before part.after
      (travel route delta arc data part)) := by
  rw [run.first, run.last]
  exact run.legs.outside (run.top shape control pos) ready.positive (run.tiny.trans ready.first.1)
    (run.tiny.trans ready.last.1)

theorem complete (matchEq : part.gap = 0) : Cycle (field fast slow (delta ^ 3) data.2)
    (trace route delta arc data part) (durationAt route delta arc data part) := by
  have center : Central.Segment fast slow (delta ^ 3) data.2 route.cut route.low route.high part.center :=
    run.pair.segment (sub_eq_zero.mp matchEq)
  refine center.cycle shape route.corridor.toBand ready.positive ?_ (run.legs.avoid (run.top shape control pos))
  rw [part.start route.sections.positive, part.finish route.sections.positive]
  exact run.physical shape control pos ready

theorem identifies (member : data.2 ∈ Icc lower upper)
    (cycle : Cycle (field fast slow (delta ^ 3) data.2) orbit duration)
    (point : (fold + route.radius, data.1) ∈ orbit) :
    part.gap = 0 ∧ orbit = trace route delta arc data part ∧ duration = durationAt route delta arc data part := by
  have smooth := (smooth_field shape.smooth control.smooth (delta ^ 3) data.2).of_le
    (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have outer := run.physical shape control pos ready
  have here := hit route arc data part run.valid
  have supported := outer.on_cycle cycle smooth here point
  have band := route.corridor.toBand
  have firstHit := run.pair.minus.on_cycle shape control band ready.positive (by norm_num) cycle
    (by rw [neg_one_mul]; exact supported outer.endpoints.1)
  have lastHit := run.pair.plus.on_cycle shape control band ready.positive abs_one cycle
    (by rw [one_mul]; exact supported outer.endpoints.2)
  have same : part.gap = 0 := by
    obtain ⟨curve, peak, west, east, rfl, turns⟩ := Competitor.turns_exist shape control ready.positive member
      (control.equilibrium_at member) cycle
    have origin := left_mem_Icc.mpr band.length.le
    have lo := sub_lt_self (fast 0) (mul_pos ready.positive (band.positive.trans_le (run.pair.minus.bounded origin).1))
    have hi := sub_lt_self (fast 0) (mul_pos ready.positive (band.positive.trans_le (run.pair.plus.bounded origin).1))
    exact sub_eq_zero.mpr (mul_left_cancel₀ ready.positive.ne'
      (sub_right_inj.mp (turns.lower_unique lo firstHit hi lastHit)))
  exact ⟨same, cycle.common (run.complete shape control pos ready same) smooth point (Or.inr here)⟩

end Raw
end LongestPeriod.Outlet

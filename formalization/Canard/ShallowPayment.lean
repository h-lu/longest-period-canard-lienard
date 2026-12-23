module

public import Canard.ShallowJump

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage Varying

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height} {charts : Sample → Outlet.ChartData}

def before (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) : Branch.Sample Trial :=
  ⟨fun trial => -setting charts trial, fun _ => height - route.eta, fun trial => -input route charts trial,
    fun trial => (details charts trial).before, fun trial => (details charts trial).first⟩

def after (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) : Branch.Sample Trial :=
  ⟨setting charts, entry route charts, fun _ => route.port,
    fun trial => (details charts trial).after, fun trial => (details charts trial).last⟩

def middleCost (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (trial : Trial) :=
  Central.slowIntegral (fun _ => 1) route.cut (details charts trial).center

def rest (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (trial : Trial) :=
  middleCost route charts trial + ((before route charts).pay (Branch.reverseSpeed slow) (fun _ => 1) trial +
    jumpCost route charts trial + (after route charts).pay slow (fun _ => 1) trial)

namespace Catalog
variable (family : Catalog route lower upper boundary size price charts)
include family

theorem left : Branch.Paired (trialFilter route lower upper boundary) route.sections.middlePart width (shift route)
    ((before route charts).pull (original route)) (before route charts) 0 := by
  have tiny := family.tiny.neg
  have bias := family.bias_drift.neg
  have start := Drift.neg family.input_change
  rw [neg_zero] at tiny bias start
  refine Varying.paired (base := outlet route) route.sections.middlePart (before route charts) family.limits.delta
    ?_ tiny bias tendsto_const_nhds (Eventually.of_forall fun _ => continuousAt_const)
    (Drift.const (trialFilter route lower upper boundary) (shift route) (fun _ => height - route.eta)) start
  filter_upwards [family.covers] with sample record
  exact record.solved.follows.mono fun _ run => run.1.raw.legs.first

theorem right : Branch.Paired (trialFilter route lower upper boundary) route.sections.rightPart width (shift route)
    ((after route charts).pull (original route)) (after route charts) 1 := by
  obtain ⟨slope, _, approach⟩ := family.jump_change
  refine Varying.paired (base := outlet route) route.sections.rightPart (after route charts) family.limits.delta
    ?_ family.tiny family.bias_drift approach
    ?_ slope (Drift.const _ _ (fun _ => route.port))
  · filter_upwards [family.covers] with sample record
    exact record.solved.follows.mono fun _ run => run.1.raw.legs.last
  filter_upwards [family.covers] with sample record
  have good := record.solved.follows.self_of_nhds
  exact (good.1.entry.comp _ good.2.2).continuousAt

theorem central : Response (shallow fast slow fold height lower upper boundary) (outlet route)
    (middleCost route charts) 0 := by
  let sound := fun trial : Trial =>
    Outlet.Raw route (width trial) (charts trial.1).arc (Outlet.track (charts trial.1).solve trial.2)
      (details charts trial) ∧ Central.Segment fast slow (width trial ^ 3) (setting charts trial) route.cut
        route.low route.high (details charts trial).center
  have runs : ∀ᶠ test in trialFilter route lower upper boundary, sound (original route test) ∧ sound test := by
    apply Varying.both (prop := sound)
    filter_upwards [family.covers] with sample record
    filter_upwards [record.solved.follows, Outlet.Solved.segment record.solved] with level good segment
    exact ⟨good.1.raw, segment.1⟩
  have leftAt (test : Trial) (valid : sound test) :
      (before route charts).read (Branch.mirror fast) route.cut width test = (details charts test).center (-route.cut) :=
    valid.1.first.symm.trans ((details charts test).start route.sections.positive).symm
  have rightAt (test : Trial) (valid : sound test) :
      (after route charts).read fast route.cut width test = (details charts test).center route.cut :=
    valid.1.last.symm.trans ((details charts test).finish route.sections.positive).symm
  refine Central.payment_drift (fast := fast) (step := shift route) (widths := fun test => width test ^ 3)
    (paths := fun test => (details charts (original route test)).center) (biases := setting charts ∘ original route)
    (targets := setting charts) (others := fun test => (details charts test).center) (scale := route.scale)
    route.corridor.toBand (weight := fun _ => 1) continuousOn_const (Branch.cube_pos_limit family.small)
    (runs.mono fun _ good => good.2.1.tiny) (runs.mono fun _ good => good.1.2)
    (runs.mono fun _ good => good.2.2) family.bias_drift ?_ ?_
  · exact family.left.endpoint.congr (runs.mono fun _ good => leftAt _ good.1) (runs.mono fun _ good => leftAt _ good.2)
  exact family.right.endpoint.congr (runs.mono fun _ good => rightAt _ good.1) (runs.mono fun _ good => rightAt _ good.2)

theorem rest_drift : Response (shallow fast slow fold height lower upper boundary) (outlet route)
    (rest route charts) (1 / slow (LongestPeriod.right fast height)) := by
  have first := family.left.payment (weight := fun _ => 1) contDiff_const
  have last := family.right.payment (weight := fun _ => 1) contDiff_const
  have sum := Drift.add family.central ((first.add family.jump_change.2.1).add last)
  simp only [zero_mul, one_mul, zero_add, Branch.integrand, sub_zero] at sum
  exact sum

end Catalog
end LongestPeriod.Competitor

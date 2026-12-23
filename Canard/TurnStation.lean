module

public import Canard.TurnIncoming

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow curve speed : ℝ → ℝ} {fold height lower upper coeff sign gain cut root level : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ}
  {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane}

structure TurnStation (route : Route fast slow fold height) (laps : Plane → Lap)
    (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane) : Prop where
  valid : ∀ᶠ data in escaping, station.Run (data.1 ^ 3) (line.bias data) (line.entry data)
    (line.initial data) (line.path data) (line.stop data)
  tiny : Tendsto line.bias escaping (𝓝 0)
  near : Tendsto line.entry escaping (𝓝 level)
  regular : ∀ᶠ data in escaping, ContinuousAt (fun label => line.entry (data.1, label)) data.2
  param : ∀ sign order, TurnDrift route laps order line.bias sign 0
  start : ∀ sign, |sign| = 1 → TurnDrift route laps 3 line.initial sign 0
  drift : ∀ sign, ∃ gain, TurnDrift route laps 3 line.entry sign gain
  bias : TinyTurn route laps 29 (alongLap line.bias)
  initial : TinyTurn route laps 3 (alongLap line.initial)
  entry : TinyTurn route laps 3 (alongLap line.entry)

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem before_turn : TurnStation route laps route.sections.middlePart (route.beforeSample laps) := by
  have limit := built.passage.departure.biasSmall.neg
  rw [neg_zero] at limit
  have bias : TinyTurn route laps 29 (alongLap (fun data => (laps data).bias)) := TinyTurn.bias (by decide)
  have initial := (built.incoming_second localData).down (show 3 ≤ 26 by decide)
  constructor
  · exact built.runs.mono fun _ run => run.circuit.legs.first
  · exact limit
  · exact tendsto_const_nhds (x := height - route.eta)
  · exact Eventually.of_forall fun _ => continuousAt_const (y := height - route.eta)
  · intro sign order
    have result := (built.turn_bias localData.shape localData.bias localData.units sign order).neg
    rw [neg_zero] at result
    exact result
  · intro sign unit
    have result := (built.incoming_turn localData.shape localData.bias localData.units unit).neg
    rw [neg_zero] at result
    exact result
  · exact fun sign => ⟨0, TurnDrift.const route laps 3 (fun _ => height - route.eta) sign⟩
  · exact bias.lap_neg
  · exact initial.lap_neg
  · exact TinyTurn.lap_const route laps 3 (fun _ => height - route.eta)

theorem after_turn : TurnStation route laps route.sections.rightPart (route.afterSample laps) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have response := (built.jump_response localData.shape localData.bias localData.units basis).1
  exact ⟨built.runs.mono fun _ run => run.circuit.legs.last, built.passage.departure.biasSmall, response.approaches,
    response.regular.mono fun _ diff => diff.continuousAt, built.turn_bias localData.shape localData.bias localData.units,
    fun sign _ => TurnDrift.const route laps 3 (fun _ => route.port) sign,
    fun sign => ⟨_, built.port_turn localData basis sign⟩, TinyTurn.bias (by decide),
    TinyTurn.lap_const route laps 3 (fun _ => route.port), (built.jump_turn localData).1⟩

end Assembled

namespace TurnStation
variable (turn : TurnStation route laps station line)
include turn

theorem close (sign : ℝ) {radii : Plane → ℝ} (pos : ∀ᶠ data in escaping, 0 < radii data) :
    ∀ᶠ test in atTurns route laps, |line.entry (shift sign test) - line.entry test.1| ≤ radii test.1 := by
  apply BentProbe.near (prop := fun data label => |line.entry (data.1, label) - line.entry data| ≤ radii data) sign
  filter_upwards [(turn.regular.and pos).filter_mono stationary_finer] with data ready
  exact (Metric.tendsto_nhds.mp ready.1.tendsto _ ready.2).mono fun _ bound => (Real.dist_eq _ _).symm.le.trans bound.le

theorem paired (unit : |sign| = 1) (change : TurnDrift route laps 3 line.entry sign gain) :
    Branch.Paired (atTurns route laps) station Probe.width (signedStep 3) (line.pull Prod.fst)
      (line.pull (shift sign)) gain := by
  refine ⟨turn_small, turn.near.comp (turn_side sign), turn.tiny.comp (turn_side sign), ?_, ?_,
    change, turn.start sign unit⟩
  · have modest := turn.tiny.abs.eventually_le_const (show |(0 : ℝ)| < station.small by simpa using station.box.positive)
    have short := (universal_scale.small.const_mul 2).eventually_le_const
      (show 2 * (0 : ℝ) < station.delay by simpa using station.window.long)
    have down := universal_scale.cube.eventually (station.box.negative_velocity (half_pos station.window.long))
    have room := turn.close sign (radii := fun data => station.length - line.stop data)
      (turn.valid.mono fun _ run => sub_pos.mpr run.inside.2)
    have center := turn_center (route := route) (laps := laps)
    have side := turn_side (route := route) (laps := laps) sign
    filter_upwards [turn_pos, center.eventually turn.valid, side.eventually turn.valid,
      center.eventually modest, side.eventually modest, center.eventually short, center.eventually down,
      turn.close sign universal_scale.positive, room] with test pos one two bound next duration velocity tight fits
    refine ⟨pow_pos pos 3, pos, duration, bound, next, one, two, tight, ?_, velocity⟩
    exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp ((le_abs_self _).trans fits))
  · have param := turn.param sign (3 + 3)
    rw [TurnDrift, show signedStep (3 + 3) = fun test => signedStep 3 test * Probe.width test ^ 3 by
      funext test; rw [signedStep, signedStep, pow_add, mul_assoc]; rfl] at param
    exact param

theorem endpoint (unit : |sign| = 1) :
    TurnDrift route laps 3 (line.read curve cut Prod.fst) sign 0 := by
  obtain ⟨gain, change⟩ := turn.drift sign
  exact (turn.paired unit change).endpoint

end TurnStation
end LongestPeriod.Passage

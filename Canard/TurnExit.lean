module

public import Canard.TurnDrift

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order more : ℕ} {read : Plane → ℝ}

theorem TinyTurn.physical (limit : TinyTurn route laps order (alongLap read)) (offset : ℝ) (more : ℕ) :
    TinyTurn route laps (order + more) (alongLap (fun data => offset + data.1 ^ more * read data)) := by
  apply Tendsto.congr' _ limit
  filter_upwards [turn_pos] with test pos
  rw [budget_add, show alongLap (fun data => offset + data.1 ^ more * read data) test =
    alongLap read test * test.1.1 ^ more by
      simp only [alongLap, difference, shift, secondStep, Prod.mk.eta]; ring]
  exact (mul_div_mul_right _ _ (pow_ne_zero more pos.ne')).symm

theorem TinyTurn.lap_neg (small : TinyTurn route laps order (alongLap read)) :
    TinyTurn route laps order (alongLap (fun data => -read data)) := by
  apply (small.const_mul (-1)).congr
  exact Eventually.of_forall fun test => by simp only [alongLap, difference, secondStep]; ring

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built localData

theorem initial_control : TurnControl route laps 1 (fun data => (laps data).foldPath 0) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  exact TurnControl.real (fun sign _ => ⟨_, built.initial_turn localData basis sign⟩)
    ((built.datum_turn localData).congr (alongLap_congr (built.datum_eq localData.shape localData.bias)))

theorem outgoing_turn : TinyTurn route laps 1 (alongLap (fun data => (laps data).stop)) ∧
    TinyTurn route laps 1 (alongLap (fun data => (outgoing slow fold laps data.1 data.2).2)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have positive : 0 < route.radius := by linarith [route.departure.1]
  obtain ⟨signal, readout, chart⟩ := exit_chart localData.shape localData.bias localData.units basis positive
    built.zero_exit_box.phi_pos (Airy.airyX 0)
  have input := (TurnControl.const route laps 1 signal).pair ((built.initial_control localData).pair
    (built.turn_bias_control localData (by decide)))
  have family := built.passage.departure
  have pair := (built.passage.initial_limit localData.shape localData.bias localData.units).prodMk_nhds family.biasSmall
  have signalLimit := (chart.continuous.tendsto 0).comp built.scale.small
  apply input.map_pair (by decide) (signalLimit.prodMk_nhds pair) chart.smooth
  filter_upwards [(built.scale.small.prodMk_nhds pair).eventually chart.represents, family.positive,
    family.boxes, family.solutions] with data eq width valid departure
  exact eq width valid _ _ departure

theorem physical_turn : TinyTurn route laps 3 (alongLap (fun data => outgoingHeight height laps data.1 data.2)) ∧
    TinyTurn route laps 3 (alongLap (fun data => outgoingCost slow fold laps data.1 data.2)) := by
  obtain ⟨first, last⟩ := built.outgoing_turn localData
  refine ⟨first.physical height 2, (last.physical 0 2).congr (alongLap_congr ?_)⟩
  exact Eventually.of_forall fun data => by
    simp only [outgoing, exitPair, elapsed, outgoingCost, cost, integrand, weighted, density, speed,
      inner, one_mul, zero_add]

theorem physical_control : TurnControl route laps 3 (fun data => outgoingHeight height laps data.1 data.2) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have response := built.physical_exit localData.shape localData.bias localData.units basis
  have pos := built.outScale_pos localData.shape localData.bias
  exact TurnControl.real (fun sign _ => ⟨_, response.turn pos (built.turn_out_scale localData basis) sign⟩)
    (built.physical_turn localData).1

theorem jump_turn : TinyTurn route laps 3 (alongLap (fun data => route.portAt laps data.1 data.2)) ∧
    TinyTurn route laps 3 (alongLap (fun data => route.jumpAt laps data.1 data.2)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  obtain ⟨solve, _, smooth, nearby⟩ := route.channel.chart localData.shape localData.bias
  have input := (TurnControl.const route laps 3 (fun delta => delta ^ 3)).pair ((built.physical_control localData).pair
    (built.turn_bias_control localData (by decide)))
  have pair := (built.physical_exit localData.shape localData.bias localData.units basis).approaches.prodMk_nhds
    built.passage.departure.biasSmall
  have tends := (built.scale.cube.mono_right nhdsWithin_le_nhds).prodMk_nhds pair
  apply input.map_pair (by decide) tends smooth
  filter_upwards [tends.eventually nearby, built.runs] with data seg run
  exact seg.read localData.shape run.jump

theorem port_control : TurnControl route laps 3 (fun data => route.portAt laps data.1 data.2) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  exact TurnControl.real (fun sign _ => ⟨_, built.port_turn localData basis sign⟩) (built.jump_turn localData).1

end Assembled
end LongestPeriod.Passage

module

public import Canard.CentralPayment
public import Canard.PairedLegs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def foldGain (fast slow : ℝ → ℝ) (fold height : ℝ) := density slow 0 fold - density slow 0 (right fast height)

def returnGain (fast slow : ℝ → ℝ) (fold height : ℝ) (basis : Airy.Basis) :=
  foldGain fast slow fold height * airyGain basis

variable {fast slow weight : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem foldGain_eq (units : Normalized fast slow fold) (height : ℝ) :
    foldGain fast slow fold height = 1 + 1 / slow (right fast height) := by
  simp only [foldGain, density, zero_sub, units.2, inv_one, inv_neg, sub_neg_eq_add, one_div]

theorem returnGain_pos (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) : 0 < returnGain fast slow fold height basis := by
  have pos := (control.sign control.zero_in control.zero _).2 shape.right_pos
  rw [returnGain, foldGain_eq units]
  exact mul_pos (by positivity) (airyGain_pos basis)

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (basis : Airy.Basis)
include built shape control units basis

theorem center_drift (regular : Continuous weight) : Drift probing (route.increment laps)
    (fun test => Central.slowIntegral weight route.cut (laps test.1).center)
    (fun test => Central.slowIntegral weight route.cut (laps (Probe.shift test)).center) 0 := by
  have source := Probe.source.eventually built.runs
  have result := Probe.result.eventually built.runs
  have first := (built.paired_before shape control units).endpoint
  have last := (built.paired_after shape control units basis).endpoint
  refine Central.payment_drift (fast := fast) (step := route.increment laps) (widths := fun test => test.width ^ 3)
    (paths := fun test => (laps test.1).center)
    (biases := fun test => (laps test.1).bias) (targets := fun test => (laps (Probe.shift test)).bias)
    (others := fun test => (laps (Probe.shift test)).center) (scale := route.scale)
    route.corridor.toBand regular.continuousOn (Branch.cube_pos_limit Probe.small)
    ?_ ?_ ?_ (built.bias_drift shape control units) ?_ ?_
  · filter_upwards [result] with test run
    exact run.tiny.le
  · filter_upwards [source] with test run
    exact run.circuit.closed.segment
  · filter_upwards [result] with test run
    exact run.circuit.closed.segment
  · refine first.congr ?_ ?_
    · filter_upwards [source] with test run
      exact run.circuit.closed.firstAt.symm
    filter_upwards [result] with test run
    exact run.circuit.closed.firstAt.symm
  refine last.congr ?_ ?_
  · filter_upwards [source] with test run
    exact run.circuit.closed.lastAt.symm
  filter_upwards [result] with test run
  exact run.circuit.closed.lastAt.symm

theorem return_drift : Drift probing (route.increment laps)
    (fun test => route.returnCost test.1.1 (laps test.1))
    (fun test => route.returnCost test.1.1 (laps (Probe.shift test)))
    (airyGain basis * (1 / slow (right fast height))) := by
  have middle := (built.paired_before shape control units).payment
    (weight := Branch.mirror (fun _ => 1)) contDiff_const
  have right := (built.paired_after shape control units basis).payment (weight := fun _ => 1) contDiff_const
  have jump := (built.jump_response shape control units basis).2.drift
  have center := built.center_drift shape control units basis (weight := fun _ => 1) continuous_const
  have full := center.add ((middle.add jump).add right)
  simp only [zero_mul, zero_add, Branch.integrand, sub_zero] at full
  exact full

theorem remaining_limit : Tendsto (fun data : Plane => deriv (route.remaining laps data.1) data.2 /
    route.outScale laps data) escaping (𝓝 (returnGain fast slow fold height basis)) := by
  apply (Probe.change_iff ((built.rest_diff shape control units).mono fun _ ready => ready.1)).mp
  have sum := (built.physical_cost shape control units basis).drift.add (built.return_drift shape control units basis)
  rw [returnGain, foldGain_eq units, add_mul, one_mul, mul_comm (1 / _)]
  exact sum

end Assembled
end LongestPeriod.Passage

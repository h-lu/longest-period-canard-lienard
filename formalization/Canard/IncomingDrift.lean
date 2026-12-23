module

public import Canard.Probe

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def entryShot (fast slow : ℝ → ℝ) (fold delta bias cap label : ℝ) :=
  lateral fold delta (shot fast slow fold delta cap (label, bias)) (-cap)

def Route.increment (route : Route fast slow fold height) (laps : Plane → Lap) := Probe.step (route.outScale laps)

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control

theorem frozen_entry : ∀ᶠ data in escaping,
    DifferentiableAt ℝ (atFixed laps route.eta (entryShot fast slow fold) data) data.2 ∧
    deriv (atFixed laps route.eta (entryShot fast slow fold) data) data.2 =
      data.1 * -sensitivity fast slow fold data.1 (laps data).bias (route.eta / data.1 ^ 2) data.2
        (-(route.eta / data.1 ^ 2)) ∧
    atFixed laps route.eta (entryShot fast slow fold) data data.2 = route.incoming data.1 (laps data) := by
  have enter := built.passage.entrance
  filter_upwards [enter.solutions, enter.boxes, enter.escape.interior] with data arc box valid
  have diff := (arc.shot_diff box shape control valid (right_mem_Icc.mpr box.nonneg)).differentiableAt
  have actual := (diff.hasDerivAt.const_mul data.1).const_add fold
  refine ⟨actual.differentiableAt, actual.deriv.trans ?_, ?_⟩
  · rw [sensitivity, neg_neg]
  exact congrArg (fun value => fold + data.1 * value)
    (arc.shot_eq box shape control valid (left_mem_Icc.mpr (neg_nonpos.mpr box.nonneg)))

theorem frozen_entry_flat : FlatError (fun data =>
    deriv (atFixed laps route.eta (entryShot fast slow fold) data) data.2) := by
  obtain ⟨rate, pos, bound⟩ := built.passage.entrance.initial_flat shape control
  refine ⟨rate, pos, ?_⟩
  filter_upwards [bound, built.frozen_entry shape control, built.scale.positive,
    built.scale.small.eventually_le_const zero_lt_one] with data estimate ready positive tiny
  rw [ready.2.1, abs_mul, abs_neg, abs_of_pos positive, abs_of_pos estimate.1]
  exact (mul_le_of_le_one_left estimate.1.le tiny).trans estimate.2

theorem fixed_drift : Drift probing (route.increment laps)
    (fun test => atFixed laps route.eta (entryShot fast slow fold) test.1 test.1.2)
    (fun test => atFixed laps route.eta (entryShot fast slow fold) test.1 test.2) 0 := by
  apply (Probe.drift_iff ((built.frozen_entry shape control).mono fun _ ready => ready.1)).mpr
  refine (built.relative_flat shape control (built.frozen_entry_flat shape control)).square.congr fun data => ?_
  unfold Route.outScale physicalScale Route.transmission
  rw [div_div, mul_comm]

include units

theorem bias_drift : Drift probing (fun test => route.increment laps test * Probe.width test ^ 3)
    (fun test => (laps test.1).bias) (fun test => (laps (Probe.shift test)).bias) 0 := by
  have flat := built.relative_flat shape control (built.bias_flat shape control units)
  have limit := (flat.scaled 2).mul built.scale.small
  rw [zero_mul] at limit
  let scale := fun data : Plane => route.outScale laps data * data.1 ^ 3
  have tiny : Tendsto (fun data => deriv (biasAt laps data.1) data.2 / scale data) escaping (𝓝 0) := by
    refine limit.congr' ?_
    filter_upwards [built.scale.positive] with data pos
    unfold scale Route.outScale physicalScale Route.transmission
    field_simp
  have change := (Probe.change_iff (built.bias_response shape control units).regular).mpr tiny
  exact Tendsto.congr (fun test => by
    simp only [Route.increment, Probe.width, Probe.step, scale, Probe.shift, biasAt, mul_assoc]) change

theorem incoming_drift : Drift probing (route.increment laps)
    (fun test => route.incoming test.1.1 (laps test.1)) (fun test => route.incoming test.1.1 (laps (Probe.shift test))) 0 := by
  let frozen := atFixed laps route.eta (entryShot fast slow fold)
  let error := fun test : Probe => (route.incoming test.1.1 (laps (Probe.shift test)) - frozen test.1 test.2) /
    route.increment laps test
  have enter := built.passage.entrance
  have small : Tendsto error probing (𝓝 0) := by
    have bound := (built.physical_bias shape control units).drift.abs.const_mul (4 * -fold)
    rw [abs_zero, mul_zero] at bound
    refine squeeze_zero_norm' ?_ bound
    filter_upwards [Probe.source.eventually enter.strips, Probe.result.eventually enter.strips,
      Probe.result.eventually enter.solutions, Probe.result.eventually enter.escape.interior] with test strip last arc valid
    have other := shot_spec shape control strip.box (Ioo_subset_Icc_self valid)
    have close := last.lateral_change arc strip other shape control (left_mem_Icc.mpr (neg_nonpos.mpr strip.box.nonneg))
    unfold error
    rw [Real.norm_eq_abs, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right close (abs_nonneg _)
  have total := Tendsto.add small (built.fixed_drift shape control)
  rw [zero_add] at total
  refine total.congr' ?_
  filter_upwards [Probe.source.eventually (built.frozen_entry shape control)] with test ready
  rw [ready.2.2]
  unfold error frozen
  rw [← add_div, sub_add_sub_cancel]

end Assembled
end LongestPeriod.Passage

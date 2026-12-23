module

public import Canard.IncomingDrift

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

def Branch.Sample.pull {Index Target : Type*} (sample : Branch.Sample Index) (select : Target → Index) :
    Branch.Sample Target :=
  ⟨sample.bias ∘ select, sample.entry ∘ select, sample.initial ∘ select, sample.path ∘ select, sample.stop ∘ select⟩

namespace Passage

theorem Probe.paired {curve speed : ℝ → ℝ} {cut root level gain : ℝ}
    (station : Branch.Station curve speed cut root level) (sample : Branch.Sample Plane) (scale : Plane → ℝ)
    (valid : ∀ᶠ data in escaping, station.Run (data.1 ^ 3) (sample.bias data) (sample.entry data)
      (sample.initial data) (sample.path data) (sample.stop data))
    (tiny : Tendsto sample.bias escaping (𝓝 0))
    (bias : Drift probing (fun test => step scale test * width test ^ 3) (sample.bias ∘ Prod.fst) (sample.bias ∘ shift) 0)
    (entry : ScaledResponse scale (fun delta label => sample.entry (delta, label)) level gain)
    (initial : Drift probing (step scale) (sample.initial ∘ Prod.fst) (sample.initial ∘ shift) 0) :
    Branch.Paired probing station width (step scale) (sample.pull Prod.fst) (sample.pull shift) gain := by
  refine ⟨small, entry.approaches.comp result, tiny.comp result, ?_, bias, entry.drift, initial⟩
  have cont := entry.regular.mono fun _ diff => diff.continuousAt
  have close := near (values := fun delta label => sample.entry (delta, label)) cont universal_scale.positive
  have room := near (values := fun delta label => sample.entry (delta, label)) cont
    (radii := fun data => station.length - sample.stop data)
    (valid.mono fun _ run => sub_pos.mpr run.inside.2)
  have modest := tiny.abs.eventually_le_const (show |(0 : ℝ)| < station.small by simpa using station.box.positive)
  have short := (universal_scale.small.const_mul 2).eventually_le_const
    (show 2 * (0 : ℝ) < station.delay by simpa using station.window.long)
  have down := universal_scale.cube.eventually (station.box.negative_velocity (half_pos station.window.long))
  filter_upwards [source.eventually universal_scale.positive, source.eventually valid, result.eventually valid,
    source.eventually modest, result.eventually modest, source.eventually short, source.eventually down, close, room]
    with test pos one two bound next duration velocity tight fits
  refine ⟨pow_pos pos 3, pos, duration, bound, next, one, two, tight, ?_, velocity⟩
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp ((le_abs_self _).trans fits))

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.beforeSample (route : Route fast slow fold height) (laps : Plane → Lap) : Branch.Sample Plane :=
  ⟨fun data => -(laps data).bias, fun _ => height - route.eta, fun data => -route.incoming data.1 (laps data),
    fun data => (laps data).before, fun data => (laps data).first⟩

def Route.afterSample (route : Route fast slow fold height) (laps : Plane → Lap) : Branch.Sample Plane :=
  ⟨fun data => (laps data).bias, fun data => route.portAt laps data.1 data.2, fun _ => route.port,
    fun data => (laps data).after, fun data => (laps data).last⟩

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control units

theorem paired_before : Branch.Paired probing route.sections.middlePart Probe.width (route.increment laps)
    ((route.beforeSample laps).pull Prod.fst) ((route.beforeSample laps).pull Probe.shift) 0 := by
  have constant := ScaledResponse.const (tendsto_const_nhds (x := height - route.eta) (f := 𝓝[>] (0 : ℝ)))
    (route.outScale laps)
  have tiny := built.passage.departure.biasSmall.neg
  have param := (built.bias_drift shape control units).neg
  have start := (built.incoming_drift shape control units).neg
  rw [neg_zero] at tiny param start
  exact Probe.paired _ _ _ (built.runs.mono fun _ run => run.circuit.legs.first) tiny param constant start

theorem paired_after (basis : Airy.Basis) : Branch.Paired probing route.sections.rightPart Probe.width
    (route.increment laps) ((route.afterSample laps).pull Prod.fst) ((route.afterSample laps).pull Probe.shift)
      (airyGain basis) :=
  Probe.paired _ _ _ (built.runs.mono fun _ run => run.circuit.legs.last) built.passage.departure.biasSmall
    (built.bias_drift shape control units) (built.jump_response shape control units basis).1
    (Drift.const _ _ (fun _ => route.port))

end Assembled
end Passage
end LongestPeriod

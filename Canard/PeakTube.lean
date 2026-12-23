module

public import Canard.SharpFamily

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure PeakTube (fast slow : ℝ → ℝ) (fold height lower upper delta eps threshold depth best bias duration : ℝ)
    (trace : Set Plane) (domain : Set Plane) : Prop where
  openSet : IsOpen domain
  chosen : (best, bias) ∈ domain ∧ MarkedCycle fast slow fold height delta eps best bias duration trace
  range : ∀ data ∈ domain, data.1 ∈ Ioo threshold (depth / delta ^ 2) ∧ data.2 ∈ Ioo lower upper
  graph : ∃ biases periods traces, InjOn biases (Ioo threshold (depth / delta ^ 2)) ∧
    (∀ label ∈ Ioo threshold (depth / delta ^ 2), (label, biases label) ∈ domain ∧
      LabelChart fast slow fold height delta eps label biases periods traces) ∧
    ∀ data ∈ domain, ∀ time orbit, MarkedCycle fast slow fold height delta eps data.1 data.2 time orbit ↔
      biases data.1 = data.2 ∧ periods data.1 = time ∧ traces data.1 = orbit
  maximum : ∀ data ∈ domain, ∀ time orbit, MarkedCycle fast slow fold height delta eps data.1 data.2 time orbit →
    time < duration ∨ data = (best, bias) ∧ time = duration ∧ orbit = trace
  critical : ∀ data ∈ domain, ∀ time orbit, MarkedCycle fast slow fold height delta eps data.1 data.2 time orbit →
    Hyperbolic fast slow eps data.2 orbit time ∧ ∀ levels lengths paths,
      BiasContinuation fast slow eps data.2 orbit time (mark fold height delta data.1) levels lengths paths →
      (deriv lengths data.2 = 0 ↔ data = (best, bias)) ∧ (IsLocalMax lengths data.2 ↔ data = (best, bias)) ∧
      (data = (best, bias) → NegativeCurvature lengths data.2 ∧ CriticalOrder lengths data.2 1)

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace PeakArc
variable {delta eps threshold depth best : ℝ} (arc : PeakArc route laps lower upper delta eps threshold depth best)
include arc

theorem anchored {label : ℝ} {other : Lap} (mem : label ∈ Ioo threshold (depth / delta ^ 2))
    (crossing : route.Anchor delta (height - delta ^ 2 * label) other) :
    route.period delta other < route.periodAt laps delta best ∨
      label = best ∧ other.bias = biasAt laps delta best ∧ route.period delta other = route.periodAt laps delta best ∧
      route.orbit delta other = route.traceAt laps delta best := by
  obtain ⟨same, trace, duration⟩ := (arc.projected _ mem).sole.2 _ crossing
  rcases eq_or_ne label best with rfl | diff
  · exact Or.inr ⟨rfl, same.symm, duration.symm, trace.symm⟩
  exact Or.inl (duration.symm.trans_lt (arc.beats _ mem diff))

theorem tube (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ domain, PeakTube fast slow fold height lower upper delta eps threshold depth best (biasAt laps delta best)
      (route.periodAt laps delta best) (route.traceAt laps delta best) domain := by
  let biases := biasAt laps delta
  let periods := route.periodAt laps delta
  let traces := route.traceAt laps delta
  let interval := Ioo threshold (depth / delta ^ 2)
  let strip := {data : Plane | data.1 ∈ interval ∧ data.2 ∈ Ioo lower upper ∧ ∀ time orbit,
    MarkedCycle fast slow fold height delta eps data.1 data.2 time orbit →
      biases data.1 = data.2 ∧ periods data.1 = time ∧ traces data.1 = orbit}
  have contains (label : ℝ) (mem : label ∈ interval) : (label, biases label) ∈ interior strip := by
    have good := arc.projected label mem
    apply mem_interior_iff_mem_nhds.mpr
    have first := (isOpen_Ioo.preimage (continuous_fst (Y := ℝ))).eventually_mem
      (show (label, biases label) ∈ Prod.fst ⁻¹' interval from mem)
    have second := (isOpen_Ioo.preimage (continuous_snd (X := ℝ))).eventually_mem
      (show (label, biases label) ∈ Prod.snd ⁻¹' Ioo lower upper from good.inside)
    exact first.and (second.and good.chart.unique)
  have identify {label param time : ℝ} {orbit : Set Plane} (mem : (label, param) ∈ interior strip)
      (actual : MarkedCycle fast slow fold height delta eps label param time orbit) :
      biases label = param ∧ periods label = time ∧ traces label = orbit :=
    (show (label, param) ∈ strip from interior_subset mem).2.2 _ _ actual
  have chosen := (arc.projected best arc.inside).chart.regular.self_of_nhds.1
  refine ⟨interior strip, isOpen_interior, ⟨contains _ arc.inside, chosen⟩, fun data mem =>
    ⟨(show data ∈ strip from interior_subset mem).1, (show data ∈ strip from interior_subset mem).2.1⟩,
    ⟨biases, periods, traces, arc.injective, fun _ mem => ⟨contains _ mem, (arc.projected _ mem).chart⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨label, param⟩ mem time orbit
    refine ⟨identify mem, ?_⟩
    change biases label = param ∧ periods label = time ∧ traces label = orbit → _
    rintro ⟨rfl, rfl, rfl⟩
    exact (arc.projected _ (show (label, biases label) ∈ strip from interior_subset mem).1).chart.regular.self_of_nhds.1
  · rintro ⟨label, param⟩ mem time orbit actual
    obtain ⟨rfl, rfl, rfl⟩ := identify mem actual
    rcases eq_or_ne label best with rfl | diff
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    exact Or.inl (arc.beats _ (show (label, biases label) ∈ strip from interior_subset mem).1 diff)
  rintro ⟨label, param⟩ mem time orbit actual
  obtain ⟨rfl, rfl, rfl⟩ := identify mem actual
  have inside : label ∈ interval := (show (label, biases label) ∈ strip from interior_subset mem).1
  refine ⟨(arc.projected _ inside).hyperbolic, ?_⟩
  intro levels lengths paths branch
  have eq : (label, biases label) = (best, biasAt laps delta best) ↔ label = best :=
    ⟨fun same => congrArg Prod.fst same, by rintro rfl; rfl⟩
  rw [eq]
  exact arc.stationary shape control inside branch

end PeakArc

theorem SharpFamily.tubes {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}
    (family : SharpFamily fast slow fold height lower upper labels biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ threshold > 0, ∃ depth > 0, ∀ᶠ eps in 𝓝[>] 0, ∃ domain,
      PeakTube fast slow fold height lower upper (cubeRoot eps) eps threshold depth (labels eps)
        (biases eps) (periods eps) (traces eps) domain := by
  obtain ⟨route, laps, _, threshold, high, depth, deep, all⟩ := family.comparison
  refine ⟨threshold, high, depth, deep, ?_⟩
  filter_upwards [all] with eps result
  rw [← result.2.1, ← result.2.2.1, ← result.2.2.2]
  exact result.1.tube shape control

end LongestPeriod.Passage

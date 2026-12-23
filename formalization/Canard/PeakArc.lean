module

public import Canard.PeakUniqueness

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {labels : ℝ → ℝ}

structure PeakArc (route : Route fast slow fold height) (laps : Plane → Lap)
    (lower upper delta eps threshold depth best : ℝ) : Prop where
  positive : 0 < delta
  high : 0 < threshold
  inside : best ∈ Ioo threshold (depth / delta ^ 2)
  projected : ∀ label ∈ Ioo threshold (depth / delta ^ 2), Projected route laps lower upper delta eps label
  critical : ∀ label ∈ Ioo threshold (depth / delta ^ 2), deriv (route.periodAt laps delta) label = 0 ↔ label = best
  sharp : NegativeCurvature (route.periodAt laps delta) best
  beats : ∀ label ∈ Ioo threshold (depth / delta ^ 2), label ≠ best →
    route.periodAt laps delta label < route.periodAt laps delta best

namespace PeakArc
variable {delta eps threshold depth best label : ℝ}
  (arc : PeakArc route laps lower upper delta eps threshold depth best)
include arc

theorem injective : InjOn (biasAt laps delta) (Ioo threshold (depth / delta ^ 2)) := projected_injective arc.projected

theorem local_max : IsLocalMax (route.periodAt laps delta) best := by
  filter_upwards [Ioo_mem_nhds arc.inside.1 arc.inside.2] with label mem
  rcases eq_or_ne label best with rfl | diff
  · exact le_rfl
  exact (arc.beats label mem diff).le

theorem stationary (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : label ∈ Ioo threshold (depth / delta ^ 2)) {levels lengths : ℝ → ℝ} {paths : ℝ → ℝ → Plane}
    (branch : BiasContinuation fast slow eps (biasAt laps delta label) (route.traceAt laps delta label)
      (route.periodAt laps delta label) (mark fold height delta label) levels lengths paths) :
    (deriv lengths (biasAt laps delta label) = 0 ↔ label = best) ∧
    (IsLocalMax lengths (biasAt laps delta label) ↔ label = best) ∧
    (label = best → NegativeCurvature lengths (biasAt laps delta label) ∧
      CriticalOrder lengths (biasAt laps delta label) 1) := by
  have change := (arc.projected label mem).chart.reparametrize shape control arc.positive (arc.high.trans mem.1) branch
  have only := change.critical.symm.trans (arc.critical label mem)
  refine ⟨only, ⟨fun peak => only.mp peak.deriv_eq_zero, ?_⟩, ?_⟩
  · rintro rfl
    exact change.maximum.mp arc.local_max
  rintro rfl
  have curved := change.curvature.mp arc.sharp
  exact ⟨curved, curved.simple⟩

theorem at_peak (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ levels lengths paths, BiasContinuation fast slow eps (biasAt laps delta best) (route.traceAt laps delta best)
      (route.periodAt laps delta best) (mark fold height delta best) levels lengths paths ∧
      IsLocalMax lengths (biasAt laps delta best) ∧ NegativeCurvature lengths (biasAt laps delta best) ∧
      CriticalOrder lengths (biasAt laps delta best) 1 := by
  obtain ⟨levels, lengths, paths, branch, _⟩ := (arc.projected best arc.inside).coordinate shape control
    arc.positive (arc.high.trans arc.inside.1)
  have result := arc.stationary shape control arc.inside branch
  exact ⟨_, _, _, branch, result.2.1.mpr rfl, result.2.2 rfl⟩

end PeakArc

theorem Assembled.peak_arc (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
    (peaks : ∀ᶠ delta in 𝓝[>] 0, WindowPeak (route.periodAt laps delta) delta (labels delta)) :
    ∃ threshold > 0, ∃ depth > 0, ∀ᶠ eps in 𝓝[>] 0,
      PeakArc route laps lower upper (cubeRoot eps) eps threshold depth (labels (cubeRoot eps)) := by
  have reg := built.projection localData.shape localData.bias localData.units
  obtain ⟨⟨width, threshold, depth⟩, ⟨wide, high, deep⟩, works⟩ := escaping_basis.eventually_iff.mp
    (reg.and ((built.stationary_negative localData).and
      ((built.peak_only localData peaks).and (built.peak_strict localData peaks))))
  have scale := bracketed_scale (peaks.mono fun _ peak => Ioo_subset_Icc_self peak.inside)
  have fixed : ∀ᶠ delta in 𝓝[>] 0, PeakArc route laps lower upper delta (delta ^ 3) threshold depth (labels delta) := by
    filter_upwards [scale.positive, scale.small.eventually_lt_const wide, scale.recedes.eventually_gt_atTop threshold,
      scale.shallow.eventually_lt_const deep] with delta pos small big short
    have all := fun label (mem : label ∈ Ioo threshold (depth / delta ^ 2)) => works (x := (delta, label))
      ⟨⟨pos, small⟩, mem.1, mul_pos (pow_pos pos 2) (high.trans mem.1), (lt_div_iff₀' (pow_pos pos 2)).mp mem.2⟩
    have inside : labels delta ∈ Ioo threshold (depth / delta ^ 2) := ⟨big, (lt_div_iff₀' (pow_pos pos 2)).mpr short⟩
    have best := all _ inside
    have zero := best.2.2.1.mpr rfl
    exact ⟨pos, high, inside, fun _ mem => (all _ mem).1, fun _ mem => (all _ mem).2.2.1,
      ⟨zero, best.2.1 zero⟩, fun _ mem => (all _ mem).2.2.2⟩
  refine ⟨threshold, high, depth, deep, ?_⟩
  filter_upwards [cubeRoot_limit.eventually fixed, eventually_mem_nhdsWithin] with eps arc pos
  rwa [cubeRoot_cube pos] at arc

end LongestPeriod.Passage

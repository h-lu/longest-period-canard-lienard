module

public import Canard.WindowMaximum

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

def BiasCritical (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) (point : Plane) :=
  ∃ levels lengths paths, BiasContinuation fast slow eps bias trace duration point levels lengths paths ∧
    deriv lengths bias = 0

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff depth threshold size cost : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {eps labels : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Projected.critical_iff {delta parameter label : ℝ} (projection : Projected route laps lower upper delta parameter label)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (high : 0 < label) :
    BiasCritical fast slow parameter (biasAt laps delta label) (route.traceAt laps delta label)
      (route.periodAt laps delta label) (mark fold height delta label) ↔ deriv (route.periodAt laps delta) label = 0 := by
  constructor
  · rintro ⟨levels, lengths, paths, branch, zero⟩
    exact (projection.chart.reparametrize shape control pos high branch).critical.mpr zero
  intro zero
  obtain ⟨levels, lengths, paths, branch, change⟩ := projection.coordinate shape control pos high
  exact ⟨_, _, _, branch, change.critical.mp zero⟩

namespace CriticalWindow
variable (window : CriticalWindow route laps lower upper order threshold depth size cost)
  (inputs : LocalData fast slow fold height lower upper order coeff)
include window inputs

theorem critical_bound : ∀ᶠ parameter in 𝓝[>] 0, ∀ label ∈ labelSet threshold depth (cubeRoot parameter),
    BiasCritical fast slow parameter (biasAt laps (cubeRoot parameter) label)
      (route.traceAt laps (cubeRoot parameter) label) (route.periodAt laps (cubeRoot parameter) label)
      (mark fold height (cubeRoot parameter) label) →
    |route.periodAt laps (cubeRoot parameter) label - periodModel fast slow fold height (cubeRoot parameter)| ≤ cost := by
  filter_upwards [window.works, self_mem_nhdsWithin] with parameter ready pos
  intro label mem critical
  have data := ready label mem
  exact data.2.2.2 ((data.1.critical_iff inputs.shape inputs.bias (Real.rpow_pos_of_pos pos _)
    (window.high.trans mem.1)).mp critical)

theorem critical_family (atlas : Atlas route laps) (small : Tendsto eps along (𝓝[>] 0))
    (inside : ∀ᶠ idx in along, labels idx ∈ labelSet threshold depth (cubeRoot (eps idx)))
    (critical : ∀ᶠ idx in along, BiasCritical fast slow (eps idx) (biasAt laps (cubeRoot (eps idx)) (labels idx))
      (route.traceAt laps (cubeRoot (eps idx)) (labels idx)) (route.periodAt laps (cubeRoot (eps idx)) (labels idx))
      (mark fold height (cubeRoot (eps idx)) (labels idx))) :
    CrossingFamily along fast slow fold height lower upper eps labels
      (fun idx => biasAt laps (cubeRoot (eps idx)) (labels idx))
      (fun idx => route.periodAt laps (cubeRoot (eps idx)) (labels idx))
      (fun idx => route.leftmost (cubeRoot (eps idx)) (laps (cubeRoot (eps idx), labels idx)))
      (fun idx => route.traceAt laps (cubeRoot (eps idx)) (labels idx)) := by
  apply window.family small inside _ atlas inputs
  filter_upwards [small.eventually window.works, small.eventually self_mem_nhdsWithin, inside, critical]
    with idx ready pos mem zero
  exact ((ready _ mem).1.critical_iff inputs.shape inputs.bias (Real.rpow_pos_of_pos pos _)
    (window.high.trans mem.1)).mp zero

end CriticalWindow

theorem labeled_periods (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap) (threshold depth size cost : ℝ) (labels : ℝ → ℝ),
      Atlas route laps ∧ CriticalWindow route laps lower upper order threshold depth size cost ∧
      (∀ᶠ parameter in 𝓝[>] 0, InjOn (biasAt laps (cubeRoot parameter)) (labelSet threshold depth (cubeRoot parameter)) ∧
        LongestLabel route laps threshold depth parameter (labels parameter) ∧
        BiasPeak fast slow parameter (biasAt laps (cubeRoot parameter) (labels parameter))
          (route.traceAt laps (cubeRoot parameter) (labels parameter)) (route.periodAt laps (cubeRoot parameter) (labels parameter))
          (mark fold height (cubeRoot parameter) (labels parameter))) ∧
      CrossingFamily (𝓝[>] 0) fast slow fold height lower upper id labels
        (fun parameter => biasAt laps (cubeRoot parameter) (labels parameter))
        (fun parameter => route.periodAt laps (cubeRoot parameter) (labels parameter))
        (fun parameter => route.leftmost (cubeRoot parameter) (laps (cubeRoot parameter, labels parameter)))
        (fun parameter => route.traceAt laps (cubeRoot parameter) (labels parameter)) := by
  obtain ⟨route, laps, atlas⟩ := assemble inputs.shape inputs.bias inputs.units universal_scale
  obtain ⟨threshold, depth, size, cost, window⟩ := atlas.critical_window inputs
  obtain ⟨labels, longest⟩ := window.choose_maximum
  refine ⟨route, laps, threshold, depth, size, cost, labels, atlas, window, ?_, ?_⟩
  · filter_upwards [window.works, longest, window.maximum_peaks inputs] with parameter ready best peak
    exact ⟨projected_injective (fun _ mem => (ready _ mem).1), best, peak _ best⟩
  exact window.family (eps := id) (labels := labels) tendsto_id (longest.mono fun _ best => best.1)
    (longest.mono fun _ best => best.local_max.deriv_eq_zero) atlas inputs

end LongestPeriod.Passage

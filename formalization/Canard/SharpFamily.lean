module

public import Canard.PeakArc

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

structure SharpFamily (fast slow : ℝ → ℝ) (fold height lower upper : ℝ)
    (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop extends
    PeakFamily fast slow fold height lower upper labels biases periods minima traces where
  comparison : ∃ (route : Route fast slow fold height) (laps : Plane → Lap), Atlas route laps ∧
    ∃ threshold > 0, ∃ depth > 0, ∀ᶠ eps in 𝓝[>] 0,
      PeakArc route laps lower upper (cubeRoot eps) eps threshold depth (labels eps) ∧
      biasAt laps (cubeRoot eps) (labels eps) = biases eps ∧
      route.traceAt laps (cubeRoot eps) (labels eps) = traces eps ∧
      route.periodAt laps (cubeRoot eps) (labels eps) = periods eps
  sharp : ∀ᶠ eps in 𝓝[>] 0, ∃ levels lengths paths,
    BiasContinuation fast slow eps (biases eps) (traces eps) (periods eps)
      (mark fold height (cubeRoot eps) (labels eps)) levels lengths paths ∧
    IsLocalMax lengths (biases eps) ∧ NegativeCurvature lengths (biases eps) ∧ CriticalOrder lengths (biases eps) 1

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {labels : ℝ → ℝ}

theorem Assembled.sharp_family (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
    (peaks : ∀ᶠ delta in 𝓝[>] 0, WindowPeak (route.periodAt laps delta) delta (labels delta)) :
    SharpFamily fast slow fold height lower upper (labels ∘ cubeRoot)
      (fun eps => biasAt laps (cubeRoot eps) (labels (cubeRoot eps)))
      (fun eps => route.periodAt laps (cubeRoot eps) (labels (cubeRoot eps)))
      (fun eps => route.leftmost (cubeRoot eps) (laps (cubeRoot eps, labels (cubeRoot eps))))
      (fun eps => route.traceAt laps (cubeRoot eps) (labels (cubeRoot eps))) := by
  obtain ⟨threshold, high, depth, deep, all⟩ := built.peak_arc localData peaks
  exact ⟨built.peak_family localData peaks,
    ⟨route, laps, built, threshold, high, depth, deep, all.mono fun _ arc => ⟨arc, rfl, rfl, rfl⟩⟩,
    all.mono fun _ arc => arc.at_peak localData.shape localData.bias⟩

theorem sharp_family_exists (localData : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ labels biases periods minima traces, SharpFamily fast slow fold height lower upper labels biases periods minima traces := by
  obtain ⟨route, laps, built⟩ := assemble localData.shape localData.bias localData.units universal_scale
  obtain ⟨labels, peaks⟩ := built.window_peaks localData
  exact ⟨_, _, _, _, _, built.sharp_family localData peaks⟩

theorem vdp_sharp_peaks : ∃ labels biases periods minima traces,
    SharpFamily cubic id (-1) (1/6) (-1/2) (1/2) labels biases periods minima traces ∧
    Tendsto (fun eps => eps * periods eps) (𝓝[>] 0) (𝓝 (9/8)) ∧
    (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps < 0 ∧ Attracting cubic id eps (biases eps) (traces eps) (periods eps) := by
  obtain ⟨labels, biases, periods, minima, traces, family⟩ := sharp_family_exists vdp_local
  exact ⟨_, _, _, _, _, family, family.toPeakFamily.vdp⟩

end LongestPeriod.Passage

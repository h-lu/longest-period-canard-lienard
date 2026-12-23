module

public import Canard.PeakWindow

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

structure BiasPeak (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) (point : Plane) : Prop where
  regular : Hyperbolic fast slow eps bias trace duration
  maximum : ∃ levels lengths paths, BiasContinuation fast slow eps bias trace duration point levels lengths paths ∧
    IsLocalMax lengths bias ∧ deriv lengths bias = 0

structure PeakFamily (fast slow : ℝ → ℝ) (fold height lower upper : ℝ)
    (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop extends
    CrossingFamily (𝓝[>] 0) fast slow fold height lower upper id labels biases periods minima traces where
  peaks : ∀ᶠ eps in 𝓝[>] 0, BiasPeak fast slow eps (biases eps) (traces eps) (periods eps)
    (mark fold height (cubeRoot eps) (labels eps))
  cubicLaw : (fun eps => (fold - minima eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps))
  expansion : ∃ cut > 0, ∃ terms, Central.Series fast slow cut terms ∧ ∀ order : ℕ,
    (fun eps => biases eps - Central.partialBias terms order eps) =O[𝓝[>] 0] (fun eps => eps ^ (order + 1))

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {labels : ℝ → ℝ}

theorem Projected.peak {delta eps label : ℝ} (projected : Projected route laps lower upper delta eps label)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (big : 0 < label)
    (peak : IsLocalMax (route.periodAt laps delta) label) :
    BiasPeak fast slow eps (biasAt laps delta label) (route.traceAt laps delta label)
      (route.periodAt laps delta label) (mark fold height delta label) := by
  obtain ⟨levels, lengths, paths, branch, change⟩ := projected.coordinate shape control pos big
  exact ⟨projected.hyperbolic, levels, lengths, paths, branch, change.maximum.mp peak,
    change.critical.mp peak.deriv_eq_zero⟩

theorem Assembled.peak_family (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
    (peaks : ∀ᶠ delta in 𝓝[>] 0, WindowPeak (route.periodAt laps delta) delta (labels delta)) :
    PeakFamily fast slow fold height lower upper (labels ∘ cubeRoot)
      (fun eps => biasAt laps (cubeRoot eps) (labels (cubeRoot eps)))
      (fun eps => route.periodAt laps (cubeRoot eps) (labels (cubeRoot eps)))
      (fun eps => route.leftmost (cubeRoot eps) (laps (cubeRoot eps, labels (cubeRoot eps))))
      (fun eps => route.traceAt laps (cubeRoot eps) (labels (cubeRoot eps))) := by
  have bracketed := bracketed_scale (peaks.mono fun _ peak => Ioo_subset_Icc_self peak.inside)
  have scale : Scale (𝓝[>] 0) (cubeRoot ∘ id) (labels ∘ cubeRoot) :=
    ⟨cubeRoot_limit.eventually bracketed.positive, bracketed.recedes.comp cubeRoot_limit,
      bracketed.shallow.comp cubeRoot_limit⟩
  have inside := cubeRoot_limit.eventually peaks
  have shape := localData.shape
  have control := localData.bias
  have units := localData.units
  have positive : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < eps := eventually_mem_nhdsWithin
  have selected := built.reindex scale
  obtain ⟨terms, series, expansion⟩ := selected.expansion shape control
  refine ⟨selected.family shape control units positive, ?_, ?_, _, route.sections.positive, terms, series, ?_⟩
  · filter_upwards [inside, scale.toward.eventually (built.projection shape control units), positive, scale.positive,
      scale.recedes.eventually_gt_atTop 0] with eps peak projected pos width big
    simp only [Function.comp_apply, id_eq, cubeRoot_cube pos] at projected
    exact projected.peak shape control width big peak.local_max
  · have law := built.critical_excursion localData scale (inside.mono fun _ peak => peak.local_max.deriv_eq_zero)
    refine law.congr' ?_ ?_ <;> filter_upwards [positive] with eps pos <;>
      simp only [Pi.sub_apply, Function.comp_apply, id_eq, cubeRoot_cube pos]
  intro order
  exact (expansion order).congr' (positive.mono fun eps pos => by
    simp only [Function.comp_apply, id_eq, cubeRoot_cube pos]; rfl)
    (positive.mono fun eps pos => by simp only [Function.comp_apply, id_eq, cubeRoot_cube pos])

theorem peak_family_exists (localData : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ labels biases periods minima traces, PeakFamily fast slow fold height lower upper labels biases periods minima traces := by
  obtain ⟨route, laps, built⟩ := assemble localData.shape localData.bias localData.units universal_scale
  obtain ⟨labels, best⟩ := built.window_peaks localData
  exact ⟨_, _, _, _, _, built.peak_family localData best⟩

theorem PeakFamily.vdp {biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}
    (family : PeakFamily cubic id (-1) (1/6) (-1/2) (1/2) labels biases periods minima traces) :
    Tendsto (fun eps => eps * periods eps) (𝓝[>] 0) (𝓝 (9/8)) ∧
    (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps < 0 ∧ Attracting cubic id eps (biases eps) (traces eps) (periods eps) := by
  obtain ⟨cut, length, terms, series, expansion⟩ := family.expansion
  refine ⟨by simpa only [id_eq, vdp_slowTime] using family.leading, ?_, ?_⟩
  · simpa only [series.vdp_second length] using expansion 2
  have positive : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < eps := eventually_mem_nhdsWithin
  filter_upwards [positive, family.actual, family.toCrossingFamily.attracting cubic_shape vdp_bias positive
    (by rw [vdp_weightedTime]; norm_num)] with eps pos actual stable
  exact ⟨lt_of_not_ge fun nonneg => vdp_no_cycle pos nonneg _ actual.2.1, stable⟩

theorem vdp_local_peaks : ∃ labels biases periods minima traces,
    PeakFamily cubic id (-1) (1/6) (-1/2) (1/2) labels biases periods minima traces ∧
    Tendsto (fun eps => eps * periods eps) (𝓝[>] 0) (𝓝 (9/8)) ∧
    (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps < 0 ∧ Attracting cubic id eps (biases eps) (traces eps) (periods eps) := by
  obtain ⟨labels, biases, periods, minima, traces, family⟩ := peak_family_exists vdp_local
  exact ⟨_, _, _, _, _, family, family.vdp⟩

end LongestPeriod.Passage

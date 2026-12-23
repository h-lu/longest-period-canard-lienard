module

public import Canard.DeepSection

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace LongestPeriod.Passage
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary coeff eps : ℝ}
  {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}

theorem DeepPeak.within (family : DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → separation fast fold height bias trace < radius →
      ∀ label > boundary, mark fold height (cubeRoot eps) label ∈ trace →
      Defeats (periods eps) (biases eps) (traces eps) duration bias trace ∧
      Hyperbolic fast slow eps bias trace duration ∧
      (BiasCritical fast slow eps bias trace duration (mark fold height (cubeRoot eps) label) ↔ label = labels eps) := by
  refine fixed_neighborhood (property := fun eps bias trace duration => ∀ label > boundary,
    mark fold height (cubeRoot eps) label ∈ trace →
    Defeats (periods eps) (biases eps) (traces eps) duration bias trace ∧
    Hyperbolic fast slow eps bias trace duration ∧
    (BiasCritical fast slow eps bias trace duration (mark fold height (cubeRoot eps) label) ↔ label = labels eps))
    shape control ?_
  filter_upwards [family.comparisonNear, family.onlyNear] with sample dominates only label big hit
  exact ⟨dominates ⟨label, big, hit⟩, only _ big hit⟩

theorem DeepPeak.comparison_all (family : DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (gaps : Gaps fast slow fold height lower) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), Deep fold height boundary eps (traces eps) ∧
      ∀ bias ∈ Icc lower upper, ∀ trace duration, Cycle (field fast slow eps bias) trace duration →
        Deep fold height boundary eps trace → Defeats (periods eps) (biases eps) (traces eps) duration bias trace := by
  have localized := localizes (property := fun eps bias trace duration => Deep fold height boundary eps trace →
    Defeats (periods eps) (biases eps) (traces eps) duration bias trace)
    shape control gaps (periods := periods) family.leading family.comparisonNear
  filter_upwards [localized, family.large.eventually_gt_atTop boundary, family.actual] with eps all large actual
  refine ⟨⟨labels eps, large, actual.2.2.1.1⟩, ?_⟩
  intro bias mem trace duration cycle deep
  rcases lt_or_ge duration (periods eps) with short | long
  · exact Or.inl short
  exact all bias mem trace duration cycle long deep

theorem vdp_deep : ∃ boundary labels biases periods minima traces,
    DeepPeak cubic id (-1) (1/6) (-1/2) (1/2) boundary labels biases periods minima traces ∧
    (fun eps => periods eps - (9 / (8 * eps) + 3 * Airy.airyPole * eps ^ (-(1 : ℝ) / 3) - Real.log (1 / eps)))
      =O[𝓝[>] 0] (fun _ => (1 : ℝ)) ∧
    (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps < 0 ∧ Attracting cubic id eps (biases eps) (traces eps) (periods eps) ∧
      Deep (-1) (1/6) boundary eps (traces eps) ∧
      ∀ bias ≥ -1/2, ∀ trace duration, Cycle (field cubic id eps bias) trace duration →
        Deep (-1) (1/6) boundary eps trace → Defeats (periods eps) (biases eps) (traces eps) duration bias trace := by
  obtain ⟨boundary, labels, biases, periods, minima, traces, family⟩ := deep_peak vdp_local
  obtain ⟨_, expansion, stable⟩ := family.toPeakFamily.vdp
  refine ⟨_, _, _, _, _, _, family, (family.period_expansion vdp_local).congr' ?_ EventuallyEq.rfl, expansion, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with eps pos
    rw [vdp_period_model pos]
  filter_upwards [self_mem_nhdsWithin, stable, family.comparison_all cubic_shape vdp_bias vdp_gaps]
    with eps pos good win
  exact ⟨good.1, good.2, win.1, fun bias low orbit duration cycle => win.2 bias
    ((vdp_halfline_iff pos orbit).mp ⟨low, cycle⟩).1 orbit duration cycle⟩

end LongestPeriod.Passage

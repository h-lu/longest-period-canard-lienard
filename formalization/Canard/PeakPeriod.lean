module

public import Canard.PeriodLog
public import Canard.PeakTube

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage
open Airy

variable {fast slow weight : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}

namespace SharpFamily
variable (family : SharpFamily fast slow fold height lower upper labels biases periods minima traces)
  (localData : LocalData fast slow fold height lower upper 0 coeff)
include family localData

theorem selected : Scale (𝓝[>] 0) cubeRoot labels ∧
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap), Atlas route laps ∧
      ∀ᶠ eps in 𝓝[>] 0, deriv (route.periodAt laps (cubeRoot eps)) (labels eps) = 0 ∧
        biasAt laps (cubeRoot eps) (labels eps) = biases eps ∧
        route.traceAt laps (cubeRoot eps) (labels eps) = traces eps ∧
        route.periodAt laps (cubeRoot eps) (labels eps) = periods eps := by
  obtain ⟨route, laps, built, threshold, _, depth, deep, all⟩ := family.comparison
  obtain ⟨centers, peaks⟩ := built.window_peaks localData
  have scale := bracketed_scale (peaks.mono fun _ peak => Ioo_subset_Icc_self peak.inside)
  have same : centers ∘ cubeRoot =ᶠ[𝓝[>] 0] labels := by
    filter_upwards [all, cubeRoot_limit.eventually peaks, cubeRoot_limit.eventually (scale.recedes.eventually_gt_atTop threshold),
      cubeRoot_limit.eventually (scale.shallow.eventually_lt_const deep)] with eps result peak big small
    have inside := And.intro big ((lt_div_iff₀' (pow_pos result.1.positive 2)).mpr small)
    exact (result.1.critical _ inside).mp peak.local_max.deriv_eq_zero
  refine ⟨⟨cubeRoot_limit.eventually self_mem_nhdsWithin, (scale.recedes.comp cubeRoot_limit).congr' same,
    (scale.shallow.comp cubeRoot_limit).congr' ?_⟩, route, laps, built,
    all.mono fun _ result => ⟨result.1.sharp.1, result.2⟩⟩
  exact same.mono fun eps eq => congrArg (cubeRoot eps ^ 2 * ·) eq

theorem period_expansion :
    (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨scale, route, laps, built, chosen⟩ := family.selected localData
  exact (built.critical_period scale localData (chosen.mono fun _ result => result.1)).congr'
    (chosen.mono fun _ result => congrArg (· - _) result.2.2.2) EventuallyEq.rfl

theorem integral_expansion (reg : ContDiff ℝ ∞ weight) :
    (fun eps => periodIntegral (field fast slow eps (biases eps)) (traces eps) (periods eps) weight -
      (weightedTime fast slow weight fold height / eps +
        weightGain fast slow weight fold height * airyPole / cubeRoot eps +
        (weightGain fast slow weight fold height * foldCorrection fast slow fold - deriv (weighted slow weight 0) fold) *
          logWidth (cubeRoot eps))) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨scale, route, laps, built, chosen⟩ := family.selected localData
  refine (built.critical_integral scale localData reg (chosen.mono fun _ result => result.1)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, chosen] with eps pos result
  rw [cubeRoot_cube pos, result.2.1, result.2.2.1, result.2.2.2]

end SharpFamily

theorem vdp_period_model {eps : ℝ} (positive : 0 < eps) :
    periodModel cubic id (-1) (1/6) (cubeRoot eps) =
      9 / (8 * eps) + 3 * airyPole * eps ^ (-(1 : ℝ) / 3) - Real.log (1 / eps) := by
  have logs := Real.log_pow (cubeRoot eps) 3
  rw [cubeRoot_cube positive] at logs
  have inverse : eps ^ (-(1 : ℝ) / 3) = (cubeRoot eps)⁻¹ := by
    rw [neg_div, one_div, Real.rpow_neg positive.le, cubeRoot]
  rw [periodModel, vdp_slowTime, vdp_coefficients.1, vdp_coefficients.2.1, vdp_coefficients.2.2,
    cubeRoot_cube positive, inverse, logWidth, Real.log_inv, one_div, Real.log_inv, logs]
  push_cast
  ring

theorem vdp_period_peaks : ∃ labels biases periods minima traces,
    SharpFamily cubic id (-1) (1/6) (-1/2) (1/2) labels biases periods minima traces ∧
    (fun eps => periods eps - (9 / (8 * eps) + 3 * airyPole * eps ^ (-(1 : ℝ) / 3) - Real.log (1 / eps)))
      =O[𝓝[>] 0] (fun _ => (1 : ℝ)) ∧
    (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps < 0 ∧ Attracting cubic id eps (biases eps) (traces eps) (periods eps) := by
  obtain ⟨labels, biases, periods, minima, traces, family, _, expansion, stable⟩ := vdp_sharp_peaks
  refine ⟨_, _, _, _, _, family, (family.period_expansion vdp_local).congr' ?_ EventuallyEq.rfl, expansion, stable⟩
  filter_upwards [self_mem_nhdsWithin] with eps pos
  rw [vdp_period_model pos]

end LongestPeriod.Passage

module

public import Canard.WinningPeriod

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Metric
namespace LongestPeriod
open Passage Blowup

def VdpMaximum (eps : ℝ) (pair : ℝ × Set Plane) (duration : ℝ) :=
  -1 / 2 ≤ pair.1 ∧ Cycle (field cubic id eps pair.1) pair.2 duration ∧
    ∀ bias ≥ -1 / 2, ∀ orbit time, Cycle (field cubic id eps bias) orbit time → time ≤ duration

theorem vdp_unique {eps bias period : ℝ} {trace : Set Plane}
    (eligible : -1 / 2 ≤ bias) (actual : Cycle (field cubic id eps bias) trace period)
    (beats : ∀ target ≥ -1 / 2, ∀ orbit time, Cycle (field cubic id eps target) orbit time →
      Defeats period bias trace time target orbit) :
    VdpMaximum eps (bias, trace) period ∧ ∀ pair time, VdpMaximum eps pair time → pair = (bias, trace) ∧ time = period := by
  refine ⟨⟨eligible, actual, ?_⟩, ?_⟩
  · intro target mem orbit time cycle
    exact (beats target mem orbit time cycle).elim (fun short => short.le) (fun equal => equal.2.2.ge)
  rintro ⟨target, orbit⟩ time ⟨mem, cycle, longest⟩
  obtain ⟨same, eq, equal⟩ := (beats target mem orbit time cycle).resolve_left (longest bias eligible trace period actual).not_gt
  exact ⟨Prod.ext same.symm eq.symm, equal.symm⟩

theorem vdp_longest :
    ∃ (biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
      (∀ᶠ eps : ℝ in 𝓝[>] 0,
        VdpMaximum eps (biases eps, traces eps) (periods eps) ∧
        (∀ pair time, VdpMaximum eps pair time → pair = (biases eps, traces eps) ∧ time = periods eps) ∧
        Hyperbolic cubic id eps (biases eps) (traces eps) (periods eps) ∧
        Attracting cubic id eps (biases eps) (traces eps) (periods eps) ∧
        IsLeast (Prod.fst '' traces eps) (minima eps) ∧
        ∃ point ∈ traces eps, ∃ levels lengths paths,
          BiasContinuation cubic id eps (biases eps) (traces eps) (periods eps) point levels lengths paths ∧
          IsLocalMax lengths (biases eps) ∧ deriv lengths (biases eps) = 0 ∧ deriv (deriv lengths) (biases eps) < 0) ∧
      (fun eps => (-1 - minima eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps)) ∧
      Tendsto (fun eps => hausdorffDist (liftSet (-1) (1/6) eps (traces eps))
        (liftedLimit cubic (-1) (1/6))) (𝓝[>] 0) (𝓝 0) ∧
      (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
      (fun eps => periods eps - (9 / (8 * eps) + 3 * Airy.airyPole * eps ^ (-(1 : ℝ) / 3) - Real.log (1 / eps)))
        =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨_, labels, biases, periods, minima, traces, peak, expansion, bias, stable⟩ := vdp_deep
  refine ⟨biases, periods, minima, traces, ?_, peak.cubicLaw, peak.lifted, bias, expansion⟩
  filter_upwards [self_mem_nhdsWithin, peak.actual, peak.global vdp_local vdp_gaps, peak.peaks, peak.sharp, stable]
    with eps pos actual global localPeak sharp attract
  obtain ⟨levels, lengths, paths, branch, maximum, negative, _⟩ := sharp
  obtain ⟨longest, only⟩ := vdp_unique actual.1.1.le actual.2.1 (fun target mem orbit time cycle =>
    global target ((vdp_halfline_iff pos orbit).mp ⟨mem, cycle⟩).1 orbit time cycle)
  exact ⟨longest, only, localPeak.regular, attract.2.1, actual.2.2.2, _, actual.2.2.1.1,
    levels, lengths, paths, branch, maximum, negative⟩

theorem vdp_unique_maximizer : ∀ᶠ eps : ℝ in 𝓝[>] 0, ∃! pair, ∃ duration, VdpMaximum eps pair duration := by
  obtain ⟨biases, periods, _, traces, result, _⟩ := vdp_longest
  filter_upwards [result] with eps proof
  exact ⟨(biases eps, traces eps), ⟨periods eps, proof.1⟩, fun pair ⟨_, best⟩ => (proof.2.1 pair _ best).1⟩

end LongestPeriod

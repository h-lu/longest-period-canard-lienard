module

public import Canard.TheoremOne
public import Canard.PeakIntegral
public import Canard.Stability

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Metric
open scoped ContDiff Classical
namespace LongestPeriod
open Passage Competitor Blowup Higher

/-! ### Part 1: Explicit fold-split and bias-series coefficients for `Example.restoring b` -/

private theorem example_A_coeffs {b : ℝ} (valid : b ∈ Icc (3 : ℝ) 4)
    (s : FoldSplit cubic (Example.restoring b) (-1) (1 / 6) 4 1) :
    s.A_coeff 1 = √b ∧ s.A_coeff 2 = 0 ∧ s.A_coeff 3 = 0 ∧
      s.A_coeff 4 = -Example.correction b := by
  have hb_nn : 0 ≤ b := by linarith [valid.1]
  let Δ : ℝ → ℝ := fun D => s.A0 D - Example.smoothPart b D
  have hS_smooth : ContDiff ℝ ∞ (Example.smoothPart b) := by
    unfold Example.smoothPart; fun_prop
  have hΔ_cd : ContDiff ℝ ((2 * 4 + 12 : ℕ) : WithTop ℕ∞) Δ :=
    s.A0_cd.sub (hS_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hΔ_zero : Δ 0 = 0 := by simp [Δ, s.A0_zero, Example.smoothPart]
  -- Show `(s.A0 D - smoothPart b D) / D ^ 4 → 0` as `D → 0⁺` by averaging `density_split`.
  have hlim4 : Tendsto (fun D => Δ D / D ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt_0 : Tendsto (fun D : ℝ => √(2 * D)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Continuous (fun D : ℝ => √(2 * D)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hxP_lim : Tendsto (fun D : ℝ => s.xInv (√(2 * D))) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      simpa only [s.xInv_zero, Function.comp_def] using (s.xInv_smooth.continuous.tendsto 0).comp hsqrt_0
    have hxM_lim : Tendsto (fun D : ℝ => s.xInv (-√(2 * D))) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      simpa only [s.xInv_zero, Function.comp_def] using (s.xInv_smooth.continuous.tendsto 0).comp (by simpa using hsqrt_0.neg)
    have hRHS_lim : Tendsto (fun D : ℝ =>
        ((s.xInv (√(2 * D)) + 1) + (s.xInv (-√(2 * D)) + 1)) / 2 +
          D * (Example.upperError b (s.xInv (√(2 * D))) + Example.upperError b (s.xInv (-√(2 * D)))) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun D : ℝ => ((s.xInv (√(2 * D)) + 1) + (s.xInv (-√(2 * D)) + 1)) / 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((hxP_lim.add_const 1).add (hxM_lim.add_const 1)).div_const 2
      have hu_cont : ContinuousAt (Example.upperError b) (-1) := (Example.upper_regular b).continuousAt
      have h2 : Tendsto (fun D : ℝ =>
          D * (Example.upperError b (s.xInv (√(2 * D))) + Example.upperError b (s.xInv (-√(2 * D)))) / 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsum := (hu_cont.tendsto.comp hxP_lim).add (hu_cont.tendsto.comp hxM_lim)
        simpa using ((tendsto_id.mono_right (nhdsWithin_le_nhds (s := Ioi 0))).mul hsum).div_const 2
      simpa using h1.add h2
    refine hRHS_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT s.dMax_pos] with D hD
    have hD_cc : D ∈ Icc 0 s.dMax := Ioo_subset_Icc_self hD
    have hD_drop : |D| ≤ s.dDrop := by
      rw [abs_of_pos hD.1]; exact hD.2.le.trans s.dMax_le_dDrop
    have hz_le : |√(2 * D)| ≤ s.rz := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (by linarith [hD.2])).trans s.dMax_le_rz
    have hzm_le : |-√(2 * D)| ≤ s.rz := by rwa [abs_neg]
    have hlv : 1 / 6 - D ∈ Ioo (0 : ℝ) (1 / 6) :=
      ⟨by linarith [hD.2, s.dMax_lt_half], by linarith [hD.1]⟩
    have hmid_spec := cubic_shape.middle_spec (Ioo_subset_Icc_self hlv)
    have hleft_spec := cubic_shape.left_spec (Ioo_subset_Icc_self hlv)
    have hint := cubic_shape.interior hlv
    have hxp_eq : s.xInv (√(2 * D)) = middle cubic (-1) (1 / 6 - D) := s.xInv_mid D hD_cc
    have hxm_eq : s.xInv (-√(2 * D)) = left cubic (-1) (1 / 6 - D) := s.xInv_left D hD_cc
    have hdP := s.density_split (s.xInv (√(2 * D))) 0 (s.xInv_range _ hz_le) (by rw [abs_zero]; exact s.aMax_pos.le)
    have hdM := s.density_split (s.xInv (-√(2 * D))) 0 (s.xInv_range _ hzm_le) (by rw [abs_zero]; exact s.aMax_pos.le)
    have hcubP : cubic (s.xInv (√(2 * D))) = 1 / 6 - D := by rw [hxp_eq]; exact hmid_spec.2
    have hcubM : cubic (s.xInv (-√(2 * D))) = 1 / 6 - D := by rw [hxm_eq]; exact hleft_spec.2
    have hnegP : s.xInv (√(2 * D)) < 0 := by rw [hxp_eq]; exact hint.2.1.2
    have hnegM : s.xInv (-√(2 * D)) < 0 := by rw [hxm_eq]; exact hint.1.trans cubic_shape.negative
    rw [hcubP, show 1 / 6 - (1 / 6 - D) = D by ring, s.A_a_zero D hD_drop, s.C_a_zero D hD_drop,
      s.signed_xInv _ hz_le] at hdP
    rw [hcubM, show 1 / 6 - (1 / 6 - D) = D by ring, s.A_a_zero D hD_drop, s.C_a_zero D hD_drop,
      s.signed_xInv _ hzm_le] at hdM
    have hA0_avg : s.A0 D = (density (Example.restoring b) 0 (s.xInv (√(2 * D))) +
        density (Example.restoring b) 0 (s.xInv (-√(2 * D)))) / 2 := by linarith
    have heP := Example.density_expansion valid hnegP hcubP
    have heM := Example.density_expansion valid hnegM hcubM
    have hDn : D ≠ 0 := hD.1.ne'
    dsimp only [Δ]
    rw [hA0_avg, heP, heM]
    field_simp [hDn]
    ring
  -- Strong induction: `iteratedDeriv j Δ 0 = 0` for all `j ≤ 4`.
  have hiter_zero : ∀ k ≤ 4, iteratedDeriv k Δ 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hcd_k : ContDiff ℝ (((2 * 4 + 12 - k) + k : ℕ) : WithTop ℕ∞) Δ := by
        have : (2 * 4 + 12 - k) + k = 2 * 4 + 12 := by omega
        rwa [this]
      obtain ⟨g, hg_cd, hg_fac, hg0⟩ := contDiff_div_pow_nat hcd_k fun j hj => ih j hj (by omega)
      have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        (hg_cd.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hzero_lim : Tendsto (fun D : ℝ => D ^ (4 - k) * (Δ D / D ^ 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hpow : Tendsto (fun D : ℝ => D ^ (4 - k)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (4 - k))) :=
          ((continuous_pow (4 - k)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using hpow.mul hlim4
      have hagree : g =ᶠ[𝓝[>] (0 : ℝ)] fun D : ℝ => D ^ (4 - k) * (Δ D / D ^ 4) := by
        filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
        have hfac := hg_fac D
        have hpow_eq : D ^ 4 = D ^ (4 - k) * D ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
        rw [hfac, hpow_eq]
        field_simp [hD.ne', (pow_ne_zero k hD.ne'), (pow_ne_zero (4 - k) hD.ne')]
      have hg0_eq : g 0 = 0 := tendsto_nhds_unique (hg_lim.congr' hagree) hzero_lim
      rw [hg0] at hg0_eq
      exact (div_eq_zero_iff.mp hg0_eq).resolve_right (by exact_mod_cast Nat.factorial_ne_zero k)
  have hmatch (j : ℕ) (hj : j ≤ 4) : s.A_coeff j = iteratedDeriv j (Example.smoothPart b) 0 / (j.factorial : ℝ) := by
    have hsub := hiter_zero j hj
    have hd_sub : iteratedDeriv j Δ 0 = iteratedDeriv j s.A0 0 - iteratedDeriv j (Example.smoothPart b) 0 := by
      have ha : ContDiffAt ℝ j s.A0 0 := (s.A0_cd.of_le (by exact_mod_cast (by omega : j ≤ 2 * 4 + 12))).contDiffAt
      have hb : ContDiffAt ℝ j (Example.smoothPart b) 0 := (hS_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      exact iteratedDeriv_sub ha hb
    rw [FoldSplit.A_coeff, show iteratedDeriv j s.A0 0 = iteratedDeriv j (Example.smoothPart b) 0 by linarith]
  -- Exact derivatives of `Example.smoothPart b D = 1 + √b * D - correction b * D ^ 4` at `0`.
  have hS1 : deriv (Example.smoothPart b) = fun D => √b - 4 * Example.correction b * D ^ 3 := by
    funext D
    unfold Example.smoothPart
    have hd := (((hasDerivAt_id' D).const_mul (√b)).const_add 1).sub
      (((hasDerivAt_id' D).fun_pow 4).const_mul (Example.correction b))
    exact (hd.congr_deriv (by ring)).deriv
  have hS2 : deriv (deriv (Example.smoothPart b)) = fun D => -12 * Example.correction b * D ^ 2 := by
    rw [hS1]; funext D
    have hd := (hasDerivAt_const D (√b)).sub (((hasDerivAt_id' D).fun_pow 3).const_mul (4 * Example.correction b))
    exact (hd.congr_deriv (by ring)).deriv
  have hS3 : deriv (deriv (deriv (Example.smoothPart b))) = fun D => -24 * Example.correction b * D := by
    rw [hS2]; funext D
    have hd := ((hasDerivAt_id' D).fun_pow 2).const_mul (-12 * Example.correction b)
    exact (hd.congr_deriv (by ring)).deriv
  have hS4 : deriv (deriv (deriv (deriv (Example.smoothPart b)))) = fun _ => -24 * Example.correction b := by
    rw [hS3]; funext D
    have hd := (hasDerivAt_id' D).const_mul (-24 * Example.correction b)
    exact (hd.congr_deriv (by ring)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmatch 1 (by omega), iteratedDeriv_one, hS1]; norm_num
  · rw [hmatch 2 (by omega), iteratedDeriv_succ, iteratedDeriv_one, hS2]; norm_num
  · rw [hmatch 3 (by omega), iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hS3]; norm_num
  · rw [hmatch 4 (by omega), iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hS4]
    norm_num [Nat.factorial]; ring

private theorem example_conv0 {b cap : ℝ} (hcap : 0 < cap)
    {terms : ℕ → ℝ → ℝ} (series : Central.Series cubic (Example.restoring b) cap terms) :
    Central.convolution terms 0 0 = -1 := by
  let g : ℝ → ℝ := fun x => (1 + x ^ 2 * Example.remainder b x) / (1 + x)
  have hg_d : HasDerivAt g (-1) 0 := by
    have hnum : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * Example.remainder b x) 0 0 := by
      have hr := (Example.remainder_smooth b).differentiable (by simp) 0
      have hp := ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul hr.hasDerivAt
      exact (hp.const_add 1).congr_deriv (by simp)
    have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add 1).congr_deriv rfl
    exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num [Example.remainder])
  have heq_ne : ∀ x ∈ Ioo (-min cap 1) (min cap 1), x ≠ 0 → terms 0 x = g x := by
    intro x hx hne
    have hxc : x ∈ Icc (-cap) cap := ⟨by linarith [hx.1, min_le_left cap 1], by linarith [hx.2, min_le_left cap 1]⟩
    have h1x : 1 + x ≠ 0 := by linarith [hx.1, min_le_right cap 1]
    have hlead := series.leading x hxc
    rw [deriv_cubic, Example.expansion b x] at hlead
    dsimp only [g]
    field_simp [hne, h1x] at hlead ⊢
    linarith [hlead]
  have h0_eq : terms 0 0 = g 0 := by
    have h1 : Tendsto (terms 0) (𝓝[≠] (0 : ℝ)) (𝓝 (terms 0 0)) :=
      ((series.smooth 0).continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h2 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) :=
      hg_d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hev : terms 0 =ᶠ[𝓝[≠] (0 : ℝ)] g := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by positivity |> neg_lt_zero.mpr : -min cap 1 < 0)
        (lt_min hcap zero_lt_one)), self_mem_nhdsWithin] with x hx hne
      exact heq_ne x hx hne
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have heq_nhds : terms 0 =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hcap zero_lt_one)) (lt_min hcap zero_lt_one)] with x hx
    by_cases h0 : x = 0
    · rw [h0, h0_eq]
    · exact heq_ne x hx h0
  have hd0 : deriv (terms 0) 0 = -1 := (hg_d.congr_of_eventuallyEq heq_nhds).deriv
  have h0_val : terms 0 0 = 1 := by rw [h0_eq]; simp [g]
  simp [Central.convolution, h0_val, hd0]

private theorem example_periodPoly {b cap : ℝ} (valid : b ∈ Icc (3 : ℝ) 4) (hcap : 0 < cap)
    (s : FoldSplit cubic (Example.restoring b) (-1) (1 / 6) 4 1)
    {terms : ℕ → ℝ → ℝ} (series : Central.Series cubic (Example.restoring b) cap terms) :
    let P := s.periodPoly terms
    P.hasBeta ∧ P.jBeta = 4 ∧ P.mBeta = 2 ∧ P.betaCoeff = -(1 + b) ∧
    P.hasGamma ∧ P.pGamma = 1 ∧ P.gammaCoeff = b ∧
    P.logI = 0 ∧ P.logJ = 2 ∧ P.logNu = 6 ∧ P.logCoeff = b ∧
    (∀ d eps, P.polyPi d eps = Example.periodPolynomial b eps d) ∧
    ∃ e : NewtonEdge 4 1 P, P.activeEdges = [e] ∧
      e.alpha = 1 / 2 ∧ e.hAlpha = 2 ∧
      e.has1 = true ∧ e.has2 = true ∧ e.has3 = true ∧
      (∀ v, e.poly v = Example.edge b v) := by
  have hb_pos : 0 < b := by linarith [valid.1]
  have hcorr_pos : 0 < Example.correction b := by unfold Example.correction; linarith [valid.1]
  obtain ⟨hA1, hA2, hA3, hA4⟩ := example_A_coeffs valid s
  have hC0 := example_conv0 hcap series
  let P := s.periodPoly terms
  have hB : P.hasBeta := ⟨4, by omega, by omega, by rw [hA4]; linarith⟩
  have hfindB : Nat.find hB = 4 := by
    apply le_antisymm
    · exact Nat.find_min' hB ⟨by omega, by omega, by rw [hA4]; linarith⟩
    · by_contra hlt; push Not at hlt
      have hs := Nat.find_spec hB
      have hcases : Nat.find hB = 2 ∨ Nat.find hB = 3 := by omega
      rcases hcases with h2 | h3
      · rw [h2] at hs; exact hs.2.2 hA2
      · rw [h3] at hs; exact hs.2.2 hA3
  have hjB : P.jBeta = 4 := by
    change (if h : P.hasBeta then Nat.find h else 4 + 1) = 4
    rw [dite_eq_left hB, hfindB]
  have hmB : P.mBeta = 2 := by
    rw [P.mBeta_eq, ite_eq_left hB, hjB]
  have hbeta : P.betaCoeff = -(1 + b) := by
    change (if P.hasBeta then s.A_coeff P.jBeta * evenHarmonic P.jBeta else 0) = -(1 + b)
    rw [ite_eq_left hB, hjB, hA4, evenHarmonic_four]
    unfold Example.correction; ring
  have hG_ex : ∃ p, 1 ≤ p ∧ p ≤ 4 - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0 :=
    ⟨1, le_rfl, by omega, by simp [hC0]⟩
  have hG : P.hasGamma := ⟨by rw [hA1]; exact (Real.sqrt_pos_of_pos hb_pos).ne', hG_ex⟩
  have hfindG : Nat.find hG.2 = 1 := by
    apply le_antisymm
    · exact Nat.find_min' hG.2 ⟨le_rfl, by omega, by simp [hC0]⟩
    · exact (Nat.find_spec hG.2).1
  have hpG : P.pGamma = 1 := by
    rw [s.periodPoly_pGamma_eq terms hG, hfindG]
  have hgamma : P.gammaCoeff = b := by
    rw [s.periodPoly_gammaCoeff_eq terms hG, hpG]
    change -(s.A_coeff 1) ^ 2 * Central.convolution terms 0 0 = b
    rw [hA1, hC0, Real.sq_sqrt hb_pos.le]; ring
  have h3p : 3 * P.pGamma < 2 * P.mBeta := by rw [hpG, hmB]; omega
  have hI : P.logI = 0 := by simp [PeriodPolyData.logI, hB, hG, h3p]
  have hJ : P.logJ = 2 := by simp [PeriodPolyData.logJ, hB, hG, hpG, hmB]
  have hNu : P.logNu = 6 := by simp [PeriodPolyData.logNu, hI, hJ]
  have hlogC : P.logCoeff = b := by simp [PeriodPolyData.logCoeff, hB, hG, h3p, hgamma]
  have hpi : ∀ d eps, P.polyPi d eps = Example.periodPolynomial b eps d := fun d eps => by
    unfold PeriodPolyData.polyPi Example.periodPolynomial
    rw [hbeta, hmB, hgamma, hpG]; ring
  have hres : P.mBeta = P.pGamma * (4 - P.mBeta) := by rw [hmB, hpG]
  let e := (P.edge_123 hB hG hres).choose
  obtain ⟨heα, heh, he1, he2, he3⟩ := (P.edge_123 hB hG hres).choose_spec
  have heα' : e.alpha = 1 / 2 := by rw [heα, hmB]; norm_num
  have heh' : e.hAlpha = 2 := by rw [heh, hpG]; norm_num
  have hact : P.activeEdges = [e] := by
    unfold PeriodPolyData.activeEdges
    rw [dite_eq_left ⟨hB, hG, hres⟩]
  have hpoly : ∀ v, e.poly v = Example.edge b v := fun v => by
    unfold NewtonEdge.poly Example.edge
    rw [he1, he2, he3, hbeta, hmB, hgamma]
    simp only [↓reduceIte]; ring
  exact ⟨hB, hjB, hmB, hbeta, hG, hpG, hgamma, hI, hJ, hNu, hlogC, hpi,
    e, hact, heα', heh', he1, he2, he3, hpoly⟩

/-! ### Part 2: Main theorem (`Theorem 2`, `paper/results.tex`, `\label{th:examples}`) -/

/-- **Theorem 2** (`paper/results.tex`, `\label{th:examples}`):
For `F(x) = x^2 / 2 + x^3 / 3` and every `b ∈ [3, 4]`, `Example.polynomial b` has degree `13`
and evaluates to `Example.restoring b`. There exists a compact bias interval `[lower, upper]`
with `0 ∈ (lower, upper)`, independent of `ε`, on which `LocalData` (with `n = 4, B = 1`) and
`Gaps` hold. For every sufficiently small `ε > 0`, there are exactly two local period maxima
near `(0, Γ)`; the cycles at and between them lie on one connected `SmoothStrand`, repel, and
are regularly parametrized by the bias `a`. Both peak cycles cross `x = -1` leftward at depths
`0 < dLog < dDeep` with `dLog / (ε log(1/ε))^(2/3) → (7 / (3 κ))^(2/3)` and `dDeep ~ √(b ε)`.
The unique global maximizer on `[lower, upper]` is the shallower cycle for `3 ≤ b < 11/3` and
the deeper one for `11/3 ≤ b ≤ 4`. -/
theorem theorem_two {b : ℝ} (valid : b ∈ Icc (3 : ℝ) 4) :
    (Example.polynomial b).natDegree = 13 ∧
    (∀ x, (Example.polynomial b).eval x = Example.restoring b x) ∧
    ∃ lower upper,
      LocalData cubic (Example.restoring b) (-1) (1 / 6) lower upper 4 1 ∧
      Gaps cubic (Example.restoring b) (-1) (1 / 6) lower ∧
      ∃ radius > 0,
        ∃ (biasLog periodLog dLog biasDeep periodDeep dDeep : ℝ → ℝ)
          (traceLog traceDeep : ℝ → Set Plane),
          (∀ᶠ eps in 𝓝[>] (0 : ℝ),
            separation cubic (-1) (1 / 6) (biasLog eps) (traceLog eps) < radius ∧
            separation cubic (-1) (1 / 6) (biasDeep eps) (traceDeep eps) < radius ∧
            (biasLog eps, traceLog eps, periodLog eps) ≠ (biasDeep eps, traceDeep eps, periodDeep eps) ∧
            NondegBiasMax cubic (Example.restoring b) eps (biasLog eps) (traceLog eps) (periodLog eps) ∧
            Multiplicity cubic (Example.restoring b) eps (biasLog eps) (traceLog eps) (periodLog eps) 1 ∧
            NondegBiasMax cubic (Example.restoring b) eps (biasDeep eps) (traceDeep eps) (periodDeep eps) ∧
            Multiplicity cubic (Example.restoring b) eps (biasDeep eps) (traceDeep eps) (periodDeep eps) 1 ∧
            (∀ bias orbit duration,
              (LocalMaxPair cubic (Example.restoring b) eps bias orbit duration ∧
                separation cubic (-1) (1 / 6) bias orbit < radius) ↔
              (bias, orbit, duration) = (biasLog eps, traceLog eps, periodLog eps) ∨
              (bias, orbit, duration) = (biasDeep eps, traceDeep eps, periodDeep eps)) ∧
            (∃ strand, SmoothStrand cubic (Example.restoring b) lower upper eps strand ∧
              ∃ (biasAtS periodAtS : ℝ → ℝ) (traceAtS : ℝ → Set Plane) (s1 s2 : ℝ),
                s1 < s2 ∧
                biasAtS s1 = biasLog eps ∧ traceAtS s1 = traceLog eps ∧ periodAtS s1 = periodLog eps ∧
                biasAtS s2 = biasDeep eps ∧ traceAtS s2 = traceDeep eps ∧ periodAtS s2 = periodDeep eps ∧
                InjOn biasAtS (Icc s1 s2) ∧
                ∀ t ∈ Icc s1 s2,
                  (biasAtS t, compactTrace (traceAtS t)) ∈ strand ∧
                  Cycle (field cubic (Example.restoring b) eps (biasAtS t)) (traceAtS t) (periodAtS t) ∧
                  Repelling cubic (Example.restoring b) eps (biasAtS t) (traceAtS t) (periodAtS t) ∧
                  deriv biasAtS t ≠ 0 ∧
                  ∃ levels lengths paths,
                    BiasContinuation cubic (Example.restoring b) eps (biasAtS t) (traceAtS t) (periodAtS t)
                      (mark (-1) (1 / 6) (cubeRoot eps) t) levels lengths paths ∧
                    PeriodChange lengths biasAtS periodAtS t) ∧
            0 < dLog eps ∧ dLog eps < dDeep eps ∧
            Marked (-1) (1 / 6) (cubeRoot eps) (dLog eps / cubeRoot eps ^ 2) (traceLog eps) ∧
            Marked (-1) (1 / 6) (cubeRoot eps) (dDeep eps / cubeRoot eps ^ 2) (traceDeep eps) ∧
            (field cubic (Example.restoring b) eps (biasLog eps) (-1, 1 / 6 - dLog eps)).1 < 0 ∧
            (field cubic (Example.restoring b) eps (biasDeep eps) (-1, 1 / 6 - dDeep eps)).1 < 0) ∧
          Tendsto (fun eps => dLog eps / (eps * Real.log (1 / eps)) ^ (2 / 3 : ℝ))
            (𝓝[>] (0 : ℝ)) (𝓝 ((7 / (3 * kappa)) ^ (2 / 3 : ℝ))) ∧
          dDeep ~[𝓝[>] 0] (fun eps => √(b * eps)) ∧
          (b < 11 / 3 → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
            periodDeep eps < periodLog eps ∧
            ∀ bias ∈ Icc lower upper, ∀ orbit duration,
              Cycle (field cubic (Example.restoring b) eps bias) orbit duration →
              Defeats (periodLog eps) (biasLog eps) (traceLog eps) duration bias orbit) ∧
          (11 / 3 ≤ b → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
            periodLog eps < periodDeep eps ∧
            ∀ bias ∈ Icc lower upper, ∀ orbit duration,
              Cycle (field cubic (Example.restoring b) eps bias) orbit duration →
              Defeats (periodDeep eps) (biasDeep eps) (traceDeep eps) duration bias orbit) := by
  have hb_pos : 0 < b := by linarith [valid.1]
  have hb_gt1 : 1 < √b := by
    rw [show (1 : ℝ) = √1 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [valid.1])
  obtain ⟨hdeg, heval, lower, upper, inputs, gaps, _⟩ := Example.inputs valid
  refine ⟨hdeg, heval, lower, upper, inputs, gaps, ?_⟩
  -- Single shared `deep_periods` construction.
  obtain ⟨route, laps, threshold, depth, size, cost, recog, window, boundary, hbd_pos, covers⟩ :=
    deep_periods inputs
  obtain ⟨r1, hr1, hstrand⟩ := covers.strands hbd_pos inputs window
  obtain ⟨r2, hr2, cover⟩ := recog.cover inputs.shape inputs.bias inputs.units threshold window.deep
  obtain ⟨s⟩ := FoldSplit.exists_of_localData inputs
  obtain ⟨sb⟩ := exists_scaledBox inputs.shape inputs.bias inputs.units s
  obtain ⟨terms, series, _⟩ := recog.atlas.expansion inputs.shape inputs.bias
  obtain ⟨fac⟩ := s.exists_factorData inputs.shape inputs.bias terms
  obtain ⟨hB, _, hmB, _, hG, hpG, hgamma, hI, hJ, hNu, hlogC, _, e, hact_e, heα, heh, he1, he2, he3, hepoly⟩ :=
    example_periodPoly valid route.sections.positive s series
  have summary : LabelCriticalSummary route laps (s.periodPoly terms) threshold depth :=
    Assembled.label_critical_count recog.atlas inputs s sb series fac window
  have hcount := Assembled.critical_count_of_window inputs window cover (s.periodPoly terms) summary
  have hlogC_pos : 0 < (s.periodPoly terms).logCoeff := by rwa [hlogC]
  -- Extract the two explicit local maxima: `sLog` (logarithmic) and `sDeep` (at `u2 = √b`).
  obtain ⟨sLog, hsLog_act, hsLog_ev⟩ := summary.log_max hlogC_pos
  have he_mem : e ∈ (s.periodPoly terms).activeEdges := by rw [hact_e]; simp
  have hu2_pos : 0 < √b := Real.sqrt_pos_of_pos hb_pos
  have hepoly_fun : e.poly = Example.edge b := funext hepoly
  have hz2 : e.poly (√b) = 0 := by rw [hepoly, (Example.positive_roots valid hu2_pos).mpr (Or.inr rfl)]
  have hd2_pos : 0 < deriv e.poly (√b) := by rw [hepoly_fun]; exact (Example.root_slopes valid).2
  obtain ⟨sDeep, hsDeep_lim, hsDeep_ev⟩ := summary.edge_max e he_mem (√b) hu2_pos hz2 hd2_pos
  -- Define observable families.
  let biasLog : ℝ → ℝ := fun eps => biasAt laps (cubeRoot eps) (sLog eps)
  let periodLog : ℝ → ℝ := fun eps => route.periodAt laps (cubeRoot eps) (sLog eps)
  let dLog : ℝ → ℝ := fun eps => cubeRoot eps ^ 2 * sLog eps
  let traceLog : ℝ → Set Plane := fun eps => route.traceAt laps (cubeRoot eps) (sLog eps)
  let biasDeep : ℝ → ℝ := fun eps => biasAt laps (cubeRoot eps) (sDeep eps)
  let periodDeep : ℝ → ℝ := fun eps => route.periodAt laps (cubeRoot eps) (sDeep eps)
  let dDeep : ℝ → ℝ := fun eps => cubeRoot eps ^ 2 * sDeep eps
  let traceDeep : ℝ → Set Plane := fun eps => route.traceAt laps (cubeRoot eps) (sDeep eps)
  -- Basic asymptotics for `sLog` and `dLog`, `dDeep`.
  have hsLog_low : Tendsto sLog (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (hsLog_ev.mono fun _ h => h.2.1.le) (low_scale.recedes.comp cubeRoot_limit)
  have hsLog_act_lim : Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 7) := by
    have : 1 + ((s.periodPoly terms).logNu : ℝ) = 7 := by rw [hNu]; norm_num
    rwa [this] at hsLog_act
  have hdLog_lim : Tendsto (fun eps => dLog eps / (eps * Real.log (1 / eps)) ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((7 / (3 * kappa)) ^ (2 / 3 : ℝ))) := by
    have hbase : Tendsto (fun eps => action (sLog eps) / (kappa * Real.log (1 / eps)))
        (𝓝[>] (0 : ℝ)) (𝓝 (7 / (3 * kappa))) := by
      have h := hsLog_act_lim.div_const (3 * kappa)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      have hlw : logWidth (cubeRoot eps) = Real.log (1 / eps) / 3 := by
        unfold logWidth cubeRoot
        rw [one_div, ← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)]; ring
      rw [hlw]; field_simp [kappa_pos.ne']
    have hrpow := (Real.continuousAt_rpow_const (7 / (3 * kappa)) (2 / 3 : ℝ)
      (Or.inl (div_ne_zero (by norm_num) (mul_pos (by norm_num) kappa_pos).ne'))).tendsto.comp hbase
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0,
      (show ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / eps) from by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with eps heps
        exact Real.log_pos (one_lt_one_div heps.1 heps.2))] with eps (heps : 0 < eps) hsLp hlogp
    dsimp only [Function.comp_apply, dLog]
    rw [action_power hsLp, mul_div_mul_left _ _ kappa_pos.ne',
      Real.div_rpow (Real.rpow_nonneg hsLp.le _) hlogp.le,
      ← Real.rpow_mul hsLp.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow heps.le hlogp.le,
      show cubeRoot eps ^ 2 = eps ^ (2 / 3 : ℝ) by
        unfold cubeRoot; rw [← Real.rpow_natCast (eps ^ _), ← Real.rpow_mul heps.le]; norm_num]
    field_simp [(Real.rpow_pos_of_pos heps _).ne', (Real.rpow_pos_of_pos hlogp _).ne']
  have hsLog_shallow : Tendsto dLog (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun eps : ℝ => eps * Real.log (1 / eps)) (𝓝[>] 0) (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        tendsto_inv_nhdsGT_zero
      refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun eps heps => ?_)
      simp only [Function.comp_apply, Real.rpow_one, one_div, div_inv_eq_mul, mul_comm]
    have hpow0 : Tendsto (fun eps : ℝ => (eps * Real.log (1 / eps)) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hlog0
      rwa [Real.zero_rpow (by norm_num)] at h
    have h := hdLog_lim.mul hpow0
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with eps heps
    have hpos : 0 < (eps * Real.log (1 / eps)) ^ (2 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (mul_pos heps.1 (Real.log_pos (one_lt_one_div heps.1 heps.2))) _
    exact div_mul_cancel₀ _ hpos.ne'
  have hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have hact_bd : ∀ᶠ eps in 𝓝[>] (0 : ℝ), action (sLog eps) ≤ 8 * logWidth (cubeRoot eps) := by
      filter_upwards [hsLog_act_lim.eventually (Iic_mem_nhds (by norm_num : (7 : ℝ) < 8)),
        (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps h hlw
      exact (div_le_iff₀ hlw).mp h
    have hmaj : Tendsto (fun eps : ℝ => (8 / kappa) ^ (8 / 3 : ℝ) *
        (logWidth (cubeRoot eps) ^ (8 / 3 : ℝ) / (cubeRoot eps)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have h := (isLittleO_log_rpow_rpow_atTop (8 / 3 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        cubeRoot_limit.inv_tendsto_nhdsGT_zero
      have h' := h.const_mul ((8 / kappa) ^ (8 / 3 : ℝ))
      rw [mul_zero] at h'
      refine h'.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun eps _ => ?_)
      simp [logWidth, Real.rpow_one]
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0] with eps (heps : 0 < eps) hsLp
      exact mul_nonneg (Real.rpow_pos_of_pos heps _).le (pow_nonneg hsLp.le 4)
    · filter_upwards [self_mem_nhdsWithin, hact_bd, hsLog_low.eventually_gt_atTop 0,
        (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps (heps : 0 < eps) hact hsLp hlw
      have hδp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      have hs_le : sLog eps ^ (3 / 2 : ℝ) ≤ (8 / kappa) * logWidth (cubeRoot eps) := by
        rw [action_power hsLp] at hact
        rw [show 8 / kappa * logWidth (cubeRoot eps) = 8 * logWidth (cubeRoot eps) / kappa by ring]
        exact (le_div_iff₀' kappa_pos).mpr hact
      have hs4 : sLog eps ^ 4 ≤ (8 / kappa) ^ (8 / 3 : ℝ) * logWidth (cubeRoot eps) ^ (8 / 3 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hsLp.le _) hs_le (by norm_num : (0 : ℝ) ≤ 8 / 3)
        have hlw' : 0 ≤ logWidth (cubeRoot eps) := hlw.le
        rw [← Real.rpow_mul hsLp.le, show (3 / 2 : ℝ) * (8 / 3) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.mul_rpow (div_nonneg (by norm_num) kappa_pos.le) hlw'] at h
        exact h
      calc cubeRoot eps * sLog eps ^ 4
          ≤ cubeRoot eps * ((8 / kappa) ^ (8 / 3 : ℝ) * logWidth (cubeRoot eps) ^ (8 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hs4 hδp.le
        _ = (8 / kappa) ^ (8 / 3 : ℝ) * (logWidth (cubeRoot eps) ^ (8 / 3 : ℝ) / (cubeRoot eps)⁻¹) := by
            rw [div_inv_eq_mul]; ring
  have hlog_small : Tendsto (fun eps => dLog eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 0) := by
    have hlog_r : Tendsto (fun eps : ℝ => Real.log (1 / eps) ^ (2 / 3 : ℝ) * eps ^ (1 / 6 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (isLittleO_log_rpow_rpow_atTop (2 / 3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero.comp
        tendsto_inv_nhdsGT_zero
      refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_)
      simp only [Function.comp_apply, one_div, Real.inv_rpow heps.le, div_inv_eq_mul]
    have h := hdLog_lim.mul hlog_r
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with eps heps
    have hlogp : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps.1 heps.2)
    rw [heα, Real.mul_rpow heps.1.le hlogp.le]
    have hne : eps ^ (2 / 3 : ℝ) * Real.log (1 / eps) ^ (2 / 3 : ℝ) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos heps.1 _).ne' (Real.rpow_pos_of_pos hlogp _).ne'
    calc dLog eps / (eps ^ (2 / 3 : ℝ) * Real.log (1 / eps) ^ (2 / 3 : ℝ)) *
          (Real.log (1 / eps) ^ (2 / 3 : ℝ) * eps ^ (1 / 6 : ℝ))
        = dLog eps * (eps ^ (1 / 6 : ℝ) / eps ^ (2 / 3 : ℝ)) := by field_simp [hne]
      _ = dLog eps * eps ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub heps.1]; norm_num
      _ = dLog eps / eps ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg heps.1.le, ← div_eq_mul_inv]
  have hdDeep_asymp : dDeep ~[𝓝[>] 0] (fun eps => √(b * eps)) := by
    have hlim : Tendsto (fun eps => dDeep eps / √(b * eps)) (𝓝[>] 0) (𝓝 1) := by
      have h := hsDeep_lim.div_const (√b)
      rw [div_self hu2_pos.ne'] at h
      refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_)
      dsimp only [dDeep]
      rw [heα, ← Real.sqrt_eq_rpow, Real.sqrt_mul hb_pos.le, div_div, mul_comm (√eps) (√b)]
    exact (isEquivalent_iff_tendsto_one (Filter.Eventually.mono self_mem_nhdsWithin fun eps heps =>
      (Real.sqrt_pos_of_pos (mul_pos hb_pos heps)).ne')).mpr hlim
  have hsLog_lt_sDeep : ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog eps < sDeep eps := by
    filter_upwards [self_mem_nhdsWithin,
      hlog_small.eventually (Iio_mem_nhds (half_pos hu2_pos)),
      hsDeep_lim.eventually (Ioi_mem_nhds (half_lt_self hu2_pos))] with eps (heps : 0 < eps) hl hd
    have h1 : dLog eps < eps ^ e.alpha * (√b / 2) := (div_lt_iff₀ (Real.rpow_pos_of_pos heps _)).mp hl |>.trans_eq (by ring)
    have h2 : eps ^ e.alpha * (√b / 2) < dDeep eps := (lt_div_iff₀ (Real.rpow_pos_of_pos heps _)).mp hd |>.trans_eq' (by ring)
    exact lt_of_mul_lt_mul_left (h1.trans h2) (sq_nonneg _)
  -- Peak ordering between `sLog` and `sDeep`:
  -- `b < 11/3` ⇒ `periodDeep < periodLog`; `11/3 ≤ b` ⇒ `periodLog < periodDeep`.
  have hord_lt : b < 11 / 3 → ∀ᶠ eps in 𝓝[>] (0 : ℝ), periodDeep eps < periodLog eps := fun hlt => by
    have hS : -2 * √2 * ∫ v in (0 : ℝ)..√b, √v * e.poly v < 0 := by
      rw [hepoly_fun]; exact (Example.leading_sign valid).1.mpr hlt
    exact (Assembled.two_peaks_order_of_integral_sign recog.atlas inputs s sb series fac e hu2_pos
      hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1) hsDeep_lim hI (by rw [hJ, hpG]) hlogC_pos
      (by rw [hlogC, hgamma]) hsLog_ord (by rw [heh, hpG]; norm_num) hlog_small).2 hS
  have hord_ge : 11 / 3 ≤ b → ∀ᶠ eps in 𝓝[>] (0 : ℝ), periodLog eps < periodDeep eps := fun hge => by
    rcases hge.eq_or_lt with rfl | hgt
    · have hint0 : ∫ v in (0 : ℝ)..√(11 / 3 : ℝ), √v * e.poly v = 0 := by
        rw [hepoly_fun]
        have h := (Example.leading_sign valid).2.1.mpr rfl
        unfold Example.leadingDifference at h
        have hne : -2 * √2 ≠ 0 := by positivity
        exact (mul_eq_zero.mp h).resolve_left hne
      have hres := Assembled.resonance_ordering recog.atlas inputs s sb series fac e hB hG
        (q := 2) (by omega) (by rw [hmB, hpG]) (by rw [hpG])
        (by rw [heα]; norm_num) (by rw [heh, hpG]; norm_num) he1 he2 he3
        hu2_pos hz2 hd2_pos hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1)
        hsLog_act hsLog_ord hI (by rw [hJ, hpG]) hlogC_pos (by rw [hlogC, hgamma]) hlog_small
        hsDeep_lim (hsDeep_ev.mono fun _ h => h.2.1) (hsDeep_ev.mono fun _ h => h.2.2.2.2.2)
      exact hres.2 ⟨rfl, hint0⟩
    · have hS : 0 < -2 * √2 * ∫ v in (0 : ℝ)..√b, √v * e.poly v := by
        rw [hepoly_fun]; exact (Example.leading_sign valid).2.2.mpr hgt
      exact (Assembled.two_peaks_order_of_integral_sign recog.atlas inputs s sb series fac e hu2_pos
        hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1) hsDeep_lim hI (by rw [hJ, hpG]) hlogC_pos
        (by rw [hlogC, hgamma]) hsLog_ord (by rw [heh, hpG]; norm_num) hlog_small).1 hS
  -- Global competition for whichever peak is strictly taller.
  obtain ⟨labels, longest⟩ := window.choose_maximum
  let winLabel : ℝ → ℝ := fun eps => if b < 11 / 3 then sLog eps else sDeep eps
  let biasWin : ℝ → ℝ := fun eps => biasAt laps (cubeRoot eps) (winLabel eps)
  let periodWin : ℝ → ℝ := fun eps => route.periodAt laps (cubeRoot eps) (winLabel eps)
  let minWin : ℝ → ℝ := fun eps => route.leftmost (cubeRoot eps) (laps (cubeRoot eps, winLabel eps))
  let traceWin : ℝ → Set Plane := fun eps => route.traceAt laps (cubeRoot eps) (winLabel eps)
  have hcomp_ord : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (b < 11 / 3 → periodDeep eps < periodLog eps) ∧
      (11 / 3 ≤ b → periodLog eps < periodDeep eps) := by
    by_cases hlt : b < 11 / 3
    · exact (hord_lt hlt).mono fun _ h => ⟨fun _ => h, fun hge => (hlt.not_ge hge).elim⟩
    · exact (hord_ge (le_of_not_gt hlt)).mono fun _ h => ⟨fun hlt' => (hlt hlt').elim, fun _ => h⟩
  have hmax_pair : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ t ∈ labelSet threshold depth (cubeRoot eps),
        IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = sLog eps ∨ t = sDeep eps := by
    filter_upwards [hsLog_ev, hsDeep_ev, hsLog_lt_sDeep, summary.count]
      with eps hsl hsd hlt_sd ⟨_, _, h12⟩ t ht hmt
    rcases h12 with ⟨a, _, hu⟩ | ⟨a, _, c, _, hac, hu⟩
    · exfalso; linarith [hu (sLog eps) ⟨hsl.1, hsl.2.2.2.2.2.2⟩, hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩]
    · have ha_eq : sLog eps = a := by
        rcases hu (sLog eps) ⟨hsl.1, hsl.2.2.2.2.2.2⟩ with h | h
        · exact h
        · rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h' | h' <;> linarith
      have hc_eq : sDeep eps = c := by
        rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h | h
        · exfalso; linarith
        · exact h
      rcases hu t ⟨ht, hmt⟩ with h | h
      · exact Or.inl (h.trans ha_eq.symm)
      · exact Or.inr (h.trans hc_eq.symm)
  have hwin_uniq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ label,
      LongestLabel route laps threshold depth eps label → label = winLabel eps := by
    filter_upwards [hsLog_ev, hsDeep_ev, hcomp_ord, hmax_pair] with eps hsl hsd hord hpair label hlab
    rcases hpair label hlab.1 hlab.local_max with h | h
    · rw [h]; dsimp only [winLabel]; split_ifs with hlt
      · rfl
      · exfalso
        have hle : periodDeep eps ≤ periodLog eps := by
          have := hlab.2 hsd.1; rw [h] at this; exact this
        exact (hord.2 (le_of_not_gt hlt)).not_ge hle
    · rw [h]; dsimp only [winLabel]; split_ifs with hlt
      · exfalso
        have hle : periodLog eps ≤ periodDeep eps := by
          have := hlab.2 hsl.1; rw [h] at this; exact this
        exact (hord.1 hlt).not_ge hle
      · rfl
  have hwin_eq_labels : ∀ᶠ eps in 𝓝[>] (0 : ℝ), labels eps = winLabel eps := by
    filter_upwards [longest, hwin_uniq] with eps best huniq; exact huniq (labels eps) best
  have hwin_long : ∀ᶠ eps in 𝓝[>] (0 : ℝ), LongestLabel route laps threshold depth eps (winLabel eps) := by
    filter_upwards [longest, hwin_eq_labels] with eps best heq; rwa [← heq]
  have hwin_family := window.family (eps := id) (labels := winLabel) tendsto_id
    (hwin_long.mono fun _ best => best.1)
    (hwin_long.mono fun _ best => best.local_max.deriv_eq_zero) recog.atlas inputs
  have hwin_exp : (fun eps => periodWin eps - periodModel cubic (Example.restoring b) (-1) (1 / 6) (cubeRoot eps))
      =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound cost ?_
    filter_upwards [hwin_long, window.works] with eps best ready
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using (ready _ best.1).2.2.2 best.local_max.deriv_eq_zero
  have comp : Competition route laps lower upper threshold depth winLabel biasWin periodWin minWin traceWin := by
    refine ⟨hwin_family, hwin_long.mono fun _ best => ⟨best, rfl, rfl, rfl⟩, hwin_exp, ?_⟩
    have near := nearby_cluster inputs.shape inputs.bias
    have all := shallow_loses inputs.shape inputs.bias inputs.units hbd_pos hwin_exp
    filter_upwards [covers, all, near.small.eventually hwin_long,
      near.small.eventually (window.maximum_peaks inputs)] with sample covered deep best peaks
    rcases lt_or_ge sample.duration (periodWin sample.eps) with short | long
    · exact Or.inl short
    obtain ⟨label, big, hit⟩ := deep long
    obtain ⟨inside, rep⟩ := covered label big hit
    have upper' : sample.duration ≤ periodWin sample.eps := rep.2.2.symm.trans_le (best.2 inside)
    have winner : LongestLabel route laps threshold depth sample.eps label :=
      ⟨inside, fun _ mem => (best.2 mem).trans (long.trans_eq rep.2.2.symm)⟩
    refine Or.inr ⟨le_antisymm upper' long, label, winner, rep, ?_⟩
    rw [← rep.1, ← rep.2.1, ← rep.2.2]
    exact peaks _ winner
  -- Uniform `Repelling` and `separation < radius` for all `t ∈ Icc (sLog eps) (sDeep eps)`.
  have hdDeep_0 : Tendsto dDeep (𝓝[>] 0) (𝓝 0) := by
    have hsqrt0 : Tendsto (fun eps : ℝ => √(b * eps)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun eps : ℝ => √(b * eps)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact hdDeep_asymp.isBigO.trans_tendsto hsqrt0
  let radius : ℝ := min r1 r2
  have hrad_pos : 0 < radius := lt_min hr1 hr2
  have hrad_r1 : radius ≤ r1 := min_le_left _ _
  have hrad_r2 : radius ≤ r2 := min_le_right _ _
  have hinterval_unif : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (sLog eps) (sDeep eps),
      separation cubic (-1) (1 / 6) (biasAt laps (cubeRoot eps) t) (route.traceAt laps (cubeRoot eps) t) < radius ∧
      Repelling cubic (Example.restoring b) eps (biasAt laps (cubeRoot eps) t)
        (route.traceAt laps (cubeRoot eps) t) (route.periodAt laps (cubeRoot eps) t) ∧
      Marked (-1) (1 / 6) (cubeRoot eps) t (route.traceAt laps (cubeRoot eps) t) := by
    let Pts := {p : ℝ × ℝ // 0 < p.1 ∧ p.2 ∈ Icc (sLog p.1) (sDeep p.1)}
    let param : Pts → ℝ := fun p => p.val.1
    have hsmall : Tendsto param (comap param (𝓝[>] 0)) (𝓝[>] 0) := tendsto_comap
    have hscale : Scale (comap param (𝓝[>] 0)) (cubeRoot ∘ param) (fun p => p.val.2) := by
      refine ⟨(cubeRoot_limit.comp hsmall).eventually self_mem_nhdsWithin, ?_, ?_⟩
      · exact tendsto_atTop_mono (fun p => p.property.2.1) (hsLog_low.comp hsmall)
      · refine squeeze_zero' ?_ ?_ (hdDeep_0.comp hsmall)
        · filter_upwards [(hsmall.eventually (hsLog_low.eventually_gt_atTop 0))] with p hsLp
          exact mul_nonneg (sq_nonneg _) (hsLp.le.trans p.property.2.1)
        · filter_upwards with p
          exact mul_le_mul_of_nonneg_left p.property.2.2 (sq_nonneg _)
    have hre := recog.atlas.reindex hscale
    have hfam := hre.family inputs.shape inputs.bias inputs.units
      (.of_forall fun p => p.property.1)
    have hrep := hfam.example_repelling valid inputs.bias (.of_forall fun p => p.property.1)
    have hsep_lim : Tendsto (fun p : Pts => separation cubic (-1) (1 / 6)
        (biasAt laps (cubeRoot (param p)) p.val.2) (route.traceAt laps (cubeRoot (param p)) p.val.2))
        (comap param (𝓝[>] 0)) (𝓝 0) := by
      simpa only [separation, abs_zero, max_self, biasAt, Route.traceAt, Function.comp_apply] using
        hfam.bias.abs.max hfam.planar
    have hact := hfam.actual
    filter_upwards [self_mem_nhdsWithin,
      eventually_comap.mp (hsep_lim.eventually_lt_const hrad_pos),
      eventually_comap.mp hrep,
      eventually_comap.mp hact] with eps (heps : 0 < eps) hsep_h hrep_h hact_h t ht
    exact ⟨hsep_h ⟨(eps, t), heps, ht⟩ rfl, hrep_h ⟨(eps, t), heps, ht⟩ rfl,
      (hact_h ⟨(eps, t), heps, ht⟩ rfl).2.2.1⟩
  -- Assemble all clauses of Theorem 2.
  refine ⟨radius, hrad_pos, biasLog, periodLog, dLog, biasDeep, periodDeep, dDeep, traceLog, traceDeep,
    ?_, hdLog_lim, hdDeep_asymp, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, window.works, hsLog_ev, hsDeep_ev, hsLog_lt_sDeep,
      hsLog_low.eventually_gt_atTop 0, hstrand, hcount, hmax_pair, hinterval_unif,
      window.classifies cover inputs]
      with eps (heps : 0 < eps) hworks hsl hsd hlt_sd hsLp ⟨strand, hsm, hmap_str, _⟩
        ⟨_, _, hmax_nd, _⟩ hpair hunif hclass
    have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    have hsub_lab : ∀ t ∈ Icc (sLog eps) (sDeep eps), t ∈ labelSet threshold depth (cubeRoot eps) :=
      fun t ht => ⟨hsl.1.1.trans_le ht.1, ht.2.trans_lt hsd.1.2⟩
    have hchart_at (t : ℝ) (ht : t ∈ labelSet threshold depth (cubeRoot eps)) :=
      (hworks t ht).1.section_chart inputs.shape inputs.bias heps hδ (window.high.trans ht.1)
    have hinj_all : InjOn (biasAt laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) :=
      projected_injective (fun t ht => (hworks t ht).1)
    have hml : LocalMaxPair cubic (Example.restoring b) eps (biasLog eps) (traceLog eps) (periodLog eps) :=
      (SectionChart.localMax_iff (hchart_at (sLog eps) hsl.1) inputs.shape inputs.bias).mpr hsl.2.2.2.2.2.2
    have hmd : LocalMaxPair cubic (Example.restoring b) eps (biasDeep eps) (traceDeep eps) (periodDeep eps) :=
      (SectionChart.localMax_iff (hchart_at (sDeep eps) hsd.1) inputs.shape inputs.bias).mpr hsd.2.2.2.2.2
    have hlog_u := hunif (sLog eps) (left_mem_Icc.mpr hlt_sd.le)
    have hdeep_u := hunif (sDeep eps) (right_mem_Icc.mpr hlt_sd.le)
    have hnd_log := hmax_nd _ _ _ hml (hlog_u.1.trans_le hrad_r2)
    have hnd_deep := hmax_nd _ _ _ hmd (hdeep_u.1.trans_le hrad_r2)
    have hne : (biasLog eps, traceLog eps, periodLog eps) ≠ (biasDeep eps, traceDeep eps, periodDeep eps) :=
      fun heq => hlt_sd.ne (hinj_all hsl.1 hsd.1 (congrArg Prod.fst heq))
    have hdLog_pos : 0 < dLog eps := mul_pos (sq_pos_of_pos hδ) hsLp
    have hd_lt : dLog eps < dDeep eps := mul_lt_mul_of_pos_left hlt_sd (sq_pos_of_pos hδ)
    have hmark_log : Marked (-1) (1 / 6) (cubeRoot eps) (dLog eps / cubeRoot eps ^ 2) (traceLog eps) := by
      simpa only [dLog, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne')] using hlog_u.2.2
    have hmark_deep : Marked (-1) (1 / 6) (cubeRoot eps) (dDeep eps / cubeRoot eps ^ 2) (traceDeep eps) := by
      simpa only [dDeep, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne')] using hdeep_u.2.2
    have hvel_log : (field cubic (Example.restoring b) eps (biasLog eps) (-1, 1 / 6 - dLog eps)).1 < 0 := by
      dsimp only [field]; rw [show cubic (-1) = 1 / 6 by norm_num [cubic]]; linarith
    have hvel_deep : (field cubic (Example.restoring b) eps (biasDeep eps) (-1, 1 / 6 - dDeep eps)).1 < 0 := by
      dsimp only [field]; rw [show cubic (-1) = 1 / 6 by norm_num [cubic]]; linarith
    refine ⟨hlog_u.1, hdeep_u.1, hne, hnd_log.1, hnd_log.2, hnd_deep.1, hnd_deep.2, ?_, ?_,
      hdLog_pos, hd_lt, hmark_log, hmark_deep, hvel_log, hvel_deep⟩
    · intro bias orbit duration
      constructor
      · rintro ⟨hmp, hsep⟩
        obtain ⟨_, _, t, ht, _, rfl, rfl, rfl⟩ :=
          (hclass _ _ _ hmp.critical.cycle (hsep.trans_le hrad_r2)).2 hmp.critical
        have hmt := (SectionChart.localMax_iff (hchart_at t ht) inputs.shape inputs.bias).mp hmp
        rcases hpair t ht hmt with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (h | h)
        · rw [show bias = biasLog eps from congrArg Prod.fst h,
            show orbit = traceLog eps from congrArg (fun q => q.2.1) h,
            show duration = periodLog eps from congrArg (fun q => q.2.2) h]
          exact ⟨hml, hlog_u.1⟩
        · rw [show bias = biasDeep eps from congrArg Prod.fst h,
            show orbit = traceDeep eps from congrArg (fun q => q.2.1) h,
            show duration = periodDeep eps from congrArg (fun q => q.2.2) h]
          exact ⟨hmd, hdeep_u.1⟩
    · refine ⟨strand, hsm, biasAt laps (cubeRoot eps), route.periodAt laps (cubeRoot eps),
        route.traceAt laps (cubeRoot eps), sLog eps, sDeep eps, hlt_sd,
        rfl, rfl, rfl, rfl, rfl, rfl, hinj_all.mono hsub_lab, ?_⟩
      intro t ht
      have htl := hsub_lab t ht
      have hprj := (hworks t htl).1
      have hmem_s : (biasAt laps (cubeRoot eps) t, compactTrace (route.traceAt laps (cubeRoot eps) t)) ∈ strand :=
        hmap_str htl
      have hcyc : Cycle (field cubic (Example.restoring b) eps (biasAt laps (cubeRoot eps) t))
          (route.traceAt laps (cubeRoot eps) t) (route.periodAt laps (cubeRoot eps) t) :=
        (hchart_at t htl).toRegularAt.cycle
      obtain ⟨levels, lengths, paths, hbr, hch⟩ :=
        hprj.coordinate inputs.shape inputs.bias hδ (window.high.trans htl.1)
      exact ⟨hmem_s, hcyc, (hunif t ht).2.1, hprj.derivative.2.1, levels, lengths, paths, hbr, hch⟩
  · -- Global maximizer for `3 ≤ b < 11/3`: `sLog`.
    intro hlt
    filter_upwards [hord_lt hlt, comp.global inputs.shape inputs.bias gaps, hwin_uniq] with eps hord hglob huniq
    refine ⟨hord, fun bias hb orbit duration cyc => ?_⟩
    have hwin := hglob bias hb orbit duration cyc
    have hwl : winLabel eps = sLog eps := by dsimp only [winLabel]; rw [ite_eq_left hlt]
    rcases hwin with hshort | ⟨heq_t, label, hlab, hrep, _⟩
    · exact Or.inl (by simpa only [periodWin, hwl] using hshort)
    · have hl_eq : label = sLog eps := (huniq label hlab).trans hwl
      subst hl_eq
      exact Or.inr ⟨hrep.1, hrep.2.1, by simpa only [periodWin, hwl] using heq_t.symm⟩
  · -- Global maximizer for `11/3 ≤ b ≤ 4`: `sDeep`.
    intro hge
    filter_upwards [hord_ge hge, comp.global inputs.shape inputs.bias gaps, hwin_uniq] with eps hord hglob huniq
    refine ⟨hord, fun bias hb orbit duration cyc => ?_⟩
    have hwin := hglob bias hb orbit duration cyc
    have hwl : winLabel eps = sDeep eps := by dsimp only [winLabel]; rw [ite_eq_right (not_lt_of_ge hge)]
    rcases hwin with hshort | ⟨heq_t, label, hlab, hrep, _⟩
    · exact Or.inl (by simpa only [periodWin, hwl] using hshort)
    · have hl_eq : label = sDeep eps := (huniq label hlab).trans hwl
      subst hl_eq
      exact Or.inr ⟨hrep.1, hrep.2.1, by simpa only [periodWin, hwl] using heq_t.symm⟩

end LongestPeriod


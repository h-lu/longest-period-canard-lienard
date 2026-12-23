module

public import Canard.CriticalCount
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open LongestPeriod.Higher

namespace LongestPeriod.Passage

/-! ### Part 1: Exact FTC `(7.3)` and exit integral bound `O(ε^{p+2})` -/

/-- Exact period difference formula `(7.3)` in label and depth variables:
`ε * (P(s₂) - P(s₁)) = 2ε ∫_{s₁}^{s₂} √(2s) Ĝ(s) ds - 2√2 ∫_{δ²s₁}^{δ²s₂} √t R(t/δ²) dt`,
where `ε = δ³`. -/
theorem periodAt_sub_eq_integrals {fast slow : ℝ → ℝ} {fold height coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    (s : FoldSplit fast slow fold height order coeff)
    {eps s1 s2 : ℝ} (heps : 0 < eps) (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hper : ∀ t ∈ Icc s1 s2, ContDiffAt ℝ 1 (route.periodAt laps (cubeRoot eps)) t)
    (hsplit : ∀ t ∈ Icc s1 s2,
      route.periodHalfSlope laps (cubeRoot eps) t =
        Route.hatGain s route laps (cubeRoot eps) t -
        Route.reducedAvg s route laps (cubeRoot eps) t)
    (hhat_c : ContinuousOn (Route.hatGain s route laps (cubeRoot eps)) (Icc s1 s2))
    (hred_c : ContinuousOn (Route.reducedAvg s route laps (cubeRoot eps)) (Icc s1 s2)) :
    let δ := cubeRoot eps
    eps * (route.periodAt laps δ s2 - route.periodAt laps δ s1) =
      2 * eps * (∫ t in s1..s2, √(2 * t) * Route.hatGain s route laps δ t) -
      2 * √2 * (∫ d in (δ ^ 2 * s1)..(δ ^ 2 * s2), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) := by
  intro δ
  have hδ : 0 < δ := Real.rpow_pos_of_pos heps _
  have hcube : δ ^ 3 = eps := cubeRoot_cube heps
  have hdiff_on : ∀ t ∈ uIcc s1 s2,
      HasDerivAt (route.periodAt laps δ)
        (2 * √(2 * t) * (Route.hatGain s route laps δ t - Route.reducedAvg s route laps δ t)) t := by
    intro t ht; rw [uIcc_of_le hs12] at ht
    have ht_p : 0 < t := hs1.trans_le ht.1
    rw [← hsplit t ht, ← periodAt_deriv_eq_mul_slope ht_p]
    exact ((hper t ht).differentiableAt one_ne_zero).hasDerivAt
  have hsq_c : ContinuousOn (fun t : ℝ => √(2 * t)) (Icc s1 s2) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
  have hi_hat : IntervalIntegrable (fun t => √(2 * t) * Route.hatGain s route laps δ t) volume s1 s2 :=
    (hsq_c.mul hhat_c).intervalIntegrable_of_Icc hs12
  have hi_red : IntervalIntegrable (fun t => √(2 * t) * Route.reducedAvg s route laps δ t) volume s1 s2 :=
    (hsq_c.mul hred_c).intervalIntegrable_of_Icc hs12
  have hi_tot : IntervalIntegrable
      (fun t => 2 * √(2 * t) * (Route.hatGain s route laps δ t - Route.reducedAvg s route laps δ t))
      volume s1 s2 := by
    have : (fun t => 2 * √(2 * t) * (Route.hatGain s route laps δ t - Route.reducedAvg s route laps δ t)) =
        fun t => 2 * (√(2 * t) * Route.hatGain s route laps δ t - √(2 * t) * Route.reducedAvg s route laps δ t) := by
      funext t; ring
    rw [this]; exact (hi_hat.sub hi_red).const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hi_tot
  rw [← hftc]
  have hlin : (∫ t in s1..s2,
      2 * √(2 * t) * (Route.hatGain s route laps δ t - Route.reducedAvg s route laps δ t)) =
      2 * (∫ t in s1..s2, √(2 * t) * Route.hatGain s route laps δ t) -
      2 * (∫ t in s1..s2, √(2 * t) * Route.reducedAvg s route laps δ t) := by
    have heq : (fun t => 2 * √(2 * t) * (Route.hatGain s route laps δ t - Route.reducedAvg s route laps δ t)) =
        fun t => 2 * (√(2 * t) * Route.hatGain s route laps δ t - √(2 * t) * Route.reducedAvg s route laps δ t) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_hat hi_red, mul_sub]
  rw [hlin, mul_sub]
  -- Change of variables `d = δ² * t` in the `reducedAvg` integral.
  have hsub_d : (∫ d in (δ ^ 2 * s1)..(δ ^ 2 * s2), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) =
      δ ^ 2 * (∫ t in s1..s2, √(δ ^ 2 * t) * Route.reducedAvg s route laps δ t) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun d => √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) (a := s1) (b := s2) (sq_pos_of_pos hδ).ne'
    simp only [smul_eq_mul] at hcomp
    have harg : (fun t => √(δ ^ 2 * t) * Route.reducedAvg s route laps δ (δ ^ 2 * t / δ ^ 2)) =
        fun t => √(δ ^ 2 * t) * Route.reducedAvg s route laps δ t := by
      funext t; rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hδ).ne']
    rw [harg] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hδ).ne', one_mul]
  have hsqrt_eq : ∀ t ∈ uIcc s1 s2,
      √(δ ^ 2 * t) * Route.reducedAvg s route laps δ t =
        (δ / √2) * (√(2 * t) * Route.reducedAvg s route laps δ t) := fun t ht => by
    rw [uIcc_of_le hs12] at ht
    have ht_nn : 0 ≤ t := (hs1.trans_le ht.1).le
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  rw [hsub_d, intervalIntegral.integral_congr hsqrt_eq, intervalIntegral.integral_const_mul]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [← hcube]; field_simp [h2]

/-- Uniform exit-integral bound on `[s1, s2]` whenever `∂_w log hatGain ≤ -1/2` on `[s1, s2]`:
`0 ≤ 2ε ∫_{s1}^{s2} √(2t) hatGain(t) dt ≤ 4ε hatGain(s1)`. -/
theorem exit_integral_le {eps s1 s2 : ℝ} {G : ℝ → ℝ}
    (heps : 0 < eps) (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hG_pos : ∀ t ∈ Icc s1 s2, 0 < G t)
    (hG_cd : ∀ t ∈ Icc s1 s2, ContDiffAt ℝ 1 G t)
    (hlog_bd : ∀ t ∈ Icc s1 s2, deriv (Real.log ∘ G) t / √(2 * t) ≤ -(1 / 2)) :
    0 ≤ 2 * eps * (∫ t in s1..s2, √(2 * t) * G t) ∧
    2 * eps * (∫ t in s1..s2, √(2 * t) * G t) ≤ 4 * eps * G s1 := by
  have hcont_G : ContinuousOn G (Icc s1 s2) := fun t ht => (hG_cd t ht).continuousAt.continuousWithinAt
  have hsq_c : ContinuousOn (fun t : ℝ => √(2 * t)) (Icc s1 s2) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
  have hnn : 0 ≤ 2 * eps * (∫ t in s1..s2, √(2 * t) * G t) :=
    mul_nonneg (by positivity) <| intervalIntegral.integral_nonneg hs12 fun t ht =>
      mul_nonneg (Real.sqrt_nonneg _) (hG_pos t ht).le
  -- Show `H(t) := log (G t) + action t / 2` is antitone on `[s1, s2]`.
  let H : ℝ → ℝ := fun t => Real.log (G t) + action t / 2
  have hH_anti : AntitoneOn H (Icc s1 s2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => ((Real.hasDerivAt_log (hG_pos t ht).ne').comp t
        ((hG_cd t ht).differentiableAt one_ne_zero).hasDerivAt).continuousAt.add
        ((action_diff (hs1.trans_le ht.1)).div_const 2).continuousAt |>.continuousWithinAt
    · intro t ht; have htm := interior_subset ht
      exact (((Real.hasDerivAt_log (hG_pos t htm).ne').comp t
        ((hG_cd t htm).differentiableAt one_ne_zero).hasDerivAt).add
        ((action_diff (hs1.trans_le htm.1)).div_const 2)).differentiableAt.differentiableWithinAt
    · intro t ht; have htm := interior_subset ht
      have hd_log : deriv (Real.log ∘ G) t = (G t)⁻¹ * deriv G t :=
        ((Real.hasDerivAt_log (hG_pos t htm).ne').comp t
          ((hG_cd t htm).differentiableAt one_ne_zero).hasDerivAt).deriv
      have hsq_p : 0 < √(2 * t) := Real.sqrt_pos_of_pos (by linarith [hs1, htm.1])
      have hbd := hlog_bd t htm
      rw [div_le_iff₀ hsq_p] at hbd
      have hH_d : HasDerivAt H ((G t)⁻¹ * deriv G t + √(2 * t) / 2) t :=
        ((Real.hasDerivAt_log (hG_pos t htm).ne').comp t
          ((hG_cd t htm).differentiableAt one_ne_zero).hasDerivAt).add
          ((action_diff (hs1.trans_le htm.1)).div_const 2)
      rw [hH_d.deriv, ← hd_log]
      linarith
  have hG_le : ∀ t ∈ Icc s1 s2, G t ≤ G s1 * Real.exp (-(action t - action s1) / 2) := fun t ht => by
    have h := hH_anti (left_mem_Icc.mpr hs12) ht ht.1
    have hlog_le : Real.log (G t) ≤ Real.log (G s1) + -(action t - action s1) / 2 := by
      dsimp only [H] at h; linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hG_pos t ht), Real.exp_add, Real.exp_log (hG_pos s1 (left_mem_Icc.mpr hs12))] at hexp
  have hi_lhs : IntervalIntegrable (fun t => √(2 * t) * G t) volume s1 s2 :=
    (hsq_c.mul hcont_G).intervalIntegrable_of_Icc hs12
  let antideriv : ℝ → ℝ := fun t => -2 * G s1 * Real.exp (-(action t - action s1) / 2)
  have hanti_d : ∀ t ∈ uIcc s1 s2,
      HasDerivAt antideriv (√(2 * t) * (G s1 * Real.exp (-(action t - action s1) / 2))) t := by
    intro t ht; rw [uIcc_of_le hs12] at ht
    have harg : HasDerivAt (fun x => -(action x - action s1) / 2) (-√(2 * t) / 2) t :=
      (((action_diff (hs1.trans_le ht.1)).sub_const _).neg).div_const 2
    exact ((harg.exp).const_mul (-2 * G s1)).congr_deriv (by ring)
  have hi_rhs : IntervalIntegrable
      (fun t => √(2 * t) * (G s1 * Real.exp (-(action t - action s1) / 2))) volume s1 s2 := by
    refine (hsq_c.mul ?_).intervalIntegrable_of_Icc hs12
    refine (continuous_const.mul (Real.continuous_exp.comp ?_)).continuousOn
    exact ((((continuous_const.mul (continuous_id.mul (Real.continuous_sqrt.comp continuous_id)))).sub
      continuous_const).neg.div_const 2)
  have hmono : (∫ t in s1..s2, √(2 * t) * G t) ≤
      ∫ t in s1..s2, √(2 * t) * (G s1 * Real.exp (-(action t - action s1) / 2)) :=
    intervalIntegral.integral_mono_on hs12 hi_lhs hi_rhs fun t ht =>
      mul_le_mul_of_nonneg_left (hG_le t ht) (Real.sqrt_nonneg _)
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti_d hi_rhs
  have hval_le : antideriv s2 - antideriv s1 ≤ 2 * G s1 := by
    dsimp only [antideriv]
    have h1 : 0 < Real.exp (-(action s2 - action s1) / 2) := Real.exp_pos _
    have h2 : -(action s1 - action s1) / 2 = 0 := by ring
    rw [h2, Real.exp_zero, mul_one]
    nlinarith [hG_pos s1 (left_mem_Icc.mpr hs12)]
  exact ⟨hnn, by linarith [mul_le_mul_of_nonneg_left (hmono.trans (heval.le.trans hval_le)) (by positivity : 0 ≤ 2 * eps)]⟩

/-- Helper: uniform eventual properties on `[s1(ε), s2(ε)]` along `escaping`. -/
theorem Assembled.interval_eventually_escaping {s1 s2 : ℝ → ℝ} {prop : Plane → Prop}
    (hprop : ∀ᶠ data in escaping, prop data)
    (hs1_low : Tendsto s1 (𝓝[>] 0) atTop)
    (hs2_hi : Tendsto (fun eps => cubeRoot eps ^ 2 * s2 eps) (𝓝[>] 0) (𝓝 0))
    (hord : ∀ᶠ eps in 𝓝[>] (0 : ℝ), s1 eps ≤ s2 eps) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (s1 eps) (s2 eps), prop (cubeRoot eps, t) := by
  obtain ⟨⟨width, thr, dep⟩, ⟨hw, ht, hd⟩, hall⟩ := escaping_basis.eventually_iff.mp hprop
  filter_upwards [self_mem_nhdsWithin, cubeRoot_limit.eventually (Ioo_mem_nhdsGT hw),
    hs1_low.eventually_gt_atTop (max thr 0), hs2_hi.eventually (Iio_mem_nhds hd), hord]
    with eps (heps : 0 < eps) htiny hlow hhi _ t ht_mem
  have hdp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
  have ht_gt : thr < t := (le_max_left thr 0).trans_lt (hlow.trans_le ht_mem.1)
  have ht_pos : 0 < t := (le_max_right thr 0).trans_lt (hlow.trans_le ht_mem.1)
  have hd_lt : depthAt (cubeRoot eps, t) < dep :=
    (mul_le_mul_of_nonneg_left ht_mem.2 (sq_nonneg (cubeRoot eps))).trans_lt hhi
  exact hall (x := (cubeRoot eps, t)) ⟨htiny, ht_gt, mul_pos (sq_pos_of_pos hdp) ht_pos, hd_lt⟩

/-- Asymptotic size of `hatGain` at the logarithmic maximum `sLog`:
under `two_maxima_structure`, `hatGain sLog / eps^(p + 1) → γ > 0`. -/
theorem Assembled.hatGain_at_log_limit {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    {sLog : ℝ → ℝ}
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0)
    (hI : (s.periodPoly terms).logI = 0)
    (hJ : (s.periodPoly terms).logJ = (s.periodPoly terms).pGamma + 1)
    (hbc : 0 < (s.periodPoly terms).logCoeff)
    (hbc_eq : (s.periodPoly terms).logCoeff = (s.periodPoly terms).gammaCoeff)
    (hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun eps => Route.hatGain s route laps (cubeRoot eps) (sLog eps) /
      eps ^ ((s.periodPoly terms).pGamma + 1)) (𝓝[>] 0) (𝓝 (s.periodPoly terms).gammaCoeff) := by
  let P := s.periodPoly terms
  have hscale : Scale (𝓝[>] 0) (cubeRoot ∘ id) sLog :=
    ⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin, hsLog_low, hsLog_shallow⟩
  have havg := (Assembled.average_leading_higher built inputs s sb series fac).2.2
  have hslope := hscale.toward.eventually (Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac)
  have ht_lim : Tendsto (fun eps =>
      Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) /
        (P.logCoeff * (cubeRoot eps ^ 3) ^ P.logJ * sLog eps ^ P.logI)) (𝓝[>] 0) (𝓝 1) := by
    let lead := fun data : Plane => P.logCoeff * data.1 ^ P.logNu * data.2 ^ P.logI
    have heq_lead (eps : ℝ) :
        lead (cubeRoot eps, sLog eps) = P.logCoeff * (cubeRoot eps ^ 3) ^ P.logJ * sLog eps ^ P.logI := by
      dsimp only [lead]
      have hnu : P.logNu = 3 * P.logJ := by
        unfold PeriodPolyData.logNu; rw [hI]; simp
      rw [hnu, pow_mul]
    let K_dom : ℝ := 2 * (|coeff| + |P.betaCoeff| + |P.gammaCoeff|) * ((order : ℝ) + 1) / |P.logCoeff|
    have hlog_small : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have hsum := hsLog_ord.add (tendsto_inv_atTop_zero.comp hsLog_low)
      rw [add_zero] at hsum
      exact hsum
    let supTerm : ℝ → ℝ := fun eps =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun t => Route.reducedAvg s route laps (cubeRoot eps) t -
          P.polyPi (cubeRoot eps ^ 2 * t) (cubeRoot eps ^ 3)) (sLog eps)| /
        P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3))
    have hmaj : Tendsto (fun eps =>
        K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) +
        (1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹)) * supTerm eps)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hlog_small.const_mul K_dom; rw [mul_zero] at h1
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).mul (havg.comp hscale.toward)
      rw [add_zero, mul_zero] at h2
      have h3 := h1.add h2; rw [add_zero] at h3
      exact h3
    have hlim' : Tendsto (fun eps => Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) /
        lead (cubeRoot eps, sLog eps)) (𝓝[>] 0) (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [self_mem_nhdsWithin,
        cubeRoot_limit.eventually (Ioo_mem_nhdsGT zero_lt_one),
        hsLog_low.eventually_ge_atTop 1] with eps (heps : 0 < eps) hδ1 hs1
      have hδp : 0 < cubeRoot eps := hδ1.1
      have hdom := P.log_dominance_bound inputs.positive hδp hδ1.2.le hs1
      have hL_ne : lead (cubeRoot eps, sLog eps) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hbc.ne' (pow_pos hδp _).ne') (pow_pos (by linarith) _).ne'
      have hs_p : 0 < sLog eps := by linarith
      have hLabs : |lead (cubeRoot eps, sLog eps)| = |P.logCoeff| * cubeRoot eps ^ P.logNu * sLog eps ^ P.logI := by
        dsimp only [lead]; rw [abs_mul, abs_mul, abs_of_pos (pow_pos hδp _), abs_of_pos (pow_pos hs_p _)]
      have hV_p : 0 < P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) :=
        P.scaleV_pos inputs.positive.ne' (mul_pos (sq_pos_of_pos hδp) hs_p) (pow_pos hδp 3).le
      let E0 := |Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) -
          P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3)| /
        P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3)
      have hE0_le : E0 ≤ supTerm eps :=
        Finset.le_sup' (fun k => |logOp^[k] (fun t => Route.reducedAvg s route laps (cubeRoot eps) t -
          P.polyPi (cubeRoot eps ^ 2 * t) (cubeRoot eps ^ 3)) (sLog eps)| /
          P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3)) (Finset.mem_range.mpr (by omega : 0 < 3))
      have hsplit : Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) - lead (cubeRoot eps, sLog eps) =
          (P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) - lead (cubeRoot eps, sLog eps)) +
          (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) -
            P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3)) := by ring
      have h1_bd : |P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) - lead (cubeRoot eps, sLog eps)| ≤
          K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) * |lead (cubeRoot eps, sLog eps)| := by
        have h1 := hdom.1
        have hsub_eq : P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) / lead (cubeRoot eps, sLog eps) - 1 =
            (P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) - lead (cubeRoot eps, sLog eps)) /
              lead (cubeRoot eps, sLog eps) := by field_simp [hL_ne]
        rw [hsub_eq, abs_div, div_le_iff₀ (abs_pos.mpr hL_ne)] at h1
        exact h1
      have hV_bd : P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) ≤
          (1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹)) * |lead (cubeRoot eps, sLog eps)| := by
        have h2 := hdom.2.1
        rw [← hLabs, abs_le] at h2
        have h2' := h2.2
        have hdiv : P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) / |lead (cubeRoot eps, sLog eps)| ≤
            1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) := by linarith
        exact (div_le_iff₀ (abs_pos.mpr hL_ne)).mp hdiv
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) / lead (cubeRoot eps, sLog eps) - 1 =
          (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) - lead (cubeRoot eps, sLog eps)) /
            lead (cubeRoot eps, sLog eps) by field_simp [hL_ne],
        abs_div, hsplit]
      have htri := abs_add_le
        (P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) - lead (cubeRoot eps, sLog eps))
        (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) -
          P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3))
      have h2_bd : |Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) -
          P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3)| ≤
          E0 * P.scaleV (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) := by
        dsimp only [E0]; rw [div_mul_cancel₀ _ hV_p.ne']
      have hsup_nn : 0 ≤ supTerm eps := (by positivity : 0 ≤ E0).trans hE0_le
      have hK_nn : 0 ≤ K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) := by
        dsimp only [K_dom]; positivity
      have hRHS_nn : 0 ≤ K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) +
          (1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹)) * supTerm eps :=
        add_nonneg hK_nn (mul_nonneg (by linarith) hsup_nn)
      have hLHS_nn : 0 ≤ |P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3) - lead (cubeRoot eps, sLog eps) +
          (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) -
            P.polyPi (cubeRoot eps ^ 2 * sLog eps) (cubeRoot eps ^ 3))| / |lead (cubeRoot eps, sLog eps)| :=
        div_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hLHS_nn]
      calc _ ≤ (K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) * |lead (cubeRoot eps, sLog eps)| +
              E0 * ((1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹)) * |lead (cubeRoot eps, sLog eps)|)) /
            |lead (cubeRoot eps, sLog eps)| :=
            div_le_div_of_nonneg_right (htri.trans (add_le_add h1_bd (h2_bd.trans
              (mul_le_mul_of_nonneg_left hV_bd (by positivity))))) (abs_pos.mpr hL_ne).le
        _ = K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹) +
            (1 + K_dom * (cubeRoot eps * sLog eps ^ order + (sLog eps)⁻¹)) * E0 := by
            field_simp [(abs_pos.mpr hL_ne).ne']
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hE0_le (by positivity))
    exact hlim'.congr' (Eventually.of_forall fun eps => by rw [heq_lead eps])
  have hlim : Tendsto (fun eps =>
      (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) /
        (P.logCoeff * (cubeRoot eps ^ 3) ^ P.logJ * sLog eps ^ P.logI)) * P.logCoeff)
      (𝓝[>] 0) (𝓝 P.gammaCoeff) := by
    rw [← hbc_eq]; simpa only [one_mul] using ht_lim.mul_const P.logCoeff
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hslope, hsLog_crit] with eps (heps : 0 < eps) hsl hcrit
  dsimp only [Function.comp_apply, id_eq] at hsl ⊢
  have hred_eq : Route.hatGain s route laps (cubeRoot eps) (sLog eps) =
      Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) := by
    rw [hsl.1.self_of_nhds] at hcrit; linarith
  rw [hred_eq, cubeRoot_cube heps, hJ, hI, pow_zero, mul_one]
  field_simp [hbc.ne', (pow_pos heps (P.pGamma + 1)).ne']
  exact mul_div_cancel_right₀ _ hbc.ne'

/-- Exact `(7.3)` + exit bound between `sLog eps` and `s = ε^α * u / δ²` for all `u ∈ [u1, u2]`:
`ε * (P(ε^α u / δ²) - P(sLog)) = -2√2 ∫_{dLog}^{ε^α u} √t R(t/δ²) dt + E(ε, u)`
with `0 ≤ E(ε, u) ≤ 5 γ ε^{p+2}` uniformly on `[u1, u2]`. -/
theorem Assembled.period_diff_with_exit_bound {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    {sLog : ℝ → ℝ} {α u1 u2 : ℝ} (hα_pos : 0 < α) (_hα_lt : α < 2 / 3)
    (hu1 : 0 < u1) (hu12 : u1 ≤ u2)
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0)
    (hdLog_div : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps / eps ^ α) (𝓝[>] 0) (𝓝 0))
    (hI : (s.periodPoly terms).logI = 0)
    (hJ : (s.periodPoly terms).logJ = (s.periodPoly terms).pGamma + 1)
    (hbc : 0 < (s.periodPoly terms).logCoeff)
    (hbc_eq : (s.periodPoly terms).logCoeff = (s.periodPoly terms).gammaCoeff)
    (hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0)) :
    let P := s.periodPoly terms
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let δ := cubeRoot eps
      ∀ u ∈ Icc u1 u2,
        let sEnd := eps ^ α * u / δ ^ 2
        let E := eps * (route.periodAt laps δ sEnd - route.periodAt laps δ (sLog eps)) +
          2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ α * u),
            √d * Route.reducedAvg s route laps δ (d / δ ^ 2))
        0 ≤ E ∧ E ≤ 5 * P.gammaCoeff * eps ^ (P.pGamma + 2) := by
  intro P
  let sHi : ℝ → ℝ := fun eps => eps ^ α * u2 / cubeRoot eps ^ 2
  have hsHi_hi : Tendsto (fun eps => cubeRoot eps ^ 2 * sHi eps) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto.comp
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const u2
    rw [Real.zero_rpow hα_pos.ne', zero_mul] at h
    refine h.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
    dsimp only [sHi, Function.comp_apply, id_eq]
    have hδp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    field_simp [hδp.ne']
  have hord : ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog eps ≤ sHi eps := by
    filter_upwards [self_mem_nhdsWithin, hdLog_div.eventually (Iio_mem_nhds hu1)] with eps (heps : 0 < eps) hlt
    have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    have h1 : cubeRoot eps ^ 2 * sLog eps < eps ^ α * u1 := by
      linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos heps α)).mp hlt]
    have h2 : eps ^ α * u1 ≤ eps ^ α * u2 := mul_le_mul_of_nonneg_left hu12 (Real.rpow_pos_of_pos heps α).le
    rw [show sHi eps = eps ^ α * u2 / cubeRoot eps ^ 2 from rfl, le_div_iff₀' (sq_pos_of_pos hδ)]
    linarith
  have hslope_ev := Assembled.interval_eventually_escaping
    (Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac) hsLog_low hsHi_hi hord
  have hproj_ev := Assembled.interval_eventually_escaping
    (built.projection inputs.shape inputs.bias inputs.units) hsLog_low hsHi_hi hord
  have hGpos_ev := Assembled.interval_eventually_escaping
    (Assembled.hatGain_pos built inputs.shape inputs.bias inputs.units s sb fac) hsLog_low hsHi_hi hord
  have hGlog_ev := Assembled.interval_eventually_escaping
    ((Assembled.hatGain_log_deriv built inputs.shape inputs.bias inputs.units s sb fac).2.eventually
      (Iic_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))) hsLog_low hsHi_hi hord
  have hG_at_log := Assembled.hatGain_at_log_limit built inputs s sb series fac
    hsLog_low hsLog_shallow hsLog_crit hI hJ hbc hbc_eq hsLog_ord
  have hγ_pos : 0 < P.gammaCoeff := hbc_eq ▸ hbc
  filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0,
    hdLog_div.eventually (Iio_mem_nhds hu1), hslope_ev, hproj_ev, hGpos_ev, hGlog_ev,
    hG_at_log.eventually (Iic_mem_nhds (show P.gammaCoeff < 5 / 4 * P.gammaCoeff by linarith))]
    with eps (heps : 0 < eps) hsL_pos hd_lt hslope hproj hGpos hGlog hGlim
  dsimp only
  intro u hu
  let δ := cubeRoot eps
  have hδ : 0 < δ := Real.rpow_pos_of_pos heps _
  let sEnd := eps ^ α * u / δ ^ 2
  have hsEnd_le : sEnd ≤ sHi eps :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (Real.rpow_pos_of_pos heps α).le) (sq_nonneg _)
  have hsL_le_end : sLog eps ≤ sEnd := by
    have h1 : δ ^ 2 * sLog eps < eps ^ α * u1 := by
      linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos heps α)).mp hd_lt]
    have h2 : eps ^ α * u1 ≤ eps ^ α * u := mul_le_mul_of_nonneg_left hu.1 (Real.rpow_pos_of_pos heps α).le
    rw [show sEnd = eps ^ α * u / δ ^ 2 from rfl, le_div_iff₀' (sq_pos_of_pos hδ)]; linarith
  have hsub : Icc (sLog eps) sEnd ⊆ Icc (sLog eps) (sHi eps) := Icc_subset_Icc_right hsEnd_le
  have hftc := periodAt_sub_eq_integrals s heps hsL_pos hsL_le_end
    (fun t ht => (hproj t (hsub ht)).derivative.2.2.of_le (by simp))
    (fun t ht => (hslope t (hsub ht)).1.self_of_nhds)
    (fun t ht => (hslope t (hsub ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hslope t (hsub ht)).2.2.1.continuousAt.continuousWithinAt)
  have hex := exit_integral_le heps hsL_pos hsL_le_end
    (fun t ht => hGpos t (hsub ht))
    (fun t ht => (hslope t (hsub ht)).2.1.of_le (by norm_num))
    (fun t ht => hGlog t (hsub ht))
  have hdEnd : δ ^ 2 * sEnd = eps ^ α * u := by
    dsimp only [sEnd]; rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne']
  have hE_eq : eps * (route.periodAt laps δ sEnd - route.periodAt laps δ (sLog eps)) +
      2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ α * u),
        √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) =
      2 * eps * (∫ t in (sLog eps)..sEnd, √(2 * t) * Route.hatGain s route laps δ t) := by
    rw [← hdEnd, hftc]; ring
  rw [hE_eq]
  refine ⟨hex.1, hex.2.trans ?_⟩
  have hG_bd : Route.hatGain s route laps δ (sLog eps) ≤ 5 / 4 * P.gammaCoeff * eps ^ (P.pGamma + 1) :=
    (div_le_iff₀ (pow_pos heps (P.pGamma + 1))).mp hGlim
  calc 4 * eps * Route.hatGain s route laps δ (sLog eps)
      ≤ 4 * eps * (5 / 4 * P.gammaCoeff * eps ^ (P.pGamma + 1)) :=
        mul_le_mul_of_nonneg_left hG_bd (by positivity)
    _ = 5 * P.gammaCoeff * eps ^ (P.pGamma + 2) := by rw [pow_succ]; ring

/-! ### Part 2: Leading difference `(7.2)` under `two_maxima_structure` -/

/-- Uniform leading difference `(7.2)` along an active edge `e` (`e.has1 = true`, `e.has2 = true`):
`ε * (P(ε^α u / δ²) - P(sLog)) / ε^(h_α + 3α/2) → -2√2 ∫_0^u √v e.poly v dv`
uniformly for `u ∈ [u1, u2] ⊂ (0, ∞)`. -/
private theorem integral_sqrt_zero (b : ℝ) (hb : 0 ≤ b) :
    (∫ v in (0 : ℝ)..b, √v) = 2 / 3 * b ^ (3 / 2 : ℝ) := by
  have hint_sqrt (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
      (∫ v in a..c, √v) = 2 / 3 * (c ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := c)
      (f := fun v : ℝ => 2 / 3 * v ^ (3 / 2 : ℝ)) (f' := fun v : ℝ => √v)
      (fun v hv => by
        rw [uIcc_of_le hac] at hv
        have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (ha.trans_le hv.1).ne')).const_mul (2 / 3)
        refine hd.congr_deriv ?_
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
      (Real.continuous_sqrt.intervalIntegrable a c)
    linarith only [h]
  rcases hb.eq_or_lt with rfl | hbp
  · rw [intervalIntegral.integral_same, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
  · have hcontL : Continuous (fun a : ℝ => ∫ v in a..b, √v) := by
      have h : Continuous (fun a : ℝ => ∫ v in b..a, √v) :=
        intervalIntegral.continuous_primitive (μ := volume)
          (fun x y => Real.continuous_sqrt.intervalIntegrable x y) b
      have heq_f : (fun a : ℝ => ∫ v in a..b, √v) = fun a => -(∫ v in b..a, √v) :=
        funext fun a => intervalIntegral.integral_symm b a
      rw [heq_f]; exact h.neg
    have hcontR : Continuous (fun a : ℝ => 2 / 3 * (b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)))
    have hL : Tendsto (fun a : ℝ => ∫ v in a..b, √v) (𝓝[>] 0) (𝓝 (∫ v in (0 : ℝ)..b, √v)) :=
      hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun a : ℝ => 2 / 3 * (b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ))) (𝓝[>] 0)
        (𝓝 (2 / 3 * b ^ (3 / 2 : ℝ))) := by
      have := hcontR.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ)))
      rwa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero] at this
    have heq : (fun a : ℝ => ∫ v in a..b, √v) =ᶠ[𝓝[>] (0 : ℝ)]
        fun a => 2 / 3 * (b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ)) :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hbp) fun a ha => hint_sqrt a b ha.1 ha.2.le
    exact tendsto_nhds_unique hL (hR.congr' heq.symm)

theorem Assembled.two_max_leading_integral {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    {sLog : ℝ → ℝ} {u1 u2 : ℝ} (hu1 : 0 < u1) (hu12 : u1 ≤ u2)
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0)
    (hI : (s.periodPoly terms).logI = 0)
    (hJ : (s.periodPoly terms).logJ = (s.periodPoly terms).pGamma + 1)
    (hbc : 0 < (s.periodPoly terms).logCoeff)
    (hbc_eq : (s.periodPoly terms).logCoeff = (s.periodPoly terms).gammaCoeff)
    (hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0))
    (hh_le : e.hAlpha ≤ ((s.periodPoly terms).pGamma + 1 : ℝ))
    (hlog_small : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 0)) :
    ∀ η > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let δ := cubeRoot eps
      ∀ u ∈ Icc u1 u2,
        |eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) /
            eps ^ (e.hAlpha + 3 * e.alpha / 2) -
          (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v)| ≤ η := by
  intro η hη
  let P := s.periodPoly terms
  have hc : 0 < coeff := inputs.positive
  have hγ_pos : 0 < P.gammaCoeff := hbc_eq ▸ hbc
  have hex_ev := Assembled.period_diff_with_exit_bound built inputs s sb series fac e.alpha_pos e.alpha_lt
    hu1 hu12 hsLog_low hsLog_shallow hsLog_crit hlog_small hI hJ hbc hbc_eq hsLog_ord
  -- Upper bound for `scaleV(d, ε) / ε^{h_α}` on `0 ≤ d ≤ ε^α * u2`.
  let M_V : ℝ := coeff * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff| + 1
  have hu2_pos : 0 < u2 := hu1.trans_le hu12
  have hMV_pos : 0 < M_V := by unfold M_V; positivity
  have hV_bd : ∀ {eps d : ℝ}, 0 < eps → eps ≤ 1 → 0 ≤ d → d ≤ eps ^ e.alpha * u2 →
      P.scaleV d eps / eps ^ e.hAlpha ≤ M_V := fun {eps d} heps heps1 hd0 hd_le => by
    have h1_le : e.hAlpha ≤ e.alpha * (order : ℝ) := by
      cases h : e.has1
      · exact (e.h1_gt h).le
      · exact (e.h1_eq h).symm.le
    have h1 : d ^ order ≤ (eps ^ e.alpha) ^ order * u2 ^ order := by
      calc d ^ order ≤ (eps ^ e.alpha * u2) ^ order := pow_le_pow_left₀ hd0 hd_le order
        _ = (eps ^ e.alpha) ^ order * u2 ^ order := mul_pow _ _ _
    have h1' : (eps ^ e.alpha) ^ order ≤ eps ^ e.hAlpha := by
      rw [← Real.rpow_natCast (eps ^ e.alpha) order, ← Real.rpow_mul heps.le]
      exact Real.rpow_le_rpow_of_exponent_ge heps heps1 h1_le
    have ht1 : |coeff| * d ^ order ≤ coeff * u2 ^ order * eps ^ e.hAlpha := by
      have hu2_nn : 0 ≤ u2 := le_trans hu1.le hu12
      rw [abs_of_pos hc]
      calc coeff * d ^ order ≤ coeff * (eps ^ e.hAlpha * u2 ^ order) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h1' (by positivity))) hc.le
        _ = _ := by ring
    have ht2 : |P.betaCoeff| * eps * d ^ P.mBeta ≤ |P.betaCoeff| * u2 ^ P.mBeta * eps ^ e.hAlpha := by
      have hu2_nn : 0 ≤ u2 := le_trans hu1.le hu12
      by_cases hB : P.hasBeta
      · have h2_le : e.hAlpha ≤ 1 + e.alpha * (P.mBeta : ℝ) := by
          cases h : e.has2
          · exact ((e.h2_gt h).resolve_left (not_not.mpr hB)).le
          · exact (e.h2_eq h).2.symm.le
        have h2 : eps * d ^ P.mBeta ≤ eps ^ (1 + e.alpha * P.mBeta) * u2 ^ P.mBeta := by
          calc eps * d ^ P.mBeta ≤ eps * (eps ^ e.alpha * u2) ^ P.mBeta :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd_le _) heps.le
            _ = eps * (eps ^ e.alpha) ^ P.mBeta * u2 ^ P.mBeta := by rw [mul_pow]; ring
            _ = eps ^ (1 + e.alpha * P.mBeta) * u2 ^ P.mBeta := by
                rw [Real.rpow_add heps, Real.rpow_one, ← Real.rpow_natCast (eps ^ e.alpha), ← Real.rpow_mul heps.le]
        have h2' : eps ^ (1 + e.alpha * P.mBeta) ≤ eps ^ e.hAlpha :=
          Real.rpow_le_rpow_of_exponent_ge heps heps1 h2_le
        calc |P.betaCoeff| * eps * d ^ P.mBeta = |P.betaCoeff| * (eps * d ^ P.mBeta) := by ring
          _ ≤ |P.betaCoeff| * (eps ^ e.hAlpha * u2 ^ P.mBeta) :=
              mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h2' (by positivity))) (abs_nonneg _)
          _ = _ := by ring
      · have hu2_p : 0 ≤ u2 ^ P.mBeta := by positivity
        rw [P.beta_zero_of_not hB]; simp only [abs_zero, zero_mul]; positivity
    have ht3 : |P.gammaCoeff| * eps ^ (P.pGamma + 1) ≤ |P.gammaCoeff| * eps ^ e.hAlpha := by
      by_cases hG : P.hasGamma
      · have h3_le : e.hAlpha ≤ (P.pGamma + 1 : ℝ) := by
          cases h : e.has3
          · exact ((e.h3_gt h).resolve_left (not_not.mpr hG)).le
          · exact (e.h3_eq h).2.symm.le
        have h3' : eps ^ (P.pGamma + 1) ≤ eps ^ e.hAlpha := by
          rw [← Real.rpow_natCast eps (P.pGamma + 1)]
          exact Real.rpow_le_rpow_of_exponent_ge heps heps1 (by push_cast; linarith)
        exact mul_le_mul_of_nonneg_left h3' (abs_nonneg _)
      · rw [P.gamma_zero_of_not hG]; simp only [abs_zero, zero_mul]; positivity
    rw [div_le_iff₀ (Real.rpow_pos_of_pos heps e.hAlpha)]
    unfold PeriodPolyData.scaleV M_V
    have hrp : 0 < eps ^ e.hAlpha := Real.rpow_pos_of_pos heps e.hAlpha
    linarith
  -- Bound for the uniform polyPi/e.poly error on `[0, u2]`:
  let M_p : ℝ := |coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff| + 1
  have hMp_pos : 0 < M_p := by unfold M_p; positivity
  -- Split `η` into 4 equal parts.
  let I_pref : ℝ := 2 * √2 * (2 / 3 * u2 ^ (3 / 2 : ℝ) + 1)
  have hIp_pos : 0 < I_pref := by unfold I_pref; positivity
  let sHi : ℝ → ℝ := fun eps => eps ^ e.alpha * u2 / cubeRoot eps ^ 2
  have hsHi_hi : Tendsto (fun eps => cubeRoot eps ^ 2 * sHi eps) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const u2
    rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
    refine h.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
    dsimp only [sHi, Function.comp_apply, id_eq]
    have hδp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    field_simp [hδp.ne']
  have hord : ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog eps ≤ sHi eps := by
    filter_upwards [self_mem_nhdsWithin, hlog_small.eventually (Iio_mem_nhds hu1)] with eps (heps : 0 < eps) hlt
    have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    have h1 : cubeRoot eps ^ 2 * sLog eps < eps ^ e.alpha * u1 := by
      linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos heps e.alpha)).mp hlt]
    rw [show sHi eps = eps ^ e.alpha * u2 / cubeRoot eps ^ 2 from rfl, le_div_iff₀' (sq_pos_of_pos hδ)]
    linarith [mul_le_mul_of_nonneg_left hu12 (Real.rpow_pos_of_pos heps e.alpha).le]
  have havg_ev := Assembled.interval_eventually_escaping
    ((Assembled.average_leading_higher built inputs s sb series fac).2.2.eventually
      (Iio_mem_nhds (show 0 < η / (4 * I_pref * M_V) by positivity))) hsLog_low hsHi_hi hord
  have hred_c_ev := Assembled.interval_eventually_escaping
    (Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac) hsLog_low hsHi_hi hord
  have hex_gap : 0 < (P.pGamma + 2 : ℝ) - (e.hAlpha + 3 * e.alpha / 2) := by
    linarith [e.alpha_lt, hh_le]
  have hex_0 : Tendsto (fun eps : ℝ => 5 * P.gammaCoeff * eps ^ ((P.pGamma + 2 : ℝ) - (e.hAlpha + 3 * e.alpha / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hex_gap.le)).tendsto.comp
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    rw [Real.zero_rpow hex_gap.ne'] at h
    have h' := h.const_mul (5 * P.gammaCoeff)
    rw [mul_zero] at h'
    exact h'.congr fun _ => rfl
  have hgap_poly : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ v ∈ Icc 0 u2, |P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v| ≤ η / (4 * I_pref) := by
    let gap := min (if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha)
      (min (if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1)
           (if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1))
    have hgap_pos : 0 < gap := by
      refine lt_min ?_ (lt_min ?_ ?_)
      · cases h : e.has1 with
        | true => norm_num
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; linarith [e.h1_gt h]
      · cases h : e.has2 with
        | true => norm_num
        | false =>
          by_cases hB : P.hasBeta
          · simp only [Bool.false_eq_true, hB, ↓reduceIte]; linarith [(e.h2_gt h).resolve_left (not_not.mpr hB)]
          · simp [hB]
      · cases h : e.has3 with
        | true => norm_num
        | false =>
          by_cases hG : P.hasGamma
          · simp only [Bool.false_eq_true, hG, ↓reduceIte]; linarith [(e.h3_gt h).resolve_left (not_not.mpr hG)]
          · simp [hG]
    have hg1 : Tendsto (fun eps : ℝ => (|coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff|) *
        eps ^ gap) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 gap (Or.inr hgap_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      rw [Real.zero_rpow hgap_pos.ne'] at h
      have h' := h.const_mul (|coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff|)
      rw [mul_zero] at h'
      exact h'.congr fun _ => rfl
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one),
      hg1.eventually (Iic_mem_nhds (show 0 < η / (4 * I_pref) by positivity))] with eps (heps : 0 < eps) heps1 hgb v hv
    have he1 : eps ≤ 1 := heps1
    have hdiff : P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v =
        (if e.has1 then 0 else coeff * eps ^ (e.alpha * order - e.hAlpha) * v ^ order) +
        (if e.has2 then 0 else P.betaCoeff * eps ^ (1 + e.alpha * P.mBeta - e.hAlpha) * v ^ P.mBeta) +
        (if e.has3 then 0 else P.gammaCoeff * eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) := by
      unfold PeriodPolyData.polyPi NewtonEdge.poly
      have h1 : (eps ^ e.alpha * v) ^ order / eps ^ e.hAlpha = eps ^ (e.alpha * order - e.hAlpha) * v ^ order := by
        rw [mul_pow, ← Real.rpow_natCast (eps ^ e.alpha), ← Real.rpow_mul heps.le, mul_div_right_comm, ← Real.rpow_sub heps]
      have h2 : eps * (eps ^ e.alpha * v) ^ P.mBeta / eps ^ e.hAlpha =
          eps ^ (1 + e.alpha * P.mBeta - e.hAlpha) * v ^ P.mBeta := by
        rw [mul_pow, ← Real.rpow_natCast (eps ^ e.alpha), ← Real.rpow_mul heps.le,
          show eps * (eps ^ (e.alpha * ↑P.mBeta) * v ^ P.mBeta) / eps ^ e.hAlpha =
            eps ^ (1 + e.alpha * ↑P.mBeta - e.hAlpha) * v ^ P.mBeta by
              rw [Real.rpow_sub heps, Real.rpow_add heps, Real.rpow_one]; ring]
      have h3 : eps ^ (P.pGamma + 1) / eps ^ e.hAlpha = eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha) := by
        rw [← Real.rpow_natCast eps (P.pGamma + 1), ← Real.rpow_sub heps]; push_cast; rfl
      rw [show (coeff * (eps ^ e.alpha * v) ^ order + P.betaCoeff * eps * (eps ^ e.alpha * v) ^ P.mBeta +
            P.gammaCoeff * eps ^ (P.pGamma + 1)) / eps ^ e.hAlpha =
          coeff * ((eps ^ e.alpha * v) ^ order / eps ^ e.hAlpha) +
          P.betaCoeff * (eps * (eps ^ e.alpha * v) ^ P.mBeta / eps ^ e.hAlpha) +
          P.gammaCoeff * (eps ^ (P.pGamma + 1) / eps ^ e.hAlpha) by ring, h1, h2, h3]
      cases c1 : e.has1 <;> cases c2 : e.has2 <;> cases c3 : e.has3 <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals try (rw [show e.alpha * ↑order - e.hAlpha = 0 by linarith [e.h1_eq c1], Real.rpow_zero, one_mul])
      all_goals try (rw [show 1 + e.alpha * ↑P.mBeta - e.hAlpha = 0 by linarith [(e.h2_eq c2).2], Real.rpow_zero, one_mul])
      all_goals try (rw [show (P.pGamma + 1 : ℝ) - e.hAlpha = 0 by linarith [(e.h3_eq c3).2], Real.rpow_zero, mul_one])
      all_goals ring
    rw [hdiff]
    have hb1 : |if e.has1 then 0 else coeff * eps ^ (e.alpha * order - e.hAlpha) * v ^ order| ≤
        |coeff| * u2 ^ order * eps ^ gap := by
      cases c1 : e.has1 with
      | true => simp only [↓reduceIte, abs_zero]; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hgp : gap ≤ e.alpha * order - e.hAlpha :=
          (min_le_left _ _).trans (by simp [c1])
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps _), abs_of_nonneg (pow_nonneg hv.1 _)]
        calc |coeff| * eps ^ (e.alpha * order - e.hAlpha) * v ^ order
            ≤ |coeff| * eps ^ gap * u2 ^ order :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge heps he1 hgp) (abs_nonneg _))
                (pow_le_pow_left₀ hv.1 hv.2 _) (pow_nonneg hv.1 _) (by positivity)
          _ = _ := by ring
    have hb2 : |if e.has2 then 0 else P.betaCoeff * eps ^ (1 + e.alpha * P.mBeta - e.hAlpha) * v ^ P.mBeta| ≤
        |P.betaCoeff| * u2 ^ P.mBeta * eps ^ gap := by
      cases c2 : e.has2 with
      | true => simp only [↓reduceIte, abs_zero]; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hB : P.hasBeta
        · have hgp : gap ≤ 1 + e.alpha * P.mBeta - e.hAlpha :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (by simp [c2, hB]))
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps _), abs_of_nonneg (pow_nonneg hv.1 _)]
          calc |P.betaCoeff| * eps ^ (1 + e.alpha * P.mBeta - e.hAlpha) * v ^ P.mBeta
              ≤ |P.betaCoeff| * eps ^ gap * u2 ^ P.mBeta :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge heps he1 hgp) (abs_nonneg _))
                  (pow_le_pow_left₀ hv.1 hv.2 _) (pow_nonneg hv.1 _) (by positivity)
            _ = _ := by ring
        · rw [P.beta_zero_of_not hB]; simp only [zero_mul, abs_zero]; positivity
    have hb3 : |if e.has3 then 0 else P.gammaCoeff * eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)| ≤
        |P.gammaCoeff| * eps ^ gap := by
      cases c3 : e.has3 with
      | true => simp only [↓reduceIte, abs_zero]; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hG : P.hasGamma
        · have hgp : gap ≤ (P.pGamma + 1 : ℝ) - e.hAlpha :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (by simp only [c3, Bool.false_eq_true, ↓reduceIte, hG, le_rfl]))
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps _)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge heps he1 hgp) (abs_nonneg _)
        · rw [P.gamma_zero_of_not hG]; simp only [zero_mul, abs_zero]; positivity
    have htri : |(if e.has1 then 0 else coeff * eps ^ (e.alpha * ↑order - e.hAlpha) * v ^ order) +
        (if e.has2 then 0 else P.betaCoeff * eps ^ (1 + e.alpha * ↑P.mBeta - e.hAlpha) * v ^ P.mBeta) +
        (if e.has3 then 0 else P.gammaCoeff * eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha))| ≤
        |if e.has1 then 0 else coeff * eps ^ (e.alpha * ↑order - e.hAlpha) * v ^ order| +
        |if e.has2 then 0 else P.betaCoeff * eps ^ (1 + e.alpha * ↑P.mBeta - e.hAlpha) * v ^ P.mBeta| +
        |if e.has3 then 0 else P.gammaCoeff * eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine htri.trans ((add_le_add (add_le_add hb1 hb2) hb3).trans ?_)
    have hgb' : (|coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff|) * eps ^ gap ≤ η / (4 * I_pref) := hgb
    linarith
  have hlow_0 : Tendsto (fun eps : ℝ => 2 * √2 * M_p * (2 / 3) * (cubeRoot eps ^ 2 * sLog eps / eps ^ e.alpha) ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (3 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp hlog_small).const_mul
      (2 * √2 * M_p * (2 / 3))
    rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero] at h
    exact h
  have hint_sqrt (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      (∫ v in a..b, √v) = 2 / 3 * (b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun v : ℝ => 2 / 3 * v ^ (3 / 2 : ℝ)) (f' := fun v : ℝ => √v)
      (fun v hv => by
        rw [uIcc_of_le hab] at hv
        have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (ha.trans_le hv.1).ne')).const_mul (2 / 3)
        refine hd.congr_deriv ?_
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
      (Real.continuous_sqrt.intervalIntegrable a b)
    linarith
  have hint_sqrt0 (b : ℝ) (hb : 0 ≤ b) : (∫ v in (0 : ℝ)..b, √v) = 2 / 3 * b ^ (3 / 2 : ℝ) :=
    integral_sqrt_zero b hb
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one),
    hex_ev, havg_ev, hred_c_ev, hgap_poly,
    hex_0.eventually (Iic_mem_nhds (show 0 < η / 4 by positivity)),
    hlow_0.eventually (Iic_mem_nhds (show 0 < η / 4 by positivity)),
    hlog_small.eventually (Iio_mem_nhds hu1),
    hsLog_low.eventually_gt_atTop 0]
    with eps (heps : 0 < eps) heps1 hex havg hred_c hgp hex_le hlow_le hd_lt hsL_pos
  dsimp only
  intro u hu
  let δ := cubeRoot eps
  have hδ : 0 < δ := Real.rpow_pos_of_pos heps _
  let v0 := δ ^ 2 * sLog eps / eps ^ e.alpha
  have hv0_pos : 0 < v0 := by dsimp [v0]; positivity
  have hv0_lt_u : v0 < u := lt_of_lt_of_le hd_lt hu.1
  have hu_pos : 0 < u := hu1.trans_le hu.1
  have hsub_int : (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
      √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) / eps ^ (e.hAlpha + 3 * e.alpha / 2) =
      ∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun d => √d * Route.reducedAvg s route laps δ (d / δ ^ 2))
      (a := v0) (b := u) (Real.rpow_pos_of_pos heps e.alpha).ne'
    simp only [smul_eq_mul] at hcomp
    have hva : eps ^ e.alpha * v0 = δ ^ 2 * sLog eps := by
      dsimp [v0]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos heps e.alpha).ne']
    rw [hva] at hcomp
    have hcomp' : (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
        √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) =
        eps ^ e.alpha * ∫ v in v0..u,
          √(eps ^ e.alpha * v) * Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos heps e.alpha).ne', one_mul]
    rw [hcomp']
    have hpull : (fun v => √(eps ^ e.alpha * v) * Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2)) =
        fun v => eps ^ (e.alpha / 2) * (√v * Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2)) := by
      funext v; rw [Real.sqrt_mul (Real.rpow_pos_of_pos heps e.alpha).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul heps.le, show e.alpha * (1 / 2) = e.alpha / 2 by ring]; ring
    rw [hpull, intervalIntegral.integral_const_mul,
      show eps ^ (e.hAlpha + 3 * e.alpha / 2) = eps ^ e.alpha * eps ^ (e.alpha / 2) * eps ^ e.hAlpha by
        rw [← Real.rpow_add heps, ← Real.rpow_add heps]; congr 1; ring,
      show eps ^ e.alpha * (eps ^ (e.alpha / 2) * ∫ v in v0..u, √v * Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2)) /
          (eps ^ e.alpha * eps ^ (e.alpha / 2) * eps ^ e.hAlpha) =
        (∫ v in v0..u, √v * Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2)) / eps ^ e.hAlpha by
          field_simp [(Real.rpow_pos_of_pos heps e.alpha).ne', (Real.rpow_pos_of_pos heps (e.alpha / 2)).ne',
            (Real.rpow_pos_of_pos heps e.hAlpha).ne'],
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun v _ => by ring
  have hE := hex u hu
  have hE_bd : |eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) /
      eps ^ (e.hAlpha + 3 * e.alpha / 2) -
      (-2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
        √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) / eps ^ (e.hAlpha + 3 * e.alpha / 2))| ≤ η / 4 := by
    have heq : eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
        2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
          √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) =
        eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) -
        (-2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
          √d * Route.reducedAvg s route laps δ (d / δ ^ 2))) := by ring
    rw [← sub_div, ← heq, abs_div, abs_of_pos (Real.rpow_pos_of_pos heps _), abs_of_nonneg hE.1]
    calc _ ≤ 5 * P.gammaCoeff * eps ^ (P.pGamma + 2) / eps ^ (e.hAlpha + 3 * e.alpha / 2) :=
          div_le_div_of_nonneg_right hE.2 (Real.rpow_pos_of_pos heps _).le
      _ = 5 * P.gammaCoeff * eps ^ ((P.pGamma + 2 : ℝ) - (e.hAlpha + 3 * e.alpha / 2)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast eps (P.pGamma + 2), ← Real.rpow_sub heps]; push_cast; rfl
      _ ≤ η / 4 := hex_le
  -- Bound the integral difference between `reducedAvg` and `polyPi` on `[v0, u]`.
  have hmem_s (v : ℝ) (hv : v ∈ Icc v0 u) : eps ^ e.alpha * v / δ ^ 2 ∈ Icc (sLog eps) (sHi eps) := by
    constructor
    · rw [le_div_iff₀' (sq_pos_of_pos hδ)]
      have h : δ ^ 2 * sLog eps ≤ eps ^ e.alpha * v :=
        (div_le_iff₀ (Real.rpow_pos_of_pos heps e.alpha)).mp hv.1 |>.trans_eq (by ring)
      linarith
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv.2.trans hu.2) (Real.rpow_pos_of_pos heps e.alpha).le) (sq_nonneg _)
  have hi_R : IntervalIntegrable (fun v => √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha))
      volume v0 u := by
    refine ContinuousOn.intervalIntegrable_of_Icc hv0_lt_u.le (Real.continuous_sqrt.continuousOn.mul ?_)
    intro v hv
    have hc := (hred_c _ (hmem_s v hv)).2.2.1.continuousAt
    have hcomp := hc.comp (f := fun x : ℝ => eps ^ e.alpha * x / δ ^ 2) (by fun_prop)
    exact (hcomp.div_const _).continuousWithinAt
  have hi_Pi : IntervalIntegrable (fun v => √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) volume v0 u := by
    unfold PeriodPolyData.polyPi; exact Continuous.intervalIntegrable (by fun_prop) v0 u
  have hi_e : IntervalIntegrable (fun v => √v * e.poly v) volume v0 u :=
    (Real.continuous_sqrt.mul e.poly_contDiff.continuous).intervalIntegrable v0 u
  have hi_e0 : IntervalIntegrable (fun v => √v * e.poly v) volume 0 v0 :=
    (Real.continuous_sqrt.mul e.poly_contDiff.continuous).intervalIntegrable 0 v0
  have hsq_int_le : (∫ v in v0..u, √v) ≤ 2 / 3 * u2 ^ (3 / 2 : ℝ) + 1 := by
    rw [hint_sqrt v0 u hv0_pos hv0_lt_u.le]
    have h1 : u ^ (3 / 2 : ℝ) ≤ u2 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hu_pos.le hu.2 (by norm_num)
    have h2 : 0 ≤ v0 ^ (3 / 2 : ℝ) := by positivity
    linarith
  have hdiff_RPi : |2 * √2 * ∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
      P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)| ≤ η / 4 := by
    have hpt (v : ℝ) (hv : v ∈ Icc v0 u) :
        |Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
          P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha| ≤ η / (4 * I_pref) := by
      let tv := eps ^ e.alpha * v / δ ^ 2
      have hvp : 0 < v := hv0_pos.trans_le hv.1
      have htv_nn : 0 ≤ tv := div_nonneg (mul_nonneg (Real.rpow_pos_of_pos heps _).le hvp.le) (sq_nonneg _)
      have hV_p : 0 < P.scaleV (δ ^ 2 * tv) (δ ^ 3) :=
        P.scaleV_pos hc.ne' (mul_pos (sq_pos_of_pos hδ) (div_pos (mul_pos (Real.rpow_pos_of_pos heps _) hvp) (sq_pos_of_pos hδ))) (pow_pos hδ 3).le
      have hdv : δ ^ 2 * tv = eps ^ e.alpha * v := by dsimp [tv]; rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne']
      have hsup0 : |Route.reducedAvg s route laps δ tv - P.polyPi (δ ^ 2 * tv) (δ ^ 3)| / P.scaleV (δ ^ 2 * tv) (δ ^ 3) ≤
          η / (4 * I_pref * M_V) :=
        (Finset.le_sup' (fun k => |logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) tv| /
          P.scaleV (δ ^ 2 * tv) (δ ^ 3)) (Finset.mem_range.mpr (by omega : 0 < 3))).trans (havg tv (hmem_s v hv)).le
      have hV_le := hV_bd heps heps1 (mul_nonneg (Real.rpow_pos_of_pos heps _).le hvp.le)
        (mul_le_mul_of_nonneg_left (hv.2.trans hu.2) (Real.rpow_pos_of_pos heps _).le)
      rw [hdv, cubeRoot_cube heps] at hsup0 hV_p
      rw [← sub_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos heps e.hAlpha)]
      calc |Route.reducedAvg s route laps δ tv - P.polyPi (eps ^ e.alpha * v) eps| / eps ^ e.hAlpha
          = (P.scaleV (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) *
            (|Route.reducedAvg s route laps δ tv - P.polyPi (eps ^ e.alpha * v) eps| / P.scaleV (eps ^ e.alpha * v) eps) := by
              field_simp [hV_p.ne']
        _ ≤ M_V * (η / (4 * I_pref * M_V)) := mul_le_mul hV_le hsup0 (by positivity) hMV_pos.le
        _ = η / (4 * I_pref) := by field_simp [hMV_pos.ne', hIp_pos.ne']
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2)]
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hv0_lt_u.le
      (f := fun v => √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
        P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha))
    have hmono : (∫ v in v0..u, |√v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
        P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)|) ≤
        (η / (4 * I_pref)) * ∫ v in v0..u, √v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hv0_lt_u.le ?_
        ((Real.continuous_sqrt.intervalIntegrable v0 u).const_mul _) fun v hv => ?_
      · exact ((hi_R.sub hi_Pi).congr fun v _ => by ring).abs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpt v hv) (Real.sqrt_nonneg _)
    calc 2 * √2 * |∫ v in v0..u, _|
        ≤ 2 * √2 * ((η / (4 * I_pref)) * ∫ v in v0..u, √v) :=
          mul_le_mul_of_nonneg_left (hnorm.trans hmono) (by positivity)
      _ ≤ 2 * √2 * ((η / (4 * I_pref)) * (2 / 3 * u2 ^ (3 / 2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_int_le (by positivity)) (by positivity)
      _ = η / 4 := by unfold I_pref; field_simp [hIp_pos.ne']
  have hdiff_Pie : |2 * √2 * ∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v)| ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2)]
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hv0_lt_u.le
      (f := fun v => √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v))
    have hmono : (∫ v in v0..u, |√v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v)|) ≤
        (η / (4 * I_pref)) * ∫ v in v0..u, √v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hv0_lt_u.le ?_
        ((Real.continuous_sqrt.intervalIntegrable v0 u).const_mul _) fun v hv => ?_
      · exact ((hi_Pi.sub hi_e).congr fun v _ => by ring).abs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hgp v ⟨hv0_pos.le.trans hv.1, hv.2.trans hu.2⟩) (Real.sqrt_nonneg _)
    calc 2 * √2 * |∫ v in v0..u, _|
        ≤ 2 * √2 * ((η / (4 * I_pref)) * ∫ v in v0..u, √v) :=
          mul_le_mul_of_nonneg_left (hnorm.trans hmono) (by positivity)
      _ ≤ 2 * √2 * ((η / (4 * I_pref)) * (2 / 3 * u2 ^ (3 / 2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_int_le (by positivity)) (by positivity)
      _ = η / 4 := by unfold I_pref; field_simp [hIp_pos.ne']
  have hdiff_tail : |2 * √2 * ∫ v in (0 : ℝ)..v0, √v * e.poly v| ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2)]
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hv0_pos.le (f := fun v => √v * e.poly v)
    have hmono : (∫ v in (0 : ℝ)..v0, |√v * e.poly v|) ≤ M_p * ∫ v in (0 : ℝ)..v0, √v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hv0_pos.le hi_e0.abs
        ((Real.continuous_sqrt.intervalIntegrable 0 v0).const_mul _) fun v hv => ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hv_le : v ≤ u2 := hv.2.trans (hv0_lt_u.le.trans hu.2)
      unfold NewtonEdge.poly M_p
      have ha1 : |if e.has1 then coeff * v ^ order else 0| ≤ |coeff| * u2 ^ order := by
        split_ifs
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hv.1 _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv_le _) (abs_nonneg _)
        · simp only [abs_zero]; positivity
      have ha2 : |if e.has2 then P.betaCoeff * v ^ P.mBeta else 0| ≤ |P.betaCoeff| * u2 ^ P.mBeta := by
        split_ifs
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hv.1 _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv_le _) (abs_nonneg _)
        · simp only [abs_zero]; positivity
      have ha3 : |if e.has3 then P.gammaCoeff else 0| ≤ |P.gammaCoeff| := by
        split_ifs <;> simp only [abs_zero, le_rfl, abs_nonneg]
      have htri := (abs_add_le
        ((if e.has1 then coeff * v ^ order else 0) + (if e.has2 then P.betaCoeff * v ^ P.mBeta else 0))
        (if e.has3 then P.gammaCoeff else 0)).trans
        (add_le_add (abs_add_le (if e.has1 then coeff * v ^ order else 0)
          (if e.has2 then P.betaCoeff * v ^ P.mBeta else 0)) le_rfl)
      linarith only [htri, ha1, ha2, ha3]
    rw [hint_sqrt0 v0 hv0_pos.le] at hmono
    exact (mul_le_mul_of_nonneg_left (hnorm.trans hmono) (by positivity)).trans (by linarith [hlow_le])
  -- Combine all 4 pieces via the triangle inequality!
  have hsplit_all :
      (-2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
        √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) / eps ^ (e.hAlpha + 3 * e.alpha / 2)) -
      (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v) =
      -(2 * √2 * ∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
          P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) -
      (2 * √2 * ∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v)) +
      (2 * √2 * ∫ v in (0 : ℝ)..v0, √v * e.poly v) := by
    rw [show -2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u), _) / eps ^ (e.hAlpha + 3 * e.alpha / 2) =
      -2 * √2 * ((∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u), _) / eps ^ (e.hAlpha + 3 * e.alpha / 2)) by ring,
      hsub_int]
    have hsplit0 := (intervalIntegral.integral_add_adjacent_intervals hi_e0 hi_e).symm
    have hs1 : (∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
        P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) =
        (∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha)) -
        (∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) := by
      simpa only [mul_sub] using intervalIntegral.integral_sub hi_R hi_Pi
    have hs2 : (∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v)) =
        (∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) -
        (∫ v in v0..u, √v * e.poly v) := by
      simpa only [mul_sub] using intervalIntegral.integral_sub hi_Pi hi_e
    rw [hsplit0, hs1, hs2]; ring
  calc |eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) /
          eps ^ (e.hAlpha + 3 * e.alpha / 2) - (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v)|
      ≤ |eps * (route.periodAt laps δ (eps ^ e.alpha * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) /
            eps ^ (e.hAlpha + 3 * e.alpha / 2) -
          (-2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
            √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) / eps ^ (e.hAlpha + 3 * e.alpha / 2))| +
        |(-2 * √2 * (∫ d in (δ ^ 2 * sLog eps)..(eps ^ e.alpha * u),
            √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) / eps ^ (e.hAlpha + 3 * e.alpha / 2)) -
          (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v)| := abs_sub_le _ _ _
    _ ≤ η / 4 + (η / 4 + η / 4 + η / 4) := by
        refine add_le_add hE_bd ?_
        rw [hsplit_all]
        have h1 := abs_add_le
          (-(2 * √2 * ∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
              P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)) -
            (2 * √2 * ∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v)))
          (2 * √2 * ∫ v in (0 : ℝ)..v0, √v * e.poly v)
        have h2 := abs_sub
          (-(2 * √2 * ∫ v in v0..u, √v * (Route.reducedAvg s route laps δ (eps ^ e.alpha * v / δ ^ 2) / eps ^ e.hAlpha -
              P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha)))
          (2 * √2 * ∫ v in v0..u, √v * (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v))
        rw [abs_neg] at h2
        linarith
    _ = η := by ring

/-- When the limiting integral `-2√2 ∫_0^{u_+} √v e.poly v dv` is nonzero, its sign strictly
determines the ordering between `P(sLog)` and `P(sDeep)` for all sufficiently small `ε > 0`. -/
theorem Assembled.two_peaks_order_of_integral_sign {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    {sLog sDeep : ℝ → ℝ} {uPlus : ℝ} (huPlus : 0 < uPlus)
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0)
    (hsDeep_lim : Tendsto (fun eps => cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 uPlus))
    (hI : (s.periodPoly terms).logI = 0)
    (hJ : (s.periodPoly terms).logJ = (s.periodPoly terms).pGamma + 1)
    (hbc : 0 < (s.periodPoly terms).logCoeff)
    (hbc_eq : (s.periodPoly terms).logCoeff = (s.periodPoly terms).gammaCoeff)
    (hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0))
    (hh_le : e.hAlpha ≤ ((s.periodPoly terms).pGamma + 1 : ℝ))
    (hlog_small : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 0)) :
    let S := -2 * √2 * ∫ v in (0 : ℝ)..uPlus, √v * e.poly v
    (0 < S → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      route.periodAt laps (cubeRoot eps) (sLog eps) < route.periodAt laps (cubeRoot eps) (sDeep eps)) ∧
    (S < 0 → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      route.periodAt laps (cubeRoot eps) (sDeep eps) < route.periodAt laps (cubeRoot eps) (sLog eps)) := by
  intro S
  have hcont_I : Continuous (fun u : ℝ => -2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v) :=
    continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_sqrt.mul e.poly_contDiff.continuous).intervalIntegrable a b) 0)
  have hmain (hpos : 0 < |S|) :
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        |eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) /
            eps ^ (e.hAlpha + 3 * e.alpha / 2) - S| ≤ |S| / 2 := by
    have hev_u := (hcont_I.continuousAt (x := uPlus)).tendsto.eventually
      (Metric.ball_mem_nhds S (by positivity : 0 < |S| / 4))
    obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_u
    let r0 := min (r / 2) (uPlus / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hr) (half_pos huPlus)
    have hu1 : 0 < uPlus - r0 := by linarith [min_le_right (r / 2) (uPlus / 2)]
    have hlead := Assembled.two_max_leading_integral built inputs s sb series fac e (u2 := uPlus + r0) hu1 (by linarith [hr0_pos])
      hsLog_low hsLog_shallow hsLog_crit hI hJ hbc hbc_eq hsLog_ord hh_le hlog_small (|S| / 4) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hlead,
      hsDeep_lim.eventually (Icc_mem_nhds (by linarith : uPlus - r0 < uPlus) (by linarith : uPlus < uPlus + r0))]
      with eps (heps : 0 < eps) hld hin
    let u := cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha
    have hs_eq : eps ^ e.alpha * u / cubeRoot eps ^ 2 = sDeep eps := by
      dsimp [u]
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos heps e.alpha).ne']
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (Real.rpow_pos_of_pos heps _).ne')
    have h1 := hld u hin; rw [hs_eq] at h1
    have hdist : dist u uPlus < r := by
      rw [Real.dist_eq, abs_lt]
      have hro : r0 ≤ r / 2 := min_le_left _ _
      exact ⟨by linarith [(Set.mem_Icc.mp hin).1], by linarith [(Set.mem_Icc.mp hin).2]⟩
    have h2 : |(-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v) - S| < |S| / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hr_sub (y := u) hdist
    have htri := abs_sub_le
      (eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) /
        eps ^ (e.hAlpha + 3 * e.alpha / 2))
      (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v) S
    have h1' : |eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) /
        eps ^ (e.hAlpha + 3 * e.alpha / 2) - (-2 * √2 * ∫ v in (0 : ℝ)..u, √v * e.poly v)| ≤ |S| / 4 := h1
    linarith
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hmain (abs_pos.mpr hS.ne')] with eps (heps : 0 < eps) hbd
    rw [abs_of_pos hS] at hbd
    have hp : 0 < eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) /
        eps ^ (e.hAlpha + 3 * e.alpha / 2) := by linarith [(abs_le.mp hbd).1]
    have hmul : 0 < eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) :=
      (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos heps _)).mp hp
    linarith [pos_of_mul_pos_right hmul heps.le]
  · filter_upwards [self_mem_nhdsWithin, hmain (abs_pos.mpr hS.ne)] with eps (heps : 0 < eps) hbd
    rw [abs_of_neg hS] at hbd
    have hn : eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) /
        eps ^ (e.hAlpha + 3 * e.alpha / 2) < 0 := by linarith [(abs_le.mp hbd).2]
    have hmul : eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) < 0 :=
      ((div_neg_iff.mp hn).resolve_left (fun h => by linarith [h.2, Real.rpow_pos_of_pos heps (e.hAlpha + 3 * e.alpha / 2)])).1
    have hsub : route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps) < 0 :=
      ((mul_neg_iff.mp hmul).resolve_right (fun h => by linarith [h.1])).2
    linarith

/-! ### Part 3: Resonance case — Lemma 17 (`(7.5)–(7.7)`) -/

/-- **Lemma 17 (Resonance case `(7.5)–(7.7)`)**:
When `m = p * q`, `n = (p + 1) * q`, `q ≥ 2`, `e` is the single trinomial edge with two simple
positive roots `0 < u_- < u_+`, and `e.poly` has `0 < deriv e.poly u_+`, the smooth continuation
`H_+(λ)` of `-2√2 ∫_0^{u_+} √v Q₀(λ, v) dv` is `C^{n+10}` at `0` and satisfies:
1. `ε * (P(sDeep) - P(sLog)) = λ^(n + 3/2) * H_+(λ) + 2 γ ε^(p + 2) wLog * (1 + o(1))` where `λ = ε^{1/q}`;
2. **Taylor dichotomy**: if some `j ≤ q - 2` has `iteratedDeriv j H_+ 0 ≠ 0`, its sign decides
   `P(sDeep) > P(sLog)` vs `P(sDeep) < P(sLog)`; if all `j ≤ q - 2` vanish, then `P(sDeep) > P(sLog)`
   eventually!
3. **Tie-breaker corollary (`q = 2`)**: if `q = 2` and `∫_0^{u_+} √v e.poly v dv = 0`, then
   `P(sDeep) > P(sLog)` eventually! -/
theorem Assembled.resonance_Q0_exists {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (_built : Atlas route laps)
    (_inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (_sb : ScaledBox fast slow fold height lower upper coeff order s)
    (_series : Central.Series fast slow route.cut terms)
    (_fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    (hB : (s.periodPoly terms).hasBeta) (hG : (s.periodPoly terms).hasGamma)
    {q : ℕ} (hq : 2 ≤ q)
    (hm_eq : (s.periodPoly terms).mBeta = (s.periodPoly terms).pGamma * q)
    (hn_eq : order = ((s.periodPoly terms).pGamma + 1) * q)
    (_hα_eq : e.alpha = 1 / (q : ℝ))
    (_hh_eq : e.hAlpha = ((s.periodPoly terms).pGamma + 1 : ℝ))
    (he1 : e.has1 = true) (he2 : e.has2 = true) (he3 : e.has3 = true)
    (uMax : ℝ) (huMax : 0 < uMax) :
    let P := s.periodPoly terms
    let aBar : ℝ → ℝ := fun eps => Central.partialBias terms order eps
    ∃ Q0 : ℝ → ℝ → ℝ,
      ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => Q0 p.1 p.2) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc 0 uMax,
        Q0 lam v = s.J0_fn (lam * v) (aBar (lam ^ q)) (lam ^ q) / lam ^ order) ∧
      (∀ v ∈ Icc 0 uMax, Q0 0 v = e.poly v) ∧
      Q0 0 0 = P.gammaCoeff := by
  intro P aBar
  have hp_pos : 1 ≤ P.pGamma := (P.pGamma_spec hG).1
  have hm_ge2 : 2 ≤ P.mBeta := by rw [hm_eq]; exact Nat.mul_le_mul hp_pos hq
  have hord_ge4 : 4 ≤ order := by rw [hn_eq]; nlinarith
  have hm_add_q : P.mBeta + q = order := by
    calc P.mBeta + q = P.pGamma * q + q := by rw [hm_eq]
      _ = (P.pGamma + 1) * q := by ring
      _ = order := hn_eq.symm
  have hq_le_ord : q ≤ order := by rw [hn_eq]; nlinarith
  have ha_zero_lt : ∀ j < P.mBeta, iteratedDeriv j (deriv (deriv s.A0)) 0 = 0 := by
    intro j hj
    rw [show iteratedDeriv j (deriv (deriv s.A0)) 0 = iteratedDeriv (j + 2) s.A0 0 by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']]
    have hB' : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 := hB
    have hjeq : P.jBeta = Nat.find hB' := by
      dsimp only [P, FoldSplit.periodPoly]; rw [dite_eq_left hB']
    have hjB : P.jBeta = P.mBeta + 2 := by
      have := P.mBeta_eq; rw [ite_eq_left hB] at this; have := (P.jBeta_spec hB).1; omega
    have hlt_jB : j + 2 < Nat.find hB' := by omega
    by_contra hne
    have hAj : s.A_coeff (j + 2) ≠ 0 := by
      unfold FoldSplit.A_coeff; exact div_ne_zero hne (by exact_mod_cast Nat.factorial_ne_zero _)
    exact Nat.find_min hB' hlt_jB ⟨by omega, by have := (P.jBeta_spec hB).2; omega, hAj⟩
  have hA0_dd_cd : ContDiff ℝ (((order + 10) + P.mBeta : ℕ) : WithTop ℕ∞) (deriv (deriv s.A0)) := by
    have h1 : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞) (deriv (deriv s.A0)) := by
      have hA1 : ContDiff ℝ (((2 * order + 11 : ℕ) : WithTop ℕ∞)) (deriv s.A0) := by
        have h : ContDiff ℝ (((2 * order + 11 : ℕ) : WithTop ℕ∞) + 1) s.A0 := by rw [← Nat.cast_succ]; exact s.A0_cd
        exact h.deriv'
      have h : ContDiff ℝ (((2 * order + 10 : ℕ) : WithTop ℕ∞) + 1) (deriv s.A0) := by rw [← Nat.cast_succ]; exact hA1
      exact h.deriv'
    refine h1.of_le ?_; exact_mod_cast (by have := P.mBeta_le (by omega); omega : (order + 10) + P.mBeta ≤ 2 * order + 10)
  obtain ⟨GA, hGA_cd, hGA_fac, hGA_0⟩ := contDiff_div_pow_nat hA0_dd_cd ha_zero_lt
  -- Rewrite `aBar (eps) = eps ^ P.pGamma * aTilde eps`.
  have hconv_zero : ∀ i < P.pGamma - 1, Central.convolution terms i 0 = 0 := by
    intro i hi
    have hpeq : P.pGamma = Nat.find hG.2 := s.periodPoly_pGamma_eq terms hG
    by_contra hne
    exact Nat.find_min hG.2 (show i + 1 < Nat.find hG.2 by omega)
      ⟨by omega, by have := (P.pGamma_spec hG).2; omega, by simpa using hne⟩
  let aTilde : ℝ → ℝ := fun eps =>
    ∑ k ∈ Finset.range (order - P.pGamma + 1), eps ^ k * Central.convolution terms (P.pGamma - 1 + k) 0
  have haBar_eq (eps : ℝ) : aBar eps = eps ^ P.pGamma * aTilde eps := by
    dsimp only [aBar, aTilde, Central.partialBias]
    have hsplit_sum : ∑ i ∈ Finset.range order, eps ^ (i + 1) * Central.convolution terms i 0 =
        ∑ i ∈ Finset.Ico (P.pGamma - 1) order, eps ^ (i + 1) * Central.convolution terms i 0 := by
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun i hi hni => ?_
      have hlt : i < P.pGamma - 1 := by
        have := Finset.mem_range.mp hi; rw [Finset.mem_Ico] at hni; omega
      rw [hconv_zero i hlt, mul_zero]
    rw [hsplit_sum, Finset.mul_sum]
    have hlen : order - (P.pGamma - 1) = order - P.pGamma + 1 := by have := (P.pGamma_spec hG).2; omega
    refine Finset.sum_bij (fun i _ => i - (P.pGamma - 1)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Ico] at hi1 hi2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨P.pGamma - 1 + k, Finset.mem_Ico.mpr ⟨by omega, by have := (P.pGamma_spec hG).2; omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Ico] at hi
      have hexp : i + 1 = P.pGamma + (i - (P.pGamma - 1)) := by omega
      have hidx : P.pGamma - 1 + (i - (P.pGamma - 1)) = i := by omega
      rw [hidx, hexp, pow_add]; ring
  have haTilde_0 : aTilde 0 = Central.convolution terms (P.pGamma - 1) 0 := by
    dsimp only [aTilde]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [zero_pow hk, zero_mul]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  have haTilde_cd : ContDiff ℝ ∞ aTilde :=
    ContDiff.sum fun k _ => (contDiff_id.pow k).mul contDiff_const
  -- Smooth remainder `A_a(D, a) = A0(D) + a * R(D, a)`.
  have hdDrop_pos : 0 < s.dDrop := s.dMax_pos.trans_le s.dMax_le_dDrop
  let d_cl := s.dDrop / 2; let a_cl := s.aMax / 2
  have hd_pos : 0 < d_cl := half_pos hdDrop_pos
  have ha_pos : 0 < a_cl := half_pos s.aMax_pos
  obtain ⟨clD, hclD_sm, hclD_eq, hclD_bd⟩ := smooth_clamp hd_pos
  obtain ⟨clA, hclA_sm, hclA_eq, hclA_bd⟩ := smooth_clamp ha_pos
  let den1 : Plane → ℝ := fun p => 1 + clA p.2 * s.A0 (clD p.1)
  let den2 : Plane → ℝ := fun p => den1 p ^ 2 - 2 * clA p.2 ^ 2 * clD p.1 * s.C0 (clD p.1) ^ 2
  have hden_ge : ∀ p : Plane, 1 / 2 ≤ den1 p ∧ 1 / 4 ≤ den2 p := fun p =>
    s.denom_pos (clD p.1) (clA p.2)
      ((hclD_bd p.1).trans (by dsimp [d_cl]; linarith [hdDrop_pos]))
      ((hclA_bd p.2).trans (by dsimp [a_cl]; linarith [s.aMax_pos]))
  let R : ℝ → ℝ → ℝ := fun D a =>
    -(s.A0 (clD D) ^ 2 / den1 (D, a)) - 2 * clD D * s.C0 (clD D) ^ 2 / (den1 (D, a) * den2 (D, a))
  let N : WithTop ℕ∞ := ((2 * order + 12 : ℕ) : WithTop ℕ∞)
  let M : WithTop ℕ∞ := ((order + 10 : ℕ) : WithTop ℕ∞)
  have hN_le_inf : N ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hM_le_inf : M ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hM_le_N : M ≤ N := by
    dsimp only [M, N]; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : order + 10 ≤ 2 * order + 12))
  have hM_le_o12 : M ≤ ((order + 12 : ℕ) : WithTop ℕ∞) := by
    dsimp only [M]; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : order + 10 ≤ order + 12))
  have hclD_N : ContDiff ℝ N clD := hclD_sm.of_le hN_le_inf
  have hclA_N : ContDiff ℝ N clA := hclA_sm.of_le hN_le_inf
  have hden1_cd : ContDiff ℝ N den1 :=
    contDiff_const.add ((hclA_N.comp contDiff_snd).mul
      (s.A0_cd.comp (hclD_N.comp contDiff_fst)))
  have hden2_cd : ContDiff ℝ N den2 :=
    (hden1_cd.pow 2).sub
      ((((contDiff_const.mul ((hclA_N.comp contDiff_snd).pow 2)).mul
        (hclD_N.comp contDiff_fst))).mul
        ((s.C0_cd.comp (hclD_N.comp contDiff_fst)).pow 2))
  have hR_cd : ContDiff ℝ N (fun p : Plane => R p.1 p.2) :=
    (((s.A0_cd.comp (hclD_N.comp contDiff_fst)).pow 2).div hden1_cd
      (fun p => by linarith [(hden_ge p).1])).neg.sub
      (((contDiff_const.mul (hclD_N.comp contDiff_fst)).mul
        ((s.C0_cd.comp (hclD_N.comp contDiff_fst)).pow 2)).div
        (hden1_cd.mul hden2_cd) (fun p => mul_ne_zero (by linarith [(hden_ge p).1]) (by linarith [(hden_ge p).2])))
  have hR_dd_cd : ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞)
      (fun p : Plane => deriv (deriv (fun t => R t p.2)) p.1) := by
    have h1 : ContDiff ℝ (((2 * order + 11 : ℕ) : WithTop ℕ∞) + 1) (fun p : Plane => R p.1 p.2) := by
      rw [← Nat.cast_succ]; exact hR_cd
    have hR1 : ContDiff ℝ ((2 * order + 11 : ℕ) : WithTop ℕ∞) (fun p : Plane => deriv (fun t => R t p.2) p.1) := by
      have heq : (fun p : Plane => deriv (fun t => R t p.2) p.1) =
          fun p : Plane => fderiv ℝ (fun q : Plane => R q.1 q.2) p (1, 0) := by
        funext ⟨t, a⟩
        exact ((h1.differentiable (by simp) (t, a)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))).deriv
      rw [heq]; exact (h1.fderiv_right le_rfl).clm_apply contDiff_const
    have h2 : ContDiff ℝ (((2 * order + 10 : ℕ) : WithTop ℕ∞) + 1)
        (fun p : Plane => deriv (fun t => R t p.2) p.1) := by rw [← Nat.cast_succ]; exact hR1
    have hR2 : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞)
        (fun p : Plane => deriv (deriv (fun t => R t p.2)) p.1) := by
      have heq : (fun p : Plane => deriv (deriv (fun t => R t p.2)) p.1) =
          fun p : Plane => fderiv ℝ (fun q : Plane => deriv (fun t => R t q.2) q.1) p (1, 0) := by
        funext ⟨t, a⟩
        exact ((h2.differentiable (by simp) (t, a)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))).deriv
      rw [heq]; exact (h2.fderiv_right le_rfl).clm_apply contDiff_const
    exact hR2.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : order + 10 ≤ 2 * order + 10)))
  have hR_eq (D a : ℝ) (hD : |D| ≤ d_cl) (ha : |a| ≤ a_cl) : s.A_a D a = s.A0 D + a * R D a := by
    have hd_drop : |D| ≤ s.dDrop := hD.trans (by dsimp [d_cl]; linarith [hdDrop_pos])
    have ha_max : |a| ≤ s.aMax := ha.trans (by dsimp [a_cl]; linarith [s.aMax_pos])
    rw [s.A_a_formula D a hd_drop ha_max]
    obtain ⟨hd1, hd2⟩ := s.denom_pos D a hd_drop ha_max
    dsimp only [R, den1, den2]; rw [hclD_eq D hD, hclA_eq a ha]
    have h1ne : 1 + a * s.A0 D ≠ 0 := by linarith
    have h2ne : (1 + a * s.A0 D) ^ 2 - 2 * a ^ 2 * D * s.C0 D ^ 2 ≠ 0 := by linarith
    set A := s.A0 D
    set C := s.C0 D
    have h1ne' : 1 + A * a ≠ 0 := by linarith
    have h2ne' : (1 + A * a) ^ 2 - 2 * a ^ 2 * D * C ^ 2 ≠ 0 := by linarith
    rw [show 1 + a * A = 1 + A * a by ring,
      show A / (1 + A * a) - 2 * a * D * C ^ 2 / ((1 + A * a) * ((1 + A * a) ^ 2 - 2 * a ^ 2 * D * C ^ 2)) =
        A + a * (-(A ^ 2 / (1 + A * a)) - 2 * D * C ^ 2 / ((1 + A * a) * ((1 + A * a) ^ 2 - 2 * a ^ 2 * D * C ^ 2))) by
        field_simp [h1ne', h2ne']; ring]
  -- Define globally `C^{order + 10}` function `Q0(lam, v)`.
  let denC : ℝ → ℝ → ℝ := fun lam v => den2 (lam * v, aBar (lam ^ q))
  let Q1 : ℝ → ℝ → ℝ := fun lam v => v ^ order * s.C0Red (lam * v) / denC lam v
  let Q2 : ℝ → ℝ → ℝ := fun lam v =>
    (1 / 2) * ∫ w in (-1 : ℝ)..1,
      (aBar (lam ^ q) * s.E1 (lam * v * w ^ 2) + s.E2 (lam * v * w ^ 2)) *
      ∫ u in (0 : ℝ)..1, (1 - u) *
        (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta * GA (lam * v * (1 + u * (w ^ 2 - 1)))
  let Q3 : ℝ → ℝ → ℝ := fun lam v =>
    (1 / 2) * aTilde (lam ^ q) * ∫ w in (-1 : ℝ)..1,
      (aBar (lam ^ q) * s.E1 (lam * v * w ^ 2) + s.E2 (lam * v * w ^ 2)) *
      ∫ u in (0 : ℝ)..1, (1 - u) *
        deriv (deriv (fun t => R t (aBar (lam ^ q)))) (lam * v * (1 + u * (w ^ 2 - 1)))
  let Q0 : ℝ → ℝ → ℝ := fun lam v => Q1 lam v + Q2 lam v + Q3 lam v
  have haBar_cd : ContDiff ℝ M (fun p : Plane => aBar (p.1 ^ q)) := by
    have h : ContDiff ℝ M (fun p : Plane => (p.1 ^ q) ^ P.pGamma * aTilde (p.1 ^ q)) :=
      ((contDiff_fst.pow q).pow P.pGamma).mul
        ((haTilde_cd.of_le hM_le_inf).comp (contDiff_fst.pow q))
    have heq : (fun p : Plane => aBar (p.1 ^ q)) = fun p : Plane => (p.1 ^ q) ^ P.pGamma * aTilde (p.1 ^ q) :=
      funext fun p => haBar_eq (p.1 ^ q)
    rwa [heq]
  have hQ1_cd : ContDiff ℝ M (fun p : Plane => Q1 p.1 p.2) := by
    have hC0R_M : ContDiff ℝ M s.C0Red := s.C0Red_cd.of_le hM_le_o12
    have hden2_M : ContDiff ℝ M den2 := hden2_cd.of_le hM_le_N
    refine ((contDiff_snd.pow order).mul (hC0R_M.comp (contDiff_fst.mul contDiff_snd))).div ?_
      (fun p => by linarith [(hden_ge (p.1 * p.2, aBar (p.1 ^ q))).2])
    exact hden2_M.comp ((contDiff_fst.mul contDiff_snd).prodMk haBar_cd)
  have hE1_M : ContDiff ℝ M s.E1 := s.E1_cd.of_le hM_le_N
  have hE2_M : ContDiff ℝ M s.E2 := s.E2_cd.of_le hM_le_N
  have hQ2_cd : ContDiff ℝ M (fun p : Plane => Q2 p.1 p.2) := by
    have h_lam : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    have h_v : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.1.2) :=
      contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    have h_w : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.2) :=
      contDiff_snd.comp contDiff_fst
    have h_u : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.2) := contDiff_snd
    have h_fac : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => 1 + x.2 * (x.1.2 ^ 2 - 1)) :=
      contDiff_const.add (h_u.mul ((h_w.pow 2).sub contDiff_const))
    have hinner : ContDiff ℝ M
        (fun x : (Plane × ℝ) × ℝ =>
          (1 - x.2) * (x.1.1.2 * (1 + x.2 * (x.1.2 ^ 2 - 1))) ^ P.mBeta *
          GA (x.1.1.1 * x.1.1.2 * (1 + x.2 * (x.1.2 ^ 2 - 1)))) :=
      ((contDiff_const.sub h_u).mul ((h_v.mul h_fac).pow P.mBeta)).mul
        (hGA_cd.comp ((h_lam.mul h_v).mul h_fac))
    have hinner_int : ContDiff ℝ M
        (fun x : Plane × ℝ =>
          ∫ u in (0 : ℝ)..1, (1 - u) * (x.1.2 * (1 + u * (x.2 ^ 2 - 1))) ^ P.mBeta *
            GA (x.1.1 * x.1.2 * (1 + u * (x.2 ^ 2 - 1)))) :=
      hinner.parametric_intervalIntegral
    have h_argw : ContDiff ℝ M (fun x : Plane × ℝ => x.1.1 * x.1.2 * x.2 ^ 2) :=
      ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).mul (contDiff_snd.pow 2)
    have houter : ContDiff ℝ M
        (fun x : Plane × ℝ =>
          (aBar (x.1.1 ^ q) * s.E1 (x.1.1 * x.1.2 * x.2 ^ 2) + s.E2 (x.1.1 * x.1.2 * x.2 ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * (x.1.2 * (1 + u * (x.2 ^ 2 - 1))) ^ P.mBeta *
            GA (x.1.1 * x.1.2 * (1 + u * (x.2 ^ 2 - 1)))) :=
      (((haBar_cd.comp contDiff_fst).mul (hE1_M.comp h_argw)).add (hE2_M.comp h_argw)).mul hinner_int
    have houter_int : ContDiff ℝ M
        (fun p : Plane =>
          ∫ w in (-1 : ℝ)..1,
            (aBar (p.1 ^ q) * s.E1 (p.1 * p.2 * w ^ 2) + s.E2 (p.1 * p.2 * w ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * (p.2 * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
              GA (p.1 * p.2 * (1 + u * (w ^ 2 - 1)))) :=
      houter.parametric_intervalIntegral
    exact contDiff_const.mul houter_int
  have hQ3_cd : ContDiff ℝ M (fun p : Plane => Q3 p.1 p.2) := by
    have h_lam : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    have h_v : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.1.2) :=
      contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    have h_w : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.1.2) :=
      contDiff_snd.comp contDiff_fst
    have h_u : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => x.2) := contDiff_snd
    have h_fac : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => 1 + x.2 * (x.1.2 ^ 2 - 1)) :=
      contDiff_const.add (h_u.mul ((h_w.pow 2).sub contDiff_const))
    have h_aBar_x : ContDiff ℝ M (fun x : (Plane × ℝ) × ℝ => aBar (x.1.1.1 ^ q)) :=
      haBar_cd.comp (contDiff_fst.comp contDiff_fst)
    have hRdd_cd : ∃ Rdd : Plane → ℝ, Rdd = (fun p : Plane => deriv (deriv (fun t => R t p.2)) p.1) ∧
        ContDiff ℝ M Rdd := ⟨_, rfl, hR_dd_cd⟩
    obtain ⟨Rdd, hRdd_eq, hRdd_cd'⟩ := hRdd_cd
    suffices ContDiff ℝ M (fun p : Plane =>
        (1 / 2) * aTilde (p.1 ^ q) * ∫ w in (-1 : ℝ)..1,
          (aBar (p.1 ^ q) * s.E1 (p.1 * p.2 * w ^ 2) + s.E2 (p.1 * p.2 * w ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * Rdd (p.1 * p.2 * (1 + u * (w ^ 2 - 1)), aBar (p.1 ^ q))) by
      simpa only [hRdd_eq] using this
    have hinner : ContDiff ℝ M
        (fun x : (Plane × ℝ) × ℝ =>
          (1 - x.2) * Rdd (x.1.1.1 * x.1.1.2 * (1 + x.2 * (x.1.2 ^ 2 - 1)), aBar (x.1.1.1 ^ q))) :=
      (contDiff_const.sub h_u).mul
        (hRdd_cd'.comp (((h_lam.mul h_v).mul h_fac).prodMk h_aBar_x))
    have hinner_int : ContDiff ℝ M
        (fun x : Plane × ℝ =>
          ∫ u in (0 : ℝ)..1, (1 - u) * Rdd (x.1.1 * x.1.2 * (1 + u * (x.2 ^ 2 - 1)), aBar (x.1.1 ^ q))) :=
      hinner.parametric_intervalIntegral
    have h_argw : ContDiff ℝ M (fun x : Plane × ℝ => x.1.1 * x.1.2 * x.2 ^ 2) :=
      ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).mul (contDiff_snd.pow 2)
    have houter : ContDiff ℝ M
        (fun x : Plane × ℝ =>
          (aBar (x.1.1 ^ q) * s.E1 (x.1.1 * x.1.2 * x.2 ^ 2) + s.E2 (x.1.1 * x.1.2 * x.2 ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * Rdd (x.1.1 * x.1.2 * (1 + u * (x.2 ^ 2 - 1)), aBar (x.1.1 ^ q))) :=
      (((haBar_cd.comp contDiff_fst).mul (hE1_M.comp h_argw)).add (hE2_M.comp h_argw)).mul hinner_int
    have houter_int : ContDiff ℝ M
        (fun p : Plane =>
          ∫ w in (-1 : ℝ)..1,
            (aBar (p.1 ^ q) * s.E1 (p.1 * p.2 * w ^ 2) + s.E2 (p.1 * p.2 * w ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * Rdd (p.1 * p.2 * (1 + u * (w ^ 2 - 1)), aBar (p.1 ^ q))) :=
      houter.parametric_intervalIntegral
    exact (contDiff_const.mul ((haTilde_cd.of_le hM_le_inf).comp (contDiff_fst.pow q))).mul houter_int
  have hQ0_cd : ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => Q0 p.1 p.2) :=
    (hQ1_cd.add hQ2_cd).add hQ3_cd
  -- Exact identity `Q0 lam v = s.J0_fn (lam * v) (aBar (lam ^ q)) (lam ^ q) / lam ^ order` for small `lam > 0`.
  have haBar_0 : Tendsto (fun lam : ℝ => |aBar (lam ^ q)|) (𝓝[>] 0) (𝓝 0) := by
    have h := (haBar_cd.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).tendsto 0
    have h0 : aBar ((0 : ℝ) ^ q) = 0 := by rw [haBar_eq, zero_pow (by omega), zero_pow (by omega), zero_mul]
    simpa only [Function.comp_apply, id_eq, h0, abs_zero] using (h.mono_left nhdsWithin_le_nhds).abs
  have hQ0_eq : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc 0 uMax,
      Q0 lam v = s.J0_fn (lam * v) (aBar (lam ^ q)) (lam ^ q) / lam ^ order := by
    filter_upwards [self_mem_nhdsWithin,
      (Ioo_mem_nhdsGT (show 0 < d_cl / (2 * uMax) by positivity)),
      haBar_0.eventually (Iic_mem_nhds ha_pos)] with lam (hlam : 0 < lam) hlam_d ha_le v hv
    let d := lam * v; let a := aBar (lam ^ q); let eps := lam ^ q
    have hd_cl : |d| ≤ d_cl := by
      rw [abs_of_nonneg (mul_nonneg hlam.le hv.1)]
      have h1 : lam * v ≤ lam * uMax := mul_le_mul_of_nonneg_left hv.2 hlam.le
      have h2 : lam * uMax < d_cl / 2 := by
        have := (lt_div_iff₀ (show 0 < 2 * uMax by positivity)).mp hlam_d.2; linarith
      linarith
    have hC_eq : s.C_a d a / lam ^ order = Q1 lam v := by
      have hd_drop : |d| ≤ s.dDrop := hd_cl.trans (by dsimp [d_cl]; linarith [hdDrop_pos])
      have ha_max : |a| ≤ s.aMax := ha_le.trans (by dsimp [a_cl]; linarith [s.aMax_pos])
      rw [s.C_a_formula d a hd_drop ha_max, s.C0_eq d]
      dsimp only [Q1, denC, den2, den1]
      rw [hclD_eq d hd_cl, hclA_eq a ha_le, s.C0_eq d]
      dsimp only [d]
      rw [mul_pow]
      have hden_ne : (1 + a * s.A0 (lam * v)) ^ 2 - 2 * a ^ 2 * (lam * v) * ((lam * v) ^ order * s.C0Red (lam * v)) ^ 2 ≠ 0 := by
        have := (s.denom_pos d a hd_drop ha_max).2; rw [s.C0_eq d] at this; dsimp only [d] at this; linarith
      field_simp [(pow_pos hlam order).ne', hden_ne]
    have hE_eq (w : ℝ) (hw : w ∈ uIcc (-1 : ℝ) 1) :
        s.E_a_derivD (d * w ^ 2) d a =
        lam ^ P.mBeta * (∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
            GA (lam * v * (1 + u * (w ^ 2 - 1)))) +
        a * (∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a))
            (lam * v * (1 + u * (w ^ 2 - 1)))) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
      have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
      have harg_cl (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : |d + u * (d * w ^ 2 - d)| < d_cl := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hlin : d + u * (d * w ^ 2 - d) = d * (1 - u * (1 - w ^ 2)) := by ring
        rw [hlin, abs_of_nonneg (mul_nonneg (mul_nonneg hlam.le hv.1) (by nlinarith [hu.1, hu.2, hw2]))]
        have hle : d * (1 - u * (1 - w ^ 2)) ≤ d := mul_le_of_le_one_right (mul_nonneg hlam.le hv.1) (by nlinarith [hu.1, hw2])
        have hlt : d < d_cl := by
          have h1 : lam * v ≤ lam * uMax := mul_le_mul_of_nonneg_left hv.2 hlam.le
          have h2 : lam * uMax < d_cl / 2 := by
            have := (lt_div_iff₀ (show 0 < 2 * uMax by positivity)).mp hlam_d.2; linarith
          linarith
        exact hle.trans_lt hlt
      rw [s.E_a_derivD_integral]
      have hdd_eq (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
          deriv (deriv (fun t => s.A_a t a)) (d + u * (d * w ^ 2 - d)) =
          deriv (deriv s.A0) (d + u * (d * w ^ 2 - d)) + a * deriv (deriv (fun t => R t a)) (d + u * (d * w ^ 2 - d)) := by
        have heq_t : (fun t => s.A_a t a) =ᶠ[𝓝 (d + u * (d * w ^ 2 - d))] fun t => s.A0 t + a * R t a :=
          (continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds (harg_cl u hu))).mono fun t ht =>
            hR_eq t a ht.le ha_le
        rw [heq_t.deriv.deriv_eq]
        have h1 : deriv (fun t => s.A0 t + a * R t a) = fun t => deriv s.A0 t + a * deriv (fun x => R x a) t :=
          funext fun t => ((s.A0_cd.differentiable (by simp) t).hasDerivAt.add
            (((hR_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
              (by dsimp [N]; exact_mod_cast (by omega : 2 * order + 12 ≠ 0)) t).hasDerivAt.const_mul a)).deriv
        rw [h1]
        have hdA1 : DifferentiableAt ℝ (deriv s.A0) (d + u * (d * w ^ 2 - d)) :=
          (contDiffAt_deriv_nat (n := 1) (s.A0_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * order + 12)) |>.contDiffAt)).differentiableAt one_ne_zero
        have hdR1 : DifferentiableAt ℝ (deriv (fun x => R x a)) (d + u * (d * w ^ 2 - d)) :=
          (contDiffAt_deriv_nat (n := 1) ((hR_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
            (by dsimp [N]; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : 1 + 1 ≤ 2 * order + 12))) |>.contDiffAt)).differentiableAt one_ne_zero
        exact (hdA1.hasDerivAt.add (hdR1.hasDerivAt.const_mul a)).deriv
      have hi1 : IntervalIntegrable (fun u => (1 - u) * deriv (deriv s.A0) (d + u * (d * w ^ 2 - d))) volume 0 1 :=
        Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul
          ((hA0_dd_cd.continuous).comp (by fun_prop))) 0 1
      have hi2 : IntervalIntegrable (fun u => (1 - u) * (a * deriv (deriv (fun t => R t a)) (d + u * (d * w ^ 2 - d)))) volume 0 1 :=
        Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul
          (continuous_const.mul ((hR_dd_cd.continuous.comp ((continuous_id).prodMk continuous_const)).comp (by fun_prop)))) 0 1
      rw [intervalIntegral.integral_congr fun u hu => by rw [hdd_eq u hu, mul_add],
        intervalIntegral.integral_add hi1 hi2]
      have h1' : (∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv s.A0) (d + u * (d * w ^ 2 - d))) =
          lam ^ P.mBeta * ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
            GA (lam * v * (1 + u * (w ^ 2 - 1))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hGA_fac (d + u * (d * w ^ 2 - d)), show d + u * (d * w ^ 2 - d) = lam * (v * (1 + u * (w ^ 2 - 1))) by
          dsimp [d]; ring, mul_pow, show lam * (v * (1 + u * (w ^ 2 - 1))) = lam * v * (1 + u * (w ^ 2 - 1)) by ring]
        ring
      have h2' : (∫ u in (0 : ℝ)..1, (1 - u) * (a * deriv (deriv (fun t => R t a)) (d + u * (d * w ^ 2 - d)))) =
          a * ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a)) (lam * v * (1 + u * (w ^ 2 - 1))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [show d + u * (d * w ^ 2 - d) = lam * v * (1 + u * (w ^ 2 - 1)) by dsimp [d]; ring]; ring
      rw [h1', h2']
    dsimp only [Q0, FoldSplit.J0_fn]
    rw [add_div, hC_eq, add_assoc]
    congr 1
    have hfi : IntervalIntegrable (fun w =>
        (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
        (lam ^ P.mBeta * ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
          GA (lam * v * (1 + u * (w ^ 2 - 1))))) volume (-1) 1 := by
      have hc1 : Continuous (fun w : ℝ => a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) :=
        (continuous_const.mul (s.E1_cd.continuous.comp (by fun_prop))).add (s.E2_cd.continuous.comp (by fun_prop))
      have hc2 : Continuous (fun w : ℝ => ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
          GA (lam * v * (1 + u * (w ^ 2 - 1)))) :=
        ((contDiff_const.sub contDiff_snd).mul
          ((contDiff_const.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const)))).pow P.mBeta) |>.mul
          (hGA_cd.comp (contDiff_const.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const))))) :
          ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun x : ℝ × ℝ => _)).parametric_intervalIntegral.continuous
      exact (hc1.mul (continuous_const.mul hc2)).intervalIntegrable (-1) 1
    have hfi2 : IntervalIntegrable (fun w =>
        (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
        (a * ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a))
          (lam * v * (1 + u * (w ^ 2 - 1))))) volume (-1) 1 := by
      have hc1 : Continuous (fun w : ℝ => a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) :=
        (continuous_const.mul (s.E1_cd.continuous.comp (by fun_prop))).add (s.E2_cd.continuous.comp (by fun_prop))
      have hc2 : Continuous (fun w : ℝ => ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a))
          (lam * v * (1 + u * (w ^ 2 - 1)))) :=
        ((contDiff_const.sub contDiff_snd).mul
          (hR_dd_cd.comp ((contDiff_const.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const)))).prodMk contDiff_const)) :
          ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun x : ℝ × ℝ => _)).parametric_intervalIntegral.continuous
      exact (hc1.mul (continuous_const.mul hc2)).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_congr fun w hw => by rw [hE_eq w hw, mul_add],
      intervalIntegral.integral_add hfi hfi2]
    have hp1 : (∫ w in (-1 : ℝ)..1, (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
        (lam ^ P.mBeta * ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
          GA (lam * v * (1 + u * (w ^ 2 - 1))))) =
        lam ^ P.mBeta * ∫ w in (-1 : ℝ)..1, (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
            GA (lam * v * (1 + u * (w ^ 2 - 1))) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun w _ => by ring
    have hp2 : (∫ w in (-1 : ℝ)..1, (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
        (a * ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a))
          (lam * v * (1 + u * (w ^ 2 - 1))))) =
        a * ∫ w in (-1 : ℝ)..1, (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t a))
            (lam * v * (1 + u * (w ^ 2 - 1))) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun w _ => by ring
    rw [hp1, hp2]; dsimp only [Q2, Q3, eps, a]; rw [haBar_eq (lam ^ q)]
    have hpow_m : lam ^ q * lam ^ P.mBeta = lam ^ order := by rw [← pow_add, add_comm, hm_add_q]
    have hpow_a : lam ^ q * ((lam ^ q) ^ P.pGamma * aTilde (lam ^ q)) = lam ^ order * aTilde (lam ^ q) := by
      rw [← pow_mul, ← mul_assoc, ← pow_add, show q + q * P.pGamma = (P.pGamma + 1) * q by ring, ← hn_eq]
    field_simp [(pow_pos hlam order).ne']
    have hpow_a' : lam ^ q * (lam ^ q) ^ P.pGamma = lam ^ order := by
      rw [← pow_mul, ← pow_add, show q + q * P.pGamma = (P.pGamma + 1) * q by ring, ← hn_eq]
    dsimp only [d]
    set I2 := ∫ w in (-1 : ℝ)..1,
      ((lam ^ q) ^ P.pGamma * aTilde (lam ^ q) * s.E1 (lam * v * w ^ 2) + s.E2 (lam * v * w ^ 2)) *
      ∫ u in (0 : ℝ)..1, (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
        GA (lam * v * (1 + u * (w ^ 2 - 1)))
    set I3 := ∫ w in (-1 : ℝ)..1,
      ((lam ^ q) ^ P.pGamma * aTilde (lam ^ q) * s.E1 (lam * v * w ^ 2) + s.E2 (lam * v * w ^ 2)) *
      ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => R t ((lam ^ q) ^ P.pGamma * aTilde (lam ^ q))))
        (lam * v * (1 + u * (w ^ 2 - 1)))
    symm
    calc lam ^ q * (lam ^ P.mBeta * I2 + (lam ^ q) ^ P.pGamma * aTilde (lam ^ q) * I3)
        = (lam ^ q * lam ^ P.mBeta) * I2 + (lam ^ q * (lam ^ q) ^ P.pGamma) * (aTilde (lam ^ q) * I3) := by ring
      _ = (I2 + aTilde (lam ^ q) * I3) * lam ^ order := by rw [hpow_m, hpow_a']; ring
  -- Evaluate `Q0 (0, v) = e.poly v` directly by algebra!
  have hQ0_0 (v : ℝ) : Q0 0 v = e.poly v := by
    have hA0_0 : s.A0 0 = 1 := s.A0_zero
    have haB0 : aBar (0 ^ q) = 0 := by rw [zero_pow (by omega), haBar_eq, zero_pow (by omega), zero_mul]
    have hq1_0 : Q1 0 v = coeff * v ^ order := by
      dsimp only [Q1, denC, den2, den1]; rw [zero_mul, haB0, hclD_eq 0 (by simpa using hd_pos.le),
        hclA_eq 0 (by simpa using ha_pos.le), s.C0Red_zero]
      simp [mul_comm]
    have hq2_0 : Q2 0 v = P.betaCoeff * v ^ P.mBeta := by
      dsimp only [Q2]; rw [haB0]
      simp only [zero_mul, zero_add, s.E2_zero, one_mul, hGA_0]
      have hjB : P.jBeta = P.mBeta + 2 := by
        have := P.mBeta_eq; rw [ite_eq_left hB] at this; have := (P.jBeta_spec hB).1; omega
      have hfac : iteratedDeriv P.mBeta (deriv (deriv s.A0)) 0 / (P.mBeta.factorial : ℝ) =
          s.A_coeff P.jBeta * ((P.mBeta + 2) * (P.mBeta + 1)) := by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ← hjB]
        unfold FoldSplit.A_coeff
        rw [hjB, Nat.factorial_succ, Nat.factorial_succ]; push_cast
        have hf : (P.mBeta.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp [hf]; ring
      have hcoeff_eq : P.betaCoeff = s.A_coeff P.jBeta * evenHarmonic P.jBeta := by
        have hB' : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 := hB
        dsimp only [P, FoldSplit.periodPoly]; rw [ite_eq_left hB']
      rw [hfac, hcoeff_eq, hjB]
      have hlin : (∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta) =
          v ^ P.mBeta * ∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
            (1 - u) * (1 - u + u * w ^ 2) ^ P.mBeta := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [mul_pow, show 1 + u * (w ^ 2 - 1) = 1 - u + u * w ^ 2 by ring]; ring
      have hpull : (∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          (1 - u) * (v * (1 + u * (w ^ 2 - 1))) ^ P.mBeta *
            (s.A_coeff (P.mBeta + 2) * ((P.mBeta + 2) * (P.mBeta + 1)))) =
          (s.A_coeff (P.mBeta + 2) * ((P.mBeta + 2) * (P.mBeta + 1))) *
            (v ^ P.mBeta * ∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
              (1 - u) * (1 - u + u * w ^ 2) ^ P.mBeta) := by
        rw [← hlin, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      have heh : (∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          (1 - u) * (1 - u + u * w ^ 2) ^ P.mBeta) =
          2 * evenHarmonic (P.mBeta + 2) / (((P.mBeta : ℝ) + 2) * ((P.mBeta : ℝ) + 1)) := by
        have h := evenHarmonic_integral P.mBeta
        have hcongr : (∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
            (1 - u) * (1 - u + u * w ^ 2) ^ P.mBeta) =
            ∫ w in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1,
              (1 - u) * (1 + u * (w ^ 2 - 1)) ^ P.mBeta := by
          refine intervalIntegral.integral_congr fun w _ => intervalIntegral.integral_congr fun u _ => ?_
          congr 2; ring
        rw [hcongr]
        have hden : ((P.mBeta : ℝ) + 2) * ((P.mBeta : ℝ) + 1) ≠ 0 := by positivity
        rw [eq_div_iff hden]; linarith
      rw [hpull, heh]
      have hden : ((P.mBeta : ℝ) + 2) * ((P.mBeta : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
    have hq3_0 : Q3 0 v = P.gammaCoeff := by
      dsimp only [Q3]; rw [zero_pow (by omega), haBar_eq, zero_pow (by omega), zero_mul, haTilde_0]
      simp only [zero_mul, zero_add, s.E2_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hR0_dd : deriv (deriv (fun t => R t 0)) 0 = -2 * s.A_coeff 1 ^ 2 := by
        have hR0_eq : (fun D => R D 0) =ᶠ[𝓝 (0 : ℝ)] fun D => -s.A0 D ^ 2 - 2 * D * s.C0 D ^ 2 := by
          filter_upwards [Icc_mem_nhds (neg_neg_of_pos hd_pos) hd_pos] with D hD
          dsimp only [R, den1, den2]; rw [hclD_eq D (abs_le.mpr hD), hclA_eq 0 (by simpa using ha_pos.le)]; ring
        rw [hR0_eq.deriv.deriv_eq]
        have hA0_dd : deriv (deriv (fun t => -s.A0 t ^ 2)) 0 = -2 * s.A_coeff 1 ^ 2 := by
          have h1 : deriv (fun t => -s.A0 t ^ 2) = fun D => -2 * s.A0 D * deriv s.A0 D := funext fun D =>
            (((s.A0_cd.differentiable (by simp) D).hasDerivAt.pow 2).neg).congr_deriv (by ring) |>.deriv
          rw [h1]
          have hd1 := ((s.A0_cd.differentiable (by simp) 0).hasDerivAt).const_mul (-2)
          have hd2 := ((contDiffAt_deriv_nat (n := 1)
            (s.A0_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * order + 12)) |>.contDiffAt (x := 0))).differentiableAt one_ne_zero).hasDerivAt
          have hdd_z : deriv (deriv s.A0) 0 = 0 := by simpa only [iteratedDeriv_zero] using ha_zero_lt 0 (by omega)
          have hprod : deriv (fun D => -2 * s.A0 D * deriv s.A0 D) 0 =
              -2 * deriv s.A0 0 * deriv s.A0 0 + (-2 * s.A0 0) * deriv (deriv s.A0) 0 := (hd1.mul hd2).deriv
          rw [hprod, hdd_z, show s.A_coeff 1 = deriv s.A0 0 by simp [FoldSplit.A_coeff, iteratedDeriv_one]]
          ring
        have hC0_dd : deriv (deriv (fun t => -2 * t * s.C0 t ^ 2)) 0 = 0 := by
          have h_eq : (fun t => -2 * t * s.C0 t ^ 2) = fun t => t ^ (2 * order + 1) * (-2 * s.C0Red t ^ 2) := by
            funext t; rw [s.C0_eq t]; ring
          rw [h_eq]
          have hd1 : Differentiable ℝ (fun t => -2 * s.C0Red t ^ 2) :=
            (contDiff_const.mul (s.C0Red_cd.pow 2)).differentiable (by simp)
          have h1_eq : deriv (fun t => t ^ (2 * order + 1) * (-2 * s.C0Red t ^ 2)) =
              fun t => ((2 * order + 1 : ℕ) : ℝ) * t ^ (2 * order) * (-2 * s.C0Red t ^ 2) +
                t ^ (2 * order + 1) * deriv (fun x => -2 * s.C0Red x ^ 2) t := funext fun t =>
            (((hasDerivAt_id' t).pow (2 * order + 1)).mul (hd1 t).hasDerivAt).congr_deriv (by
              simp only [Nat.add_sub_cancel, Pi.pow_apply]; ring) |>.deriv
          rw [h1_eq]
          have hp1 : HasDerivAt (fun t : ℝ => ((2 * order + 1 : ℕ) : ℝ) * t ^ (2 * order) * (-2 * s.C0Red t ^ 2)) 0 0 := by
            have hpow_d := ((hasDerivAt_id' (0 : ℝ)).pow (2 * order)).const_mul ((2 * order + 1 : ℕ) : ℝ)
            have hd := hpow_d.mul (hd1 0).hasDerivAt
            refine hd.congr_deriv ?_
            simp only [Pi.pow_apply, zero_pow (by omega : 2 * order ≠ 0), zero_pow (by omega : 2 * order - 1 ≠ 0)]; ring
          have hred_d : DifferentiableAt ℝ (deriv (fun x => -2 * s.C0Red x ^ 2)) 0 :=
            (contDiffAt_deriv_nat (n := 1) (((contDiff_const.mul (s.C0Red_cd.pow 2)).of_le
              (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : 2 ≤ order + 12)))) |>.contDiffAt)).differentiableAt one_ne_zero
          have hp2 : HasDerivAt (fun t : ℝ => t ^ (2 * order + 1) * deriv (fun x => -2 * s.C0Red x ^ 2) t) 0 0 := by
            have hd := ((hasDerivAt_id' (0 : ℝ)).pow (2 * order + 1)).mul hred_d.hasDerivAt
            refine hd.congr_deriv ?_
            simp only [Pi.pow_apply, Nat.add_sub_cancel, zero_pow (by omega : 2 * order + 1 ≠ 0), zero_pow (by omega : 2 * order ≠ 0)]; ring
          exact (hp1.add hp2).congr_deriv (by ring) |>.deriv
        have h1 : deriv (fun D => -s.A0 D ^ 2 - 2 * D * s.C0 D ^ 2) =
            fun D => deriv (fun t => -s.A0 t ^ 2) D + deriv (fun t => -2 * t * s.C0 t ^ 2) D := funext fun D => by
          rw [show (fun t => -s.A0 t ^ 2 - 2 * t * s.C0 t ^ 2) = fun t => -s.A0 t ^ 2 + (-2 * t * s.C0 t ^ 2) by funext t; ring]
          exact (((s.A0_cd.pow 2).neg).differentiable (by simp) D |>.hasDerivAt.add
            (((contDiff_const.mul contDiff_id).mul (s.C0_cd.pow 2)).differentiable (by simp) D |>.hasDerivAt)).deriv
        rw [h1]
        have ha1 := (contDiffAt_deriv_nat (n := 1) (((s.A0_cd.pow 2).neg).of_le
          (by exact_mod_cast (by omega : 2 ≤ 2 * order + 12)) |>.contDiffAt (x := 0))).differentiableAt one_ne_zero
        have hbc_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) (fun t : ℝ => -2 * t * s.C0 t ^ 2) :=
          ((contDiff_const (c := (-2 : ℝ))).mul contDiff_id).mul (s.C0_cd.pow 2)
        have hb1 : DifferentiableAt ℝ (deriv (fun t : ℝ => -2 * t * s.C0 t ^ 2)) 0 :=
          (contDiffAt_deriv_nat (n := 1) (hbc_cd.of_le
            (by exact_mod_cast (by omega : 2 ≤ 2 * order + 12)) |>.contDiffAt (x := 0))).differentiableAt one_ne_zero
        have hsum_d : deriv (fun D => deriv (fun t => -s.A0 t ^ 2) D + deriv (fun t => -2 * t * s.C0 t ^ 2) D) 0 =
            deriv (deriv (fun t => -s.A0 t ^ 2)) 0 + deriv (deriv (fun t => -2 * t * s.C0 t ^ 2)) 0 :=
          (ha1.hasDerivAt.add hb1.hasDerivAt).deriv
        rw [hsum_d, hA0_dd, hC0_dd, add_zero]
      have hiu : (∫ u in (0 : ℝ)..1, (1 - u)) = 1 / 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u - u ^ 2 / 2)]
        · norm_num
        · intro u _; exact ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).congr_deriv (by ring)
        · exact Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [hR0_dd, intervalIntegral.integral_mul_const, hiu, s.periodPoly_gammaCoeff_eq terms hG]
      change (1 / 2) * Central.convolution terms (P.pGamma - 1) 0 * ((1 - -1) * (1 / 2 * (-2 * s.A_coeff 1 ^ 2))) =
        -s.A_coeff 1 ^ 2 * Central.convolution terms (P.pGamma - 1) 0; ring
    dsimp only [Q0]; rw [hq1_0, hq2_0, hq3_0]
    unfold NewtonEdge.poly; simp only [he1, he2, he3, ↓reduceIte]; rfl
  refine ⟨Q0, hQ0_cd, hQ0_eq, fun v _ => hQ0_0 v, ?_⟩
  rw [hQ0_0 0]; unfold NewtonEdge.poly; simp only [he1, he2, he3, ↓reduceIte,
    zero_pow (by omega : order ≠ 0), mul_zero, zero_add]
  have hm_ne_0 : (s.periodPoly terms).mBeta ≠ 0 := by
    change P.mBeta ≠ 0; omega
  dsimp only [P]; rw [zero_pow hm_ne_0, mul_zero, zero_add]

private theorem foldSplit_J0_lip {fast slow : ℝ → ℝ} {fold height coeff : ℝ} {order : ℕ}
    (s : FoldSplit fast slow fold height order coeff) :
    ∃ M > 0, ∀ d ∈ Icc 0 (s.dDrop / 2), ∀ a1 a2, |a1| ≤ s.aMax / 2 → |a2| ≤ s.aMax / 2 →
      ∀ eps ∈ Icc (0 : ℝ) 1, |s.J0_fn d a1 eps - s.J0_fn d a2 eps| ≤ M * |a1 - a2| := by
  have hC_da : ContDiff ℝ 1 (fun p : Plane => deriv (fun a => s.C_a p.1 a) p.2) := by
    have h1 : ContDiff ℝ ((2 * order + 11 : ℕ) + 1 : WithTop ℕ∞) (fun p : Plane => s.C_a p.1 p.2) := by
      exact_mod_cast s.C_a_cd
    have heq : (fun p : Plane => deriv (fun a => s.C_a p.1 a) p.2) =
        fun p : Plane => fderiv ℝ (fun q : Plane => s.C_a q.1 q.2) p (0, 1) := by
      funext ⟨D, a⟩
      exact ((h1.differentiable (by simp) (D, a)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_const a D).prodMk (hasDerivAt_id' a))).deriv
    rw [heq]; exact ((h1.fderiv_right le_rfl).clm_apply contDiff_const).of_le
      (by exact_mod_cast (by omega : 1 ≤ 2 * order + 11))
  have hE_cd : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => s.E_a_derivD p.1.1 p.1.2 p.2) :=
    s.E_a_derivD_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * order + 10))
  have hcomp_I : IsCompact (Icc (0 : ℝ) (s.dDrop / 2) ×ˢ Icc (-(s.aMax / 2)) (s.aMax / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hcomp_I.exists_bound_of_continuousOn hC_da.continuous.continuousOn
  have hcomp_E : IsCompact ((Icc (0 : ℝ) (s.dDrop / 2) ×ˢ Icc (0 : ℝ) (s.dDrop / 2)) ×ˢ
      Icc (-(s.aMax / 2)) (s.aMax / 2)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hE_da : Continuous (fun p : (ℝ × ℝ) × ℝ => deriv (fun a => s.E_a_derivD p.1.1 p.1.2 a) p.2) := by
    have h1 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) (fun p : (ℝ × ℝ) × ℝ => s.E_a_derivD p.1.1 p.1.2 p.2) := by
      norm_num; exact hE_cd
    have heq : (fun p : (ℝ × ℝ) × ℝ => deriv (fun a => s.E_a_derivD p.1.1 p.1.2 a) p.2) =
        fun p => fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => s.E_a_derivD q.1.1 q.1.2 q.2) p ((0, 0), 1) := by
      funext ⟨⟨U, D⟩, a⟩
      exact ((h1.differentiable (by simp) ((U, D), a)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_const a (U, D)).prodMk (hasDerivAt_id' a))).deriv
    rw [heq]; exact ((h1.fderiv_right le_rfl).clm_apply contDiff_const).continuous
  obtain ⟨M2, hM2⟩ := hcomp_E.exists_bound_of_continuousOn hE_da.continuousOn
  obtain ⟨M3, hM3⟩ := hcomp_E.exists_bound_of_continuousOn hE_cd.continuous.continuousOn
  obtain ⟨ME1, hME1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s.E1_cd.continuous.continuousOn (s := Icc 0 (s.dDrop / 2)))
  obtain ⟨ME2, hME2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s.E2_cd.continuous.continuousOn (s := Icc 0 (s.dDrop / 2)))
  let M : ℝ := max M1 0 + max ME1 0 * max M3 0 +
    (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0 + 1
  have hM_pos : 0 < M := by
    have hB0 : 0 ≤ s.aMax / 2 * max ME1 0 + max ME2 0 := by
      nlinarith [s.aMax_pos, le_max_right ME1 0, le_max_right ME2 0]
    dsimp only [M]
    nlinarith [le_max_right M1 0, mul_nonneg (le_max_right ME1 0) (le_max_right M3 0),
      mul_nonneg hB0 (le_max_right M2 0)]
  refine ⟨M, hM_pos, fun d hd a1 a2 ha1 ha2 eps heps => ?_⟩
  have hlip_C : |s.C_a d a1 - s.C_a d a2| ≤ max M1 0 * |a1 - a2| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-(s.aMax / 2)) (s.aMax / 2))
      (f := fun a => s.C_a d a) (C := max M1 0)
      (fun a _ => (s.C_a_cd.comp (contDiff_const (c := d) |>.prodMk contDiff_id)).differentiable (by simp) a)
      (fun a ha => (hM1 (d, a) ⟨hd, ha⟩).trans (le_max_left _ _))
      (convex_Icc _ _) (abs_le.mp ha2) (abs_le.mp ha1)
    simpa only [Real.norm_eq_abs] using hmv
  have hcont_w (a : ℝ) : Continuous (fun w : ℝ =>
      (a * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a) := by
    have hdw : Continuous (fun w : ℝ => d * w ^ 2) := continuous_const.mul (continuous_pow 2)
    exact ((continuous_const.mul (s.E1_cd.continuous.comp hdw)).add (s.E2_cd.continuous.comp hdw)).mul
      (hE_cd.continuous.comp ((hdw.prodMk continuous_const).prodMk continuous_const))
  have hlip_int : |∫ w in (-1 : ℝ)..1,
      ((a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
       (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2)| ≤
      2 * (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2| := by
    have hpt (w : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1) :
        |(a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
         (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2| ≤
        (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2| := by
      have hw2 : d * w ^ 2 ∈ Icc 0 (s.dDrop / 2) :=
        ⟨mul_nonneg hd.1 (sq_nonneg _), (mul_le_of_le_one_right hd.1 (by nlinarith [hw.1, hw.2])).trans hd.2⟩
      have h1 : |s.E1 (d * w ^ 2)| ≤ max ME1 0 := (Real.norm_eq_abs _ ▸ hME1 _ hw2).trans (le_max_left _ _)
      have h2 : |s.E2 (d * w ^ 2)| ≤ max ME2 0 := (Real.norm_eq_abs _ ▸ hME2 _ hw2).trans (le_max_left _ _)
      have h3 : |s.E_a_derivD (d * w ^ 2) d a1| ≤ max M3 0 :=
        (Real.norm_eq_abs _ ▸ hM3 ((d * w ^ 2, d), a1) ⟨⟨hw2, hd⟩, abs_le.mp ha1⟩).trans (le_max_left _ _)
      have h4 : |s.E_a_derivD (d * w ^ 2) d a1 - s.E_a_derivD (d * w ^ 2) d a2| ≤ max M2 0 * |a1 - a2| := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-(s.aMax / 2)) (s.aMax / 2))
          (f := fun a => s.E_a_derivD (d * w ^ 2) d a) (C := max M2 0)
          (fun a _ => (hE_cd.comp (contDiff_const (c := (d * w ^ 2, d)) |>.prodMk contDiff_id)).differentiable (by simp) a)
          (fun a ha => (hM2 ((d * w ^ 2, d), a) ⟨⟨hw2, hd⟩, ha⟩).trans (le_max_left _ _))
          (convex_Icc _ _) (abs_le.mp ha2) (abs_le.mp ha1)
        simpa only [Real.norm_eq_abs] using hmv
      have hrew : (a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
          (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2 =
          (a1 - a2) * s.E1 (d * w ^ 2) * s.E_a_derivD (d * w ^ 2) d a1 +
          (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
            (s.E_a_derivD (d * w ^ 2) d a1 - s.E_a_derivD (d * w ^ 2) d a2) := by ring
      rw [hrew]
      have htri := abs_add_le
        ((a1 - a2) * s.E1 (d * w ^ 2) * s.E_a_derivD (d * w ^ 2) d a1)
        ((a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
          (s.E_a_derivD (d * w ^ 2) d a1 - s.E_a_derivD (d * w ^ 2) d a2))
      have hA : |(a1 - a2) * s.E1 (d * w ^ 2) * s.E_a_derivD (d * w ^ 2) d a1| ≤
          max ME1 0 * max M3 0 * |a1 - a2| := by
        rw [abs_mul, abs_mul]
        calc |a1 - a2| * |s.E1 (d * w ^ 2)| * |s.E_a_derivD (d * w ^ 2) d a1|
            = |s.E1 (d * w ^ 2)| * |s.E_a_derivD (d * w ^ 2) d a1| * |a1 - a2| := by ring
          _ ≤ (max ME1 0 * max M3 0) * |a1 - a2| :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (abs_nonneg _) (le_max_right ME1 0)) (abs_nonneg _)
      have hB' : |a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)| ≤ s.aMax / 2 * max ME1 0 + max ME2 0 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ h2)
        rw [abs_mul]; exact mul_le_mul ha2 h1 (abs_nonneg _) (by linarith [s.aMax_pos])
      have hB_nn : 0 ≤ s.aMax / 2 * max ME1 0 + max ME2 0 :=
        add_nonneg (mul_nonneg (half_pos s.aMax_pos).le (le_max_right ME1 0)) (le_max_right ME2 0)
      have hC'' : |(a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) *
          (s.E_a_derivD (d * w ^ 2) d a1 - s.E_a_derivD (d * w ^ 2) d a2)| ≤
          (s.aMax / 2 * max ME1 0 + max ME2 0) * (max M2 0 * |a1 - a2|) := by
        rw [abs_mul]; exact mul_le_mul hB' h4 (abs_nonneg _) hB_nn
      linarith [htri, hA, hC'']
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (f := fun w => (a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
        (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2)
    have hmono : (∫ w in (-1 : ℝ)..1,
        |(a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
         (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2|) ≤
        ∫ _ in (-1 : ℝ)..1, (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2| :=
      intervalIntegral.integral_mono_on (by norm_num)
        (((hcont_w a1).sub (hcont_w a2)).abs.intervalIntegrable (-1) 1)
        intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  unfold FoldSplit.J0_fn
  have hsub : s.C_a d a1 + eps / 2 * (∫ w in (-1 : ℝ)..1, (a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1) -
      (s.C_a d a2 + eps / 2 * (∫ w in (-1 : ℝ)..1, (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2)) =
      (s.C_a d a1 - s.C_a d a2) +
      (eps / 2) * ∫ w in (-1 : ℝ)..1,
        ((a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
         (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2) := by
    rw [intervalIntegral.integral_sub ((hcont_w a1).intervalIntegrable (-1) 1)
      ((hcont_w a2).intervalIntegrable (-1) 1)]
    ring
  rw [hsub]
  have htri := abs_add_le (s.C_a d a1 - s.C_a d a2)
    ((eps / 2) * ∫ w in (-1 : ℝ)..1,
      ((a1 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a1 -
       (a2 * s.E1 (d * w ^ 2) + s.E2 (d * w ^ 2)) * s.E_a_derivD (d * w ^ 2) d a2))
  rw [abs_mul, abs_of_nonneg (by linarith [heps.1] : 0 ≤ eps / 2)] at htri
  have heps_mul := mul_le_mul_of_nonneg_left hlip_int (by linarith [heps.1] : 0 ≤ eps / 2)
  have he1 : eps / 2 * (2 * (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2|) ≤
      (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2| := by
    have hB_nn : 0 ≤ s.aMax / 2 * max ME1 0 + max ME2 0 :=
      add_nonneg (mul_nonneg (half_pos s.aMax_pos).le (le_max_right ME1 0)) (le_max_right ME2 0)
    have hK_nn : 0 ≤ (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2| :=
      mul_nonneg (add_nonneg (mul_nonneg (le_max_right ME1 0) (le_max_right M3 0))
        (mul_nonneg hB_nn (le_max_right M2 0))) (abs_nonneg _)
    rw [show eps / 2 * (2 * (max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2|) =
      eps * ((max ME1 0 * max M3 0 + (s.aMax / 2 * max ME1 0 + max ME2 0) * max M2 0) * |a1 - a2|) by ring]
    exact mul_le_of_le_one_left hK_nn heps.2
  dsimp only [M]; linarith [hlip_C, abs_nonneg (a1 - a2)]

private theorem resonance_diff_at {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order q : ℕ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (P : PeriodPolyData order coeff)
    (_hcoeff_pos : 0 < coeff) (_hγ_pos : 0 < P.gammaCoeff)
    (Q0 : ℝ → ℝ → ℝ) (H0 : ℝ → ℝ → ℝ)
    (_hQ0_cd : ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => Q0 p.1 p.2))
    (hH0_eq_int : ∀ lam u, 0 < u → H0 lam u = -2 * √2 * ∫ v in (0 : ℝ)..u, √v * Q0 lam v)
    (hJ0_cont : ∀ eps' : ℝ, Continuous (fun p : Plane => s.J0_fn p.1 p.2 eps'))
    (sLog sHi : ℝ → ℝ) (uPlus r : ℝ)
    (_huPlus : 0 < uPlus) (_hr_pos : 0 < r) (hu1_pos : 0 < uPlus - r) (hu2_le : uPlus + r ≤ uPlus + 1)
    (eps δ lam : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) (hδ : 0 < δ) (hδ_eq : δ = cubeRoot eps)
    (hlam_p : 0 < lam) (hlam_q : lam ^ q = eps) (_hlam_n_eq : lam ^ order = eps ^ (P.pGamma + 1))
    (hdLog_p : 0 < δ ^ 2 * sLog eps) (hdLog_lt : δ ^ 2 * sLog eps < lam * (uPlus - r))
    (hsLp : 0 < sLog eps)
    (hd_upper : ∀ u ∈ Icc (uPlus - r) (uPlus + r), lam * u ≤ s.dDrop / 2)
    (hQ0_e : ∀ v ∈ Icc 0 (uPlus + 1),
      Q0 lam v = s.J0_fn (lam * v) (Central.partialBias terms order (lam ^ q)) (lam ^ q) / lam ^ order)
    (hsHi_eq : sHi eps = lam * (uPlus + r) / δ ^ 2)
    (hr_i : ∀ t ∈ Icc (sLog eps) (sHi eps), ContDiffAt ℝ 2 (Route.reducedAvg s route laps δ) t)
    (hprj_i : ∀ t ∈ Icc (sLog eps) (sHi eps), Projected route laps lower upper δ (δ ^ 3) t)
    (C_p K_V M_lip B_bias : ℝ) (hCp : 0 < C_p) (hMlip_pos : 0 < M_lip)
    (hp_i : ∀ t ∈ Icc (sLog eps) (sHi eps),
      |Route.reducedAvg s route laps δ t - s.J0_fn (δ ^ 2 * t) (biasAt laps δ t) (δ ^ 3)| ≤
        C_p * P.scaleV (δ ^ 2 * t) (δ ^ 3) * (√(δ ^ 2 * t) * tau t + tau t ^ 2))
    (hb_i : ∀ t ∈ Icc (sLog eps) (sHi eps),
      |biasAt laps δ t - Central.partialBias terms order (δ ^ 3)| ≤ B_bias * |(δ ^ 3) ^ (order + 1)|)
    (hV_le : ∀ d, 0 ≤ d → d ≤ lam * (uPlus + r) → P.scaleV d eps ≤ K_V * eps ^ (P.pGamma + 1))
    (hKV_nn : 0 ≤ K_V)
    (haB_s : |Central.partialBias terms order eps| ≤ s.aMax / 4)
    (hb_small : max B_bias 0 * eps ^ (order + 1) ≤ s.aMax / 4)
    (hlip : ∀ d ∈ Icc 0 (s.dDrop / 2), ∀ a1 a2, |a1| ≤ s.aMax / 2 → |a2| ≤ s.aMax / 2 →
      ∀ eps' ∈ Icc 0 1, |s.J0_fn d a1 eps' - s.J0_fn d a2 eps'| ≤ M_lip * |a1 - a2|)
    (hcorr_bd : |2 * √2 * (∫ d in (0 : ℝ)..(δ ^ 2 * sLog eps),
        √d * s.J0_fn d (Central.partialBias terms order eps) eps) -
      2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)| ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)))
    (hex_le : 5 * P.gammaCoeff * eps ^ (P.pGamma + 2) ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)))
    (hpr_le : 2 * √2 * C_p * K_V * eps ^ (P.pGamma + 1) *
        (2 * eps * √(lam * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps)) ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)))
    (hbi_le : 2 * √2 * M_lip * max B_bias 0 * eps ^ (order + 1) * (2 / 3) * (lam * (uPlus + r)) ^ (3 / 2 : ℝ) ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)))
    (hE_u : ∀ u ∈ Icc (uPlus - r) (uPlus + r),
      0 ≤ eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
          2 * √2 * ∫ d in (δ ^ 2 * sLog eps)..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2) ∧
      eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
          2 * √2 * ∫ d in (δ ^ 2 * sLog eps)..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2) ≤
        5 * P.gammaCoeff * eps ^ (P.pGamma + 2))
    (u : ℝ) (hu : u ∈ Icc (uPlus - r) (uPlus + r)) :
    |eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) -
      lam ^ ((order : ℝ) + 3 / 2) * H0 lam u -
      2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)| ≤
    (1 / 2) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
  let dLog := δ ^ 2 * sLog eps
  have hδ3 : δ ^ 3 = eps := by rw [hδ_eq, cubeRoot_cube heps]
  have hpw_dLog : dLog ^ (3 / 2 : ℝ) = eps * sLog eps ^ (3 / 2 : ℝ) := by
    dsimp only [dLog]
    rw [Real.mul_rpow (sq_nonneg _) hsLp.le, ← Real.rpow_natCast δ 2,
      ← Real.rpow_mul hδ.le, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hδ3]
  have hlam_n32 : lam ^ ((order : ℝ) + 3 / 2) = lam ^ order * lam ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_add hlam_p, Real.rpow_natCast]
  have hmem_s (d : ℝ) (hd : d ∈ Icc dLog (lam * u)) : d / δ ^ 2 ∈ Icc (sLog eps) (sHi eps) := by
    constructor
    · dsimp [dLog] at hd; rw [le_div_iff₀' (sq_pos_of_pos hδ)]; exact hd.1
    · rw [hsHi_eq]
      exact div_le_div_of_nonneg_right (hd.2.trans (mul_le_mul_of_nonneg_left hu.2 hlam_p.le)) (sq_nonneg _)
  have hE := hE_u u hu
  have hd_le : dLog ≤ lam * u := hdLog_lt.le.trans (mul_le_mul_of_nonneg_left hu.1 hlam_p.le)
  have hH0_rew : lam ^ ((order : ℝ) + 3 / 2) * H0 lam u =
      -2 * √2 * ∫ d in (0 : ℝ)..(lam * u), √d * s.J0_fn d (Central.partialBias terms order eps) eps := by
    rw [hH0_eq_int lam u (hu1_pos.trans_le hu.1), hlam_n32]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun d => √d * s.J0_fn d (Central.partialBias terms order eps) eps) (a := 0) (b := u) hlam_p.ne'
    simp only [smul_eq_mul, mul_zero] at hcomp
    have hcomp' : (∫ d in (0 : ℝ)..(lam * u), √d * s.J0_fn d (Central.partialBias terms order eps) eps) =
        lam * ∫ v in (0 : ℝ)..u, √(lam * v) * s.J0_fn (lam * v) (Central.partialBias terms order eps) eps := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hlam_p.ne', one_mul]
    rw [hcomp']
    have hcong : ∀ v ∈ uIcc (0 : ℝ) u,
        √(lam * v) * s.J0_fn (lam * v) (Central.partialBias terms order eps) eps =
        lam ^ (1 / 2 : ℝ) * lam ^ order * (√v * Q0 lam v) := fun v hv => by
      rw [uIcc_of_le (hu1_pos.trans_le hu.1).le] at hv
      have hq := hQ0_e v ⟨hv.1, hv.2.trans (hu.2.trans hu2_le)⟩
      rw [hlam_q] at hq
      rw [hq, Real.sqrt_mul hlam_p.le, Real.sqrt_eq_rpow lam]
      field_simp [(pow_pos hlam_p order).ne']
    rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_const_mul,
      show lam ^ (3 / 2 : ℝ) = lam * lam ^ (1 / 2 : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlam_p, Real.rpow_one]]
    ring
  have hi_R : IntervalIntegrable (fun d => √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) volume dLog (lam * u) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hd_le (Real.continuous_sqrt.continuousOn.mul ?_)
    intro d hd
    have hc_r : ContinuousAt (Route.reducedAvg s route laps δ) (d / δ ^ 2) := (hr_i _ (hmem_s d hd)).continuousAt
    have hc_d : ContinuousAt (fun x : ℝ => x / δ ^ 2) d := (continuous_id.div_const (δ ^ 2)).continuousAt
    exact (ContinuousAt.comp (g := Route.reducedAvg s route laps δ) (f := fun x : ℝ => x / δ ^ 2) (x := d)
      hc_r hc_d).continuousWithinAt
  have hi_J : IntervalIntegrable (fun d => √d * s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps) volume dLog (lam * u) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hd_le (Real.continuous_sqrt.continuousOn.mul ?_)
    intro d hd
    have hc_b : ContinuousAt (biasAt laps δ) (d / δ ^ 2) := (hprj_i _ (hmem_s d hd)).derivative.1.continuousAt
    have hc_d : ContinuousAt (fun x : ℝ => x / δ ^ 2) d := (continuous_id.div_const (δ ^ 2)).continuousAt
    have ha_c : ContinuousAt (fun x : ℝ => biasAt laps δ (x / δ ^ 2)) d :=
      ContinuousAt.comp (g := biasAt laps δ) (f := fun x : ℝ => x / δ ^ 2) (x := d) hc_b hc_d
    exact ((hJ0_cont eps).continuousAt.comp (continuousAt_id.prodMk ha_c)).continuousWithinAt
  have hi_Jb : IntervalIntegrable (fun d => √d * s.J0_fn d (Central.partialBias terms order eps) eps) volume dLog (lam * u) :=
    (Real.continuous_sqrt.mul ((hJ0_cont eps).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hi_Jb0 : IntervalIntegrable (fun d => √d * s.J0_fn d (Central.partialBias terms order eps) eps) volume 0 dLog :=
    (Real.continuous_sqrt.mul ((hJ0_cont eps).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have herr_prec : |2 * √2 * ∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
      s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)| ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2)]
    have hpt (d : ℝ) (hd : d ∈ Icc dLog (lam * u)) :
        |√d * (Route.reducedAvg s route laps δ (d / δ ^ 2) - s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)| ≤
        C_p * K_V * eps ^ (P.pGamma + 1) * (√d * (eps / d + eps ^ 2 / d ^ 3)) := by
      let td := d / δ ^ 2
      have hp0 := hp_i td (hmem_s d hd)
      rw [hδ3, show δ ^ 2 * td = d from mul_div_cancel₀ d (pow_ne_zero 2 hδ.ne')] at hp0
      have hdp : 0 < d := hdLog_p.trans_le hd.1
      have hV := hV_le d hdp.le (hd.2.trans (mul_le_mul_of_nonneg_left hu.2 hlam_p.le))
      have htau_eq : tau td = eps / d ^ (3 / 2 : ℝ) := by
        unfold tau; dsimp [td]
        have h1 : (d / δ ^ 2) ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / eps := by
          rw [Real.div_rpow hdp.le (sq_nonneg δ), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le,
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hδ3]
        have hdt : d / δ ^ 2 * √(d / δ ^ 2) = (d / δ ^ 2) ^ (3 / 2 : ℝ) := by
          calc d / δ ^ 2 * √(d / δ ^ 2)
              = (d / δ ^ 2) ^ (1 : ℝ) * (d / δ ^ 2) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
            _ = (d / δ ^ 2) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add (div_pos hdp (sq_pos_of_pos hδ)) 1 (1 / 2)).symm
            _ = (d / δ ^ 2) ^ (3 / 2 : ℝ) := by norm_num
        rw [hdt, h1, one_div_div]
      have hst : √d * tau td = eps / d := by
        rw [htau_eq, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add hdp, Real.rpow_one]; field_simp [hdp.ne', (Real.rpow_pos_of_pos hdp _).ne']
      have hst2 : tau td ^ 2 = eps ^ 2 / d ^ 3 := by
        rw [htau_eq, div_pow, ← Real.rpow_natCast (d ^ _), ← Real.rpow_mul hdp.le,
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show √d * tau td + tau td ^ 2 = eps / d + eps ^ 2 / d ^ 3 by rw [hst, hst2]] at hp0
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √d * |Route.reducedAvg s route laps δ td - s.J0_fn d (biasAt laps δ td) eps|
          ≤ √d * (C_p * P.scaleV d eps * (eps / d + eps ^ 2 / d ^ 3)) :=
            mul_le_mul_of_nonneg_left hp0 (Real.sqrt_nonneg _)
        _ ≤ √d * (C_p * (K_V * eps ^ (P.pGamma + 1)) * (eps / d + eps ^ 2 / d ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hV hCp.le) (by positivity)) (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hi_rhs : IntervalIntegrable (fun d => √d * (eps / d + eps ^ 2 / d ^ 3)) volume dLog (lam * u) :=
      ContinuousOn.intervalIntegrable_of_Icc hd_le (Real.continuous_sqrt.continuousOn.mul
        ((continuousOn_const.div continuousOn_id fun d (hd : d ∈ Icc dLog (lam * u)) => (hdLog_p.trans_le hd.1).ne').add
         (continuousOn_const.div (continuousOn_id.pow 3) fun d (hd : d ∈ Icc dLog (lam * u)) => pow_ne_zero 3 (hdLog_p.trans_le hd.1).ne')))
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hd_le
      (f := fun d => √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) - s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps))
    have hmono := intervalIntegral.integral_mono_on hd_le
      (((hi_R.sub hi_J).congr fun d _ => by ring).abs) (hi_rhs.const_mul _) hpt
    have heval : (∫ d in dLog..(lam * u), √d * (eps / d + eps ^ 2 / d ^ 3)) ≤
        2 * eps * √(lam * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps) := by
      have h1 : (∫ d in dLog..(lam * u), √d * (eps / d + eps ^ 2 / d ^ 3)) ≤
          2 * eps * √(lam * u) + (2 / 3) * eps ^ 2 / dLog ^ (3 / 2 : ℝ) := by
        have hI1 : (∫ t in dLog..(lam * u), eps * t ^ (-(1 / 2 : ℝ))) = 2 * eps * (√(lam * u) - √dLog) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 * eps * √t)]
          · ring
          · intro t ht; rw [uIcc_of_le hd_le] at ht; have htp : 0 < t := hdLog_p.trans_le ht.1
            exact ((Real.hasDerivAt_sqrt htp.ne').const_mul (2 * eps)).congr_deriv (by
              rw [Real.rpow_neg htp.le, ← Real.sqrt_eq_rpow]; ring)
          · exact ContinuousOn.intervalIntegrable_of_Icc hd_le (continuousOn_const.mul fun t (ht : t ∈ Icc dLog (lam * u)) =>
              (Real.continuousAt_rpow_const t _ (Or.inl (hdLog_p.trans_le ht.1).ne')).continuousWithinAt)
        have hI2 : (∫ t in dLog..(lam * u), eps ^ 2 * t ^ (-(5 / 2 : ℝ))) =
            (2 / 3) * eps ^ 2 * (dLog ^ (-(3 / 2 : ℝ)) - (lam * u) ^ (-(3 / 2 : ℝ))) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(2 / 3) * eps ^ 2 * t ^ (-(3 / 2 : ℝ)))]
          · ring
          · intro t ht; rw [uIcc_of_le hd_le] at ht; have htp : 0 < t := hdLog_p.trans_le ht.1
            exact ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl htp.ne')).const_mul (-(2 / 3) * eps ^ 2)).congr_deriv (by
              rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
          · exact ContinuousOn.intervalIntegrable_of_Icc hd_le (continuousOn_const.mul fun t (ht : t ∈ Icc dLog (lam * u)) =>
              (Real.continuousAt_rpow_const t _ (Or.inl (hdLog_p.trans_le ht.1).ne')).continuousWithinAt)
        have heq_in : ∀ t ∈ uIcc dLog (lam * u), √t * (eps / t + eps ^ 2 / t ^ 3) =
            eps * t ^ (-(1 / 2 : ℝ)) + eps ^ 2 * t ^ (-(5 / 2 : ℝ)) := fun t ht => by
          rw [uIcc_of_le hd_le] at ht; have htp : 0 < t := hdLog_p.trans_le ht.1
          rw [Real.sqrt_eq_rpow, mul_add, mul_div_assoc', mul_div_assoc']
          congr 1
          · rw [show t ^ (1 / 2 : ℝ) * eps / t = eps * (t ^ (1 / 2 : ℝ) / t ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
              ← Real.rpow_sub htp]; norm_num
          · rw [show t ^ (1 / 2 : ℝ) * eps ^ 2 / t ^ 3 = eps ^ 2 * (t ^ (1 / 2 : ℝ) / t ^ (3 : ℝ)) by
                rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
              ← Real.rpow_sub htp]; norm_num
        have hadd_i := intervalIntegral.integral_add (μ := volume)
          (f := fun t => eps * t ^ (-(1 / 2 : ℝ))) (g := fun t => eps ^ 2 * t ^ (-(5 / 2 : ℝ)))
          (ContinuousOn.intervalIntegrable_of_Icc hd_le (continuousOn_const.mul fun t (ht : t ∈ Icc dLog (lam * u)) =>
            (Real.continuousAt_rpow_const t _ (Or.inl (hdLog_p.trans_le ht.1).ne')).continuousWithinAt))
          (ContinuousOn.intervalIntegrable_of_Icc hd_le (continuousOn_const.mul fun t (ht : t ∈ Icc dLog (lam * u)) =>
            (Real.continuousAt_rpow_const t _ (Or.inl (hdLog_p.trans_le ht.1).ne')).continuousWithinAt))
        rw [intervalIntegral.integral_congr heq_in, hadd_i, hI1, hI2, Real.rpow_neg hdLog_p.le]
        have hsub_nn : 0 ≤ 2 * eps * √dLog + (2 / 3) * eps ^ 2 * (lam * u) ^ (-(3 / 2 : ℝ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) heps.le) (Real.sqrt_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (Real.rpow_nonneg (hdLog_p.le.trans hd_le) _))
        have hinv_eq : (2 / 3) * eps ^ 2 * (dLog ^ (3 / 2 : ℝ))⁻¹ = (2 / 3) * eps ^ 2 / dLog ^ (3 / 2 : ℝ) :=
          (div_eq_mul_inv _ _).symm
        linarith only [hsub_nn, hinv_eq]
      have h2 : √(lam * u) ≤ √(lam * (uPlus + r)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.2 hlam_p.le)
      have h3 : eps ^ 2 / dLog ^ (3 / 2 : ℝ) = kappa * eps / action (sLog eps) := by
        rw [hpw_dLog, action_power hsLp]; field_simp [heps.ne', kappa_pos.ne', (Real.rpow_pos_of_pos hsLp _).ne']
      have h3' : 2 / 3 * eps ^ 2 / dLog ^ (3 / 2 : ℝ) = 2 / 3 * kappa * eps / action (sLog eps) := by
        calc 2 / 3 * eps ^ 2 / dLog ^ (3 / 2 : ℝ)
            = 2 / 3 * (eps ^ 2 / dLog ^ (3 / 2 : ℝ)) := by ring
          _ = 2 / 3 * (kappa * eps / action (sLog eps)) := by rw [h3]
          _ = 2 / 3 * kappa * eps / action (sLog eps) := by ring
      have hmul_ep : 2 * eps * √(lam * u) ≤ 2 * eps * √(lam * (uPlus + r)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) heps.le)
      linarith only [h1, h3', hmul_ep]
    have hcp_nn : 0 ≤ C_p * K_V * eps ^ (P.pGamma + 1) :=
      mul_nonneg (mul_nonneg hCp.le hKV_nn) (pow_pos heps _).le
    have h2s_nn : 0 ≤ 2 * √2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
    calc 2 * √2 * |∫ d in dLog..(lam * u), _|
        ≤ 2 * √2 * (C_p * K_V * eps ^ (P.pGamma + 1) * ∫ d in dLog..(lam * u), √d * (eps / d + eps ^ 2 / d ^ 3)) :=
          mul_le_mul_of_nonneg_left (hnorm.trans (by rwa [intervalIntegral.integral_const_mul] at hmono)) h2s_nn
      _ ≤ 2 * √2 * (C_p * K_V * eps ^ (P.pGamma + 1) * (2 * eps * √(lam * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heval hcp_nn) h2s_nn
      _ = 2 * √2 * C_p * K_V * eps ^ (P.pGamma + 1) * (2 * eps * √(lam * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps)) := by ring
      _ ≤ (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := hpr_le
  have herr_bias : |2 * √2 * ∫ d in dLog..(lam * u), √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps -
      s.J0_fn d (Central.partialBias terms order eps) eps)| ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2)]
    have hpt (d : ℝ) (hd : d ∈ Icc dLog (lam * u)) :
        |√d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps - s.J0_fn d (Central.partialBias terms order eps) eps)| ≤
        M_lip * max B_bias 0 * eps ^ (order + 1) * √d := by
      let td := d / δ ^ 2
      have hb_td := hb_i td (hmem_s d hd)
      simp only [hδ3, abs_of_pos (pow_pos heps (order + 1))] at hb_td
      have ha_bd1 : |biasAt laps δ td| ≤ s.aMax / 2 := by
        have htri := abs_add_le (biasAt laps δ td - Central.partialBias terms order eps)
          (Central.partialBias terms order eps)
        have h1 : biasAt laps δ td = (biasAt laps δ td - Central.partialBias terms order eps) +
            Central.partialBias terms order eps := by ring
        have he_s : B_bias * eps ^ (order + 1) ≤ s.aMax / 4 :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos heps _).le).trans hb_small
        rw [h1]; linarith only [htri, hb_td, he_s, haB_s]
      have hlp := hlip d ⟨hdLog_p.le.trans hd.1, hd.2.trans (hd_upper u hu)⟩
        (biasAt laps δ td) (Central.partialBias terms order eps) ha_bd1 (by linarith only [haB_s, s.aMax_pos])
        eps ⟨heps.le, heps1⟩
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √d * |s.J0_fn d (biasAt laps δ td) eps - s.J0_fn d (Central.partialBias terms order eps) eps|
          ≤ √d * (M_lip * |biasAt laps δ td - Central.partialBias terms order eps|) :=
            mul_le_mul_of_nonneg_left hlp (Real.sqrt_nonneg _)
        _ ≤ √d * (M_lip * (max B_bias 0 * eps ^ (order + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hb_td.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos heps (order + 1)).le)) hMlip_pos.le)
              (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hd_le
      (f := fun d => √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps - s.J0_fn d (Central.partialBias terms order eps) eps))
    have hmono := intervalIntegral.integral_mono_on hd_le
      (((hi_J.sub hi_Jb).congr fun d _ => by ring).abs)
      ((Real.continuous_sqrt.intervalIntegrable _ _).const_mul _) hpt
    have hsq_u : (∫ d in dLog..(lam * u), √d) ≤ (2 / 3) * (lam * (uPlus + r)) ^ (3 / 2 : ℝ) := by
      have h1 : (∫ d in dLog..(lam * u), √d) = (2 / 3) * ((lam * u) ^ (3 / 2 : ℝ) - dLog ^ (3 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 / 3 * t ^ (3 / 2 : ℝ))]
        · ring
        · intro t ht; rw [uIcc_of_le hd_le] at ht
          exact ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (hdLog_p.trans_le ht.1).ne')).const_mul (2 / 3)).congr_deriv (by
            rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
        · exact Real.continuous_sqrt.intervalIntegrable _ _
      have h2 : (lam * u) ^ (3 / 2 : ℝ) ≤ (lam * (uPlus + r)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hlam_p.le (hu1_pos.le.trans hu.1))
          (mul_le_mul_of_nonneg_left hu.2 hlam_p.le) (by norm_num)
      have h3 : 0 ≤ dLog ^ (3 / 2 : ℝ) := Real.rpow_nonneg hdLog_p.le _
      linarith only [h1, h2, h3]
    have h2s_nn : 0 ≤ 2 * √2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
    have hmb_nn : 0 ≤ M_lip * max B_bias 0 * eps ^ (order + 1) :=
      mul_nonneg (mul_nonneg hMlip_pos.le (le_max_right B_bias 0)) (pow_pos heps _).le
    calc 2 * √2 * |∫ d in dLog..(lam * u), _|
        ≤ 2 * √2 * (M_lip * max B_bias 0 * eps ^ (order + 1) * ∫ d in dLog..(lam * u), √d) :=
          mul_le_mul_of_nonneg_left (hnorm.trans (by rwa [intervalIntegral.integral_const_mul] at hmono)) h2s_nn
      _ ≤ 2 * √2 * (M_lip * max B_bias 0 * eps ^ (order + 1) * ((2 / 3) * (lam * (uPlus + r)) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_u hmb_nn) h2s_nn
      _ = 2 * √2 * M_lip * max B_bias 0 * eps ^ (order + 1) * (2 / 3) * (lam * (uPlus + r)) ^ (3 / 2 : ℝ) := by ring
      _ ≤ (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := hbi_le
  have hs1 : (∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
      s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)) =
      (∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) -
      (∫ d in dLog..(lam * u), √d * s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps) := by
    rw [← intervalIntegral.integral_sub hi_R hi_J]
    exact intervalIntegral.integral_congr fun d _ => by ring
  have hs2 : (∫ d in dLog..(lam * u), √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps -
      s.J0_fn d (Central.partialBias terms order eps) eps)) =
      (∫ d in dLog..(lam * u), √d * s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps) -
      (∫ d in dLog..(lam * u), √d * s.J0_fn d (Central.partialBias terms order eps) eps) := by
    rw [← intervalIntegral.integral_sub hi_J hi_Jb]
    exact intervalIntegral.integral_congr fun d _ => by ring
  have hdecomp :
      eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) -
        lam ^ ((order : ℝ) + 3 / 2) * H0 lam u -
        2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) =
      (eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
        2 * √2 * ∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) -
      (2 * √2 * ∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
        s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)) -
      (2 * √2 * ∫ d in dLog..(lam * u), √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps -
        s.J0_fn d (Central.partialBias terms order eps) eps)) +
      (2 * √2 * (∫ d in (0 : ℝ)..dLog, √d * s.J0_fn d (Central.partialBias terms order eps) eps) -
        2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
    rw [hH0_rew, ← intervalIntegral.integral_add_adjacent_intervals hi_Jb0 hi_Jb, hs1, hs2]; ring
  rw [hdecomp]
  have hE_abs : |eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
      2 * √2 * ∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)| ≤
      (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
    rw [abs_of_nonneg hE.1]; exact hE.2.trans hex_le
  have htri1 := abs_add_le
    ((eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
        2 * √2 * ∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) -
      (2 * √2 * ∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
        s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)) -
      (2 * √2 * ∫ d in dLog..(lam * u), √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps -
        s.J0_fn d (Central.partialBias terms order eps) eps)))
    (2 * √2 * (∫ d in (0 : ℝ)..dLog, √d * s.J0_fn d (Central.partialBias terms order eps) eps) -
      2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps))
  have htri2 := abs_sub
    ((eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
        2 * √2 * ∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2)) -
      (2 * √2 * ∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
        s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps)))
    (2 * √2 * ∫ d in dLog..(lam * u), √d * (s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps -
      s.J0_fn d (Central.partialBias terms order eps) eps))
  have htri3 := abs_sub
    (eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) +
      2 * √2 * ∫ d in dLog..(lam * u), √d * Route.reducedAvg s route laps δ (d / δ ^ 2))
    (2 * √2 * ∫ d in dLog..(lam * u), √d * (Route.reducedAvg s route laps δ (d / δ ^ 2) -
      s.J0_fn d (biasAt laps δ (d / δ ^ 2)) eps))
  linarith only [htri1, htri2, htri3, hE_abs, herr_prec, herr_bias, hcorr_bd]

private theorem resonance_taylor_dichotomy {fast slow : ℝ → ℝ} {fold height coeff : ℝ} {order q : ℕ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    (P : PeriodPolyData order coeff) (e : NewtonEdge order coeff P)
    (hq : 2 ≤ q) (hq_le_ord : q ≤ order) (hn_eq : order = (P.pGamma + 1) * q)
    (hα_eq : e.alpha = 1 / (q : ℝ)) (hγ_pos : 0 < P.gammaCoeff)
    {uPlus : ℝ} {Hplus : ℝ → ℝ}
    (hHplus_cd : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) Hplus 0)
    (hHplus_0 : Hplus 0 = -2 * √2 * ∫ v in (0 : ℝ)..uPlus, √v * e.poly v)
    {sLog sDeep : ℝ → ℝ}
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_act : Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0)
      (𝓝 (1 + (P.logNu : ℝ))))
    (hQ0_sign : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let lam := eps ^ e.alpha
      let W := 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)
      |eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) -
        lam ^ ((order : ℝ) + 3 / 2) * Hplus lam - W| ≤ W / 2) :
    (∀ᶠ eps in 𝓝[>] (0 : ℝ),
      route.periodAt laps (cubeRoot eps) (sLog eps) ≠ route.periodAt laps (cubeRoot eps) (sDeep eps)) ∧
    ((q = 2 ∧ (∫ v in (0 : ℝ)..uPlus, √v * e.poly v) = 0) →
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        route.periodAt laps (cubeRoot eps) (sLog eps) < route.periodAt laps (cubeRoot eps) (sDeep eps)) := by
  have hq_pos : 0 < q := by omega
  let lamOf : ℝ → ℝ := fun eps => eps ^ e.alpha
  have hlam_0 : Tendsto lamOf (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h := (Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
            (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
          rwa [Real.zero_rpow e.alpha_pos.ne'] at h)
      (Filter.Eventually.mono self_mem_nhdsWithin fun eps heps => Real.rpow_pos_of_pos heps _)
  obtain ⟨ρH, hρH, hρH_sub⟩ := Metric.eventually_nhds_iff.mp
    (hHplus_cd.eventually (by exact (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (order + 10))).ne :
      ((order + 10 : ℕ) : WithTop ℕ∞) ≠ ∞))
  let bumpH : ContDiffBump (0 : ℝ) := ⟨ρH / 4, ρH / 2, by linarith, by linarith⟩
  let Hloc : ℝ → ℝ := fun lam => bumpH lam * Hplus lam
  have hHloc_cd : ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) Hloc := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases ho : ρH / 2 < |x|
    · have heq : Hloc =ᶠ[𝓝 x] fun _ => 0 :=
        ((continuous_abs.continuousAt (x := x)).tendsto.eventually (Ioi_mem_nhds ho)).mono fun w hw => by
          simp [Hloc, bumpH.zero_of_le_dist (by simpa [bumpH, Real.dist_eq] using hw.le)]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hx : dist x 0 < ρH := by rw [Real.dist_eq, sub_zero]; linarith [le_of_not_gt ho]
      exact (bumpH.contDiff.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt).mul (hρH_sub hx)
  have hHloc_eq : Hloc =ᶠ[𝓝 (0 : ℝ)] Hplus :=
    Filter.Eventually.mono (Icc_mem_nhds (by linarith : -(ρH / 4) < 0) (by linarith : 0 < ρH / 4)) fun x hx => by
      simp [Hloc, bumpH.one_of_mem_closedBall (by simpa [bumpH, Real.dist_eq] using abs_le.mpr hx)]
  have hW_o_lam (j : ℕ) (hj : j ≤ q - 2) :
      Tendsto (fun eps => 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) /
        lamOf eps ^ ((order : ℝ) + 3 / 2 + (j : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hexp_pos : 0 < (P.pGamma + 2 : ℝ) * (q : ℝ) - ((order : ℝ) + 3 / 2 + (j : ℝ)) := by
      have h1 : (P.pGamma + 2 : ℝ) * (q : ℝ) = (order : ℝ) + (q : ℝ) := by
        have ho : (order : ℝ) = ((P.pGamma : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hn_eq
        linarith
      have h2 : (j : ℝ) ≤ (q : ℝ) - 2 := by
        have : (j : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ q)
        linarith
      linarith
    have hlog_eq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        action (sLog eps) ≤ (2 + (P.logNu : ℝ)) * logWidth (cubeRoot eps) := by
      filter_upwards [hsLog_act.eventually (Iic_mem_nhds (by linarith : 1 + (P.logNu : ℝ) < 2 + (P.logNu : ℝ))),
        (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps h hlw
      exact (div_le_iff₀ hlw).mp h
    have hmaj : Tendsto (fun eps => (2 * P.gammaCoeff * (2 + (P.logNu : ℝ)) / 3) *
        (Real.log eps⁻¹ / (eps⁻¹) ^ (e.alpha * ((P.pGamma + 2 : ℝ) * (q : ℝ) - ((order : ℝ) + 3 / 2 + (j : ℝ))))))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((isLittleO_log_rpow_atTop (mul_pos e.alpha_pos hexp_pos)).tendsto_div_nhds_zero.comp
        tendsto_inv_nhdsGT_zero).const_mul (2 * P.gammaCoeff * (2 + (P.logNu : ℝ)) / 3)
      rwa [mul_zero] at h
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0] with eps heps hsLp
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) (pow_pos heps _).le) (action_pos hsLp).le)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos heps _) _).le
    · filter_upwards [self_mem_nhdsWithin, hlog_eq, (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0]
        with eps (heps : 0 < eps) hact hlw
      have hlw_eq : logWidth (cubeRoot eps) = Real.log eps⁻¹ / 3 := by
        unfold logWidth cubeRoot; rw [← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)]; ring
      have heps_p : eps ^ (P.pGamma + 2) / lamOf eps ^ ((order : ℝ) + 3 / 2 + (j : ℝ)) =
          ((eps⁻¹) ^ (e.alpha * ((P.pGamma + 2 : ℝ) * (q : ℝ) - ((order : ℝ) + 3 / 2 + (j : ℝ)))))⁻¹ := by
        dsimp only [lamOf]
        rw [← Real.rpow_mul heps.le, ← Real.rpow_natCast eps (P.pGamma + 2), ← Real.rpow_sub heps,
          Real.inv_rpow heps.le, ← Real.rpow_neg heps.le, ← Real.rpow_neg heps.le]
        congr 1; rw [hα_eq]; push_cast; field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0)]
      calc 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) / lamOf eps ^ ((order : ℝ) + 3 / 2 + (j : ℝ))
          ≤ 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * ((2 + (P.logNu : ℝ)) * logWidth (cubeRoot eps)) /
              lamOf eps ^ ((order : ℝ) + 3 / 2 + (j : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hact (by positivity)) (by positivity)
        _ = (2 * P.gammaCoeff * (2 + (P.logNu : ℝ)) / 3) *
              (Real.log eps⁻¹ * (eps ^ (P.pGamma + 2) / lamOf eps ^ ((order : ℝ) + 3 / 2 + (j : ℝ)))) := by
            rw [hlw_eq]; ring
        _ = _ := by rw [heps_p, ← div_eq_mul_inv]
  have hlam_o_W : Tendsto (fun eps => lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) /
      (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps))) (𝓝[>] 0) (𝓝 0) := by
    have hexp_pos : 0 < e.alpha * (((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) - (P.pGamma + 2 : ℝ) * (q : ℝ)) := by
      refine mul_pos e.alpha_pos ?_
      have h1 : (P.pGamma + 2 : ℝ) * (q : ℝ) = (order : ℝ) + (q : ℝ) := by
        have ho : (order : ℝ) = ((P.pGamma : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hn_eq
        linarith
      have h2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ q)
      linarith
    have hpow0 : Tendsto (fun eps : ℝ => eps ^ (e.alpha * (((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) - (P.pGamma + 2 : ℝ) * (q : ℝ))) /
        (2 * P.gammaCoeff)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      rw [Real.zero_rpow hexp_pos.ne'] at h
      have h' := h.div_const (2 * P.gammaCoeff)
      rw [zero_div] at h'
      exact h'.congr fun _ => rfl
    refine squeeze_zero' ?_ ?_ hpow0
    · filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0] with eps heps hsLp
      exact div_nonneg (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos heps _) _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) (pow_pos heps _).le) (action_pos hsLp).le)
    · filter_upwards [self_mem_nhdsWithin,
        (action_grows.comp (show Tendsto (fun eps => (cubeRoot eps, sLog eps)) (𝓝[>] 0) escaping from
          (⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin, hsLog_low, hsLog_shallow⟩ : Scale _ _ _).toward)).eventually_ge_atTop 1]
        with eps (heps : 0 < eps) hact1
      have hrat : lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) / eps ^ (P.pGamma + 2) =
          eps ^ (e.alpha * (((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) - (P.pGamma + 2 : ℝ) * (q : ℝ))) := by
        dsimp only [lamOf]
        rw [← Real.rpow_mul heps.le, ← Real.rpow_natCast eps (P.pGamma + 2), ← Real.rpow_sub heps]
        congr 1; rw [hα_eq]; push_cast; field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0)]
      have hrew : lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) /
            (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) =
          (lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) / eps ^ (P.pGamma + 2)) /
            (2 * P.gammaCoeff * action (sLog eps)) := by ring
      rw [hrew, hrat]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) hact1)
  have hall_vanish_win (hv : ∀ j ≤ q - 2, iteratedDeriv j Hloc 0 = 0) :
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        route.periodAt laps (cubeRoot eps) (sLog eps) < route.periodAt laps (cubeRoot eps) (sDeep eps) := by
    have hcd_div : ContDiff ℝ (((order + 10 - (q - 1)) + (q - 1) : ℕ) : WithTop ℕ∞) Hloc := by
      have : (order + 10 - (q - 1)) + (q - 1) = order + 10 := by omega
      rwa [this]
    obtain ⟨gR, hgR_cd, hgR_fac, _⟩ := contDiff_div_pow_nat hcd_div fun j hj => hv j (by omega)
    have hgR_bd : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |gR lam| ≤ |gR 0| + 1 :=
      (hgR_cd.continuous.abs.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
        (Iic_mem_nhds (lt_add_one |gR 0|))
    filter_upwards [self_mem_nhdsWithin, hQ0_sign, hlam_0.eventually hgR_bd,
      hlam_0.eventually (Ioo_mem_nhdsGT (show 0 < ρH / 4 by linarith)),
      (hlam_o_W.const_mul (|gR 0| + 1)).eventually (Iio_mem_nhds (by norm_num : (|gR 0| + 1) * 0 < (1 : ℝ) / 4)),
      hsLog_low.eventually_gt_atTop 0] with eps (heps : 0 < eps) hsgn hgbd hlam_ρ hsm hsLp
    have hW_p : 0 < 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) :=
      mul_pos (mul_pos (mul_pos two_pos hγ_pos) (pow_pos heps _)) (action_pos hsLp)
    have hH_eq : Hplus (lamOf eps) = lamOf eps ^ (q - 1) * gR (lamOf eps) := by
      have he : Hloc (lamOf eps) = Hplus (lamOf eps) := by
        dsimp only [Hloc]; rw [bumpH.one_of_mem_closedBall (by
          simp [bumpH, abs_of_pos hlam_ρ.1]; exact hlam_ρ.2.le), one_mul]
      rw [← he, hgR_fac]
    have hH_bd : |lamOf eps ^ ((order : ℝ) + 3 / 2) * Hplus (lamOf eps)| <
        (1 / 4) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
      rw [hH_eq, ← mul_assoc, show lamOf eps ^ ((order : ℝ) + 3 / 2) * lamOf eps ^ (q - 1) =
          lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) by
            symm; rw [Real.rpow_add (Real.rpow_pos_of_pos heps e.alpha), Real.rpow_natCast],
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos heps _) _)]
      have h1 : lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) * |gR (lamOf eps)| ≤
          (|gR 0| + 1) * lamOf eps ^ ((order : ℝ) + 3 / 2 + ((q - 1 : ℕ) : ℝ)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgbd (by positivity)
      rw [← mul_div_assoc] at hsm
      have h2 := (div_lt_iff₀ hW_p).mp hsm
      linarith
    have hmul_p : 0 < eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) := by
      linarith [(abs_le.mp hsgn).1, (abs_lt.mp hH_bd).1]
    linarith [pos_of_mul_pos_right hmul_p heps.le]
  refine ⟨?_, fun ⟨hq2, hint0⟩ => hall_vanish_win fun j hj => by
    have : j = 0 := by omega
    subst this; rw [iteratedDeriv_zero, hHloc_eq.self_of_nhds, hHplus_0, hint0, mul_zero]⟩
  by_cases hex_j : ∃ j, j ≤ q - 2 ∧ iteratedDeriv j Hloc 0 ≠ 0
  · let j0 := Nat.find hex_j
    have hj0_le : j0 ≤ q - 2 := (Nat.find_spec hex_j).1
    have hj0_ne : iteratedDeriv j0 Hloc 0 ≠ 0 := (Nat.find_spec hex_j).2
    have hcd_div : ContDiff ℝ (((order + 10 - j0) + j0 : ℕ) : WithTop ℕ∞) Hloc := by
      have : (order + 10 - j0) + j0 = order + 10 := by omega
      rwa [this]
    obtain ⟨g0, hg0_cd, hg0_fac, hg0_0⟩ := contDiff_div_pow_nat hcd_div fun j hj => by
      by_contra hne; exact Nat.find_min hex_j hj ⟨by omega, hne⟩
    have hg0_ne : g0 0 ≠ 0 := by
      rw [hg0_0]; exact div_ne_zero hj0_ne (by exact_mod_cast Nat.factorial_ne_zero _)
    have hW_sm := (hW_o_lam j0 hj0_le).eventually (Iio_mem_nhds (show 0 < |g0 0| / 4 by positivity))
    have hg0_near := ((hg0_cd.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (Metric.ball_mem_nhds (g0 0) (show 0 < |g0 0| / 4 by positivity))
    filter_upwards [self_mem_nhdsWithin, hQ0_sign, hlam_0.eventually hg0_near,
      hlam_0.eventually (Ioo_mem_nhdsGT (show 0 < ρH / 4 by linarith)),
      hW_sm, hsLog_low.eventually_gt_atTop 0] with eps (heps : 0 < eps) hsgn hg_n hlam_ρ hw_s hsLp
    have hH_eq : Hplus (lamOf eps) = lamOf eps ^ j0 * g0 (lamOf eps) := by
      have he : Hloc (lamOf eps) = Hplus (lamOf eps) := by
        dsimp only [Hloc]; rw [bumpH.one_of_mem_closedBall (by
          simp [bumpH, abs_of_pos hlam_ρ.1]; exact hlam_ρ.2.le), one_mul]
      rw [← he, hg0_fac]
    have hlam_p : 0 < lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) := by positivity
    have hW_le : 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) <
        (|g0 0| / 4) * lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) := (div_lt_iff₀ hlam_p).mp hw_s
    have hg_bd : |g0 (lamOf eps) - g0 0| < |g0 0| / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hg_n
    have hterm : lamOf eps ^ ((order : ℝ) + 3 / 2) * Hplus (lamOf eps) =
        lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 (lamOf eps) := by
      rw [hH_eq, ← mul_assoc, ← Real.rpow_natCast (lamOf eps) j0,
        ← Real.rpow_add (Real.rpow_pos_of_pos heps e.alpha)]
    intro heq_p
    have hsub0 : eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) = 0 := by
      rw [heq_p, sub_self, mul_zero]
    dsimp only at hsgn
    rw [hsub0] at hsgn
    change |0 - lamOf eps ^ ((order : ℝ) + 3 / 2) * Hplus (lamOf eps) -
        2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)| ≤
      2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) / 2 at hsgn
    rw [hterm] at hsgn
    have hW_p : 0 < 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) :=
      mul_pos (mul_pos (mul_pos two_pos hγ_pos) (pow_pos heps _)) (action_pos hsLp)
    rcases lt_or_gt_of_ne hg0_ne with hn | hp
    · rw [abs_of_neg hn] at hg_bd hW_le
      have hg_up : g0 (lamOf eps) < 3 / 4 * g0 0 := by linarith only [(abs_lt.mp hg_bd).2]
      have ht_up : lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 (lamOf eps) <
          3 / 4 * (lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 0) := by
        have := mul_lt_mul_of_pos_left hg_up hlam_p; linarith only [this]
      linarith only [(abs_le.mp hsgn).2, ht_up, hW_le, mul_neg_of_pos_of_neg hlam_p hn]
    · rw [abs_of_pos hp] at hg_bd hW_le
      have hg_lo : 3 / 4 * g0 0 < g0 (lamOf eps) := by linarith only [(abs_lt.mp hg_bd).1]
      have ht_lo : 3 / 4 * (lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 0) <
          lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 (lamOf eps) := by
        have := mul_lt_mul_of_pos_left hg_lo hlam_p; linarith only [this]
      have hterm_pos : 0 < lamOf eps ^ ((order : ℝ) + 3 / 2 + (j0 : ℝ)) * g0 (lamOf eps) :=
        mul_pos hlam_p (by linarith only [hp, hg_lo])
      linarith only [(abs_le.mp hsgn).1, hterm_pos, hW_p]
  · push Not at hex_j
    exact (hall_vanish_win hex_j).mono fun _ h => h.ne

private theorem resonance_period_ge {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    {eps δ lam hAlpha uPlus r' uDeep uF sLog_eps sHi_eps sDeep_eps : ℝ}
    {poly : ℝ → ℝ}
    (heps : 0 < eps) (hδ : 0 < δ) (hlam_p : 0 < lam)
    (hdp : 0 < deriv poly uPlus)
    (hu1_pos : 0 < uPlus - r')
    (hdLog_lt : δ ^ 2 * sLog_eps ≤ lam * (uPlus - r'))
    (hsHi_eq : lam * (uPlus + r') / δ ^ 2 ≤ sHi_eps)
    (hsd_eq : lam * uDeep / δ ^ 2 = sDeep_eps)
    (hsD_crit : route.periodHalfSlope laps δ sDeep_eps = 0)
    (huFn_in' : uF ∈ Ioo (uPlus - r') (uPlus + r'))
    (huD_in' : uDeep ∈ Ioo (uPlus - r') (uPlus + r'))
    (hc2 : ∀ u ∈ Icc (uPlus - r') (uPlus + r'),
      ContDiffAt ℝ 2 (fun u => route.periodHalfSlope laps δ (lam * u / δ ^ 2) / eps ^ hAlpha) u ∧
      |deriv (fun u => route.periodHalfSlope laps δ (lam * u / δ ^ 2) / eps ^ hAlpha) u + deriv poly u| ≤
        deriv poly uPlus / 4 ∧
      deriv poly uPlus / 2 < deriv poly u)
    (hprj : ∀ t ∈ Icc sLog_eps sHi_eps, Projected route laps lower upper δ (δ ^ 3) t) :
    route.periodAt laps δ (lam * uF / δ ^ 2) ≤ route.periodAt laps δ sDeep_eps := by
  let g := fun u => route.periodHalfSlope laps δ (lam * u / δ ^ 2) / eps ^ hAlpha
  have hdg_neg : ∀ u ∈ Icc (uPlus - r') (uPlus + r'), deriv g u < 0 := fun u hu => by
    have ⟨_, hbd, hp⟩ := hc2 u hu
    change deriv (fun u => route.periodHalfSlope laps δ (lam * u / δ ^ 2) / eps ^ hAlpha) u < 0
    linarith only [(abs_le.mp hbd).2, hp, hdp]
  have hg_anti : StrictAntiOn g (Icc (uPlus - r') (uPlus + r')) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (hc2 u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => hdg_neg u (interior_subset hu))
  have hguD : g uDeep = 0 := by
    dsimp only [g]; rw [hsd_eq, hsD_crit, zero_div]
  let P_u := fun u => route.periodAt laps δ (lam * u / δ ^ 2)
  have hPu_d (u : ℝ) (hu : u ∈ Icc (uPlus - r') (uPlus + r')) :
      HasDerivAt P_u (2 * √(2 * (lam * u / δ ^ 2)) * (lam / δ ^ 2) * eps ^ hAlpha * g u) u := by
    have hmem_i : lam * u / δ ^ 2 ∈ Icc sLog_eps sHi_eps := by
      constructor
      · rw [le_div_iff₀' (sq_pos_of_pos hδ)]
        exact hdLog_lt.trans (mul_le_mul_of_nonneg_left hu.1 hlam_p.le)
      · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hlam_p.le) (sq_nonneg _)).trans hsHi_eq
    have hpd := ((hprj _ hmem_i).derivative.2.2.differentiableAt (by simp)).hasDerivAt
    have harg : HasDerivAt (fun x : ℝ => lam * x / δ ^ 2) (lam / δ ^ 2) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul lam).div_const (δ ^ 2)
    have hcomp := hpd.comp u harg
    refine hcomp.congr_deriv ?_
    have hup : 0 < lam * u / δ ^ 2 := by
      have : 0 < u := lt_of_lt_of_le hu1_pos hu.1
      positivity
    rw [periodAt_deriv_eq_mul_slope hup]
    dsimp only [g]
    have hne : eps ^ hAlpha ≠ 0 := (Real.rpow_pos_of_pos heps hAlpha).ne'
    calc 2 * √(2 * (lam * u / δ ^ 2)) * route.periodHalfSlope laps δ (lam * u / δ ^ 2) * (lam / δ ^ 2)
        = 2 * √(2 * (lam * u / δ ^ 2)) * (lam / δ ^ 2) * (eps ^ hAlpha * (route.periodHalfSlope laps δ (lam * u / δ ^ 2) / eps ^ hAlpha)) := by
            rw [mul_div_cancel₀ _ hne]; ring
      _ = _ := by ring
  rcases le_or_gt uF uDeep with hle | hgt
  · rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hsd_eq]
    · have hmono : StrictMonoOn P_u (Icc uF uDeep) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun u hu => (hPu_d u ⟨huFn_in'.1.le.trans hu.1, hu.2.trans huD_in'.2.le⟩).continuousAt.continuousWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            have hwm := Ioo_subset_Icc_self hu
            rw [(hPu_d u ⟨huFn_in'.1.le.trans hwm.1, hwm.2.trans huD_in'.2.le⟩).deriv]
            have hgp : 0 < g u := by
              rw [← hguD]
              exact hg_anti ⟨huFn_in'.1.le.trans hwm.1, hwm.2.trans huD_in'.2.le⟩
                (Ioo_subset_Icc_self huD_in') hu.2
            have hup : 0 < lam * u / δ ^ 2 := by
              have : 0 < u := lt_of_lt_of_le hu1_pos (huFn_in'.1.le.trans hwm.1)
              positivity
            exact mul_pos (mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos_of_pos (mul_pos two_pos hup)))
              (div_pos hlam_p (sq_pos_of_pos hδ))) (Real.rpow_pos_of_pos heps hAlpha)) hgp)
      have h := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      change route.periodAt laps δ (lam * uF / δ ^ 2) < route.periodAt laps δ (lam * uDeep / δ ^ 2) at h
      rw [hsd_eq] at h; exact h.le
  · have hanti : StrictAntiOn P_u (Icc uDeep uF) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun u hu => (hPu_d u ⟨huD_in'.1.le.trans hu.1, hu.2.trans huFn_in'.2.le⟩).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          have hwm := Ioo_subset_Icc_self hu
          rw [(hPu_d u ⟨huD_in'.1.le.trans hwm.1, hwm.2.trans huFn_in'.2.le⟩).deriv]
          have hgn : g u < 0 := by
            rw [← hguD]
            exact hg_anti (Ioo_subset_Icc_self huD_in')
              ⟨huD_in'.1.le.trans hwm.1, hwm.2.trans huFn_in'.2.le⟩ hu.1
          have hup : 0 < lam * u / δ ^ 2 := by
            have : 0 < u := lt_of_lt_of_le hu1_pos (huD_in'.1.le.trans hwm.1)
            positivity
          exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos_of_pos (mul_pos two_pos hup)))
            (div_pos hlam_p (sq_pos_of_pos hδ))) (Real.rpow_pos_of_pos heps hAlpha)) hgn)
    have h := hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    change route.periodAt laps δ (lam * uF / δ ^ 2) < route.periodAt laps δ (lam * uDeep / δ ^ 2) at h
    rw [hsd_eq] at h; exact h.le

/-- **Lemma 17 (full expansion `(7.7)` and Taylor dichotomy through degree `q - 2`)**. -/
theorem Assembled.resonance_ordering {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    (hB : (s.periodPoly terms).hasBeta) (hG : (s.periodPoly terms).hasGamma)
    {q : ℕ} (hq : 2 ≤ q)
    (hm_eq : (s.periodPoly terms).mBeta = (s.periodPoly terms).pGamma * q)
    (hn_eq : order = ((s.periodPoly terms).pGamma + 1) * q)
    (hα_eq : e.alpha = 1 / (q : ℝ))
    (hh_eq : e.hAlpha = ((s.periodPoly terms).pGamma + 1 : ℝ))
    (he1 : e.has1 = true) (he2 : e.has2 = true) (he3 : e.has3 = true)
    {uPlus : ℝ} (huPlus : 0 < uPlus)
    (hz_u : e.poly uPlus = 0) (hd_u : 0 < deriv e.poly uPlus)
    {sLog sDeep : ℝ → ℝ}
    (hsLog_low : Tendsto sLog (𝓝[>] 0) atTop)
    (hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0))
    (hsLog_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0)
    (hsLog_act : Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0)
      (𝓝 (1 + ((s.periodPoly terms).logNu : ℝ))))
    (hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0))
    (hI : (s.periodPoly terms).logI = 0)
    (hJ : (s.periodPoly terms).logJ = (s.periodPoly terms).pGamma + 1)
    (hbc : 0 < (s.periodPoly terms).logCoeff)
    (hbc_eq : (s.periodPoly terms).logCoeff = (s.periodPoly terms).gammaCoeff)
    (hlog_small : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 0))
    (hsDeep_lim : Tendsto (fun eps => cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 uPlus))
    (hsDeep_crit : ∀ᶠ eps in 𝓝[>] (0 : ℝ), route.periodHalfSlope laps (cubeRoot eps) (sDeep eps) = 0)
    (_hsDeep_max : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IsLocalMax (route.periodAt laps (cubeRoot eps)) (sDeep eps)) :
    (∀ᶠ eps in 𝓝[>] (0 : ℝ),
      route.periodAt laps (cubeRoot eps) (sLog eps) ≠ route.periodAt laps (cubeRoot eps) (sDeep eps)) ∧
    ((q = 2 ∧ (∫ v in (0 : ℝ)..uPlus, √v * e.poly v) = 0) →
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        route.periodAt laps (cubeRoot eps) (sLog eps) < route.periodAt laps (cubeRoot eps) (sDeep eps)) := by
  let P := s.periodPoly terms
  have hp_pos : 1 ≤ P.pGamma := (P.pGamma_spec hG).1
  have hγ_pos : 0 < P.gammaCoeff := hbc_eq ▸ hbc
  have hq_pos : 0 < q := by omega
  have hq_le_ord : q ≤ order := by rw [hn_eq]; nlinarith
  have huMax : 0 < uPlus + 1 := by linarith
  obtain ⟨Q0, hQ0_cd, hQ0_eq, hQ0_0, hQ0_00⟩ :=
    Assembled.resonance_Q0_exists built inputs s sb series fac e hB hG hq hm_eq hn_eq hα_eq hh_eq
      he1 he2 he3 (uPlus + 1) huMax
  -- Define `H0(λ, u) = -4√2 u^(3/2) ∫_0^1 w^2 Q0(λ, u * w^2) dw` = `-2√2 ∫_0^u √v Q0(λ, v) dv`.
  let H0 : ℝ → ℝ → ℝ := fun lam u =>
    -4 * √2 * u ^ (3 / 2 : ℝ) * ∫ w in (0 : ℝ)..1, w ^ 2 * Q0 lam (u * w ^ 2)
  have hH0_eq_int (lam u : ℝ) (hu : 0 < u) :
      H0 lam u = -2 * √2 * ∫ v in (0 : ℝ)..u, √v * Q0 lam v := by
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (f := fun w : ℝ => u * w ^ 2) (f' := fun w => 2 * u * w)
      (g := fun v => √v * Q0 lam v)
      (fun w _ => ((hasDerivAt_id' w).pow 2 |>.const_mul u).congr_deriv (by ring))
      (by fun_prop) (Real.continuous_sqrt.mul (hQ0_cd.continuous.comp (continuous_const.prodMk continuous_id)))
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, one_pow, mul_one, Function.comp_def] at hsub
    rw [← hsub]; dsimp only [H0]
    have heq : (∫ w in (0 : ℝ)..1, √(u * w ^ 2) * Q0 lam (u * w ^ 2) * (2 * u * w)) =
        2 * u ^ (3 / 2 : ℝ) * ∫ w in (0 : ℝ)..1, w ^ 2 * Q0 lam (u * w ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hw
      rw [Real.sqrt_mul hu.le, Real.sqrt_sq hw.1,
        show u ^ (3 / 2 : ℝ) = √u * u by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hu, Real.rpow_one, Real.sqrt_eq_rpow]]
      ring
    rw [heq]; ring
  have hH0_cd : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => H0 p.1 p.2) (0, uPlus) := by
    have hpow : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => p.2 ^ (3 / 2 : ℝ)) (0, uPlus) :=
      contDiffAt_snd.rpow_const_of_ne huPlus.ne'
    have hfam : ContDiff ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun x : Plane × ℝ => x.2 ^ 2 * Q0 x.1.1 (x.1.2 * x.2 ^ 2)) :=
      (contDiff_snd.pow 2).mul (hQ0_cd.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul (contDiff_snd.pow 2))))
    exact (contDiffAt_const.mul hpow).mul hfam.parametric_intervalIntegral.contDiffAt
  -- Implicit function `u_+_fn` solving `F(λ, u) = -2√2 √u Q0(λ, u) = 0`.
  let F : Plane → ℝ := fun p => -2 * √2 * √p.2 * Q0 p.1 p.2
  have hF_cd : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) F (0, uPlus) := by
    have hsq : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => √p.2) (0, uPlus) := by
      simpa only [Real.sqrt_eq_rpow] using (contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).rpow_const_of_ne huPlus.ne'
    exact (contDiffAt_const.mul hsq).mul hQ0_cd.contDiffAt
  have hF_0 : F (0, uPlus) = 0 := by dsimp [F]; rw [hQ0_0 uPlus ⟨huPlus.le, by linarith⟩, hz_u, mul_zero]
  have hF_du : HasDerivAt (fun u => F (0, u)) (-2 * √2 * √uPlus * deriv e.poly uPlus) uPlus := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * √uPlus)) uPlus := by
      simpa using Real.hasDerivAt_sqrt huPlus.ne'
    have hQ : HasDerivAt (fun u => Q0 0 u) (deriv e.poly uPlus) uPlus := by
      have heq : (fun u => Q0 0 u) =ᶠ[𝓝 uPlus] e.poly :=
        Filter.Eventually.mono (Icc_mem_nhds (by linarith : uPlus / 2 < uPlus) (by linarith : uPlus < uPlus + 1))
          fun u hu => hQ0_0 u ⟨by linarith [hu.1], hu.2⟩
      exact (e.poly_contDiff.differentiable (by simp) uPlus).hasDerivAt.congr_of_eventuallyEq heq
    refine (((hsq.const_mul (-2 * √2)).mul hQ)).congr_deriv ?_
    rw [hQ0_0 uPlus ⟨huPlus.le, by linarith⟩, hz_u]; ring
  have hF_du_neg : -2 * √2 * √uPlus * deriv e.poly uPlus < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)])
      (Real.sqrt_pos_of_pos huPlus)) hd_u
  have hinv : (fderiv ℝ F (0, uPlus) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have heq_f : fderiv ℝ F (0, uPlus) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
        (-2 * √2 * √uPlus * deriv e.poly uPlus) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      have hd := (hF_cd.differentiableAt (by simp)).hasFDerivAt
      have h1 := (hd.comp_hasDerivAt uPlus ((hasDerivAt_const uPlus (0 : ℝ)).prodMk (hasDerivAt_id' uPlus))).deriv
      have h2 := hF_du.deriv
      rw [show (fderiv ℝ F (0, uPlus) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = fderiv ℝ F (0, uPlus) (0, 1) from rfl]
      simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using
        (h1.symm.trans h2)
    rw [heq_f]
    exact ⟨{
      toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (-2 * √2 * √uPlus * deriv e.poly uPlus) hF_du_neg.ne
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id
    }, by ext; simp⟩
  let uFn : ℝ → ℝ := hF_cd.implicitFunction (by simp) hinv
  have huFn_0 : uFn 0 = uPlus := hF_cd.implicitFunction_apply_self (by simp) hinv
  have huFn_cd : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) uFn 0 :=
    hF_cd.contDiffAt_implicitFunction (by simp) hinv
  have huFn_eq : ∀ᶠ lam in 𝓝 (0 : ℝ), F (lam, uFn lam) = 0 := by
    simpa only [hF_0] using hF_cd.eventually_apply_implicitFunction (by simp) hinv
  have huFn_iff : ∀ᶠ p : Plane in 𝓝 (0, uPlus), F p = 0 ↔ uFn p.1 = p.2 := by
    simpa only [hF_0] using hF_cd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  let Hplus : ℝ → ℝ := fun lam => H0 lam (uFn lam)
  have hHplus_cd : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) Hplus 0 := by
    have hp : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun x : ℝ => (x, uFn x)) 0 :=
      (contDiffAt_id (𝕜 := ℝ) (x := (0 : ℝ))).prodMk huFn_cd
    have hH0' : ContDiffAt ℝ ((order + 10 : ℕ) : WithTop ℕ∞) (fun p : Plane => H0 p.1 p.2) (0, uFn 0) :=
      huFn_0.symm ▸ hH0_cd
    exact hH0'.comp (0 : ℝ) hp
  have hHplus_0 : Hplus 0 = -2 * √2 * ∫ v in (0 : ℝ)..uPlus, √v * e.poly v := by
    dsimp only [Hplus]; rw [huFn_0, hH0_eq_int 0 uPlus huPlus]
    congr 1; refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le huPlus.le] at hv; rw [hQ0_0 v ⟨hv.1, by linarith [hv.2]⟩]
  -- Pick a small closed interval `[uPlus - r, uPlus + r]` where `∂_u F < 0`, so `uFn lam` uniquely maximizes `H0 lam`.
  have hdF_cont : ContinuousAt (fun p : Plane => fderiv ℝ F p (0, 1)) (0, uPlus) := by
    have h1 : ContDiffAt ℝ (((order + 9 : ℕ) : WithTop ℕ∞) + 1) F (0, uPlus) := by
      rw [← Nat.cast_succ]; exact hF_cd
    exact ((h1.fderiv_right le_rfl).clm_apply contDiffAt_const).continuousAt
  obtain ⟨rF, hrF, hrF_sub⟩ := Metric.eventually_nhds_iff.mp
    (hdF_cont.tendsto.eventually (Iio_mem_nhds (by
      have hd := (hF_cd.differentiableAt (by simp)).hasFDerivAt
      have h1 := (hd.comp_hasDerivAt uPlus ((hasDerivAt_const uPlus (0 : ℝ)).prodMk (hasDerivAt_id' uPlus))).deriv
      change fderiv ℝ F (0, uPlus) (0, 1) < 0
      have h1' : fderiv ℝ F (0, uPlus) (0, 1) = deriv (fun u => F (0, u)) uPlus := h1.symm
      rw [h1', hF_du.deriv]; exact hF_du_neg)))
  let r : ℝ := min (rF / 2) (min (uPlus / 2) (1 / 2 : ℝ))
  have hr_pos : 0 < r := lt_min (half_pos hrF) (lt_min (half_pos huPlus) (by norm_num))
  have hr_le_half : r ≤ uPlus / 2 := (min_le_right (rF / 2) _).trans (min_le_left (uPlus / 2) _)
  have hr_le_one : r ≤ 1 / 2 := (min_le_right (rF / 2) _).trans (min_le_right (uPlus / 2) _)
  have hu1_pos : 0 < uPlus - r := by linarith
  have hu2_le : uPlus + r ≤ uPlus + 1 := by linarith
  have hQ0_max : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      uFn lam ∈ Ioo (uPlus - r) (uPlus + r) ∧
      ∀ u ∈ Icc (uPlus - r) (uPlus + r), H0 lam u ≤ Hplus lam := by
    filter_upwards [huFn_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
        (by rw [huFn_0]; exact Ioo_mem_nhds (by linarith : uPlus - r < uPlus) (by linarith : uPlus < uPlus + r)),
      huFn_eq.filter_mono nhdsWithin_le_nhds,
      (Ioo_mem_nhdsGT (half_pos hrF))] with lam hmem hFz hlam_lt
    refine ⟨hmem, fun u hu => ?_⟩
    have hF_d_neg (w : ℝ) (hw : w ∈ Icc (uPlus - r) (uPlus + r)) : deriv (fun x => F (lam, x)) w < 0 := by
      have hd_pt : dist (lam, w) (0, uPlus) < rF := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [Real.dist_eq, sub_zero, abs_of_pos hlam_lt.1]; linarith [hlam_lt.2]
        · rw [Real.dist_eq, abs_lt]; have : r ≤ rF / 2 := min_le_left _ _; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hcd_w : DifferentiableAt ℝ F (lam, w) := by
        by_contra hnd
        have : fderiv ℝ F (lam, w) (0, 1) = 0 := by simp [fderiv_zero_of_not_differentiableAt hnd]
        linarith [hrF_sub hd_pt]
      have h1 := (hcd_w.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_const w lam).prodMk (hasDerivAt_id' w))).deriv
      have h1' : deriv (fun x => F (lam, x)) w = fderiv ℝ F (lam, w) (0, 1) := h1
      rw [h1']; exact hrF_sub hd_pt
    have hH0_d (w : ℝ) (hw : w ∈ Icc (uPlus - r) (uPlus + r)) : HasDerivAt (H0 lam) (F (lam, w)) w := by
      have hw_pos : 0 < w := hu1_pos.trans_le hw.1
      have heq_w : H0 lam =ᶠ[𝓝 w] fun x => -2 * √2 * ∫ v in (0 : ℝ)..x, √v * Q0 lam v :=
        Filter.Eventually.mono (Ioi_mem_nhds hw_pos) fun x hx => hH0_eq_int lam x hx
      have hcont_g : Continuous (fun v : ℝ => √v * Q0 lam v) :=
        Real.continuous_sqrt.mul (hQ0_cd.continuous.comp (continuous_const.prodMk continuous_id))
      have hprim : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, √v * Q0 lam v) (√w * Q0 lam w) w :=
        intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 w)
          (hcont_g.stronglyMeasurableAtFilter volume (𝓝 w)) hcont_g.continuousAt
      exact ((hprim.const_mul (-2 * √2)).congr_of_eventuallyEq heq_w).congr_deriv (by dsimp [F]; ring)
    have hF_anti : StrictAntiOn (fun x => F (lam, x)) (Icc (uPlus - r) (uPlus + r)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun w hw => (by
          have : ContinuousAt F (lam, w) :=
            (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)).mul hQ0_cd.continuous |>.continuousAt
          exact (this.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt))
        (fun w hw => hF_d_neg w (interior_subset hw))
    rcases le_or_gt u (uFn lam) with hle | hgt
    · rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hmono : StrictMonoOn (H0 lam) (Icc u (uFn lam)) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (fun w hw => (hH0_d w ⟨hu.1.trans hw.1, hw.2.trans hmem.2.le⟩).continuousAt.continuousWithinAt)
            (fun w hw => by
              rw [interior_Icc] at hw
              have hwm := Ioo_subset_Icc_self hw
              rw [(hH0_d w ⟨hu.1.trans hwm.1, hwm.2.trans hmem.2.le⟩).deriv]
              have hlt_F := hF_anti ⟨hu.1.trans hwm.1, hwm.2.trans hmem.2.le⟩ (Ioo_subset_Icc_self hmem) hw.2
              dsimp only at hlt_F; linarith [hFz])
        exact (hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).le
    · have hanti : StrictAntiOn (H0 lam) (Icc (uFn lam) u) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun w hw => (hH0_d w ⟨hmem.1.le.trans hw.1, hw.2.trans hu.2⟩).continuousAt.continuousWithinAt)
          (fun w hw => by
            rw [interior_Icc] at hw
            have hwm := Ioo_subset_Icc_self hw
            rw [(hH0_d w ⟨hmem.1.le.trans hwm.1, hwm.2.trans hu.2⟩).deriv]
            have hlt_F := hF_anti (Ioo_subset_Icc_self hmem) ⟨hmem.1.le.trans hwm.1, hwm.2.trans hu.2⟩ hw.1
            dsimp only at hlt_F; linarith [hFz])
      exact (hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt).le
  -- Uniform Lemma 17 expansion `(7.7)`:
  -- `ε * (P(sDeep) - P(sLog)) = λ^(n + 3/2) * H_+(λ) + 2 γ ε^(p+2) wLog * (1 + o(1))`!
  let lamOf : ℝ → ℝ := fun eps => eps ^ e.alpha
  have hlam_0 : Tendsto lamOf (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h := (Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
            (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
          rwa [Real.zero_rpow e.alpha_pos.ne'] at h)
      (Filter.Eventually.mono self_mem_nhdsWithin fun eps heps => Real.rpow_pos_of_pos heps _)
  have hlam_pow_q : ∀ᶠ eps in 𝓝[>] (0 : ℝ), lamOf eps ^ q = eps :=
    Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => by
      dsimp only [lamOf]; rw [hα_eq, ← Real.rpow_natCast (eps ^ _), ← Real.rpow_mul heps.le,
        one_div_mul_cancel (by exact_mod_cast hq_pos.ne'), Real.rpow_one]
  -- Uniform Lemma 17 bound:
  -- `|ε * (P(sDeep) - P(sLog)) - λ^(n + 3/2) * H_+(λ) - W| ≤ W / 2` where `W = 2 γ ε^(p+2) action(sLog)`.
  have hex_ev := Assembled.period_diff_with_exit_bound built inputs s sb series fac e.alpha_pos e.alpha_lt
    hu1_pos (by linarith : uPlus - r ≤ uPlus + r) hsLog_low hsLog_shallow hsLog_crit hlog_small hI hJ hbc hbc_eq hsLog_ord
  obtain ⟨C_p, hCp, hp_ev⟩ := (Assembled.average_leading_higher built inputs s sb series fac).1
  obtain ⟨B_bias, hB_bias⟩ := (series.expansion route.corridor (scale := route.scale) built.scale.cube
    (built.runs.mono fun _ run => run.tiny.le) (built.runs.mono fun _ run => run.matches) order).bound
  have hQ0_sign :
      (∀ᶠ eps in 𝓝[>] (0 : ℝ),
        let lam := lamOf eps
        let W := 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)
        |eps * (route.periodAt laps (cubeRoot eps) (sDeep eps) - route.periodAt laps (cubeRoot eps) (sLog eps)) -
          lam ^ ((order : ℝ) + 3 / 2) * Hplus lam - W| ≤ W / 2) := by
    have hW_pos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) := by
      filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0] with eps heps hsLp
      exact mul_pos (mul_pos (mul_pos two_pos hγ_pos) (pow_pos heps _)) (action_pos hsLp)
    -- Uniform upper bound on `eps * (P(sDeep) - P(sLog)) - λ^(n+3/2) H_+(λ) - 2γ ε^(p+2) action(sLog)`!
    let sHi : ℝ → ℝ := fun eps => eps ^ e.alpha * (uPlus + r) / cubeRoot eps ^ 2
    have hsHi_hi : Tendsto (fun eps => cubeRoot eps ^ 2 * sHi eps) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const (uPlus + r)
      rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
      refine h.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
      dsimp only [sHi, Function.comp_apply, id_eq]
      have hδp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      field_simp [hδp.ne']
    have hord : ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog eps ≤ sHi eps := by
      filter_upwards [self_mem_nhdsWithin, hlog_small.eventually (Iio_mem_nhds hu1_pos)] with eps (heps : 0 < eps) hlt
      have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      have h1 : cubeRoot eps ^ 2 * sLog eps < eps ^ e.alpha * (uPlus - r) := by
        linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos heps e.alpha)).mp hlt]
      rw [show sHi eps = eps ^ e.alpha * (uPlus + r) / cubeRoot eps ^ 2 from rfl, le_div_iff₀' (sq_pos_of_pos hδ)]
      linarith [mul_le_mul_of_nonneg_left (by linarith : uPlus - r ≤ uPlus + r) (Real.rpow_pos_of_pos heps e.alpha).le]
    have hprec_int := Assembled.interval_eventually_escaping hp_ev hsLog_low hsHi_hi hord
    have hbias_int := Assembled.interval_eventually_escaping hB_bias hsLog_low hsHi_hi hord
    have hproj_int := Assembled.interval_eventually_escaping
      (built.projection inputs.shape inputs.bias inputs.units) hsLog_low hsHi_hi hord
    have hred_c_int := Assembled.interval_eventually_escaping
      (Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac) hsLog_low hsHi_hi hord
    have heps_bias : ∀ᶠ eps in 𝓝[>] (0 : ℝ), max B_bias 0 * eps ^ (order + 1) ≤ s.aMax / 4 := by
      have h := (((tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow
        (order + 1)).const_mul (max B_bias 0))
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero] at h
      exact h.eventually (Iic_mem_nhds (by linarith [s.aMax_pos]))
    have hC2_I := Assembled.edge_window_C2 built inputs s sb series fac e hu1_pos (by linarith : uPlus - r ≤ uPlus + r)
    -- Shrink `r`? Even better: take `r1 ≤ r` where `deriv e.poly > deriv e.poly uPlus / 2 > 0`!
    have hd_e_pos : ∀ᶠ u in 𝓝 uPlus, deriv e.poly uPlus / 2 < deriv e.poly u :=
      (contDiff_infty_iff_deriv.mp e.poly_contDiff).2.continuous.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (half_lt_self hd_u))
    obtain ⟨rE, hrE, hrE_sub⟩ := Metric.eventually_nhds_iff.mp hd_e_pos
    let r' := min r (rE / 2)
    have hr'_pos : 0 < r' := lt_min hr_pos (half_pos hrE)
    have hr'_le : r' ≤ r := min_le_left _ _
    have hde_lb : ∀ u ∈ Icc (uPlus - r') (uPlus + r'), deriv e.poly uPlus / 2 < deriv e.poly u := fun u hu =>
      hrE_sub (by rw [Real.dist_eq, abs_lt]; have : r' ≤ rE / 2 := min_le_right _ _; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hC2_r' := hC2_I (deriv e.poly uPlus / 4) (by positivity)
    have hQ0_near := (hQ0_cd.continuous.continuousAt (x := (0, 0))).tendsto.eventually
      (by rw [hQ0_00]; exact Metric.ball_mem_nhds P.gammaCoeff (show 0 < P.gammaCoeff / 8 by positivity))
    obtain ⟨ρ0, hρ0, hρ0_sub⟩ := Metric.eventually_nhds_iff.mp hQ0_near
    obtain ⟨M_lip, hMlip_pos, hlip⟩ := foldSplit_J0_lip s
    let K_V : ℝ := coeff * (uPlus + r) ^ order + |P.betaCoeff| * (uPlus + r) ^ P.mBeta + |P.gammaCoeff| + 1
    have hV_le_p1 : ∀ {eps d : ℝ}, 0 < eps → eps ≤ 1 → 0 ≤ d → d ≤ lamOf eps * (uPlus + r) →
        P.scaleV d eps ≤ K_V * eps ^ (P.pGamma + 1) := fun {eps d} heps _ hd0 hd_le => by
      have h1 : lamOf eps ^ order = eps ^ (P.pGamma + 1) := by
        dsimp only [lamOf]
        have hord_cast : (order : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hn_eq
        have harg : 1 / (q : ℝ) * (order : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) := by
          rw [hord_cast]; field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0)]
        rw [hα_eq, ← Real.rpow_natCast (eps ^ (1 / (q : ℝ))) order, ← Real.rpow_mul heps.le, harg, Real.rpow_natCast]
      have h2 : eps * lamOf eps ^ P.mBeta = eps ^ (P.pGamma + 1) := by
        dsimp only [lamOf]; rw [hα_eq, hm_eq, ← Real.rpow_natCast (eps ^ _), ← Real.rpow_mul heps.le,
          show 1 / (q : ℝ) * ((P.pGamma * q : ℕ) : ℝ) = (P.pGamma : ℝ) by
            push_cast; field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0)], Real.rpow_natCast, pow_succ]; ring
      unfold PeriodPolyData.scaleV K_V
      have ht1 : |coeff| * d ^ order ≤ coeff * (uPlus + r) ^ order * eps ^ (P.pGamma + 1) := by
        rw [abs_of_pos inputs.positive]
        calc coeff * d ^ order ≤ coeff * (lamOf eps * (uPlus + r)) ^ order :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd_le _) inputs.positive.le
          _ = coeff * (uPlus + r) ^ order * lamOf eps ^ order := by rw [mul_pow]; ring
          _ = _ := by rw [h1]
      have ht2 : |P.betaCoeff| * eps * d ^ P.mBeta ≤ |P.betaCoeff| * (uPlus + r) ^ P.mBeta * eps ^ (P.pGamma + 1) := by
        calc |P.betaCoeff| * eps * d ^ P.mBeta
            ≤ |P.betaCoeff| * eps * (lamOf eps * (uPlus + r)) ^ P.mBeta :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd_le _) (by positivity)
          _ = |P.betaCoeff| * (uPlus + r) ^ P.mBeta * (eps * lamOf eps ^ P.mBeta) := by rw [mul_pow]; ring
          _ = _ := by rw [h2]
      linarith [pow_pos heps (P.pGamma + 1)]
    have haBar_small : ∀ᶠ eps in 𝓝[>] (0 : ℝ), |Central.partialBias terms order eps| ≤ s.aMax / 4 := by
      have hcont : Continuous (fun eps => |Central.partialBias terms order eps|) := by
        unfold Central.partialBias
        exact (by fun_prop : Continuous fun eps : ℝ =>
          ∑ index ∈ Finset.range order, eps ^ (index + 1) * Central.convolution terms index 0).abs
      have ht := hcont.tendsto 0
      have hz : Central.partialBias terms order 0 = 0 := by
        unfold Central.partialBias; exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (Nat.succ_ne_zero _), zero_mul]
      rw [hz, abs_zero] at ht
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by linarith [s.aMax_pos]))
    have hlim_ex : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 5 * P.gammaCoeff * eps ^ (P.pGamma + 2) ≤
        (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
      filter_upwards [self_mem_nhdsWithin,
        (action_grows.comp (show Tendsto (fun eps => (cubeRoot eps, sLog eps)) (𝓝[>] 0) escaping from
          (⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin, hsLog_low, hsLog_shallow⟩ : Scale _ _ _).toward)).eventually_ge_atTop 20]
        with eps heps hact
      have hpos_ge : 0 ≤ P.gammaCoeff * eps ^ (P.pGamma + 2) := mul_nonneg hγ_pos.le (pow_pos heps _).le
      have hW0 : 0 ≤ 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) := by
        rw [mul_assoc]; exact mul_nonneg (by norm_num) hpos_ge
      calc 5 * P.gammaCoeff * eps ^ (P.pGamma + 2)
          ≤ (1 / 8) * (20 * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2))) := by
            rw [show (1 / 8) * (20 * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2))) =
              5 * P.gammaCoeff * eps ^ (P.pGamma + 2) by ring]
        _ ≤ (1 / 8) * (action (sLog eps) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hact hW0) (by norm_num)
        _ = (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by ring
    have hlim_prec : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        2 * √2 * C_p * K_V * eps ^ (P.pGamma + 1) * (2 * eps * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps)) ≤
        (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
      have hact_inf : Tendsto (fun eps => action (sLog eps)) (𝓝[>] 0) atTop :=
        action_grows.comp (show Tendsto (fun eps => (cubeRoot eps, sLog eps)) (𝓝[>] 0) escaping from
          (⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin, hsLog_low, hsLog_shallow⟩ : Scale _ _ _).toward)
      have hq0 : Tendsto (fun eps => (2 * √2 * C_p * K_V) * (2 * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa / action (sLog eps)) /
          (2 * P.gammaCoeff * action (sLog eps))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun eps => 2 * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa / action (sLog eps)) (𝓝[>] 0) (𝓝 0) := by
          have ha : Tendsto (fun eps => 2 * √(lamOf eps * (uPlus + r))) (𝓝[>] 0) (𝓝 0) := by
            have hlam_m : Tendsto (fun eps => lamOf eps * (uPlus + r)) (𝓝[>] 0) (𝓝 0) := by
              have h := (hlam_0.mono_right nhdsWithin_le_nhds).mul_const (uPlus + r)
              rwa [zero_mul] at h
            have hsq : Tendsto (fun eps => √(lamOf eps * (uPlus + r))) (𝓝[>] 0) (𝓝 0) := by
              have h := (Real.continuous_sqrt.tendsto 0).comp hlam_m
              rwa [Real.sqrt_zero] at h
            have h := hsq.const_mul 2
            rwa [mul_zero] at h
          have hb : Tendsto (fun eps => (2 / 3) * kappa / action (sLog eps)) (𝓝[>] 0) (𝓝 0) :=
            tendsto_const_nhds.div_atTop hact_inf
          simpa only [add_zero] using ha.add hb
        exact (h1.const_mul _).div_atTop (hact_inf.const_mul_atTop (by positivity : 0 < 2 * P.gammaCoeff))
      filter_upwards [self_mem_nhdsWithin, hsLog_low.eventually_gt_atTop 0,
        hq0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with eps (heps : 0 < eps) hsLp hle
      have hW : 0 < 2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) :=
        mul_pos (mul_pos (mul_pos two_pos hγ_pos) (pow_pos heps _)) (action_pos hsLp)
      have hdiv : (2 * √2 * C_p * K_V) * (2 * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa / action (sLog eps)) ≤
          (1 / 8) * (2 * P.gammaCoeff * action (sLog eps)) :=
        (div_le_iff₀ (mul_pos (mul_pos two_pos hγ_pos) (action_pos hsLp))).mp hle
      have hmul := mul_le_mul_of_nonneg_right hdiv (pow_pos heps (P.pGamma + 2)).le
      have heq_l : (2 * √2 * C_p * K_V) * (2 * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa / action (sLog eps)) *
          eps ^ (P.pGamma + 2) =
          2 * √2 * C_p * K_V * eps ^ (P.pGamma + 1) * (2 * eps * √(lamOf eps * (uPlus + r)) + (2 / 3) * kappa * eps / action (sLog eps)) := by
        rw [pow_succ]; ring
      rw [← heq_l]
      exact hmul.trans_eq (by ring)
    have hlim_bias : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        2 * √2 * M_lip * max B_bias 0 * eps ^ (order + 1) * (2 / 3) * (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ) ≤
        (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
      have hact_inf : Tendsto (fun eps => action (sLog eps)) (𝓝[>] 0) atTop :=
        action_grows.comp (show Tendsto (fun eps => (cubeRoot eps, sLog eps)) (𝓝[>] 0) escaping from
          (⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin, hsLog_low, hsLog_shallow⟩ : Scale _ _ _).toward)
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one),
        hact_inf.eventually_ge_atTop (max 1 (8 * (2 * √2 * M_lip * max B_bias 0 * (2 / 3) * (uPlus + r) ^ (3 / 2 : ℝ)) / (2 * P.gammaCoeff)))]
        with eps (heps : 0 < eps) heps1 hact
      have hlam_le1 : lamOf eps ≤ 1 := Real.rpow_le_one heps.le heps1 e.alpha_pos.le
      have hlam_r : (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ) ≤ (uPlus + r) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (by linarith) hlam_le1) (by norm_num)
      have heps_le : eps ^ (order + 1) ≤ eps ^ (P.pGamma + 2) := by
        apply pow_le_pow_of_le_one heps.le heps1
        have h1 : 2 * (P.pGamma + 1) ≤ (P.pGamma + 1) * q := by
          rw [mul_comm (P.pGamma + 1) q]; exact Nat.mul_le_mul_right _ hq
        have h2 : 2 * (P.pGamma + 1) ≤ order := h1.trans_eq hn_eq.symm
        omega
      have hact_bd : 8 * (2 * √2 * M_lip * max B_bias 0 * (2 / 3) * (uPlus + r) ^ (3 / 2 : ℝ)) ≤
          2 * P.gammaCoeff * action (sLog eps) := by
        have := (div_le_iff₀ (show 0 < 2 * P.gammaCoeff by positivity)).mp ((le_max_right _ _).trans hact)
        linarith
      have hpref_nn : 0 ≤ 2 * √2 * M_lip * max B_bias 0 * (2 / 3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hMlip_pos.le)
          (le_max_right B_bias 0)) (by norm_num)
      have hX_le : 2 * √2 * M_lip * max B_bias 0 * (2 / 3) * (uPlus + r) ^ (3 / 2 : ℝ) ≤
          (1 / 8) * (2 * P.gammaCoeff * action (sLog eps)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' (by norm_num : (0 : ℝ) < 8)]
        exact hact_bd
      have hlu_nn : 0 ≤ (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg (mul_nonneg (Real.rpow_pos_of_pos heps e.alpha).le (by linarith only [huPlus, hr_pos])) _
      have heps_p2_nn : 0 ≤ eps ^ (P.pGamma + 2) := (pow_pos heps (P.pGamma + 2)).le
      have hstep1 : 2 * √2 * M_lip * max B_bias 0 * eps ^ (order + 1) * (2 / 3) * (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ) =
          (2 * √2 * M_lip * max B_bias 0 * (2 / 3)) * (eps ^ (order + 1) * (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ)) := by ring
      have hstep2 : eps ^ (order + 1) * (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ) ≤
          eps ^ (P.pGamma + 2) * (uPlus + r) ^ (3 / 2 : ℝ) :=
        mul_le_mul heps_le hlam_r hlu_nn heps_p2_nn
      have hstep3 : (2 * √2 * M_lip * max B_bias 0 * (2 / 3)) * (eps ^ (order + 1) * (lamOf eps * (uPlus + r)) ^ (3 / 2 : ℝ)) ≤
          (2 * √2 * M_lip * max B_bias 0 * (2 / 3)) * (eps ^ (P.pGamma + 2) * (uPlus + r) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep2 hpref_nn
      have hstep4 : (2 * √2 * M_lip * max B_bias 0 * (2 / 3)) * (eps ^ (P.pGamma + 2) * (uPlus + r) ^ (3 / 2 : ℝ)) =
          (2 * √2 * M_lip * max B_bias 0 * (2 / 3) * (uPlus + r) ^ (3 / 2 : ℝ)) * eps ^ (P.pGamma + 2) := by ring
      have hstep5 : (2 * √2 * M_lip * max B_bias 0 * (2 / 3) * (uPlus + r) ^ (3 / 2 : ℝ)) * eps ^ (P.pGamma + 2) ≤
          (1 / 8) * (2 * P.gammaCoeff * action (sLog eps)) * eps ^ (P.pGamma + 2) :=
        mul_le_mul_of_nonneg_right hX_le heps_p2_nn
      have hstep6 : (1 / 8) * (2 * P.gammaCoeff * action (sLog eps)) * eps ^ (P.pGamma + 2) =
          (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by ring
      exact hstep1.le.trans (hstep3.trans (hstep4.le.trans (hstep5.trans hstep6.le)))
    have huFn_t : Tendsto (fun eps => uFn (lamOf eps)) (𝓝[>] 0) (𝓝 uPlus) := by
      rw [← huFn_0]; exact (huFn_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hlam_0
    have huFn_in'_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), uFn (lamOf eps) ∈ Ioo (uPlus - r') (uPlus + r') :=
      huFn_t.eventually (Ioo_mem_nhds (by linarith only [hr'_pos] : uPlus - r' < uPlus)
        (by linarith only [hr'_pos] : uPlus < uPlus + r'))
    have hsD_in'_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha ∈ Ioo (uPlus - r') (uPlus + r') :=
      hsDeep_lim.eventually (Ioo_mem_nhds (by linarith : uPlus - r' < uPlus) (by linarith : uPlus < uPlus + r'))
    have hlam_drop_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), lamOf eps < s.dDrop / (2 * (uPlus + r)) :=
      (hlam_0.mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (div_pos (s.dMax_pos.trans_le s.dMax_le_dDrop) (by linarith : 0 < 2 * (uPlus + r))))
    have hfilt1 := Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps) <|
      ((tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one)).and <|
      hlam_pow_q.and <| (hlam_0.eventually hQ0_max).and <| hex_ev.and <| hprec_int.and <| hbias_int.and <| hproj_int.and <| hred_c_int.and <|
      (hlam_0.eventually hQ0_eq).and <| (hlam_0.eventually (Ioo_mem_nhdsGT (half_pos hρ0)))
    have hfilt2 := (hlog_small.eventually (Iio_mem_nhds (lt_min hu1_pos (half_pos hρ0)))).and <|
      (hsLog_low.eventually_gt_atTop 0).and <|
      (hsDeep_lim.eventually (Icc_mem_nhds (by linarith : uPlus - r < uPlus) (by linarith : uPlus < uPlus + r))).and <|
      haBar_small.and <| hlam_drop_ev.and <|
      hlim_ex.and <| hlim_prec.and <| hlim_bias.and <| hW_pos.and <| heps_bias.and <|
      hC2_r'.and <| hsDeep_crit.and <| huFn_in'_ev.and hsD_in'_ev
    have hJ0_cont (eps' : ℝ) : Continuous (fun p : Plane => s.J0_fn p.1 p.2 eps') := by
      unfold FoldSplit.J0_fn
      have h1 : Continuous (fun p : Plane => s.C_a p.1 p.2) := s.C_a_cd.continuous
      have h_d : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞) (fun x : Plane × ℝ => x.1.1) :=
        contDiff_fst.comp contDiff_fst
      have h_a : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞) (fun x : Plane × ℝ => x.1.2) :=
        contDiff_snd.comp contDiff_fst
      have h_w2 : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞) (fun x : Plane × ℝ => x.1.1 * x.2 ^ 2) :=
        h_d.mul (contDiff_snd.pow 2)
      have hfam : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞)
          (fun x : Plane × ℝ => (x.1.2 * s.E1 (x.1.1 * x.2 ^ 2) + s.E2 (x.1.1 * x.2 ^ 2)) *
            s.E_a_derivD (x.1.1 * x.2 ^ 2) x.1.1 x.1.2) :=
        (((h_a.mul ((s.E1_cd.of_le (by exact_mod_cast (by omega : 2 * order + 10 ≤ 2 * order + 12))).comp h_w2)).add
          ((s.E2_cd.of_le (by exact_mod_cast (by omega : 2 * order + 10 ≤ 2 * order + 12))).comp h_w2)).mul
          (s.E_a_derivD_cd.comp ((h_w2.prodMk h_d).prodMk h_a)))
      exact h1.add (continuous_const.mul hfam.parametric_intervalIntegral.continuous)
    filter_upwards [hfilt1, hfilt2] with eps
      ⟨heps, heps1, hlam_q, hQm, hex, hp_i, hb_i, hprj_i, hr_i, hQ0_e, hlam_ρ⟩
      ⟨hd_lt, hsLp, hsD_in, haB_s, hlam_drop, hex_le, hpr_le, hbi_le, hWp, hb_small, hc2_r', hsD_crit, huFn_in', huD_in'⟩
    have heps : 0 < eps := heps
    let δ := cubeRoot eps; let lam := lamOf eps
    have hδ : 0 < δ := Real.rpow_pos_of_pos heps _
    have hlam_p : 0 < lam := Real.rpow_pos_of_pos heps _
    let dLog := δ ^ 2 * sLog eps
    let uD := dLog / lam -- wait: `uD = dLog / lam`, `uDeep = δ² * sDeep / lam`
    let uDeep := δ ^ 2 * sDeep eps / lam
    have hdLog_p : 0 < dLog := by dsimp [dLog]; positivity
    have hdLog_lt : dLog < lam * (uPlus - r) := by
      have h1 : dLog / lam < uPlus - r := hd_lt.trans_le (min_le_left _ _)
      linarith [(div_lt_iff₀ hlam_p).mp h1]
    have hd_upper (u : ℝ) (hu : u ∈ Icc (uPlus - r) (uPlus + r)) : lam * u ≤ s.dDrop / 2 := by
      have := mul_le_mul_of_nonneg_left hu.2 hlam_p.le
      have h2 := (lt_div_iff₀ (show 0 < 2 * (uPlus + r) by positivity)).mp hlam_drop
      linarith
    have hlam_n_eq : lam ^ order = eps ^ (P.pGamma + 1) := by
      dsimp only [lam, lamOf]
      have hord_cast : (order : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hn_eq
      have harg : 1 / (q : ℝ) * (order : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) := by
        rw [hord_cast]; field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0)]
      rw [hα_eq, ← Real.rpow_natCast (eps ^ (1 / (q : ℝ))) order, ← Real.rpow_mul heps.le, harg, Real.rpow_natCast]
    have hlam_n32 : lam ^ ((order : ℝ) + 3 / 2) = lam ^ order * lam ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_add hlam_p, Real.rpow_natCast]
    have hpw_dLog : dLog ^ (3 / 2 : ℝ) = eps * sLog eps ^ (3 / 2 : ℝ) := by
      dsimp only [dLog]
      rw [Real.mul_rpow (sq_nonneg _) hsLp.le, ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ.le, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, cubeRoot_cube heps]
    have hdLog_32_eq : 2 * √2 * (2 / 3) * P.gammaCoeff * eps ^ (P.pGamma + 1) * dLog ^ (3 / 2 : ℝ) =
        2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) := by
      rw [hpw_dLog, action_power hsLp]; unfold kappa; rw [pow_succ]; ring
    -- Apply lower-limit correction bound on `[0, dLog]`!
    have hcorr_bd : |2 * √2 * (∫ d in (0 : ℝ)..dLog, √d * s.J0_fn d (Central.partialBias terms order eps) eps) -
        2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)| ≤
        (1 / 8) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) := by
      have hsub_c : (∫ d in (0 : ℝ)..dLog, √d * s.J0_fn d (Central.partialBias terms order eps) eps) =
          lam ^ order * lam ^ (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..(dLog / lam), √v * Q0 lam v := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun d => √d * s.J0_fn d (Central.partialBias terms order eps) eps) (a := 0) (b := dLog / lam) hlam_p.ne'
        simp only [smul_eq_mul, mul_zero, mul_div_cancel₀ _ hlam_p.ne'] at hcomp
        rw [show (∫ d in (0 : ℝ)..dLog, _) = lam * ∫ v in (0 : ℝ)..(dLog / lam),
            √(lam * v) * s.J0_fn (lam * v) (Central.partialBias terms order eps) eps by
              rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hlam_p.ne', one_mul]]
        have hcong : ∀ v ∈ uIcc (0 : ℝ) (dLog / lam),
            √(lam * v) * s.J0_fn (lam * v) (Central.partialBias terms order eps) eps =
            lam ^ (1 / 2 : ℝ) * lam ^ order * (√v * Q0 lam v) := fun v hv => by
          rw [uIcc_of_le (by positivity)] at hv
          have hv_le : v ≤ uPlus + 1 := by
            have h1 : dLog / lam ≤ uPlus - r := (div_le_iff₀ hlam_p).mpr (by linarith only [hdLog_lt])
            linarith only [hv.2, h1, hr_pos]
          have hq := hQ0_e v ⟨hv.1, hv_le⟩
          rw [hlam_q] at hq
          change √(lam * v) * s.J0_fn (lam * v) (Central.partialBias terms order eps) eps =
            lam ^ (1 / 2 : ℝ) * lam ^ order * (√v * Q0 lam v)
          have hq' : Q0 lam v = s.J0_fn (lam * v) (Central.partialBias terms order eps) eps / lam ^ order := hq
          rw [hq', Real.sqrt_mul hlam_p.le, Real.sqrt_eq_rpow lam]
          field_simp [(pow_pos hlam_p order).ne']
        rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_const_mul]
        rw [show lam ^ (3 / 2 : ℝ) = lam * lam ^ (1 / 2 : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlam_p, Real.rpow_one]]
        ring
      have hsq_d : (∫ v in (0 : ℝ)..(dLog / lam), √v) = (2 / 3) * (dLog / lam) ^ (3 / 2 : ℝ) :=
        integral_sqrt_zero (dLog / lam) (by positivity)
      have hconst_d : 2 * √2 * (lam ^ order * lam ^ (3 / 2 : ℝ) * (P.gammaCoeff * ∫ v in (0 : ℝ)..(dLog / lam), √v)) =
          2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps) := by
        rw [hsq_d, hlam_n_eq, Real.div_rpow hdLog_p.le hlam_p.le, mul_assoc (eps ^ (P.pGamma + 1)),
          show lam ^ (3 / 2 : ℝ) * (P.gammaCoeff * (2 / 3 * (dLog ^ (3 / 2 : ℝ) / lam ^ (3 / 2 : ℝ)))) =
            (2 / 3) * P.gammaCoeff * dLog ^ (3 / 2 : ℝ) by field_simp [(Real.rpow_pos_of_pos hlam_p _).ne'],
          ← hdLog_32_eq]
        ring
      rw [hsub_c, ← hconst_d]
      have hdiff_c : (∫ v in (0 : ℝ)..(dLog / lam), √v * Q0 lam v) -
          P.gammaCoeff * ∫ v in (0 : ℝ)..(dLog / lam), √v =
          ∫ v in (0 : ℝ)..(dLog / lam), √v * (Q0 lam v - P.gammaCoeff) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
        · exact intervalIntegral.integral_congr fun v _ => by ring
        · exact (Real.continuous_sqrt.mul (hQ0_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
        · exact (continuous_const.mul Real.continuous_sqrt).intervalIntegrable _ _
      rw [show 2 * √2 * (lam ^ order * lam ^ (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..(dLog / lam), √v * Q0 lam v) -
          2 * √2 * (lam ^ order * lam ^ (3 / 2 : ℝ) * (P.gammaCoeff * ∫ v in (0 : ℝ)..(dLog / lam), √v)) =
          2 * √2 * lam ^ order * lam ^ (3 / 2 : ℝ) *
            ∫ v in (0 : ℝ)..(dLog / lam), √v * (Q0 lam v - P.gammaCoeff) by rw [← hdiff_c]; ring]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √2 * lam ^ order * lam ^ (3 / 2 : ℝ))]
      have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity : 0 ≤ dLog / lam)
        (f := fun v => √v * (Q0 lam v - P.gammaCoeff))
      have hmono : (∫ v in (0 : ℝ)..(dLog / lam), |√v * (Q0 lam v - P.gammaCoeff)|) ≤
          (P.gammaCoeff / 8) * ∫ v in (0 : ℝ)..(dLog / lam), √v := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by positivity)
          ((Real.continuous_sqrt.mul ((hQ0_cd.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const)).abs.intervalIntegrable _ _)
          ((Real.continuous_sqrt.intervalIntegrable _ _).const_mul _) fun v hv => ?_
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hd_pt : dist (lam, v) (0, 0) < ρ0 := by
          rw [Prod.dist_eq]; refine max_lt ?_ ?_
          · rw [Real.dist_eq, sub_zero, abs_of_pos hlam_p]; linarith [hlam_ρ.2]
          · rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
            exact hv.2.trans_lt (hd_lt.trans_le (min_le_right _ _)) |>.trans (by linarith)
        exact (by simpa [Metric.mem_ball, Real.dist_eq] using hρ0_sub hd_pt : |Q0 lam v - P.gammaCoeff| < P.gammaCoeff / 8).le
      calc 2 * √2 * lam ^ order * lam ^ (3 / 2 : ℝ) * |∫ v in (0 : ℝ)..(dLog / lam), _|
          ≤ 2 * √2 * lam ^ order * lam ^ (3 / 2 : ℝ) * ((P.gammaCoeff / 8) * ∫ v in (0 : ℝ)..(dLog / lam), √v) :=
            mul_le_mul_of_nonneg_left (hnorm.trans hmono) (by positivity)
        _ = (1 / 8) * (2 * √2 * (lam ^ order * lam ^ (3 / 2 : ℝ) * (P.gammaCoeff * ∫ v in (0 : ℝ)..(dLog / lam), √v))) := by ring
    have huPr_nn : 0 ≤ uPlus + r := by linarith only [huPlus, hr_pos]
    have hKV_nn : 0 ≤ K_V :=
      add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg inputs.positive.le (pow_nonneg huPr_nn order))
        (mul_nonneg (abs_nonneg P.betaCoeff) (pow_nonneg huPr_nn P.mBeta)))
        (abs_nonneg P.gammaCoeff)) (by norm_num)
    have hdiff_at (u : ℝ) (hu : u ∈ Icc (uPlus - r) (uPlus + r)) :
        |eps * (route.periodAt laps δ (lam * u / δ ^ 2) - route.periodAt laps δ (sLog eps)) -
          lam ^ ((order : ℝ) + 3 / 2) * H0 lam u -
          2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)| ≤
        (1 / 2) * (2 * P.gammaCoeff * eps ^ (P.pGamma + 2) * action (sLog eps)) :=
      resonance_diff_at s P inputs.positive hγ_pos Q0 H0 hQ0_cd hH0_eq_int hJ0_cont sLog sHi uPlus r
        huPlus hr_pos hu1_pos hu2_le eps δ lam heps heps1 hδ rfl hlam_p hlam_q hlam_n_eq
        hdLog_p hdLog_lt hsLp hd_upper hQ0_e rfl
        (fun t ht => (hr_i t ht).2.2.1) hprj_i
        C_p K_V M_lip B_bias hCp hMlip_pos
        (fun t ht => by have h := (hp_i t ht 0 (by omega)).1; simpa only [logOp_zero] using h)
        hb_i (fun d hd0 hd_le => hV_le_p1 heps heps1 hd0 hd_le) hKV_nn haB_s hb_small hlip
        hcorr_bd hex_le hpr_le hbi_le hex u hu
    -- Upper/lower sandwich using `uDeep` and `uFn lam`!
    have hupper := hdiff_at uDeep hsD_in
    have hsd_eq : lam * uDeep / δ ^ 2 = sDeep eps := by
      dsimp [uDeep]
      rw [mul_div_cancel₀ _ hlam_p.ne']
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne')
    rw [hsd_eq] at hupper
    have hH_le : lam ^ ((order : ℝ) + 3 / 2) * H0 lam uDeep ≤ lam ^ ((order : ℝ) + 3 / 2) * Hplus lam :=
      mul_le_mul_of_nonneg_left (hQm.2 uDeep hsD_in) (by positivity)
    have hP_ge : route.periodAt laps δ (lam * uFn lam / δ ^ 2) ≤ route.periodAt laps δ (sDeep eps) :=
      resonance_period_ge heps hδ hlam_p hd_u (by linarith only [hu1_pos, hr'_le] : 0 < uPlus - r')
        (hdLog_lt.le.trans (mul_le_mul_of_nonneg_left (by linarith only [hr'_le] : uPlus - r ≤ uPlus - r') hlam_p.le))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hr'_le] : uPlus + r' ≤ uPlus + r) hlam_p.le) (sq_nonneg _))
        hsd_eq hsD_crit huFn_in' huD_in'
        (fun u hu => ⟨(hc2_r' u ⟨by linarith only [hu.1, hr'_le], by linarith only [hu.2, hr'_le]⟩).1,
          (hc2_r' u ⟨by linarith only [hu.1, hr'_le], by linarith only [hu.2, hr'_le]⟩).2.2.1,
          hde_lb u hu⟩) hprj_i
    have hlower := hdiff_at (uFn lam) (Ioo_subset_Icc_self hQm.1)
    have hlo_eq : H0 lam (uFn lam) = Hplus lam := rfl
    rw [hlo_eq] at hlower
    rw [abs_le]; constructor
    · have hpm : eps * (route.periodAt laps δ (lam * uFn lam / δ ^ 2) - route.periodAt laps δ (sLog eps)) ≤
          eps * (route.periodAt laps δ (sDeep eps) - route.periodAt laps δ (sLog eps)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hP_ge _) heps.le
      linarith only [hpm, (abs_le.mp hlower).1]
    · linarith only [(abs_le.mp hupper).2, hH_le]
  exact resonance_taylor_dichotomy P e hq hq_le_ord hn_eq hα_eq hγ_pos hHplus_cd hHplus_0
    hsLog_low hsLog_shallow hsLog_act hQ0_sign

/-! ### Part 4: Distinct heights of any two local maxima (`Assembled.two_peaks_distinct_heights`) -/

/-- If a `LabelCriticalSummary` ever produces two local maxima `t1 < t2` on `labelSet`,
then for all sufficiently small `ε > 0` their periods strictly differ (`P(t1) ≠ P(t2)`),
so the maximizer on `labelSet` is unique! -/
theorem Assembled.two_peaks_distinct_heights {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ} {threshold depth size cost : ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (window : CriticalWindow route laps lower upper order threshold depth size cost)
    (summary : LabelCriticalSummary route laps (s.periodPoly terms) threshold depth) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let δ := cubeRoot eps
      ∀ t1 ∈ labelSet threshold depth δ, ∀ t2 ∈ labelSet threshold depth δ,
        t1 < t2 →
        IsLocalMax (route.periodAt laps δ) t1 →
        IsLocalMax (route.periodAt laps δ) t2 →
        route.periodAt laps δ t1 ≠ route.periodAt laps δ t2 := by
  let P := s.periodPoly terms
  have hc : 0 < coeff := inputs.positive
  by_cases hex_two : ∃ᶠ eps in 𝓝[>] (0 : ℝ),
      ∃ t1 ∈ labelSet threshold depth (cubeRoot eps),
      ∃ t2 ∈ labelSet threshold depth (cubeRoot eps),
      t1 < t2 ∧
      IsLocalMax (route.periodAt laps (cubeRoot eps)) t1 ∧
      IsLocalMax (route.periodAt laps (cubeRoot eps)) t2
  · -- Extract `two_max_structure` facts from one witness!
    obtain ⟨eps0, ⟨t1_0, ht1_0, t2_0, ht2_0, hlt_0, hm1_0, hm2_0⟩, htw⟩ :=
      (hex_two.and_eventually summary.two_max_structure).exists
    obtain ⟨hbc, hord2, hB, hG, hm_pos, hm_lt, hβ_neg, hγ_pos, h3p_lt, hI, hJ, hNu, hbc_eq, hmp_le,
      e0, he0_m, he0_1, he0_2, hα0, hh0, u0, hu0, hz0, hu0_d⟩ := htw t1_0 ht1_0 t2_0 ht2_0 hlt_0 hm1_0 hm2_0
    obtain ⟨sLog, hsLog_act, hsLog_ev⟩ := summary.log_max hbc
    have hsLog_low : Tendsto sLog (𝓝[>] 0) atTop := by
      have hact_inf : Tendsto (fun eps => action (sLog eps)) (𝓝[>] 0) atTop := by
        have hpos : 0 < 1 + (P.logNu : ℝ) := by positivity
        refine tendsto_atTop_mono' _ ?_
          ((logWidth_grows.comp cubeRoot_limit).const_mul_atTop (half_pos hpos))
        filter_upwards [hsLog_act.eventually (Ici_mem_nhds (half_lt_self hpos)),
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps hle hlw
        exact (le_div_iff₀ hlw).mp hle
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (hact_inf.atTop_div_const kappa_pos) |>.congr' <|
          hsLog_ev.mono fun eps h => by
            dsimp only [Function.comp_apply]
            exact fromAction_action (window.high.trans h.1.1)
    have hsLog_shallow : Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps) (𝓝[>] 0) (𝓝 0) := by
      have hle_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          action (sLog eps) ≤ (2 + (P.logNu : ℝ)) * logWidth (cubeRoot eps) := by
        filter_upwards [hsLog_act.eventually (Iic_mem_nhds (by linarith : 1 + (P.logNu : ℝ) < 2 + (P.logNu : ℝ))),
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps h hlw
        exact (div_le_iff₀ hlw).mp h
      have hrat0 : Tendsto (fun eps =>
          ((2 + (P.logNu : ℝ)) / (3 * kappa) * (Real.log eps⁻¹ / eps⁻¹)) ^ ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
        have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
          tendsto_inv_nhdsGT_zero).const_mul ((2 + (P.logNu : ℝ)) / (3 * kappa))
        simp only [Real.rpow_one, mul_zero] at hl
        have hcomp := (Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hl
        rw [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at hcomp
        exact hcomp.congr fun _ => rfl
      refine squeeze_zero' ?_ ?_ hrat0
      · filter_upwards [self_mem_nhdsWithin, hsLog_ev] with eps heps h
        exact mul_nonneg (sq_nonneg _) (window.high.trans h.1.1).le
      · filter_upwards [self_mem_nhdsWithin, hsLog_ev, hle_ev] with eps (heps : 0 < eps) h hact
        have hs_p : 0 < sLog eps := window.high.trans h.1.1
        have hlw_eq : logWidth (cubeRoot eps) = Real.log eps⁻¹ / 3 := by
          unfold logWidth; rw [cubeRoot, ← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)]; ring
        have h1 : sLog eps ^ (3 / 2 : ℝ) ≤ (2 + (P.logNu : ℝ)) / (3 * kappa) * Real.log eps⁻¹ := by
          rw [action_power hs_p, hlw_eq] at hact
          have hne : kappa ≠ 0 := kappa_pos.ne'
          calc sLog eps ^ (3 / 2 : ℝ) = kappa * sLog eps ^ (3 / 2 : ℝ) / kappa := by field_simp [hne]
            _ ≤ ((2 + (P.logNu : ℝ)) * (Real.log eps⁻¹ / 3)) / kappa := div_le_div_of_nonneg_right hact kappa_pos.le
            _ = _ := by ring
        have h2 : cubeRoot eps ^ 2 * sLog eps = (eps * sLog eps ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow heps.le (by positivity), ← Real.rpow_mul hs_p.le,
            show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one, cubeRoot,
            ← Real.rpow_natCast (eps ^ ((3 : ℝ)⁻¹)) 2, ← Real.rpow_mul heps.le]
          congr 1; ring_nf
        rw [h2]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        calc eps * sLog eps ^ (3 / 2 : ℝ)
            ≤ eps * ((2 + (P.logNu : ℝ)) / (3 * kappa) * Real.log eps⁻¹) :=
              mul_le_mul_of_nonneg_left h1 heps.le
          _ = (2 + (P.logNu : ℝ)) / (3 * kappa) * (Real.log eps⁻¹ / eps⁻¹) := by
              rw [div_inv_eq_mul]; ring
    have hsLog_ord : Tendsto (fun eps => cubeRoot eps * sLog eps ^ order) (𝓝[>] 0) (𝓝 0) := by
      have hle_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          action (sLog eps) ≤ (2 + (P.logNu : ℝ)) * logWidth (cubeRoot eps) := by
        filter_upwards [hsLog_act.eventually (Iic_mem_nhds (by linarith : 1 + (P.logNu : ℝ) < 2 + (P.logNu : ℝ))),
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps h hlw
        exact (div_le_iff₀ hlw).mp h
      have hsum := PeriodPolyData.log_scale_small (order := order) (M := 2 + (P.logNu : ℝ))
        (cubeRoot_limit.eventually eventually_mem_nhdsWithin)
        (cubeRoot_limit.mono_right nhdsWithin_le_nhds) hsLog_low hle_ev
      have hsub := hsum.sub (tendsto_inv_atTop_zero.comp hsLog_low)
      rw [sub_zero] at hsub
      exact hsub.congr fun eps => by simp only [Function.comp_apply, add_sub_cancel_right]
    have hlog_small_of (α : ℝ) (hα_lt : α < 2 / 3) :
        Tendsto (fun eps => cubeRoot eps ^ 2 * sLog eps / eps ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hpos : 0 < 2 / 3 - α := by linarith
      have hle_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          action (sLog eps) ≤ (2 + (P.logNu : ℝ)) * logWidth (cubeRoot eps) := by
        filter_upwards [hsLog_act.eventually (Iic_mem_nhds (by linarith : 1 + (P.logNu : ℝ) < 2 + (P.logNu : ℝ))),
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps h hlw
        exact (div_le_iff₀ hlw).mp h
      have hmaj : Tendsto (fun eps =>
          ((2 + (P.logNu : ℝ)) / (3 * kappa)) ^ (2 / 3 : ℝ) *
          ((Real.log eps⁻¹) ^ (2 / 3 : ℝ) / (eps⁻¹) ^ (2 / 3 - α))) (𝓝[>] 0) (𝓝 0) := by
        have hl := ((isLittleO_log_rpow_atTop (show 0 < (3 / 2 : ℝ) * (2 / 3 - α) by linarith)).tendsto_div_nhds_zero.comp
          tendsto_inv_nhdsGT_zero)
        have hl' := ((Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hl).const_mul
          (((2 + (P.logNu : ℝ)) / (3 * kappa)) ^ (2 / 3 : ℝ))
        rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero] at hl'
        refine hl'.congr' ?_
        filter_upwards [self_mem_nhdsWithin, (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0]
          with eps (heps : 0 < eps) hlw
        have hln : 0 ≤ Real.log eps⁻¹ := by
          have hlw' : 0 < logWidth (cubeRoot eps) := hlw
          unfold logWidth cubeRoot at hlw'
          rw [← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)] at hlw'
          linarith
        dsimp only [Function.comp_apply]
        rw [Real.div_rpow hln (Real.rpow_pos_of_pos (inv_pos.mpr heps) _).le,
          ← Real.rpow_mul (inv_pos.mpr heps).le, show (3 / 2 : ℝ) * (2 / 3 - α) * (2 / 3) = 2 / 3 - α by ring]
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [self_mem_nhdsWithin, hsLog_ev] with eps heps h
        exact div_nonneg (mul_nonneg (sq_nonneg _) (window.high.trans h.1.1).le) (Real.rpow_pos_of_pos heps _).le
      · filter_upwards [self_mem_nhdsWithin, hsLog_ev, hle_ev,
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps (heps : 0 < eps) h hact hlw
        have hs_p : 0 < sLog eps := window.high.trans h.1.1
        have hlw_eq : logWidth (cubeRoot eps) = Real.log eps⁻¹ / 3 := by
          unfold logWidth; rw [cubeRoot, ← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)]; ring
        have h1 : sLog eps ^ (3 / 2 : ℝ) ≤ (2 + (P.logNu : ℝ)) / (3 * kappa) * Real.log eps⁻¹ := by
          rw [action_power hs_p, hlw_eq] at hact
          calc sLog eps ^ (3 / 2 : ℝ) = kappa * sLog eps ^ (3 / 2 : ℝ) / kappa := by field_simp [kappa_pos.ne']
            _ ≤ ((2 + (P.logNu : ℝ)) * (Real.log eps⁻¹ / 3)) / kappa := div_le_div_of_nonneg_right hact kappa_pos.le
            _ = _ := by ring
        have h2 : cubeRoot eps ^ 2 * sLog eps / eps ^ α =
            (sLog eps ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) / (eps⁻¹) ^ (2 / 3 - α) := by
          rw [← Real.rpow_mul hs_p.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]
          unfold cubeRoot
          rw [← Real.rpow_natCast (eps ^ ((3 : ℝ)⁻¹)) 2, ← Real.rpow_mul heps.le,
            Real.inv_rpow heps.le, ← Real.rpow_neg heps.le, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg heps.le,
            mul_comm (eps ^ _) (sLog eps), mul_assoc, ← Real.rpow_add heps]
          congr 1; rw [← Real.rpow_neg heps.le]; congr 1; push_cast; ring
        have hln : 0 ≤ Real.log eps⁻¹ := by
          have hlw' : 0 < logWidth (cubeRoot eps) := hlw
          rw [hlw_eq] at hlw'; linarith
        have hlog_nn : 0 ≤ (2 + (P.logNu : ℝ)) / (3 * kappa) :=
          div_nonneg (by positivity) (mul_pos (by norm_num) kappa_pos).le
        rw [h2, mul_div_assoc', ← Real.mul_rpow hlog_nn hln]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Real.rpow_nonneg hs_p.le _) h1 (by norm_num))
          (Real.rpow_pos_of_pos (inv_pos.mpr heps) _).le
    have hm_pos' : 0 < P.mBeta := hm_pos
    have hm_lt' : P.mBeta < order := hm_lt
    have hmp_le' : P.mBeta ≤ P.pGamma * (order - P.mBeta) := hmp_le
    -- Every two-max pair is `(sLog eps, sDeep eps)` where `sDeep` is the unique deeper local max!
    have hh0_le : e0.hAlpha ≤ (P.pGamma + 1 : ℝ) := by
      have hd_p : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
      rw [hh0, div_le_iff₀ hd_p]
      have h1 : (order : ℝ) = ((order - P.mBeta : ℕ) : ℝ) + (P.mBeta : ℝ) := by
        rw [Nat.cast_sub hm_lt'.le]; ring
      have h2 : (P.mBeta : ℝ) ≤ (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast hmp_le'
      linarith
    have hlog_sm := hlog_small_of e0.alpha e0.alpha_lt
    -- Dispatch on the 3 cases of `two_maxima_structure`:
    -- (A) `e0.has3 = false` (two distinct binomial edges): `e0.poly < 0` on `(0, u0)`, deep wins!
    -- (B) `e0.has3 = true`, double root `u0` (`deriv e0.poly u0 = 0`): `e0.poly > 0` on `(0, u0)`, log wins!
    -- (C) `e0.has3 = true`, 2 simple roots `0 < u_- < u0`: nonzero integral OR Lemma 17 resonance!
    by_cases h3 : e0.has3 = true
    · rcases (e0.roots_classified hc).1 ⟨he0_1, he0_2, h3⟩ with
        ⟨_, _, _, _, hno | ⟨u', hu', hz', huniq', hdp'⟩ | ⟨uD, huD, hzD, hd1D, hd2D, huniqD, hposD⟩ | ⟨u1, hu1, u2, hu12, hz1, hz2, huniq12, hd1_n, hd2_p⟩⟩
      · exact (hno u0 hu0 hz0).elim
      · exfalso
        have h0_eq : e0.poly 0 = P.gammaCoeff := by
          unfold NewtonEdge.poly
          rw [he0_1, he0_2, h3]
          simp only [↓reduceIte, zero_pow (by omega : order ≠ 0), mul_zero, zero_add]
          dsimp only [P]
          rw [zero_pow hm_pos'.ne', mul_zero, zero_add]
        have h0_pos : 0 < e0.poly 0 := h0_eq.symm ▸ hγ_pos
        have hslope_lim : Tendsto (fun h : ℝ => h⁻¹ * (e0.poly (u' + h) - e0.poly u')) (𝓝[<] 0) (𝓝 (deriv e0.poly u')) := by
          have := (hasDerivAt_iff_tendsto_slope_zero.mp (e0.poly_contDiff.differentiable (by simp) u').hasDerivAt).mono_left
            (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Iio (0 : ℝ)) => ne_of_lt hx)
          simpa only [smul_eq_mul] using this
        obtain ⟨h, hh_pos_s, hh_lo, hh_hi⟩ := ((hslope_lim.eventually (Ioi_mem_nhds hdp')).and
          (Ioo_mem_nhdsLT (neg_neg_of_pos hu'))).exists
        have hv_neg : e0.poly (u' + h) < 0 := by
          rw [hz', sub_zero] at hh_pos_s
          exact ((mul_pos_iff.mp hh_pos_s).resolve_left fun hp => (inv_pos.mp hp.1).not_ge hh_hi.le).2
        obtain ⟨w, hw_m, hzw⟩ := intermediate_value_Icc' (show 0 ≤ u' + h by linarith)
          e0.poly_contDiff.continuous.continuousOn ⟨hv_neg.le, h0_pos.le⟩
        have hw_pos : 0 < w := lt_of_le_of_ne hw_m.1 (fun he => by rw [← he] at hzw; linarith)
        have hw_lt : w < u' := by linarith [hw_m.2]
        linarith [(huniq' w hw_pos).mp hzw]
      · -- Case B: double root `uD`, `e0.poly > 0` on `(0, uD)` → `S < 0` → `P_deep < P_log`!
        have hS_neg : -2 * √2 * (∫ v in (0 : ℝ)..uD, √v * e0.poly v) < 0 := by
          have hint_p : 0 < ∫ v in (0 : ℝ)..uD, √v * e0.poly v :=
            intervalIntegral.integral_pos huD
              ((Real.continuous_sqrt.mul e0.poly_contDiff.continuous).continuousOn)
              (fun v hv => by
                rcases hv.2.eq_or_lt with rfl | hvl
                · simp [hzD]
                · exact (mul_pos (Real.sqrt_pos_of_pos hv.1) (hposD v ⟨hv.1, hvl⟩)).le)
              ⟨uD / 2, ⟨by linarith, by linarith⟩,
                mul_pos (Real.sqrt_pos_of_pos (half_pos huD)) (hposD (uD / 2) ⟨half_pos huD, half_lt_self huD⟩)⟩
          exact mul_neg_of_neg_of_pos (by linarith [Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)]) hint_p
        have hcont_I : Continuous (fun u : ℝ => -2 * √2 * ∫ v in (0 : ℝ)..u, √v * e0.poly v) :=
          continuous_const.mul (intervalIntegral.continuous_primitive
            (fun a b => (Real.continuous_sqrt.mul e0.poly_contDiff.continuous).intervalIntegrable a b) 0)
        obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp
          (hcont_I.continuousAt.tendsto.eventually
            (Iio_mem_nhds (by linarith : -2 * √2 * (∫ v in (0 : ℝ)..uD, √v * e0.poly v) <
              (-2 * √2 * (∫ v in (0 : ℝ)..uD, √v * e0.poly v)) / 2)))
        let r0 := min (r / 2) (uD / 2)
        have hr0_pos : 0 < r0 := lt_min (half_pos hr) (half_pos huD)
        obtain ⟨L, hL, hsuper⟩ :=
          Assembled.hatGain_superpoly built inputs.shape inputs.bias inputs.units s sb fac (2 * order + 1)
        let M0 := max (2 + 2 * (order : ℝ)) (kappa * L + 1)
        have hM0_1 : 2 + 2 * (order : ℝ) ≤ M0 := le_max_left _ _
        have hM0_2 : kappa * L + 1 ≤ M0 := le_max_right _ _
        obtain ⟨sLog', hsLog'_act, hsLog'_ev⟩ :=
          (Assembled.log_scale_count built inputs s sb series fac window hL hsuper hM0_1 hM0_2).2 hbc
        have hsLog'_eq_sLog : ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog' eps = sLog eps := by
          filter_upwards [hsLog'_ev, hsLog_ev,
            hsLog_act.eventually (Iic_mem_nhds (by
              have := (Nat.cast_le (α := ℝ)).mpr P.logNu_le
              push_cast at this; linarith : 1 + (P.logNu : ℝ) < M0)),
            (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0]
            with eps hsl' hsl hact_l hlw
          exact ((hsl'.2.2.2.2.2.2.2.2.1 (sLog eps) ⟨hsl.1, (div_le_iff₀ hlw).mp hact_l⟩).mp hsl.2.2.1).symm
        obtain ⟨r0', hr0', hdouble_ev⟩ :=
          Assembled.alg_double_root_count built inputs s sb series fac e0 huD
            (half_pos huD) (half_lt_self huD) hzD hd1D hd2D huniqD hposD (min r0 (uD / 4))
            ⟨lt_min hr0_pos (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
        have hclus' := Assembled.alg_cluster_to_active_roots built inputs s sb series fac window hL hsuper hM0_2 r0' hr0'.1
        have hlead := Assembled.two_max_leading_integral built inputs s sb series fac e0 (u2 := uD + r0)
          (by linarith [min_le_right (r / 2) (uD / 2)] : 0 < uD - r0) (by linarith [hr0_pos] : uD - r0 ≤ uD + r0)
          hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1) hI hJ hbc hbc_eq hsLog_ord hh0_le hlog_sm
          (|(-2 * √2 * ∫ v in (0 : ℝ)..uD, √v * e0.poly v)| / 4) (div_pos (abs_pos.mpr hS_neg.ne) (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hsLog'_ev, hsLog'_eq_sLog, hdouble_ev, hclus', hlead]
          with eps (heps : 0 < eps) hsl' heq_sl hdbl hcl hld
        dsimp only
        intro t1 ht1 t2 ht2 hlt hm1 hm2
        have hpos_of_in (x : ℝ) (hx : cubeRoot eps ^ 2 * x / eps ^ e0.alpha ∈ Icc (uD - r0') (uD + r0')) :
            0 < x := by
          have hup : 0 < uD - r0' := by linarith [hr0'.2.trans_le (min_le_right r0 (uD / 4))]
          have h1 := mul_pos (hup.trans_le hx.1) (Real.rpow_pos_of_pos heps e0.alpha)
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos heps e0.alpha).ne'] at h1
          exact pos_of_mul_pos_right h1 (sq_nonneg _)
        have hmax_atmost_one_alg : ∀ a b,
            cubeRoot eps ^ 2 * a / eps ^ e0.alpha ∈ Icc (uD - r0') (uD + r0') →
            cubeRoot eps ^ 2 * b / eps ^ e0.alpha ∈ Icc (uD - r0') (uD + r0') →
            IsLocalMax (route.periodAt laps (cubeRoot eps)) a →
            IsLocalMax (route.periodAt laps (cubeRoot eps)) b →
            a = b := fun a b ha hb hma hmb => by
          have hza := (periodAt_critical_iff_slope (hpos_of_in a ha)).mp hma.deriv_eq_zero
          have hzb := (periodAt_critical_iff_slope (hpos_of_in b hb)).mp hmb.deriv_eq_zero
          rcases hdbl with hno_a | ⟨sa, _, _, _, hnot_a, huniq_a⟩ | ⟨s1, s2, _, _, _, _, _, _, _, _, hnot1, _, _, huniq12⟩
          · exact (hno_a a ha hza).elim
          · exact (hnot_a (((huniq_a a ha).mp hza) ▸ hma)).elim
          · have ha_eq : a = s2 := ((huniq12 a ha).mp hza).resolve_left fun h => hnot1 (h ▸ hma)
            have hb_eq : b = s2 := ((huniq12 b hb).mp hzb).resolve_left fun h => hnot1 (h ▸ hmb)
            exact ha_eq.trans hb_eq.symm
        have h_in_alg (t : ℝ) (ht : t ∈ labelSet threshold depth (cubeRoot eps))
            (hgt_act : M0 * logWidth (cubeRoot eps) < action t) (hzt : deriv (route.periodAt laps (cubeRoot eps)) t = 0) :
            cubeRoot eps ^ 2 * t / eps ^ e0.alpha ∈ Icc (uD - r0') (uD + r0') := by
          obtain ⟨e', he', u', hu', hz', hdist⟩ :=
            hcl t ht hgt_act ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          have he'_eq : e' = e0 := by
            have hrb := P.activeEdges_root_bound hc
            rcases hrb.2 with hlen | ⟨e1, e2, heq_l, _, _, c13, c21, _, _, _, _, _⟩
            · cases hl : P.activeEdges with
              | nil => rw [hl] at he0_m; cases he0_m
              | cons e_u rest =>
                cases rest with
                | nil => rw [hl] at he0_m he'; simp only [List.mem_singleton] at he0_m he'; exact he'.trans he0_m.symm
                | cons _ _ => rw [hl] at hlen; simp at hlen
            · rw [heq_l] at he0_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at he0_m
              rcases he0_m with rfl | rfl
              · exact absurd h3 (by simp [c13])
              · exact absurd he0_1 (by simp [c21])
          subst he'_eq
          rw [(huniqD u' hu').mp hz'] at hdist
          rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
        have hact1_le : action t1 ≤ M0 * logWidth (cubeRoot eps) := by
          by_contra hgt; push Not at hgt
          have hgt2 : M0 * logWidth (cubeRoot eps) < action t2 := hgt.trans (action_strict (window.high.trans ht1.1) hlt)
          exact hlt.ne (hmax_atmost_one_alg t1 t2
            (h_in_alg t1 ht1 hgt hm1.deriv_eq_zero)
            (h_in_alg t2 ht2 hgt2 hm2.deriv_eq_zero) hm1 hm2)
        have hact2_gt : M0 * logWidth (cubeRoot eps) < action t2 := by
          by_contra hle; push Not at hle
          have h1eq := (hsl'.2.2.2.2.2.2.2.2.1 t1 ⟨ht1, hact1_le⟩).mp
            ((periodAt_critical_iff_slope (window.high.trans ht1.1)).mp hm1.deriv_eq_zero)
          have h2eq := (hsl'.2.2.2.2.2.2.2.2.1 t2 ⟨ht2, hle⟩).mp
            ((periodAt_critical_iff_slope (window.high.trans ht2.1)).mp hm2.deriv_eq_zero)
          exact hlt.ne (h1eq.trans h2eq.symm)
        have ht1_eq : t1 = sLog eps := by
          rw [← heq_sl]
          exact (hsl'.2.2.2.2.2.2.2.2.1 t1 ⟨ht1, hact1_le⟩).mp
            ((periodAt_critical_iff_slope (window.high.trans ht1.1)).mp hm1.deriv_eq_zero)
        have h_u_in' := h_in_alg t2 ht2 hact2_gt hm2.deriv_eq_zero
        have hr0'_le : r0' ≤ r0 := hr0'.2.le.trans (min_le_left _ _)
        have h_u_in : cubeRoot eps ^ 2 * t2 / eps ^ e0.alpha ∈ Icc (uD - r0) (uD + r0) :=
          ⟨by linarith [h_u_in'.1], by linarith [h_u_in'.2]⟩
        rw [ht1_eq]
        have h1 := hld _ h_u_in
        have hδ_ne : cubeRoot eps ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
        rw [show eps ^ e0.alpha * (cubeRoot eps ^ 2 * t2 / eps ^ e0.alpha) / cubeRoot eps ^ 2 = t2 by
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos heps e0.alpha).ne',
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ_ne)]] at h1
        have h2 := hr_sub (y := cubeRoot eps ^ 2 * t2 / eps ^ e0.alpha)
          (by rw [Real.dist_eq, abs_lt]; have : r0 ≤ r / 2 := min_le_left _ _
              exact ⟨by linarith [h_u_in.1], by linarith [h_u_in.2]⟩)
        rw [abs_of_neg hS_neg] at h1
        have hn : eps * (route.periodAt laps (cubeRoot eps) t2 - route.periodAt laps (cubeRoot eps) (sLog eps)) /
            eps ^ (e0.hAlpha + 3 * e0.alpha / 2) < 0 := by linarith [(abs_le.mp h1).2]
        have hm : eps * (route.periodAt laps (cubeRoot eps) t2 - route.periodAt laps (cubeRoot eps) (sLog eps)) < 0 :=
          ((div_neg_iff.mp hn).resolve_left (fun h => by linarith [h.2, Real.rpow_pos_of_pos heps (e0.hAlpha + 3 * e0.alpha / 2)])).1
        have hs' : route.periodAt laps (cubeRoot eps) t2 - route.periodAt laps (cubeRoot eps) (sLog eps) < 0 :=
          ((mul_neg_iff.mp hm).resolve_right (fun h => by linarith [h.1])).2
        linarith
      · -- Case C: single trinomial edge with 2 simple roots `0 < u1 < u2`!
        obtain ⟨sDeep, hsDeep_lim, hsDeep_ev⟩ := summary.edge_max e0 he0_m u2 (hu1.trans hu12) hz2 hd2_p
        let q := order - P.mBeta
        have hq_ge2 : 2 ≤ q := by
          have := P.mBeta_add_two_le_of_hasBeta hB; omega
        have hm_eq : P.mBeta = P.pGamma * q := by
          have ha2 := (e0.h2_eq he0_2).2; have ha3 := (e0.h3_eq h3).2
          have hd_p : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have hreal : (P.mBeta : ℝ) = (P.pGamma : ℝ) * (q : ℝ) := by
            have h := congrArg (fun x => x * (q : ℝ)) (ha2.trans ha3.symm)
            rw [hα0] at h
            have hqne : (q : ℝ) ≠ 0 := hd_p.ne'
            have hmul : 1 / (q : ℝ) * (P.mBeta : ℝ) * (q : ℝ) = (P.mBeta : ℝ) := by field_simp [hqne]
            linarith
          exact_mod_cast hreal
        have hn_eq : order = (P.pGamma + 1) * q := by
          calc order = P.mBeta + q := (Nat.add_sub_of_le hm_lt'.le).symm
            _ = P.pGamma * q + q := by rw [hm_eq]
            _ = (P.pGamma + 1) * q := by ring
        have hh_eq' : e0.hAlpha = ((P.pGamma + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using (e0.h3_eq h3).2.symm
        have hres := Assembled.resonance_ordering built inputs s sb series fac e0 hB hG hq_ge2 hm_eq hn_eq
          hα0 (by simpa [Nat.cast_add, Nat.cast_one] using hh_eq')
          he0_1 he0_2 h3 (hu1.trans hu12) hz2 hd2_p
          hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1) hsLog_act hsLog_ord hI hJ hbc hbc_eq hlog_sm
          hsDeep_lim (hsDeep_ev.mono fun _ h => h.2.1) (hsDeep_ev.mono fun _ h => h.2.2.2.2.2)
        filter_upwards [hsLog_ev, hsDeep_ev, hres.1, summary.count,
          (show ∀ᶠ eps in 𝓝[>] (0 : ℝ), sLog eps < sDeep eps from by
            filter_upwards [self_mem_nhdsWithin, hsLog_ev, hsDeep_ev,
              hlog_sm.eventually (Iio_mem_nhds (half_pos (hu1.trans hu12))),
              hsDeep_lim.eventually (Ioi_mem_nhds (half_lt_self (hu1.trans hu12)))]
              with eps (heps : 0 < eps) _ _ hl hd
            have h1 : cubeRoot eps ^ 2 * sLog eps < eps ^ e0.alpha * (u2 / 2) :=
              (div_lt_iff₀ (Real.rpow_pos_of_pos heps _)).mp hl |>.trans_eq (by ring)
            have h2 : eps ^ e0.alpha * (u2 / 2) < cubeRoot eps ^ 2 * sDeep eps :=
              (lt_div_iff₀ (Real.rpow_pos_of_pos heps _)).mp hd |>.trans_eq' (by ring)
            exact lt_of_mul_lt_mul_left (h1.trans h2) (sq_nonneg _))]
          with eps hsl hsd hne ⟨_, _, h12⟩ hlt_ld
        dsimp only
        intro t1 ht1 t2 ht2 hlt hm1 hm2
        rcases h12 with ⟨a, _, hu⟩ | ⟨a, _, b, _, hab, hu⟩
        · exfalso; linarith [hu t1 ⟨ht1, hm1⟩, hu t2 ⟨ht2, hm2⟩]
        · have ha_eq : sLog eps = a := by
            rcases hu (sLog eps) ⟨hsl.1, hsl.2.2.2.2.2.2⟩ with h | h
            · exact h
            · rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h' | h' <;> linarith
          have hb_eq : sDeep eps = b := by
            rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h | h
            · exfalso; linarith
            · exact h
          have ht1_eq : t1 = sLog eps := by
            rcases hu t1 ⟨ht1, hm1⟩ with h | h
            · rw [h, ← ha_eq]
            · rcases hu t2 ⟨ht2, hm2⟩ with h' | h' <;> linarith
          have ht2_eq : t2 = sDeep eps := by
            rcases hu t2 ⟨ht2, hm2⟩ with h | h
            · rcases hu t1 ⟨ht1, hm1⟩ with h' | h' <;> linarith
            · rw [h, ← hb_eq]
          rw [ht1_eq, ht2_eq]; exact hne
    · -- Case A: `e0.has3 = false` (two distinct binomial edges): `e0.poly < 0` on `(0, u0)` → `P_log < P_deep`!
      have hS_pos : 0 < -2 * √2 * (∫ v in (0 : ℝ)..u0, √v * e0.poly v) := by
        have hneg_on : ∀ v ∈ Ioo 0 u0, e0.poly v < 0 := fun v hv => by
          unfold NewtonEdge.poly at hz0 ⊢
          rw [he0_1, he0_2] at hz0 ⊢
          simp only [h3, Bool.false_eq_true, ↓reduceIte, add_zero] at hz0 ⊢
          have hβ : P.betaCoeff = -coeff * u0 ^ (order - P.mBeta) := by
            have h := eq_neg_of_add_eq_zero_right hz0
            have hpow : u0 ^ order = u0 ^ (order - P.mBeta) * u0 ^ P.mBeta := by
              rw [← pow_add, Nat.sub_add_cancel hm_lt'.le]
            rw [hpow] at h; nlinarith [pow_pos hu0 P.mBeta]
          rw [hβ]
          have hpow : v ^ order = v ^ (order - P.mBeta) * v ^ P.mBeta := by
            rw [← pow_add, Nat.sub_add_cancel hm_lt'.le]
          rw [hpow]
          have hlt_p : v ^ (order - P.mBeta) < u0 ^ (order - P.mBeta) :=
            pow_lt_pow_left₀ hv.2 hv.1.le (Nat.sub_pos_of_lt hm_lt').ne'
          dsimp only [P] at hβ hpow hlt_p ⊢
          rw [show coeff * (v ^ (order - (s.periodPoly terms).mBeta) * v ^ (s.periodPoly terms).mBeta) +
              -coeff * u0 ^ (order - (s.periodPoly terms).mBeta) * v ^ (s.periodPoly terms).mBeta =
              -(coeff * (u0 ^ (order - (s.periodPoly terms).mBeta) - v ^ (order - (s.periodPoly terms).mBeta)) *
                v ^ (s.periodPoly terms).mBeta) by ring]
          exact neg_lt_zero.mpr (mul_pos (mul_pos hc (sub_pos.mpr hlt_p)) (pow_pos hv.1 _))
        have hint_n : (∫ v in (0 : ℝ)..u0, √v * e0.poly v) < 0 := by
          have hpos_neg : 0 < ∫ v in (0 : ℝ)..u0, √v * -e0.poly v := intervalIntegral.integral_pos hu0
            ((Real.continuous_sqrt.mul e0.poly_contDiff.continuous.neg).continuousOn)
            (fun v hv => by
              rcases hv.2.eq_or_lt with rfl | hvl
              · simp [hz0]
              · exact (mul_pos (Real.sqrt_pos_of_pos hv.1) (neg_pos.mpr (hneg_on v ⟨hv.1, hvl⟩))).le)
            ⟨u0 / 2, ⟨by linarith, by linarith⟩,
              mul_pos (Real.sqrt_pos_of_pos (half_pos hu0)) (neg_pos.mpr (hneg_on (u0 / 2) ⟨half_pos hu0, half_lt_self hu0⟩))⟩
          have heq : (∫ v in (0 : ℝ)..u0, √v * -e0.poly v) = -(∫ v in (0 : ℝ)..u0, √v * e0.poly v) := by
            rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun v _ => by ring
          linarith
        nlinarith [Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdp0 : 0 < deriv e0.poly u0 := by
        have hd_eq : deriv e0.poly u0 = coeff * ((order - P.mBeta : ℕ) : ℝ) * u0 ^ (order - 1) := by
          unfold NewtonEdge.poly at hz0 ⊢
          rw [he0_1, he0_2] at hz0 ⊢
          simp only [h3, Bool.false_eq_true, ↓reduceIte, add_zero] at hz0 ⊢
          have hd : HasDerivAt (fun x : ℝ => coeff * x ^ order + P.betaCoeff * x ^ P.mBeta)
              (coeff * ((order : ℝ) * u0 ^ (order - 1)) + P.betaCoeff * ((P.mBeta : ℝ) * u0 ^ (P.mBeta - 1))) u0 :=
            ((hasDerivAt_pow order u0).const_mul coeff).add ((hasDerivAt_pow P.mBeta u0).const_mul P.betaCoeff)
          rw [hd.deriv]
          have h1 : P.betaCoeff * u0 ^ (P.mBeta - 1) * u0 = -coeff * u0 ^ order := by
            have : u0 ^ (P.mBeta - 1) * u0 = u0 ^ P.mBeta := by
              conv_rhs => rw [show P.mBeta = (P.mBeta - 1) + 1 by omega, pow_succ]
            rw [mul_assoc, this]; linarith
          have h2 : u0 ^ (order - 1) * u0 = u0 ^ order := by
            conv_rhs => rw [show order = (order - 1) + 1 by omega, pow_succ]
          have hne : u0 ≠ 0 := hu0.ne'
          apply mul_right_cancel₀ hne
          rw [Nat.cast_sub hm_lt'.le]
          calc (coeff * ((order : ℝ) * u0 ^ (order - 1)) + P.betaCoeff * ((P.mBeta : ℝ) * u0 ^ (P.mBeta - 1))) * u0
              = coeff * (order : ℝ) * (u0 ^ (order - 1) * u0) + (P.mBeta : ℝ) * (P.betaCoeff * u0 ^ (P.mBeta - 1) * u0) := by ring
            _ = coeff * (order : ℝ) * u0 ^ order + (P.mBeta : ℝ) * (-coeff * u0 ^ order) := by rw [h2, h1]
            _ = coeff * ((order : ℝ) - (P.mBeta : ℝ)) * (u0 ^ (order - 1) * u0) := by rw [h2]; ring
            _ = coeff * ((order : ℝ) - (P.mBeta : ℝ)) * u0 ^ (order - 1) * u0 := by ring
        rw [hd_eq]; have : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
        positivity
      obtain ⟨sDeep, hsDeep_lim, hsDeep_ev⟩ := summary.edge_max e0 he0_m u0 hu0 hz0 hdp0
      have hord := (Assembled.two_peaks_order_of_integral_sign built inputs s sb series fac e0 hu0
        hsLog_low hsLog_shallow (hsLog_ev.mono fun _ h => h.2.2.1) hsDeep_lim hI hJ hbc hbc_eq hsLog_ord hh0_le hlog_sm).1 hS_pos
      filter_upwards [self_mem_nhdsWithin, hsLog_ev, hsDeep_ev, hord, summary.count,
        hlog_sm.eventually (Iio_mem_nhds (half_pos hu0)),
        hsDeep_lim.eventually (Ioi_mem_nhds (half_lt_self hu0))]
        with eps (heps : 0 < eps) hsl hsd hlt_p ⟨_, _, h12⟩ hl hd
      dsimp only
      intro t1 ht1 t2 ht2 hlt hm1 hm2
      have hlt_ld : sLog eps < sDeep eps := by
        have h1 : cubeRoot eps ^ 2 * sLog eps < eps ^ e0.alpha * (u0 / 2) :=
          (div_lt_iff₀ (Real.rpow_pos_of_pos heps _)).mp hl |>.trans_eq (by ring)
        have h2 : eps ^ e0.alpha * (u0 / 2) < cubeRoot eps ^ 2 * sDeep eps :=
          (lt_div_iff₀ (Real.rpow_pos_of_pos heps _)).mp hd |>.trans_eq' (by ring)
        exact lt_of_mul_lt_mul_left (h1.trans h2) (sq_nonneg _)
      rcases h12 with ⟨a, _, hu⟩ | ⟨a, _, b, _, hab, hu⟩
      · exfalso; linarith [hu t1 ⟨ht1, hm1⟩, hu t2 ⟨ht2, hm2⟩]
      · have ha_eq : sLog eps = a := by
          rcases hu (sLog eps) ⟨hsl.1, hsl.2.2.2.2.2.2⟩ with h | h
          · exact h
          · rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h' | h' <;> linarith
        have hb_eq : sDeep eps = b := by
          rcases hu (sDeep eps) ⟨hsd.1, hsd.2.2.2.2.2⟩ with h | h
          · exfalso; linarith
          · exact h
        have ht1_eq : t1 = sLog eps := by
          rcases hu t1 ⟨ht1, hm1⟩ with h | h
          · rw [h, ← ha_eq]
          · rcases hu t2 ⟨ht2, hm2⟩ with h' | h' <;> linarith
        have ht2_eq : t2 = sDeep eps := by
          rcases hu t2 ⟨ht2, hm2⟩ with h | h
          · rcases hu t1 ⟨ht1, hm1⟩ with h' | h' <;> linarith
          · rw [h, ← hb_eq]
        rw [ht1_eq, ht2_eq]; exact hlt_p.ne
  · rw [Filter.not_frequently] at hex_two
    filter_upwards [hex_two] with eps hno
    dsimp only
    intro t1 ht1 t2 ht2 hlt hm1 hm2
    exact (hno ⟨t1, ht1, t2, ht2, hlt, hm1, hm2⟩).elim

end LongestPeriod.Passage

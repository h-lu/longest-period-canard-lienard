module

public import Canard.PeriodPrecision
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff
open LongestPeriod.Higher

namespace LongestPeriod.Passage

/-! ### Part 1: Logarithmic leading term of `PeriodPolyData` -/

namespace PeriodPolyData

variable {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)

/-- Index `i` of the dominant term of `P.polyPi (δ² s) δ³` on the logarithmic scale
(minimizing `2i + 3j`, tie-breaking by largest `i`). -/
def logI : ℕ :=
  if P.hasBeta then (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then 0 else P.mBeta)
  else (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then 0 else order)

/-- Index `j` of the dominant term of `P.polyPi (δ² s) δ³` on the logarithmic scale. -/
def logJ : ℕ :=
  if P.hasBeta then (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then P.pGamma + 1 else 1)
  else (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then P.pGamma + 1 else 0)

/-- Minimal weighted degree `ν₀ = 2i₀ + 3j₀`. -/
def logNu : ℕ := 2 * P.logI + 3 * P.logJ

/-- Coefficient `b₀ = b_{i₀, j₀}` of the logarithmic leading term. -/
def logCoeff : ℝ :=
  if P.hasBeta then (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then P.gammaCoeff else P.betaCoeff)
  else (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then P.gammaCoeff else coeff)

theorem mBeta_add_two_le_of_hasBeta (hB : P.hasBeta) : P.mBeta + 2 ≤ order := by
  have hj := P.jBeta_spec hB
  rw [P.mBeta_eq, ite_eq_left hB]; omega

theorem logNu_le : P.logNu ≤ 2 * order := by
  by_cases hB : P.hasBeta
  · have hm := P.mBeta_add_two_le_of_hasBeta hB
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
    · simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG]; omega
    · simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]; omega
  · by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
    · simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_left hG]; omega
    · simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG]; omega

theorem logI_le_order : P.logI ≤ order := by
  unfold logI
  by_cases hB : P.hasBeta
  · have hm := P.mBeta_add_two_le_of_hasBeta hB
    rw [ite_eq_left hB]
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
    · rw [ite_eq_left hG]; omega
    · rw [ite_eq_right hG]; omega
  · rw [ite_eq_right hB]
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
    · rw [ite_eq_left hG]; omega
    · rw [ite_eq_right hG]

theorem logCoeff_ne_zero (hc : coeff ≠ 0) : P.logCoeff ≠ 0 := by
  unfold logCoeff
  by_cases hB : P.hasBeta
  · rw [ite_eq_left hB]
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
    · rw [ite_eq_left hG]; exact P.gamma_ne_of_has hG.1
    · rw [ite_eq_right hG]; exact P.beta_ne_of_has hB
  · rw [ite_eq_right hB]
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
    · rw [ite_eq_left hG]; exact P.gamma_ne_of_has hG.1
    · rw [ite_eq_right hG]; exact hc

theorem logTerm_eq (delta s : ℝ) :
    P.logCoeff * delta ^ P.logNu * s ^ P.logI =
      if P.hasBeta then
        (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then P.gammaCoeff * (delta ^ 3) ^ (P.pGamma + 1)
         else P.betaCoeff * delta ^ 3 * (delta ^ 2 * s) ^ P.mBeta)
      else
        (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then P.gammaCoeff * (delta ^ 3) ^ (P.pGamma + 1)
         else coeff * (delta ^ 2 * s) ^ order) := by
  by_cases hB : P.hasBeta
  · by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
    · simp only [logCoeff, logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG, mul_zero, zero_add, pow_zero, mul_one, ← pow_mul]
    · simp only [logCoeff, logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG, mul_pow, ← pow_mul, pow_add]; ring
  · by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
    · simp only [logCoeff, logNu, logI, logJ, ite_eq_right hB, ite_eq_left hG, mul_zero, zero_add, pow_zero, mul_one, ← pow_mul]
    · simp only [logCoeff, logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG, mul_pow, ← pow_mul, mul_zero, add_zero]; ring

private theorem subleading_ratio_le {delta s : ℝ} (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hs : 1 ≤ s) {i j : ℕ} (hi : i ≤ order)
    (hdom : P.logNu < 2 * i + 3 * j ∨ (2 * i + 3 * j = P.logNu ∧ i < P.logI)) :
    (delta ^ (2 * i + 3 * j) * s ^ i) / (delta ^ P.logNu * s ^ P.logI) ≤
      delta * s ^ order + s⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hden : 0 < delta ^ P.logNu * s ^ P.logI := by positivity
  rcases hdom with hlt | ⟨heq, hili⟩
  · have h1 : delta ^ (2 * i + 3 * j) ≤ delta ^ (P.logNu + 1) :=
      pow_le_pow_of_le_one hd.le hd1 (by omega)
    have h2 : s ^ i ≤ s ^ (order + P.logI) := pow_le_pow_right₀ hs (by omega)
    have hnum : delta ^ (2 * i + 3 * j) * s ^ i ≤
        (delta * s ^ order) * (delta ^ P.logNu * s ^ P.logI) := by
      calc delta ^ (2 * i + 3 * j) * s ^ i
          ≤ delta ^ (P.logNu + 1) * s ^ (order + P.logI) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (delta * s ^ order) * (delta ^ P.logNu * s ^ P.logI) := by
            rw [pow_succ, pow_add]; ring
    exact ((div_le_iff₀ hden).mpr hnum).trans (le_add_of_nonneg_right (by positivity))
  · rw [heq, mul_div_mul_left _ _ (pow_pos hd _).ne']
    have h1 : s ^ (i + 1) ≤ s ^ P.logI := pow_le_pow_right₀ hs (by omega)
    have h2 : s ^ i ≤ s⁻¹ * s ^ P.logI := by
      calc s ^ i = s⁻¹ * s ^ (i + 1) := by rw [pow_succ']; field_simp
        _ ≤ s⁻¹ * s ^ P.logI := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact ((div_le_iff₀ (pow_pos hs0 _)).mpr h2).trans (le_add_of_nonneg_left (by positivity))

/-- Along any regime with `δ → 0⁺`, `s → +∞`, and `action s ≤ M * logWidth δ`,
`δ * s^order + s⁻¹ → 0`. -/
theorem log_scale_small {ι : Type*} {along : Filter ι} {deltas bases : ι → ℝ} {M : ℝ}
    (hpos : ∀ᶠ i in along, 0 < deltas i)
    (hd0 : Tendsto deltas along (𝓝 0))
    (hs_top : Tendsto bases along atTop)
    (hw : ∀ᶠ i in along, action (bases i) ≤ M * logWidth (deltas i)) :
    Tendsto (fun i => deltas i * bases i ^ order + (bases i)⁻¹) along (𝓝 0) := by
  have h1 : Tendsto (fun i => deltas i * bases i ^ order) along (𝓝 0) := by
    have hmaj : Tendsto (fun i => (max M 1 / kappa) ^ order *
        (deltas i * (Real.log (deltas i)⁻¹) ^ order)) along (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ => x * (Real.log x⁻¹) ^ order) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero order).comp
          (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        simp only [Function.comp_apply, Real.exp_neg, Real.exp_log (inv_pos.mpr hx), inv_inv]
        ring
      have hdt : Tendsto deltas along (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd0 hpos
      have hm := (hlog.comp hdt).const_mul ((max M 1 / kappa) ^ order)
      rw [mul_zero] at hm
      exact hm.congr fun i => by simp only [Function.comp_apply]
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [hpos, hs_top.eventually_ge_atTop 1] with i hd hs; positivity
    · filter_upwards [hpos, hd0.eventually (Iic_mem_nhds zero_lt_one), hs_top.eventually_ge_atTop 1, hw]
        with i hd hd1 hs hw_i
      have hlw_nn : 0 ≤ logWidth (deltas i) :=
        Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hd, hd1⟩)
      have hs_le : bases i ≤ (max M 1 / kappa) * logWidth (deltas i) := by
        have hsq : 1 ≤ √(bases i) := Real.one_le_sqrt.mpr hs
        have hact : kappa * bases i ≤ action (bases i) := by
          unfold action depthPower
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hsq) kappa_pos.le
        have hle := hact.trans (hw_i.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hlw_nn))
        rw [div_mul_eq_mul_div, le_div_iff₀' kappa_pos]
        exact hle
      calc deltas i * bases i ^ order
          ≤ deltas i * ((max M 1 / kappa) * logWidth (deltas i)) ^ order :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hs_le order) hd.le
        _ = (max M 1 / kappa) ^ order * (deltas i * (Real.log (deltas i)⁻¹) ^ order) := by
            unfold logWidth; rw [mul_pow]; ring
  have h2 := tendsto_inv_atTop_zero.comp hs_top
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun i => by simp only [Function.comp_apply]

/-- Pointwise dominance bound on the logarithmic scale for `polyPi`, `scaleV`, and `logOp polyPi`. -/
theorem log_dominance_bound (hc : 0 < coeff) {delta s : ℝ} (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hs : 1 ≤ s) :
    let L := P.logCoeff * delta ^ P.logNu * s ^ P.logI
    let K := 2 * (|coeff| + |P.betaCoeff| + |P.gammaCoeff|) * ((order : ℝ) + 1) / |P.logCoeff|
    let err := K * (delta * s ^ order + s⁻¹)
    |P.polyPi (delta ^ 2 * s) (delta ^ 3) / L - 1| ≤ err ∧
    |P.scaleV (delta ^ 2 * s) (delta ^ 3) / (|P.logCoeff| * delta ^ P.logNu * s ^ P.logI) - 1| ≤ err ∧
    |logOp (fun t => P.polyPi (delta ^ 2 * t) (delta ^ 3)) s / L - (P.logI : ℝ)| ≤ err := by
  intro L K err
  have hbc : P.logCoeff ≠ 0 := P.logCoeff_ne_zero hc.ne'
  have hs0 : 0 < s := by linarith
  have hL_ne : L ≠ 0 := mul_ne_zero (mul_ne_zero hbc (pow_pos hd _).ne') (pow_pos hs0 _).ne'
  have hLabs : |L| = |P.logCoeff| * delta ^ P.logNu * s ^ P.logI := by
    dsimp only [L]; rw [abs_mul, abs_mul, abs_of_pos (pow_pos hd _), abs_of_pos (pow_pos hs0 _)]
  have hLabs_pos : 0 < |L| := abs_pos.mpr hL_ne
  let r1 := delta ^ (2 * order + 3 * 0) * s ^ order
  let r2 := delta ^ (2 * P.mBeta + 3 * 1) * s ^ P.mBeta
  let r3 := delta ^ (2 * 0 + 3 * (P.pGamma + 1)) * s ^ 0
  have hr1 : (delta ^ 2 * s) ^ order = r1 := by dsimp only [r1]; rw [mul_pow, ← pow_mul]; simp
  have hr2 : delta ^ 3 * (delta ^ 2 * s) ^ P.mBeta = r2 := by
    dsimp only [r2]; rw [mul_pow, ← pow_mul, pow_add]; ring
  have hr3 : (delta ^ 3) ^ (P.pGamma + 1) = r3 := by dsimp only [r3]; simp [← pow_mul]
  let K0 := (|coeff| + |P.betaCoeff| + |P.gammaCoeff|) * ((order : ℝ) + 1) / |P.logCoeff|
  have hK_eq : err = 2 * K0 * (delta * s ^ order + s⁻¹) := by dsimp only [err, K, K0]; ring
  have hhalf_bd (c_r : ℝ) (i j : ℕ) (hi : i ≤ order)
      (hcr : |c_r| ≤ |coeff| + |P.betaCoeff| + |P.gammaCoeff|)
      (hdom : c_r = 0 ∨ P.logNu < 2 * i + 3 * j ∨ (2 * i + 3 * j = P.logNu ∧ i < P.logI))
      (wt : ℝ) (hwt : |wt| ≤ (order : ℝ) + 1) :
      |wt * c_r * (delta ^ (2 * i + 3 * j) * s ^ i)| / |L| ≤ K0 * (delta * s ^ order + s⁻¹) := by
    rcases hdom with rfl | hdom'
    · simp only [mul_zero, zero_mul, abs_zero, zero_div]; dsimp only [K0]; positivity
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < delta ^ (2 * i + 3 * j) * s ^ i), hLabs]
      have h1 := P.subleading_ratio_le hd hd1 hs hi hdom'
      have h2 : |wt| * |c_r| ≤ ((order : ℝ) + 1) * (|coeff| + |P.betaCoeff| + |P.gammaCoeff|) :=
        mul_le_mul hwt hcr (abs_nonneg _) (by positivity)
      calc |wt| * |c_r| * (delta ^ (2 * i + 3 * j) * s ^ i) / (|P.logCoeff| * delta ^ P.logNu * s ^ P.logI)
          = (|wt| * |c_r| / |P.logCoeff|) *
              ((delta ^ (2 * i + 3 * j) * s ^ i) / (delta ^ P.logNu * s ^ P.logI)) := by ring
        _ ≤ ((((order : ℝ) + 1) * (|coeff| + |P.betaCoeff| + |P.gammaCoeff|)) / |P.logCoeff|) *
              (delta * s ^ order + s⁻¹) :=
            mul_le_mul (div_le_div_of_nonneg_right h2 (abs_pos.mpr hbc).le) h1 (by positivity) (by positivity)
        _ = K0 * (delta * s ^ order + s⁻¹) := by dsimp only [K0]; ring
  -- Establish dominance of the winning term over the other two terms
  have hdom_all :
      (coeff = 0 ∨ P.logNu < 2 * order + 3 * 0 ∨ (2 * order + 3 * 0 = P.logNu ∧ order < P.logI)) ∧
      (P.betaCoeff = 0 ∨ P.logNu < 2 * P.mBeta + 3 * 1 ∨ (2 * P.mBeta + 3 * 1 = P.logNu ∧ P.mBeta < P.logI)) ∨
      (coeff = 0 ∨ P.logNu < 2 * order + 3 * 0 ∨ (2 * order + 3 * 0 = P.logNu ∧ order < P.logI)) ∧
      (P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨ (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI)) ∨
      (P.betaCoeff = 0 ∨ P.logNu < 2 * P.mBeta + 3 * 1 ∨ (2 * P.mBeta + 3 * 1 = P.logNu ∧ P.mBeta < P.logI)) ∧
      (P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨ (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI)) := by
    by_cases hB : P.hasBeta
    · have hm := P.mBeta_add_two_le_of_hasBeta hB
      by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
      · left; constructor
        · right; left; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG]; omega
        · right; left; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG]; omega
      · right; left; constructor
        · right; left; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]
          have := P.mBeta_add_two_le_of_hasBeta hB; omega
        · by_cases hG' : P.hasGamma
          · have hge : 2 * P.mBeta ≤ 3 * P.pGamma := by by_contra h; exact hG ⟨hG', by omega⟩
            have hpg := P.pGamma_spec hG'
            rcases hge.eq_or_lt with heq | hlt
            · right; right; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]
              exact ⟨by omega, by omega⟩
            · right; left; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]; omega
          · left; exact P.gamma_zero_of_not hG'
    · by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
      · left; constructor
        · right; left; simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_left hG]; omega
        · left; exact P.beta_zero_of_not hB
      · right; right; constructor
        · left; exact P.beta_zero_of_not hB
        · by_cases hG' : P.hasGamma
          · have hge : 2 * order ≤ 3 * P.pGamma + 3 := by by_contra h; exact hG ⟨hG', by omega⟩
            have hpg := P.pGamma_spec hG'
            have hn_pos : 0 < order := by omega
            rcases hge.eq_or_lt with heq | hlt
            · right; right; simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG]; omega
            · right; left; simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG]; omega
          · left; exact P.gamma_zero_of_not hG'
  have hwt_1 : |(1 : ℝ)| ≤ (order : ℝ) + 1 := by
    rw [abs_one]; linarith [Nat.cast_nonneg (α := ℝ) order]
  have hwt_n : |(order : ℝ)| ≤ (order : ℝ) + 1 := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  have hwt_m : P.hasBeta → |(P.mBeta : ℝ)| ≤ (order : ℝ) + 1 := fun hB => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have := P.mBeta_add_two_le_of_hasBeta hB
    exact_mod_cast (by omega : P.mBeta ≤ order + 1)
  have hm_le_ord : P.hasBeta → P.mBeta ≤ order := fun hB => by
    have := P.mBeta_add_two_le_of_hasBeta hB; omega
  have hbound_three (a b c : ℝ) (ha : |a| / |L| ≤ K0 * (delta * s ^ order + s⁻¹))
      (hb : |b| / |L| ≤ K0 * (delta * s ^ order + s⁻¹)) (hsum : a + b = c) :
      |c / L| ≤ err := by
    rw [← hsum, hK_eq, abs_div]
    calc |a + b| / |L| ≤ (|a| + |b|) / |L| := div_le_div_of_nonneg_right (abs_add_le a b) hLabs_pos.le
      _ = |a| / |L| + |b| / |L| := add_div _ _ _
      _ ≤ 2 * K0 * (delta * s ^ order + s⁻¹) := by linarith
  have hlogOp_eq : logOp (fun t => P.polyPi (delta ^ 2 * t) (delta ^ 3)) s =
      (order : ℝ) * (coeff * r1) + (P.mBeta : ℝ) * (P.betaCoeff * r2) + 0 * (P.gammaCoeff * r3) := by
    have h := P.logOp_polyPi (delta ^ 2 * s) (delta ^ 3) (k := 1) (by omega)
    have hc' := logOp_iter_comp_mul_const (delta ^ 2) (k := 1)
      (f := fun u => P.polyPi u (delta ^ 3))
      (show ContDiffAt ℝ 1 (fun u => P.polyPi u (delta ^ 3)) (delta ^ 2 * s) from
        (((contDiffAt_const.mul (contDiffAt_id.pow order)).add
          (contDiffAt_const.mul (contDiffAt_id.pow P.mBeta))).add contDiffAt_const))
    change logOp^[1] (fun t => P.polyPi (delta ^ 2 * t) (delta ^ 3)) s = _
    rw [hc', h, hr1]
    simp only [pow_one, mul_assoc, hr2, hr3]
  have hpi_eq : P.polyPi (delta ^ 2 * s) (delta ^ 3) = coeff * r1 + P.betaCoeff * r2 + P.gammaCoeff * r3 := by
    unfold PeriodPolyData.polyPi; rw [hr1, mul_assoc P.betaCoeff, hr2, hr3]
  have hsc_eq : P.scaleV (delta ^ 2 * s) (delta ^ 3) = |coeff| * r1 + |P.betaCoeff| * r2 + |P.gammaCoeff| * r3 := by
    unfold PeriodPolyData.scaleV; rw [hr1, mul_assoc |P.betaCoeff|, hr2, hr3]
  have hL_eq : L = if P.hasBeta then (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then P.gammaCoeff * r3 else P.betaCoeff * r2)
      else (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then P.gammaCoeff * r3 else coeff * r1) := by
    dsimp only [L]; rw [P.logTerm_eq, hr1, mul_assoc P.betaCoeff, hr2, hr3]
  have hI_eq : (P.logI : ℝ) = if P.hasBeta then (if P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta then 0 else (P.mBeta : ℝ))
      else (if P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order then 0 else (order : ℝ)) := by
    unfold logI; split_ifs <;> simp
  have hcr1 : |coeff| ≤ |coeff| + |P.betaCoeff| + |P.gammaCoeff| := by linarith [abs_nonneg P.betaCoeff, abs_nonneg P.gammaCoeff]
  have hcr2 : |P.betaCoeff| ≤ |coeff| + |P.betaCoeff| + |P.gammaCoeff| := by linarith [abs_nonneg coeff, abs_nonneg P.gammaCoeff]
  have hcr3 : |P.gammaCoeff| ≤ |coeff| + |P.betaCoeff| + |P.gammaCoeff| := by linarith [abs_nonneg coeff, abs_nonneg P.betaCoeff]
  have habs_div (a b c : ℝ) (h1 : |a| / |L| ≤ K0 * (delta * s ^ order + s⁻¹))
      (h2 : |b| / |L| ≤ K0 * (delta * s ^ order + s⁻¹)) (hsum : a + b = c) :
      abs (c / |L|) ≤ err := by
    rw [← hsum, hK_eq, abs_div, abs_of_pos hLabs_pos]
    calc |a + b| / |L| ≤ (|a| + |b|) / |L| := div_le_div_of_nonneg_right (abs_add_le a b) hLabs_pos.le
      _ = |a| / |L| + |b| / |L| := add_div _ _ _
      _ ≤ 2 * K0 * (delta * s ^ order + s⁻¹) := by linarith
  by_cases hB : P.hasBeta
  · have hm := hm_le_ord hB
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta
    · have hd1' : P.logNu < 2 * order + 3 * 0 := by
        have := P.mBeta_add_two_le_of_hasBeta hB
        simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG]; omega
      have hd2' : P.logNu < 2 * P.mBeta + 3 * 1 := by simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG]; omega
      have hLw : L = P.gammaCoeff * r3 := by rw [hL_eq, ite_eq_left hB, ite_eq_left hG]
      have hIw : (P.logI : ℝ) = 0 := by rw [hI_eq, ite_eq_left hB, ite_eq_left hG]
      have hLabs_w : |L| = |P.gammaCoeff| * r3 := by
        rw [hLw, abs_mul]; congr 1; exact abs_of_pos (show 0 < r3 by dsimp only [r3]; rw [pow_zero, mul_one]; exact pow_pos hd _)
      refine ⟨?_, ?_, ?_⟩
      · rw [show P.polyPi (delta ^ 2 * s) (delta ^ 3) / L - 1 = (coeff * r1 + P.betaCoeff * r2) / L by
          rw [hpi_eq, ← hLw, add_div, div_self hL_ne]; ring]
        exact hbound_three _ _ _ (by simpa only [one_mul] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) 1 hwt_1)
          (by simpa only [one_mul] using hhalf_bd P.betaCoeff P.mBeta 1 hm hcr2 (Or.inr (Or.inl hd2')) 1 hwt_1) rfl
      · rw [← hLabs, show P.scaleV (delta ^ 2 * s) (delta ^ 3) / |L| - 1 = (|coeff| * r1 + |P.betaCoeff| * r2) / |L| by
          rw [hsc_eq, ← hLabs_w, add_div, div_self hLabs_pos.ne']; ring]
        exact habs_div _ _ _ (by simpa only [one_mul] using hhalf_bd |coeff| order 0 le_rfl (by rw [abs_abs]; exact hcr1) (Or.inr (Or.inl hd1')) 1 hwt_1)
          (by simpa only [one_mul] using hhalf_bd |P.betaCoeff| P.mBeta 1 hm (by rw [abs_abs]; exact hcr2) (Or.inr (Or.inl hd2')) 1 hwt_1) rfl
      · rw [hIw, sub_zero, hlogOp_eq, zero_mul, add_zero]
        exact hbound_three _ _ _ (by simpa only [mul_assoc] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) (order : ℝ) hwt_n)
          (by simpa only [mul_assoc] using hhalf_bd P.betaCoeff P.mBeta 1 hm hcr2 (Or.inr (Or.inl hd2')) (P.mBeta : ℝ) (hwt_m hB)) rfl
    · have hd1' : P.logNu < 2 * order + 3 * 0 := by
        have := P.mBeta_add_two_le_of_hasBeta hB
        simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]; omega
      have hd3' : P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨
          (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI) := by
        · by_cases hG' : P.hasGamma
          · have hge : 2 * P.mBeta ≤ 3 * P.pGamma := by by_contra h; exact hG ⟨hG', by omega⟩
            have hpg := P.pGamma_spec hG'
            rcases hge.eq_or_lt with heq | hlt
            · right; right; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]
              exact ⟨by omega, by omega⟩
            · right; left; simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_right hG]; omega
          · left; exact P.gamma_zero_of_not hG'
      have hLw : L = P.betaCoeff * r2 := by rw [hL_eq, ite_eq_left hB, ite_eq_right hG]
      have hIw : (P.logI : ℝ) = (P.mBeta : ℝ) := by rw [hI_eq, ite_eq_left hB, ite_eq_right hG]
      have hLabs_w : |L| = |P.betaCoeff| * r2 := by
        rw [hLw, abs_mul]; congr 1; exact abs_of_pos (mul_pos (pow_pos hd _) (pow_pos hs0 _))
      refine ⟨?_, ?_, ?_⟩
      · rw [show P.polyPi (delta ^ 2 * s) (delta ^ 3) / L - 1 = (coeff * r1 + P.gammaCoeff * r3) / L by
          rw [hpi_eq, ← hLw, show coeff * r1 + L + P.gammaCoeff * r3 = L + (coeff * r1 + P.gammaCoeff * r3) by ring,
            add_div, div_self hL_ne]; ring]
        exact hbound_three _ _ _ (by simpa only [one_mul] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) 1 hwt_1)
          (by simpa only [one_mul] using hhalf_bd P.gammaCoeff 0 (P.pGamma + 1) (Nat.zero_le _) hcr3 hd3' 1 hwt_1) rfl
      · rw [← hLabs, show P.scaleV (delta ^ 2 * s) (delta ^ 3) / |L| - 1 = (|coeff| * r1 + |P.gammaCoeff| * r3) / |L| by
          rw [hsc_eq, ← hLabs_w, show |coeff| * r1 + |L| + |P.gammaCoeff| * r3 = |L| + (|coeff| * r1 + |P.gammaCoeff| * r3) by ring,
            add_div, div_self hLabs_pos.ne']; ring]
        have ha : (abs (abs coeff * r1)) / |L| ≤ K0 * (delta * s ^ order + s⁻¹) := by
          simpa only [one_mul] using hhalf_bd (abs coeff) order 0 le_rfl (by rw [abs_abs]; exact hcr1) (Or.inr (Or.inl hd1')) 1 hwt_1
        have hb : (abs (abs P.gammaCoeff * r3)) / |L| ≤ K0 * (delta * s ^ order + s⁻¹) := by
          have hd3'' : abs P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨
              (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI) :=
            hd3'.elim (fun h => Or.inl (by simp [h])) Or.inr
          simpa only [one_mul] using hhalf_bd (abs P.gammaCoeff) 0 (P.pGamma + 1) (Nat.zero_le _) (by rw [abs_abs]; exact hcr3) hd3'' 1 hwt_1
        exact habs_div _ _ _ ha hb rfl
      · rw [hIw, show logOp (fun t => P.polyPi (delta ^ 2 * t) (delta ^ 3)) s / L - (P.mBeta : ℝ) =
            ((order : ℝ) * (coeff * r1) + 0 * (P.gammaCoeff * r3)) / L by
          rw [hlogOp_eq, ← hLw, show (order : ℝ) * (coeff * r1) + (P.mBeta : ℝ) * L + 0 * (P.gammaCoeff * r3) =
            (P.mBeta : ℝ) * L + ((order : ℝ) * (coeff * r1) + 0 * (P.gammaCoeff * r3)) by ring,
            add_div, mul_div_cancel_right₀ _ hL_ne]; ring]
        exact hbound_three _ _ _ (by simpa only [mul_assoc] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) (order : ℝ) hwt_n)
          (by simpa only [zero_mul, abs_zero, zero_div] using by dsimp only [K0]; positivity :
            |0 * (P.gammaCoeff * r3)| / |L| ≤ K0 * (delta * s ^ order + s⁻¹)) rfl
  · have hbz : P.betaCoeff = 0 := P.beta_zero_of_not hB
    by_cases hG : P.hasGamma ∧ 3 * P.pGamma + 3 < 2 * order
    · have hd1' : P.logNu < 2 * order + 3 * 0 := by simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_left hG]; omega
      have hLw : L = P.gammaCoeff * r3 := by rw [hL_eq, ite_eq_right hB, ite_eq_left hG]
      have hIw : (P.logI : ℝ) = 0 := by rw [hI_eq, ite_eq_right hB, ite_eq_left hG]
      have hLabs_w : |L| = |P.gammaCoeff| * r3 := by
        rw [hLw, abs_mul]; congr 1; exact abs_of_pos (show 0 < r3 by dsimp only [r3]; rw [pow_zero, mul_one]; exact pow_pos hd _)
      refine ⟨?_, ?_, ?_⟩
      · rw [show P.polyPi (delta ^ 2 * s) (delta ^ 3) / L - 1 = (coeff * r1 + 0) / L by
          rw [hpi_eq, hbz, zero_mul, add_zero, ← hLw, add_div, div_self hL_ne]; ring]
        exact hbound_three _ _ _ (by simpa only [one_mul] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) 1 hwt_1)
          (by simp only [abs_zero, zero_div]; dsimp only [K0]; positivity) rfl
      · rw [← hLabs, show P.scaleV (delta ^ 2 * s) (delta ^ 3) / |L| - 1 = (|coeff| * r1 + 0) / |L| by
          rw [hsc_eq, hbz, abs_zero, zero_mul, add_zero, ← hLabs_w, add_div, div_self hLabs_pos.ne']; ring]
        exact habs_div _ _ _ (by simpa only [one_mul] using hhalf_bd |coeff| order 0 le_rfl (by rw [abs_abs]; exact hcr1) (Or.inr (Or.inl hd1')) 1 hwt_1)
          (by simp only [abs_zero, zero_div]; dsimp only [K0]; positivity) rfl
      · rw [hIw, sub_zero, hlogOp_eq, hbz, zero_mul, mul_zero, add_zero, zero_mul, add_zero]
        exact hbound_three _ _ _ (by simpa only [mul_assoc] using hhalf_bd coeff order 0 le_rfl hcr1 (Or.inr (Or.inl hd1')) (order : ℝ) hwt_n)
          (by rw [abs_zero, zero_div]; dsimp only [K0]; positivity) (add_zero _)
    · have hd3' : P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨
          (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI) := by
        by_cases hG' : P.hasGamma
        · have hge : 2 * order ≤ 3 * P.pGamma + 3 := by by_contra h; exact hG ⟨hG', by omega⟩
          have hpg := P.pGamma_spec hG'
          have hn_pos : 0 < order := by omega
          rcases hge.eq_or_lt with heq | hlt
          · right; right; simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG]; omega
          · right; left; simp only [logNu, logI, logJ, ite_eq_right hB, ite_eq_right hG]; omega
        · left; exact P.gamma_zero_of_not hG'
      have hLw : L = coeff * r1 := by rw [hL_eq, ite_eq_right hB, ite_eq_right hG]
      have hIw : (P.logI : ℝ) = (order : ℝ) := by rw [hI_eq, ite_eq_right hB, ite_eq_right hG]
      have hLabs_w : |L| = |coeff| * r1 := by
        rw [hLw, abs_mul]; congr 1; exact abs_of_pos (mul_pos (pow_pos hd _) (pow_pos hs0 _))
      refine ⟨?_, ?_, ?_⟩
      · rw [show P.polyPi (delta ^ 2 * s) (delta ^ 3) / L - 1 = (P.gammaCoeff * r3 + 0) / L by
          rw [hpi_eq, hbz, zero_mul, add_zero, ← hLw, add_div, div_self hL_ne]; ring]
        exact hbound_three _ _ _ (by simpa only [one_mul] using hhalf_bd P.gammaCoeff 0 (P.pGamma + 1) (Nat.zero_le _) hcr3 hd3' 1 hwt_1)
          (by simp only [abs_zero, zero_div]; dsimp only [K0]; positivity) rfl
      · rw [← hLabs, show P.scaleV (delta ^ 2 * s) (delta ^ 3) / |L| - 1 = (|P.gammaCoeff| * r3 + 0) / |L| by
          rw [hsc_eq, hbz, abs_zero, zero_mul, add_zero, ← hLabs_w, add_div, div_self hLabs_pos.ne']; ring]
        have ha : abs (abs P.gammaCoeff * r3) / |L| ≤ K0 * (delta * s ^ order + s⁻¹) := by
          have hd3'' : abs P.gammaCoeff = 0 ∨ P.logNu < 2 * 0 + 3 * (P.pGamma + 1) ∨
              (2 * 0 + 3 * (P.pGamma + 1) = P.logNu ∧ 0 < P.logI) :=
            hd3'.elim (fun h => Or.inl (by simp [h])) Or.inr
          simpa only [one_mul] using hhalf_bd (abs P.gammaCoeff) 0 (P.pGamma + 1) (Nat.zero_le _) (by rw [abs_abs]; exact hcr3) hd3'' 1 hwt_1
        exact habs_div _ _ _ ha (by simp only [abs_zero, zero_div]; dsimp only [K0]; positivity) rfl
      · rw [hIw, show logOp (fun t => P.polyPi (delta ^ 2 * t) (delta ^ 3)) s / L - (order : ℝ) = 0 by
          rw [hlogOp_eq, hbz, zero_mul, mul_zero, add_zero, zero_mul, add_zero, ← hLw,
            mul_div_cancel_right₀ _ hL_ne, sub_self]]
        rw [abs_zero]; dsimp only [err, K]; positivity

end PeriodPolyData

/-! ### Part 2: Lower Newton polygon edges and positive root classification -/

/-- A relevant edge of the lower Newton polygon of `P.polyPi`. -/
structure NewtonEdge (order : ℕ) (coeff : ℝ) (P : PeriodPolyData order coeff) where
  alpha : ℝ
  hAlpha : ℝ
  alpha_pos : 0 < alpha
  alpha_lt : alpha < 2 / 3
  hAlpha_pos : 0 < hAlpha
  has1 : Bool
  has2 : Bool
  has3 : Bool
  h1_eq : has1 = true → alpha * (order : ℝ) = hAlpha
  h1_gt : has1 = false → hAlpha < alpha * (order : ℝ)
  h2_eq : has2 = true → P.hasBeta ∧ 1 + alpha * (P.mBeta : ℝ) = hAlpha
  h2_gt : has2 = false → ¬ P.hasBeta ∨ hAlpha < 1 + alpha * (P.mBeta : ℝ)
  h3_eq : has3 = true → P.hasGamma ∧ (P.pGamma + 1 : ℝ) = hAlpha
  h3_gt : has3 = false → ¬ P.hasGamma ∨ hAlpha < (P.pGamma + 1 : ℝ)
  two_terms : (if has1 then 1 else 0) + (if has2 then 1 else 0) + (if has3 then 1 else 0) ≥ 2

namespace NewtonEdge

variable {order : ℕ} {coeff : ℝ} {P : PeriodPolyData order coeff} (e : NewtonEdge order coeff P)

/-- The edge polynomial `B_α(u) = ∑_{j + α i = h_α} b_{ij} u^i`. -/
def poly (u : ℝ) : ℝ :=
  (if e.has1 then coeff * u ^ order else 0) +
  (if e.has2 then P.betaCoeff * u ^ P.mBeta else 0) +
  (if e.has3 then P.gammaCoeff else 0)

def scalePoly (u : ℝ) : ℝ :=
  (if e.has1 then |coeff| * u ^ order else 0) +
  (if e.has2 then |P.betaCoeff| * u ^ P.mBeta else 0) +
  (if e.has3 then |P.gammaCoeff| else 0)

theorem poly_contDiff : ContDiff ℝ ∞ e.poly := by
  unfold poly
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => if e.has1 = true then coeff * u ^ order else 0) := by
    by_cases h : e.has1 = true
    · simp only [h, ite_true]; fun_prop
    · simp only [h]; exact contDiff_const
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => if e.has2 = true then P.betaCoeff * u ^ P.mBeta else 0) := by
    by_cases h : e.has2 = true
    · simp only [h, ite_true]; fun_prop
    · simp only [h]; exact contDiff_const
  have h3 : ContDiff ℝ ∞ (fun _ : ℝ => if e.has3 = true then P.gammaCoeff else 0) := contDiff_const
  exact (h1.add h2).add h3

theorem scalePoly_pos (hc : 0 < coeff) {u : ℝ} (hu : 0 < u) : 0 < e.scalePoly u := by
  unfold scalePoly
  have htwo := e.two_terms
  cases h1 : e.has1 <;> cases h2 : e.has2 <;> cases h3 : e.has3 <;>
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at htwo ⊢
  · omega
  · omega
  · omega
  · have hB := (e.h2_eq h2).1
    have hG := (e.h3_eq h3).1
    have := mul_pos (abs_pos.mpr (P.beta_ne_of_has hB)) (pow_pos hu P.mBeta)
    have := abs_pos.mpr (P.gamma_ne_of_has hG)
    linarith
  · omega
  · have := mul_pos (abs_pos.mpr hc.ne') (pow_pos hu order)
    have hG := (e.h3_eq h3).1
    have := abs_pos.mpr (P.gamma_ne_of_has hG)
    linarith
  · have := mul_pos (abs_pos.mpr hc.ne') (pow_pos hu order)
    have hB := (e.h2_eq h2).1
    have := mul_pos (abs_pos.mpr (P.beta_ne_of_has hB)) (pow_pos hu P.mBeta)
    linarith
  · have := mul_pos (abs_pos.mpr hc.ne') (pow_pos hu order)
    have hB := (e.h2_eq h2).1
    have := mul_pos (abs_pos.mpr (P.beta_ne_of_has hB)) (pow_pos hu P.mBeta)
    have hG := (e.h3_eq h3).1
    have := abs_pos.mpr (P.gamma_ne_of_has hG)
    linarith

theorem alpha_eq_of_eq (e1 e2 : NewtonEdge order coeff P)
    (h1 : e1.has1 = e2.has1) (h2 : e1.has2 = e2.has2) (h3 : e1.has3 = e2.has3) :
    e1.alpha = e2.alpha ∧ e1.hAlpha = e2.hAlpha := by
  have htwo := e1.two_terms
  cases c1 : e1.has1 <;> cases c2 : e1.has2 <;> cases c3 : e1.has3 <;>
    simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte] at htwo
  · omega
  · omega
  · omega
  · have a1 := (e1.h2_eq c2).2; have b1 := (e1.h3_eq c3).2
    have a2 := (e2.h2_eq (h2.symm.trans c2)).2; have b2 := (e2.h3_eq (h3.symm.trans c3)).2
    have hpg := (e1.h3_eq c3).1; have hp := P.pGamma_spec hpg
    have hp1 : (1 : ℝ) ≤ (P.pGamma : ℝ) := by exact_mod_cast hp.1
    have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := by
      have : 0 < e1.alpha * (P.mBeta : ℝ) := by linarith
      exact pos_of_mul_pos_right this e1.alpha_pos.le
    have ha : e1.alpha = e2.alpha := by nlinarith
    exact ⟨ha, by linarith⟩
  · omega
  · have a1 := e1.h1_eq c1; have b1 := (e1.h3_eq c3).2
    have a2 := e2.h1_eq (h1.symm.trans c1); have b2 := (e2.h3_eq (h3.symm.trans c3)).2
    have hn_pos : (0 : ℝ) < (order : ℝ) := by
      have : 0 < e1.alpha * (order : ℝ) := by linarith [e1.hAlpha_pos]
      exact pos_of_mul_pos_right this e1.alpha_pos.le
    have ha : e1.alpha = e2.alpha := by nlinarith
    exact ⟨ha, by linarith⟩
  · have a1 := e1.h1_eq c1; have b1 := (e1.h2_eq c2).2
    have a2 := e2.h1_eq (h1.symm.trans c1); have b2 := (e2.h2_eq (h2.symm.trans c2)).2
    have hm := P.mBeta_add_two_le_of_hasBeta (e1.h2_eq c2).1
    have hdiff : (0 : ℝ) < (order : ℝ) - (P.mBeta : ℝ) := by
      have : (P.mBeta : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : P.mBeta < order)
      linarith
    have ha : e1.alpha = e2.alpha := by nlinarith
    exact ⟨ha, by rw [← a1, ← a2, ha]⟩
  · have a1 := e1.h1_eq c1; have b1 := (e1.h2_eq c2).2
    have a2 := e2.h1_eq (h1.symm.trans c1); have b2 := (e2.h2_eq (h2.symm.trans c2)).2
    have hm := P.mBeta_add_two_le_of_hasBeta (e1.h2_eq c2).1
    have hdiff : (0 : ℝ) < (order : ℝ) - (P.mBeta : ℝ) := by
      have : (P.mBeta : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : P.mBeta < order)
      linarith
    have ha : e1.alpha = e2.alpha := by nlinarith
    exact ⟨ha, by rw [← a1, ← a2, ha]⟩

/-- Uniform `C^2` convergence of `ε^{-h_α} Π(ε^α u, ε)` to `B_α(u)` on every compact `[u₁, u₂] ⊂ (0, ∞)`. -/
theorem edge_polyPi_C2 {eps u1 u2 : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hu1 : 0 < u1) (_hu : u1 ≤ u2) :
    let gap := min (if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha)
      (min (if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1)
           (if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1))
    0 < gap ∧ ∀ u ∈ Icc u1 u2, ∀ k ≤ 2,
      |logOp^[k] (fun v => P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v) u| ≤
        eps ^ gap * (|coeff| * ((order : ℝ) ^ 2 + 1) * u2 ^ order +
          |P.betaCoeff| * ((P.mBeta : ℝ) ^ 2 + 1) * u2 ^ P.mBeta + |P.gammaCoeff|) ∧
      |P.scaleV (eps ^ e.alpha * u) eps / eps ^ e.hAlpha - e.scalePoly u| ≤
        eps ^ gap * (|coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff|) := by
  intro gap
  have hgap_pos : 0 < gap := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · cases h : e.has1 with
      | true => norm_num
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; linarith [e.h1_gt h]
    · cases h : e.has2 with
      | true => norm_num
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hB : P.hasBeta
        · rw [ite_eq_left hB]; linarith [(e.h2_gt h).resolve_left (not_not.mpr hB)]
        · rw [ite_eq_right hB]; norm_num
    · cases h : e.has3 with
      | true => norm_num
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hG : P.hasGamma
        · rw [ite_eq_left hG]; linarith [(e.h3_gt h).resolve_left (not_not.mpr hG)]
        · rw [ite_eq_right hG]; norm_num
  refine ⟨hgap_pos, fun u hmem k hk => ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu1 hmem.1
  have hu_le : u ≤ u2 := hmem.2
  have hu2_pos : 0 < u2 := lt_of_lt_of_le hu_pos hu_le
  have hpow_le (m : ℕ) : u ^ m ≤ u2 ^ m := pow_le_pow_left₀ hu_pos.le hu_le m
  have hsub1 : ∀ v, (eps ^ e.alpha * v) ^ order / eps ^ e.hAlpha - (if e.has1 then v ^ order else 0) =
      (if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * v ^ order) := by
    intro v; rw [mul_pow, ← Real.rpow_natCast (eps ^ e.alpha), ← Real.rpow_mul heps.le,
      mul_div_right_comm, ← Real.rpow_sub heps]
    cases h : e.has1 with
    | true => simp [e.h1_eq h]
    | false => simp
  have hsub2 : ∀ v, eps * (eps ^ e.alpha * v) ^ P.mBeta / eps ^ e.hAlpha - (if e.has2 then v ^ P.mBeta else 0) =
      (if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * v ^ P.mBeta) := by
    have hexp_ne : (1 : ℝ) + e.alpha * (P.mBeta : ℝ) ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg e.alpha_pos.le (Nat.cast_nonneg _))).ne'
    intro v; rw [mul_pow, ← Real.rpow_natCast (eps ^ e.alpha), ← Real.rpow_mul heps.le,
      ← mul_assoc, ← Real.rpow_one_add' heps.le hexp_ne,
      mul_div_right_comm, ← Real.rpow_sub heps]
    cases h : e.has2 with
    | true => simp [(e.h2_eq h).2]
    | false => simp
  have hsub3 : eps ^ (P.pGamma + 1) / eps ^ e.hAlpha - (if e.has3 then (1 : ℝ) else 0) =
      (if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) := by
    rw [← Real.rpow_natCast eps (P.pGamma + 1), ← Real.rpow_sub heps]; push_cast
    cases h : e.has3 with
    | true => simp [(e.h3_eq h).2]
    | false => simp
  have hrew : (fun v => P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v) =
      fun v => (coeff * (if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * v ^ order) +
        P.betaCoeff * (if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * v ^ P.mBeta)) +
        P.gammaCoeff * (if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) := by
    funext v; unfold PeriodPolyData.polyPi poly
    rw [show (coeff * (eps ^ e.alpha * v) ^ order + P.betaCoeff * eps * (eps ^ e.alpha * v) ^ P.mBeta +
          P.gammaCoeff * eps ^ (P.pGamma + 1)) / eps ^ e.hAlpha =
        coeff * ((eps ^ e.alpha * v) ^ order / eps ^ e.hAlpha) +
        P.betaCoeff * (eps * (eps ^ e.alpha * v) ^ P.mBeta / eps ^ e.hAlpha) +
        P.gammaCoeff * (eps ^ (P.pGamma + 1) / eps ^ e.hAlpha) by ring]
    have h1 := hsub1 v; have h2 := hsub2 v; have h3 := hsub3
    have hd1 : (if e.has1 = true then coeff * v ^ order else 0) = coeff * (if e.has1 then v ^ order else 0) := by
      cases e.has1 <;> simp
    have hd2 : (if e.has2 = true then P.betaCoeff * v ^ P.mBeta else 0) = P.betaCoeff * (if e.has2 then v ^ P.mBeta else 0) := by
      cases e.has2 <;> simp
    have hd3 : (if e.has3 = true then P.gammaCoeff else 0) = P.gammaCoeff * (if e.has3 then (1 : ℝ) else 0) := by
      cases e.has3 <;> simp
    rw [hd1, hd2, hd3]
    calc _ = coeff * ((eps ^ e.alpha * v) ^ order / eps ^ e.hAlpha - if e.has1 then v ^ order else 0) +
          P.betaCoeff * (eps * (eps ^ e.alpha * v) ^ P.mBeta / eps ^ e.hAlpha - if e.has2 then v ^ P.mBeta else 0) +
          P.gammaCoeff * (eps ^ (P.pGamma + 1) / eps ^ e.hAlpha - if e.has3 then (1 : ℝ) else 0) := by ring
      _ = _ := by rw [h1, h2, h3]
  have hmk_le (m : ℕ) (hm : k ≤ 2) : (m : ℝ) ^ k ≤ (m : ℝ) ^ 2 + 1 := by
    interval_cases k
    · simp
    · simp; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · linarith
  have hterm_bd (flag : Bool) (c_r exp_r : ℝ) (m : ℕ) (hpow : flag = false → c_r ≠ 0 → gap ≤ exp_r) :
      |logOp^[k] (fun v => c_r * if flag then 0 else eps ^ exp_r * v ^ m) u| ≤
        eps ^ gap * (|c_r| * ((m : ℝ) ^ 2 + 1) * u2 ^ m) := by
    cases hfl : flag with
    | true =>
      simp only [↓reduceIte, mul_zero]
      have hz : logOp^[k] (fun _ : ℝ => (0 : ℝ)) u = 0 := by
        interval_cases k
        · rfl
        · simp [logOp]
        · change u * deriv (fun x : ℝ => x * deriv (fun _ : ℝ => (0 : ℝ)) x) u = 0; simp [deriv_const]
      rw [hz, abs_zero]; positivity
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcr : c_r = 0
      · subst hcr
        have hz : logOp^[k] (fun _ : ℝ => (0 : ℝ)) u = 0 := by
          interval_cases k
          · rfl
          · simp [logOp]
          · change u * deriv (fun x : ℝ => x * deriv (fun _ : ℝ => (0 : ℝ)) x) u = 0; simp [deriv_const]
        simp only [zero_mul, hz, abs_zero, mul_zero]; positivity
      · have heq : (fun v => c_r * (eps ^ exp_r * v ^ m)) = fun v => (c_r * eps ^ exp_r) * v ^ m := by
          funext v; ring
        rw [heq, logOp_iter_pow, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) k), abs_of_pos (Real.rpow_pos_of_pos heps _),
          abs_of_pos (pow_pos hu_pos m)]
        have hep : eps ^ exp_r ≤ eps ^ gap := Real.rpow_le_rpow_of_exponent_ge heps heps1 (hpow hfl hcr)
        calc (m : ℝ) ^ k * (|c_r| * eps ^ exp_r * u ^ m)
            ≤ ((m : ℝ) ^ 2 + 1) * (|c_r| * eps ^ gap * u2 ^ m) := by
              have h1 := hmk_le m hk
              have h2 := hpow_le m
              gcongr
          _ = eps ^ gap * (|c_r| * ((m : ℝ) ^ 2 + 1) * u2 ^ m) := by ring
  constructor
  · have hc1 : ContDiffAt ℝ 2 (fun v => coeff * if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * v ^ order) u := by
      cases e.has1 <;> simp <;> fun_prop
    have hc2 : ContDiffAt ℝ 2 (fun v => P.betaCoeff * if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * v ^ P.mBeta) u := by
      cases e.has2 <;> simp <;> fun_prop
    have hc3 : ContDiffAt ℝ 2 (fun v => P.gammaCoeff * if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) u := by
      cases e.has3 <;> simp <;> fun_prop
    rw [hrew, logOp_iter_add_cd (hc1.add hc2) hc3 hk, logOp_iter_add_cd hc1 hc2 hk]
    have hb1 := hterm_bd e.has1 coeff (e.alpha * (order : ℝ) - e.hAlpha) order (fun hf _ => by
      have : gap ≤ if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha := min_le_left _ _
      simpa [hf] using this)
    have hb2 := hterm_bd e.has2 P.betaCoeff (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) P.mBeta (fun hf hne => by
      have hB : P.hasBeta := by by_contra h; exact hne (P.beta_zero_of_not h)
      have : gap ≤ if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1 :=
        (min_le_right _ _).trans (min_le_left _ _)
      simpa [hf, hB] using this)
    have hb3 := hterm_bd e.has3 P.gammaCoeff ((P.pGamma + 1 : ℝ) - e.hAlpha) 0 (fun hf hne => by
      have hG : P.hasGamma := by by_contra h; exact hne (P.gamma_zero_of_not h)
      have : gap ≤ if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1 :=
        (min_le_right _ _).trans (min_le_right _ _)
      simpa [hf, hG] using this)
    have hb3' : |logOp^[k] (fun _ : ℝ => P.gammaCoeff * if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) u| ≤
        eps ^ gap * |P.gammaCoeff| := by
      simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_one, pow_zero] using hb3
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ eps ^ gap * (|coeff| * ((order : ℝ) ^ 2 + 1) * u2 ^ order) +
          eps ^ gap * (|P.betaCoeff| * ((P.mBeta : ℝ) ^ 2 + 1) * u2 ^ P.mBeta) +
          eps ^ gap * |P.gammaCoeff| := add_le_add (add_le_add hb1 hb2) hb3'
      _ = _ := by ring
  · have hs_rew : P.scaleV (eps ^ e.alpha * u) eps / eps ^ e.hAlpha - e.scalePoly u =
        |coeff| * (if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * u ^ order) +
        |P.betaCoeff| * (if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * u ^ P.mBeta) +
        |P.gammaCoeff| * (if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) := by
      unfold PeriodPolyData.scaleV scalePoly
      rw [show (|coeff| * (eps ^ e.alpha * u) ^ order + |P.betaCoeff| * eps * (eps ^ e.alpha * u) ^ P.mBeta +
            |P.gammaCoeff| * eps ^ (P.pGamma + 1)) / eps ^ e.hAlpha =
          |coeff| * ((eps ^ e.alpha * u) ^ order / eps ^ e.hAlpha) +
          |P.betaCoeff| * (eps * (eps ^ e.alpha * u) ^ P.mBeta / eps ^ e.hAlpha) +
          |P.gammaCoeff| * (eps ^ (P.pGamma + 1) / eps ^ e.hAlpha) by ring]
      have hd1 : (if e.has1 = true then |coeff| * u ^ order else 0) = |coeff| * (if e.has1 then u ^ order else 0) := by
        cases e.has1 <;> simp
      have hd2 : (if e.has2 = true then |P.betaCoeff| * u ^ P.mBeta else 0) = |P.betaCoeff| * (if e.has2 then u ^ P.mBeta else 0) := by
        cases e.has2 <;> simp
      have hd3 : (if e.has3 = true then |P.gammaCoeff| else 0) = |P.gammaCoeff| * (if e.has3 then (1 : ℝ) else 0) := by
        cases e.has3 <;> simp
      rw [hd1, hd2, hd3]
      calc _ = |coeff| * ((eps ^ e.alpha * u) ^ order / eps ^ e.hAlpha - if e.has1 then u ^ order else 0) +
            |P.betaCoeff| * (eps * (eps ^ e.alpha * u) ^ P.mBeta / eps ^ e.hAlpha - if e.has2 then u ^ P.mBeta else 0) +
            |P.gammaCoeff| * (eps ^ (P.pGamma + 1) / eps ^ e.hAlpha - if e.has3 then (1 : ℝ) else 0) := by ring
        _ = _ := by rw [hsub1 u, hsub2 u, hsub3]
    rw [hs_rew]
    have h1 : |coeff| * (if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * u ^ order) ≤
        eps ^ gap * (|coeff| * u2 ^ order) := by
      cases hf : e.has1 with
      | true => simp; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hg : gap ≤ e.alpha * (order : ℝ) - e.hAlpha := by
          have h1 : gap ≤ if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha := min_le_left _ _
          rwa [hf, ite_eq_right Bool.false_ne_true] at h1
        have hep := Real.rpow_le_rpow_of_exponent_ge heps heps1 hg
        have hp1 := hpow_le order
        calc _ ≤ |coeff| * (eps ^ gap * u2 ^ order) := by gcongr
          _ = _ := by ring
    have h2 : |P.betaCoeff| * (if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * u ^ P.mBeta) ≤
        eps ^ gap * (|P.betaCoeff| * u2 ^ P.mBeta) := by
      cases hf : e.has2 with
      | true => simp; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hB : P.hasBeta
        · have hg : gap ≤ 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha := by
            have h1 : gap ≤ if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1 :=
              (min_le_right _ _).trans (min_le_left _ _)
            rwa [hf, ite_eq_right Bool.false_ne_true, ite_eq_left hB] at h1
          have hep := Real.rpow_le_rpow_of_exponent_ge heps heps1 hg
          have hp1 := hpow_le P.mBeta
          calc _ ≤ |P.betaCoeff| * (eps ^ gap * u2 ^ P.mBeta) := by gcongr
            _ = _ := by ring
        · simp [P.beta_zero_of_not hB]
    have h3 : |P.gammaCoeff| * (if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) ≤
        eps ^ gap * |P.gammaCoeff| := by
      cases hf : e.has3 with
      | true => simp; positivity
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hG : P.hasGamma
        · have hg : gap ≤ (P.pGamma + 1 : ℝ) - e.hAlpha := by
            have : gap ≤ if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1 :=
              (min_le_right _ _).trans (min_le_right _ _)
            simpa [hf, hG] using this
          have hep := Real.rpow_le_rpow_of_exponent_ge heps heps1 hg
          calc _ ≤ |P.gammaCoeff| * eps ^ gap := by gcongr
            _ = _ := by ring
        · simp [P.gamma_zero_of_not hG]
    have hnn : 0 ≤ |coeff| * (if e.has1 then 0 else eps ^ (e.alpha * (order : ℝ) - e.hAlpha) * u ^ order) +
        |P.betaCoeff| * (if e.has2 then 0 else eps ^ (1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha) * u ^ P.mBeta) +
        |P.gammaCoeff| * (if e.has3 then 0 else eps ^ ((P.pGamma + 1 : ℝ) - e.hAlpha)) := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> (split_ifs <;> positivity)
    rw [abs_of_nonneg hnn]
    linarith

/-! ### Part 3: Positive root classification for binomial and trinomial edges -/

private theorem binomial_roots (c1 c2 : ℝ) {a b : ℕ} (hab : b < a) (hc1 : c1 ≠ 0) (_hc2 : c2 ≠ 0) :
    let f : ℝ → ℝ := fun u => c1 * u ^ a + c2 * u ^ b
    (0 < c1 * c2 → ∀ u > 0, f u ≠ 0) ∧
    (c1 * c2 < 0 → ∃ u0 > 0,
      f u0 = 0 ∧
      (∀ u > 0, f u = 0 ↔ u = u0) ∧
      0 < c1 * deriv f u0) := by
  intro f
  have hdiff (u : ℝ) : HasDerivAt f (c1 * (a : ℝ) * u ^ (a - 1) + c2 * (b : ℝ) * u ^ (b - 1)) u := by
    have h1 : HasDerivAt (fun x : ℝ => c1 * x ^ a) (c1 * (a : ℝ) * u ^ (a - 1)) u :=
      ((hasDerivAt_pow a u).const_mul c1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => c2 * x ^ b) (c2 * (b : ℝ) * u ^ (b - 1)) u :=
      ((hasDerivAt_pow b u).const_mul c2).congr_deriv (by ring)
    exact h1.add h2
  have hfac (u : ℝ) (hu : 0 < u) : f u = u ^ b * (c1 * u ^ (a - b) + c2) := by
    have hpow : u ^ a = u ^ b * u ^ (a - b) := by rw [← pow_add, show b + (a - b) = a by omega]
    dsimp only [f]; rw [hpow]; ring
  constructor
  · intro hpos u hu
    rw [hfac u hu]
    refine mul_ne_zero (pow_pos hu b).ne' ?_
    rcases lt_or_gt_of_ne hc1 with hn | hp
    · have h2 : c2 < 0 := by nlinarith
      nlinarith [pow_pos hu (a - b)]
    · have h2 : 0 < c2 := by nlinarith
      nlinarith [pow_pos hu (a - b)]
  · intro hneg
    have hrat_pos : 0 < -c2 / c1 := by
      rcases lt_or_gt_of_ne hc1 with hn | hp
      · have h2 : 0 < c2 := by nlinarith
        exact div_pos_of_neg_of_neg (by linarith) hn
      · have h2 : c2 < 0 := by nlinarith
        exact div_pos (by linarith) hp
    have hd_pos : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - b)
    let u0 : ℝ := (-c2 / c1) ^ (((a - b : ℕ) : ℝ)⁻¹)
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos hrat_pos _
    have hu0_pow : u0 ^ (a - b) = -c2 / c1 := by
      dsimp only [u0]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrat_pos.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
    have hzero : f u0 = 0 := by
      rw [hfac u0 hu0_pos, hu0_pow]; field_simp [hc1]; ring
    refine ⟨u0, hu0_pos, hzero, fun u hu => ?_, ?_⟩
    · constructor
      · intro hf
        rw [hfac u hu] at hf
        have h1 : c1 * u ^ (a - b) + c2 = 0 := (mul_eq_zero.mp hf).resolve_left (pow_pos hu b).ne'
        have h2 : u ^ (a - b) = u0 ^ (a - b) := by rw [hu0_pow]; field_simp [hc1]; linarith
        exact (pow_left_inj₀ hu.le hu0_pos.le (by omega : a - b ≠ 0)).mp h2
      · rintro rfl; exact hzero
    · rw [(hdiff u0).deriv]
      have hrel : c2 * u0 ^ b = -(c1 * u0 ^ a) := by dsimp only [f] at hzero; linarith
      have hmul : u0 * (c1 * deriv f u0) = c1 ^ 2 * ((a - b : ℕ) : ℝ) * u0 ^ a := by
        rw [(hdiff u0).deriv]
        have ha1 : u0 * u0 ^ (a - 1) = u0 ^ a := by rw [← pow_succ', show a - 1 + 1 = a by omega]
        have hb1 : (b : ℝ) * (u0 * u0 ^ (b - 1)) = (b : ℝ) * u0 ^ b := by
          cases b with
          | zero => simp
          | succ b' => rw [Nat.add_sub_cancel, ← pow_succ']
        calc u0 * (c1 * (c1 * (a : ℝ) * u0 ^ (a - 1) + c2 * (b : ℝ) * u0 ^ (b - 1)))
            = c1 ^ 2 * (a : ℝ) * (u0 * u0 ^ (a - 1)) + c1 * c2 * ((b : ℝ) * (u0 * u0 ^ (b - 1))) := by ring
          _ = c1 ^ 2 * (a : ℝ) * u0 ^ a + c1 * (b : ℝ) * (c2 * u0 ^ b) := by rw [ha1, hb1]; ring
          _ = c1 ^ 2 * ((a - b : ℕ) : ℝ) * u0 ^ a := by rw [hrel, Nat.cast_sub hab.le]; ring
      have hpos_rhs : 0 < c1 ^ 2 * ((a - b : ℕ) : ℝ) * u0 ^ a := by
        exact mul_pos (mul_pos (sq_pos_of_ne_zero hc1) hd_pos) (pow_pos hu0_pos a)
      have := hmul
      rw [(hdiff u0).deriv] at this
      exact pos_of_mul_pos_right (this.symm ▸ hpos_rhs) hu0_pos.le

private theorem trinomial_roots {B β γ : ℝ} {n m : ℕ} (hB : 0 < B) (hβ : β ≠ 0) (_hγ : γ ≠ 0)
    (hm0 : 0 < m) (hmn : m < n) :
    let f : ℝ → ℝ := fun u => B * u ^ n + β * u ^ m + γ
    (0 < β → 0 < γ → ∀ u > 0, f u ≠ 0) ∧
    (γ < 0 → ∃ u0 > 0, f u0 = 0 ∧ (∀ u > 0, f u = 0 ↔ u = u0) ∧ 0 < deriv f u0) ∧
    (β < 0 → 0 < γ →
      let uc := (-((m : ℝ) * β) / ((n : ℝ) * B)) ^ (((n - m : ℕ) : ℝ)⁻¹)
      0 < uc ∧ deriv f uc = 0 ∧ 0 < deriv (deriv f) uc ∧
      (0 < f uc → ∀ u > 0, f u ≠ 0) ∧
      (f uc = 0 → (∀ u > 0, f u = 0 ↔ u = uc) ∧ (∀ u ∈ Ioo 0 uc, 0 < f u)) ∧
      (f uc < 0 → ∃ u1 ∈ Ioo 0 uc, ∃ u2 ∈ Ioi uc,
        f u1 = 0 ∧ f u2 = 0 ∧ (∀ u > 0, f u = 0 ↔ u = u1 ∨ u = u2) ∧
        deriv f u1 < 0 ∧ 0 < deriv f u2)) := by
  intro f
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hm0.trans hmn)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
  have hd1 (u : ℝ) : HasDerivAt f ((n : ℝ) * B * u ^ (n - 1) + (m : ℝ) * β * u ^ (m - 1)) u := by
    have h1 : HasDerivAt (fun x : ℝ => B * x ^ n) ((n : ℝ) * B * u ^ (n - 1)) u :=
      ((hasDerivAt_pow n u).const_mul B).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => β * x ^ m) ((m : ℝ) * β * u ^ (m - 1)) u :=
      ((hasDerivAt_pow m u).const_mul β).congr_deriv (by ring)
    exact (h1.add h2).add_const γ
  have hd2 (u : ℝ) : HasDerivAt (deriv f)
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * B * u ^ (n - 2) + (m : ℝ) * ((m - 1 : ℕ) : ℝ) * β * u ^ (m - 2)) u := by
    have hfeq : deriv f = fun x => (n : ℝ) * B * x ^ (n - 1) + (m : ℝ) * β * x ^ (m - 1) :=
      funext fun x => (hd1 x).deriv
    rw [hfeq]
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * B * x ^ (n - 1))
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * B * u ^ (n - 2)) u :=
      ((hasDerivAt_pow (n - 1) u).const_mul ((n : ℝ) * B)).congr_deriv (by
        rw [show n - 1 - 1 = n - 2 by omega]; ring)
    have h2 : HasDerivAt (fun x : ℝ => (m : ℝ) * β * x ^ (m - 1))
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * β * u ^ (m - 2)) u :=
      ((hasDerivAt_pow (m - 1) u).const_mul ((m : ℝ) * β)).congr_deriv (by
        rw [show m - 1 - 1 = m - 2 by omega]; ring)
    exact h1.add h2
  have hf_at_top : Tendsto f atTop atTop := by
    have hfac : Tendsto (fun u : ℝ => u ^ m * (B * u ^ (n - m) + β) + γ) atTop atTop := by
      have h1 : Tendsto (fun u : ℝ => B * u ^ (n - m) + β) atTop atTop :=
        ((tendsto_pow_atTop (by omega : n - m ≠ 0)).const_mul_atTop hB).atTop_add tendsto_const_nhds
      exact ((tendsto_pow_atTop hm0.ne').atTop_mul_atTop₀ h1).atTop_add tendsto_const_nhds
    refine hfac.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u _
    dsimp only [f]; rw [show u ^ n = u ^ m * u ^ (n - m) by rw [← pow_add, show m + (n - m) = n by omega]]; ring
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 γ) := by
    have hc : Continuous f := by dsimp only [f]; fun_prop
    have h0 : f 0 = γ := by dsimp only [f]; simp [zero_pow hm0.ne', zero_pow (hm0.trans hmn).ne']
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · intro hβp hγp u hu
    dsimp only [f]; positivity
  · intro hγn
    have hderiv_fac (u : ℝ) (hu : 0 < u) :
        deriv f u = u ^ (m - 1) * ((n : ℝ) * B * u ^ (n - m) + (m : ℝ) * β) := by
      rw [(hd1 u).deriv, show u ^ (n - 1) = u ^ (m - 1) * u ^ (n - m) by
        rw [← pow_add, show m - 1 + (n - m) = n - 1 by omega]]; ring
    have hf0 : f 0 = γ := by dsimp only [f]; simp [zero_pow hm0.ne', zero_pow (hm0.trans hmn).ne']
    rcases lt_or_gt_of_ne hβ with hβn | hβp
    · let r := -((m : ℝ) * β) / ((n : ℝ) * B)
      have hr_pos : 0 < r := div_pos (by nlinarith) (mul_pos hn_pos hB)
      let uc := r ^ (((n - m : ℕ) : ℝ)⁻¹)
      have huc_pos : 0 < uc := Real.rpow_pos_of_pos hr_pos _
      have huc_pow : uc ^ (n - m) = r := by
        dsimp only [uc]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ hnm_pos.ne', Real.rpow_one]
      have hd1_fac (u : ℝ) (hu : 0 < u) :
          deriv f u = (n : ℝ) * B * u ^ (m - 1) * (u ^ (n - m) - uc ^ (n - m)) := by
        rw [hderiv_fac u hu, huc_pow]; dsimp only [r]; field_simp [hn_pos.ne', hB.ne']; ring
      have hanti : StrictAntiOn f (Icc 0 uc) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 uc) (by dsimp only [f]; fun_prop : Continuous f).continuousOn
          fun x hx => by
            rw [interior_Icc] at hx; rw [hd1_fac x hx.1]
            exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hn_pos hB) (pow_pos hx.1 _))
              (sub_neg.mpr (pow_lt_pow_left₀ hx.2 hx.1.le (by omega)))
      have hmono : StrictMonoOn f (Ici uc) :=
        strictMonoOn_of_deriv_pos (convex_Ici uc) (by dsimp only [f]; fun_prop : Continuous f).continuousOn
          fun x hx => by
            rw [interior_Ici] at hx; rw [hd1_fac x (huc_pos.trans hx)]
            exact mul_pos (mul_pos (mul_pos hn_pos hB) (pow_pos (huc_pos.trans hx) _))
              (sub_pos.mpr (pow_lt_pow_left₀ hx huc_pos.le (by omega)))
      have hfuc_neg : f uc < 0 := (hanti ⟨le_rfl, huc_pos.le⟩ ⟨huc_pos.le, le_rfl⟩ huc_pos).trans (hf0 ▸ hγn)
      obtain ⟨b, hb_gt, hb_pos⟩ := ((eventually_gt_atTop uc).and (hf_at_top.eventually_gt_atTop 0)).exists
      obtain ⟨u0, hu0_m, hu0_z⟩ := intermediate_value_Icc hb_gt.le
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn ⟨hfuc_neg.le, hb_pos.le⟩
      have hu0_gt : uc < u0 := lt_of_le_of_ne hu0_m.1 (fun h => by rw [← h] at hu0_z; linarith)
      refine ⟨u0, huc_pos.trans hu0_gt, hu0_z, fun u hu => ⟨fun hfu => ?_, fun heq => heq ▸ hu0_z⟩, ?_⟩
      · rcases le_or_gt u uc with hle | hgt
        · linarith [hanti.antitoneOn ⟨le_rfl, huc_pos.le⟩ ⟨hu.le, hle⟩ hu.le]
        · exact hmono.injOn hgt.le hu0_gt.le (hfu.trans hu0_z.symm)
      · rw [hd1_fac u0 (huc_pos.trans hu0_gt)]
        exact mul_pos (mul_pos (mul_pos hn_pos hB) (pow_pos (huc_pos.trans hu0_gt) _))
          (sub_pos.mpr (pow_lt_pow_left₀ hu0_gt huc_pos.le (by omega)))
    · have hd1_pos (u : ℝ) (hu : 0 < u) : 0 < deriv f u := by
        rw [hderiv_fac u hu]; positivity
      have hmono : StrictMonoOn f (Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp only [f]; fun_prop : Continuous f).continuousOn
          fun x hx => by rw [interior_Ici] at hx; exact hd1_pos x hx
      obtain ⟨b, hb_gt, hb_pos⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hf_at_top.eventually_gt_atTop 0)).exists
      obtain ⟨u0, hu0_m, hu0_z⟩ := intermediate_value_Icc hb_gt.le
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn ⟨hf0 ▸ hγn.le, hb_pos.le⟩
      have hu0_pos : 0 < u0 := lt_of_le_of_ne hu0_m.1 (fun h => by rw [← h, hf0] at hu0_z; linarith)
      exact ⟨u0, hu0_pos, hu0_z,
        fun u hu => ⟨fun hfu => hmono.injOn hu.le hu0_pos.le (hfu.trans hu0_z.symm), fun heq => heq ▸ hu0_z⟩,
        hd1_pos u0 hu0_pos⟩
  · intro hβn hγp
    let r := -((m : ℝ) * β) / ((n : ℝ) * B)
    have hr_pos : 0 < r := div_pos (by nlinarith) (mul_pos hn_pos hB)
    let uc := r ^ (((n - m : ℕ) : ℝ)⁻¹)
    have huc_pos : 0 < uc := Real.rpow_pos_of_pos hr_pos _
    have huc_pow : uc ^ (n - m) = r := by
      dsimp only [uc]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ hnm_pos.ne', Real.rpow_one]
    have hd1_fac (u : ℝ) (hu : 0 < u) :
        deriv f u = (n : ℝ) * B * u ^ (m - 1) * (u ^ (n - m) - uc ^ (n - m)) := by
      rw [(hd1 u).deriv, huc_pow]; dsimp only [r]
      have hpow : u ^ (n - 1) = u ^ (m - 1) * u ^ (n - m) := by
        rw [← pow_add, show m - 1 + (n - m) = n - 1 by omega]
      rw [hpow]; field_simp [hn_pos.ne', hB.ne']; ring
    have hd1_neg (u : ℝ) (hu : u ∈ Ioo 0 uc) : deriv f u < 0 := by
      rw [hd1_fac u hu.1]
      have : u ^ (n - m) < uc ^ (n - m) := pow_lt_pow_left₀ hu.2 hu.1.le (by omega)
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hn_pos hB) (pow_pos hu.1 _)) (sub_neg.mpr this)
    have hd1_pos (u : ℝ) (hu : uc < u) : 0 < deriv f u := by
      rw [hd1_fac u (huc_pos.trans hu)]
      have : uc ^ (n - m) < u ^ (n - m) := pow_lt_pow_left₀ hu huc_pos.le (by omega)
      exact mul_pos (mul_pos (mul_pos hn_pos hB) (pow_pos (huc_pos.trans hu) _)) (sub_pos.mpr this)
    have hduc : deriv f uc = 0 := by rw [hd1_fac uc huc_pos, sub_self, mul_zero]
    have hd2uc : 0 < deriv (deriv f) uc := by
      rw [(hd2 uc).deriv]
      have hrel : (m : ℝ) * β * uc ^ (m - 1) = -((n : ℝ) * B * uc ^ (n - 1)) := by
        rw [(hd1 uc).deriv] at hduc; linarith
      have hmul : uc * deriv (deriv f) uc = ((n : ℝ) - (m : ℝ)) * (n : ℝ) * B * uc ^ (n - 1) := by
        rw [(hd2 uc).deriv]
        have hn1 : uc * uc ^ (n - 2) = uc ^ (n - 1) := by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
        have hm1 : ((m - 1 : ℕ) : ℝ) * ((m : ℝ) * β * (uc * uc ^ (m - 2))) =
            ((m - 1 : ℕ) : ℝ) * ((m : ℝ) * β * uc ^ (m - 1)) := by
          cases m with
          | zero => omega
          | succ m' =>
            cases m' with
            | zero => simp
            | succ m'' =>
              rw [show m'' + 1 + 1 - 2 = m'' by omega, show m'' + 1 + 1 - 1 = m'' + 1 by omega, ← pow_succ']
        calc uc * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * B * uc ^ (n - 2) +
                (m : ℝ) * ((m - 1 : ℕ) : ℝ) * β * uc ^ (m - 2))
            = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * B * (uc * uc ^ (n - 2)) +
              ((m - 1 : ℕ) : ℝ) * ((m : ℝ) * β * (uc * uc ^ (m - 2))) := by ring
          _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * B * uc ^ (n - 1) +
              ((m - 1 : ℕ) : ℝ) * (-((n : ℝ) * B * uc ^ (n - 1))) := by rw [hn1, hm1, hrel]
          _ = ((n : ℝ) - (m : ℝ)) * (n : ℝ) * B * uc ^ (n - 1) := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)]; ring
      have hpos : 0 < ((n : ℝ) - (m : ℝ)) * (n : ℝ) * B * uc ^ (n - 1) := by
        have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
        exact mul_pos (mul_pos (mul_pos (by linarith) hn_pos) hB) (pow_pos huc_pos _)
      rw [(hd2 uc).deriv] at hmul
      exact pos_of_mul_pos_right (hmul.symm ▸ hpos) huc_pos.le
    have hanti : StrictAntiOn f (Icc 0 uc) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 uc)
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn
        (fun x hx => by rw [interior_Icc] at hx; exact hd1_neg x hx)
    have hmono : StrictMonoOn f (Ici uc) :=
      strictMonoOn_of_deriv_pos (convex_Ici uc)
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn
        (fun x hx => by rw [interior_Ici] at hx; exact hd1_pos x hx)
    refine ⟨huc_pos, hduc, hd2uc, ?_, ?_, ?_⟩
    · intro hf_pos u hu
      rcases le_or_gt u uc with hle | hgt
      · linarith [hanti.antitoneOn ⟨hu.le, hle⟩ ⟨huc_pos.le, le_rfl⟩ hle]
      · linarith [hmono (show uc ∈ Ici uc from le_rfl) hgt.le hgt]
    · intro hf_z
      refine ⟨fun u hu => ⟨fun hfu => ?_, fun heq => heq ▸ hf_z⟩,
        fun u hu => by linarith [hanti ⟨hu.1.le, hu.2.le⟩ ⟨huc_pos.le, le_rfl⟩ hu.2]⟩
      rcases lt_trichotomy u uc with hlt | rfl | hgt
      · linarith [hanti ⟨hu.le, hlt.le⟩ ⟨huc_pos.le, le_rfl⟩ hlt]
      · rfl
      · linarith [hmono (show uc ∈ Ici uc from le_rfl) hgt.le hgt]
    · intro hf_neg
      have hf0 : f 0 = γ := by dsimp only [f]; simp [zero_pow hm0.ne', zero_pow (hm0.trans hmn).ne']
      obtain ⟨u1, hu1_m, hf1⟩ := intermediate_value_Icc' huc_pos.le
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn ⟨hf_neg.le, hf0 ▸ hγp.le⟩
      have hu1_ioo : u1 ∈ Ioo 0 uc :=
        ⟨lt_of_le_of_ne hu1_m.1 (fun h => by rw [← h, hf0] at hf1; linarith),
         lt_of_le_of_ne hu1_m.2 (fun h => by rw [h] at hf1; linarith)⟩
      obtain ⟨b, hb_gt, hb_pos⟩ := ((eventually_gt_atTop uc).and (hf_at_top.eventually_gt_atTop 0)).exists
      obtain ⟨u2, hu2_m, hf2⟩ := intermediate_value_Icc hb_gt.le
        (by dsimp only [f]; fun_prop : Continuous f).continuousOn ⟨hf_neg.le, hb_pos.le⟩
      have hu2_ioi : u2 ∈ Ioi uc :=
        lt_of_le_of_ne hu2_m.1 (fun h => by rw [← h] at hf2; linarith)
      refine ⟨u1, hu1_ioo, u2, hu2_ioi, hf1, hf2, fun u hu => ⟨fun hfu => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩,
        hd1_neg u1 hu1_ioo, hd1_pos u2 hu2_ioi⟩
      rcases le_or_gt u uc with hle | hgt
      · left; exact hanti.injOn ⟨hu.le, hle⟩ ⟨hu1_ioo.1.le, hu1_ioo.2.le⟩ (hfu.trans hf1.symm)
      · right; exact hmono.injOn hgt.le hu2_ioi.le (hfu.trans hf2.symm)

/-- Explicit positive root classification of an edge polynomial `e.poly` on `(0, ∞)`. -/
theorem roots_classified (hc : 0 < coeff) :
    (e.has1 = true ∧ e.has2 = true ∧ e.has3 = true →
      0 < P.mBeta ∧ P.mBeta < order ∧ P.hasBeta ∧ P.hasGamma ∧
      ((∀ u > 0, e.poly u ≠ 0) ∨
       (∃ u0 > 0, e.poly u0 = 0 ∧ (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ 0 < deriv e.poly u0) ∨
       (∃ u0 > 0, e.poly u0 = 0 ∧ deriv e.poly u0 = 0 ∧ 0 < deriv (deriv e.poly) u0 ∧
         (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ (∀ u ∈ Ioo 0 u0, 0 < e.poly u)) ∨
       (∃ u1 > 0, ∃ u2 > u1, e.poly u1 = 0 ∧ e.poly u2 = 0 ∧
         (∀ u > 0, e.poly u = 0 ↔ u = u1 ∨ u = u2) ∧
         deriv e.poly u1 < 0 ∧ 0 < deriv e.poly u2))) ∧
    (¬(e.has1 = true ∧ e.has2 = true ∧ e.has3 = true) →
      (∀ u > 0, e.poly u ≠ 0) ∨
      (∃ u0 > 0, e.poly u0 = 0 ∧ (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ deriv e.poly u0 ≠ 0 ∧
        (e.has1 = true → 0 < deriv e.poly u0) ∧
        (e.has1 = false → 0 < P.betaCoeff * deriv e.poly u0))) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hB := (e.h2_eq h2).1; have hG := (e.h3_eq h3).1
    have hmn : P.mBeta < order := by have := P.mBeta_add_two_le_of_hasBeta hB; omega
    have hm0 : 0 < P.mBeta := by
      have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2; have hp := P.pGamma_spec hG
      have hp1 : (1 : ℝ) ≤ (P.pGamma : ℝ) := by exact_mod_cast hp.1
      have : 0 < e.alpha * (P.mBeta : ℝ) := by linarith
      have : (0 : ℝ) < (P.mBeta : ℝ) := pos_of_mul_pos_right this e.alpha_pos.le
      exact_mod_cast this
    have heq : e.poly = fun u => coeff * u ^ order + P.betaCoeff * u ^ P.mBeta + P.gammaCoeff := by
      funext u; unfold poly; simp [h1, h2, h3]
    refine ⟨hm0, hmn, hB, hG, ?_⟩
    rw [heq]
    have ht := trinomial_roots hc (P.beta_ne_of_has hB) (P.gamma_ne_of_has hG) hm0 hmn
    rcases lt_or_gt_of_ne (P.gamma_ne_of_has hG) with hγn | hγp
    · exact Or.inr (Or.inl (ht.2.1 hγn))
    · rcases lt_or_gt_of_ne (P.beta_ne_of_has hB) with hβn | hβp
      · obtain ⟨huc, hduc, hd2uc, hpos, hzero, hneg⟩ := ht.2.2 hβn hγp
        set uc := (-((P.mBeta : ℝ) * P.betaCoeff) / ((order : ℝ) * coeff)) ^ (((order - P.mBeta : ℕ) : ℝ)⁻¹)
        rcases lt_trichotomy (coeff * uc ^ order + P.betaCoeff * uc ^ P.mBeta + P.gammaCoeff) 0 with hlt | he | hgt
        · obtain ⟨u1, hu1, u2, hu2, hz1, hz2, hall, hd1, hd2⟩ := hneg hlt
          exact Or.inr (Or.inr (Or.inr ⟨u1, hu1.1, u2, hu1.2.trans hu2, hz1, hz2, hall, hd1, hd2⟩))
        · obtain ⟨hall, hpos_l⟩ := hzero he
          exact Or.inr (Or.inr (Or.inl ⟨uc, huc, he, hduc, hd2uc, hall, hpos_l⟩))
        · exact Or.inl (hpos hgt)
      · exact Or.inl (ht.1 hβp hγp)
  · intro hnot
    have htwo := e.two_terms
    cases h1 : e.has1 <;> cases h2 : e.has2 <;> cases h3 : e.has3 <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at htwo hnot ⊢
    · omega
    · omega
    · omega
    · have hB := (e.h2_eq h2).1; have hG := (e.h3_eq h3).1
      have hm0 : 0 < P.mBeta := by
        have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2; have hp := P.pGamma_spec hG
        have hp1 : (1 : ℝ) ≤ (P.pGamma : ℝ) := by exact_mod_cast hp.1
        have : (0 : ℝ) < (P.mBeta : ℝ) := pos_of_mul_pos_right (by linarith : 0 < e.alpha * (P.mBeta : ℝ)) e.alpha_pos.le
        exact_mod_cast this
      have heq : e.poly = fun u => P.betaCoeff * u ^ P.mBeta + P.gammaCoeff * u ^ 0 := by
        funext u; unfold poly; simp [h1, h2, h3]
      rw [heq]
      have hb := binomial_roots P.betaCoeff P.gammaCoeff hm0 (P.beta_ne_of_has hB) (P.gamma_ne_of_has hG)
      rcases lt_or_gt_of_ne (mul_ne_zero (P.beta_ne_of_has hB) (P.gamma_ne_of_has hG)) with hneg | hpos
      · obtain ⟨u0, hu0, hz, hall, hsg⟩ := hb.2 hneg
        have hdn : deriv (fun u => P.betaCoeff * u ^ P.mBeta + P.gammaCoeff * u ^ 0) u0 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hsg; exact hsg.false
        exact Or.inr ⟨u0, hu0, hz, hall, hdn, (fun h => by cases h), (fun _ => hsg)⟩
      · exact Or.inl (hb.1 hpos)
    · omega
    · have hG := (e.h3_eq h3).1
      have hn0 : 0 < order := by
        have : (0 : ℝ) < (order : ℝ) := pos_of_mul_pos_right (by linarith [e.hAlpha_pos, e.h1_eq h1] : 0 < e.alpha * (order : ℝ)) e.alpha_pos.le
        exact_mod_cast this
      have heq : e.poly = fun u => coeff * u ^ order + P.gammaCoeff * u ^ 0 := by
        funext u; unfold poly; simp [h1, h2, h3]
      rw [heq]
      have hb := binomial_roots coeff P.gammaCoeff hn0 hc.ne' (P.gamma_ne_of_has hG)
      rcases lt_or_gt_of_ne (mul_ne_zero hc.ne' (P.gamma_ne_of_has hG)) with hneg | hpos
      · obtain ⟨u0, hu0, hz, hall, hsg⟩ := hb.2 hneg
        have hdp : 0 < deriv (fun u => coeff * u ^ order + P.gammaCoeff * u ^ 0) u0 := pos_of_mul_pos_right hsg hc.le
        exact Or.inr ⟨u0, hu0, hz, hall, hdp.ne', ⟨(fun _ => hdp), (fun h => by cases h)⟩⟩
      · exact Or.inl (hb.1 hpos)
    · have hB := (e.h2_eq h2).1
      have hmn : P.mBeta < order := by have := P.mBeta_add_two_le_of_hasBeta hB; omega
      have heq : e.poly = fun u => coeff * u ^ order + P.betaCoeff * u ^ P.mBeta := by
        funext u; unfold poly; simp [h1, h2, h3]
      rw [heq]
      have hb := binomial_roots coeff P.betaCoeff hmn hc.ne' (P.beta_ne_of_has hB)
      rcases lt_or_gt_of_ne (mul_ne_zero hc.ne' (P.beta_ne_of_has hB)) with hneg | hpos
      · obtain ⟨u0, hu0, hz, hall, hsg⟩ := hb.2 hneg
        have hdp : 0 < deriv (fun u => coeff * u ^ order + P.betaCoeff * u ^ P.mBeta) u0 := pos_of_mul_pos_right hsg hc.le
        exact Or.inr ⟨u0, hu0, hz, hall, hdp.ne', ⟨(fun _ => hdp), (fun h => by cases h)⟩⟩
      · exact Or.inl (hb.1 hpos)
    · exact (hnot ⟨trivial, trivial, trivial⟩).elim

end NewtonEdge

/-! ### Part 4: Canonical edge enumeration, subsequence extraction, and two-maxima structure -/

namespace PeriodPolyData

variable {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)

theorem edge_12 (hB : P.hasBeta)
    (h3 : ¬ P.hasGamma ∨ P.mBeta < P.pGamma * (order - P.mBeta)) :
    ∃ e : NewtonEdge order coeff P,
      e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
      e.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) ∧
      e.has1 = true ∧ e.has2 = true ∧ e.has3 = false := by
  have hm := P.mBeta_add_two_le_of_hasBeta hB
  have hdiff : (2 : ℝ) ≤ ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ order - P.mBeta)
  have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by linarith
  have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
  let α : ℝ := 1 / ((order - P.mBeta : ℕ) : ℝ)
  let h : ℝ := (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ)
  refine ⟨{
    alpha := α, hAlpha := h
    alpha_pos := by dsimp [α]; positivity
    alpha_lt := by dsimp [α]; rw [div_lt_div_iff₀ hdiff_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    hAlpha_pos := by dsimp [h]; exact div_pos (by exact_mod_cast (by omega : 0 < order)) hdiff_pos
    has1 := true, has2 := true, has3 := false
    h1_eq := fun _ => by dsimp [α, h]; ring
    h1_gt := fun hf => by cases hf
    h2_eq := fun _ => ⟨hB, by dsimp [α, h]; field_simp [hdiff_pos.ne']; linarith [hdiff_eq]⟩
    h2_gt := fun hf => by cases hf
    h3_eq := fun hf => by cases hf
    h3_gt := fun _ => by
      rcases h3 with hnG | hlt
      · exact Or.inl hnG
      · right; dsimp [h]; rw [div_lt_iff₀ hdiff_pos]
        have hlt_r : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith [hdiff_eq]
    two_terms := by decide }, rfl, rfl, rfl, rfl, rfl⟩

theorem edge_23 (hB : P.hasBeta) (hG : P.hasGamma)
    (h1 : P.mBeta < P.pGamma * (order - P.mBeta))
    (hα : 3 * P.pGamma < 2 * P.mBeta) :
    ∃ e : NewtonEdge order coeff P,
      e.alpha = (P.pGamma : ℝ) / (P.mBeta : ℝ) ∧
      e.hAlpha = (P.pGamma + 1 : ℝ) ∧
      e.has1 = false ∧ e.has2 = true ∧ e.has3 = true := by
  have hp := P.pGamma_spec hG
  have hm := P.mBeta_add_two_le_of_hasBeta hB
  have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := by exact_mod_cast (by omega : 0 < P.mBeta)
  have hp_pos : (0 : ℝ) < (P.pGamma : ℝ) := by exact_mod_cast (by omega : 0 < P.pGamma)
  have hα_r : 3 * (P.pGamma : ℝ) < 2 * (P.mBeta : ℝ) := by exact_mod_cast hα
  have h1_r : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order : ℝ) - (P.mBeta : ℝ)) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr h1
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : P.mBeta ≤ order)] at h
  let α : ℝ := (P.pGamma : ℝ) / (P.mBeta : ℝ)
  let h : ℝ := (P.pGamma + 1 : ℝ)
  refine ⟨{
    alpha := α, hAlpha := h
    alpha_pos := by dsimp [α]; positivity
    alpha_lt := by dsimp [α]; rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    hAlpha_pos := by dsimp [h]; positivity
    has1 := false, has2 := true, has3 := true
    h1_eq := fun hf => by cases hf
    h1_gt := fun _ => by dsimp [α, h]; rw [div_mul_eq_mul_div, lt_div_iff₀ hm_pos]; linarith
    h2_eq := fun _ => ⟨hB, by dsimp [α, h]; field_simp [hm_pos.ne']; ring⟩
    h2_gt := fun hf => by cases hf
    h3_eq := fun _ => ⟨hG, rfl⟩
    h3_gt := fun hf => by cases hf
    two_terms := by decide }, rfl, rfl, rfl, rfl, rfl⟩

theorem edge_13 (hG : P.hasGamma)
    (h2 : ¬ P.hasBeta ∨ P.pGamma * (order - P.mBeta) < P.mBeta)
    (hα : 3 * (P.pGamma + 1) < 2 * order) :
    ∃ e : NewtonEdge order coeff P,
      e.alpha = (P.pGamma + 1 : ℝ) / (order : ℝ) ∧
      e.hAlpha = (P.pGamma + 1 : ℝ) ∧
      e.has1 = true ∧ e.has2 = false ∧ e.has3 = true := by
  have hp := P.pGamma_spec hG
  have hn_pos : (0 : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : 0 < order)
  have hα_r : 3 * ((P.pGamma : ℝ) + 1) < 2 * (order : ℝ) := by exact_mod_cast hα
  let α : ℝ := (P.pGamma + 1 : ℝ) / (order : ℝ)
  let h : ℝ := (P.pGamma + 1 : ℝ)
  refine ⟨{
    alpha := α, hAlpha := h
    alpha_pos := by dsimp [α]; positivity
    alpha_lt := by dsimp [α]; rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    hAlpha_pos := by dsimp [h]; positivity
    has1 := true, has2 := false, has3 := true
    h1_eq := fun _ => by dsimp [α, h]; field_simp [hn_pos.ne']
    h1_gt := fun hf => by cases hf
    h2_eq := fun hf => by cases hf
    h2_gt := fun _ => by
      by_cases hB : P.hasBeta
      · right
        have hlt := h2.resolve_left (not_not.mpr hB)
        have hm := P.mBeta_add_two_le_of_hasBeta hB
        have hlt_r : (P.pGamma : ℝ) * ((order : ℝ) - (P.mBeta : ℝ)) < (P.mBeta : ℝ) := by
          have := (Nat.cast_lt (α := ℝ)).mpr hlt
          rwa [Nat.cast_mul, Nat.cast_sub (by omega : P.mBeta ≤ order)] at this
        dsimp [α, h]
        rw [show (1 : ℝ) + (P.pGamma + 1 : ℝ) / (order : ℝ) * (P.mBeta : ℝ) =
            ((order : ℝ) + (P.pGamma + 1 : ℝ) * (P.mBeta : ℝ)) / (order : ℝ) by field_simp [hn_pos.ne'],
          lt_div_iff₀ hn_pos]
        nlinarith
      · exact Or.inl hB
    h3_eq := fun _ => ⟨hG, rfl⟩
    h3_gt := fun hf => by cases hf
    two_terms := by decide }, rfl, rfl, rfl, rfl, rfl⟩

theorem edge_123 (hB : P.hasBeta) (hG : P.hasGamma)
    (heq : P.mBeta = P.pGamma * (order - P.mBeta)) :
    ∃ e : NewtonEdge order coeff P,
      e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
      e.hAlpha = (P.pGamma + 1 : ℝ) ∧
      e.has1 = true ∧ e.has2 = true ∧ e.has3 = true := by
  have hm := P.mBeta_add_two_le_of_hasBeta hB
  have hdiff : (2 : ℝ) ≤ ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ order - P.mBeta)
  have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by linarith
  have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
  have heq_r : (P.mBeta : ℝ) = (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast heq
  let α : ℝ := 1 / ((order - P.mBeta : ℕ) : ℝ)
  let h : ℝ := (P.pGamma + 1 : ℝ)
  refine ⟨{
    alpha := α, hAlpha := h
    alpha_pos := by dsimp [α]; positivity
    alpha_lt := by dsimp [α]; rw [div_lt_div_iff₀ hdiff_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    hAlpha_pos := by dsimp [h]; positivity
    has1 := true, has2 := true, has3 := true
    h1_eq := fun _ => by dsimp [α, h]; field_simp [hdiff_pos.ne']; nlinarith [hdiff_eq, heq_r]
    h1_gt := fun hf => by cases hf
    h2_eq := fun _ => ⟨hB, by dsimp [α, h]; field_simp [hdiff_pos.ne']; linarith [heq_r]⟩
    h2_gt := fun hf => by cases hf
    h3_eq := fun _ => ⟨hG, rfl⟩
    h3_gt := fun hf => by cases hf
    two_terms := by decide }, rfl, rfl, rfl, rfl, rfl⟩

/-- Subsequence extraction: if `δ → 0⁺`, `s → +∞`, `d = δ² s → 0⁺`, `ε = δ³`, and
`Π(d, ε) / V(d, ε) → 0`, then along a subsequence `d / ε^α → u₀` for a positive root `u₀`
of some lower Newton polygon edge `e` of `P`. -/
theorem polyPi_cancel_to_edge (hc : 0 < coeff)
    {deltas bases : ℕ → ℝ}
    (hpos : ∀ k, 0 < deltas k)
    (hs_top : Tendsto bases atTop atTop)
    (hd_0 : Tendsto deltas atTop (𝓝 0))
    (hcancel : Tendsto (fun k => P.polyPi (deltas k ^ 2 * bases k) (deltas k ^ 3) /
        P.scaleV (deltas k ^ 2 * bases k) (deltas k ^ 3)) atTop (𝓝 0)) :
    ∃ (e : NewtonEdge order coeff P) (u0 : ℝ) (φ : ℕ → ℕ),
      0 < u0 ∧ e.poly u0 = 0 ∧ StrictMono φ ∧
      Tendsto (fun k => (deltas (φ k) ^ 2 * bases (φ k)) / (deltas (φ k) ^ 3) ^ e.alpha) atTop (𝓝 u0) := by
  let d := fun k => deltas k ^ 2 * bases k
  let eps := fun k => deltas k ^ 3
  let V := fun k => P.scaleV (d k) (eps k)
  let t1 := fun k => |coeff| * d k ^ order / V k
  let t2 := fun k => |P.betaCoeff| * eps k * d k ^ P.mBeta / V k
  let t3 := fun k => |P.gammaCoeff| * eps k ^ (P.pGamma + 1) / V k
  have hs_pos : ∀ᶠ k in atTop, 0 < bases k := hs_top.eventually_gt_atTop 0
  have heps_pos : ∀ k, 0 < eps k := fun k => pow_pos (hpos k) 3
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hs_pos
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK_cpct : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ k, (t1 (k + N0), (t2 (k + N0), t3 (k + N0))) ∈ K := fun k => by
    have hk : 0 < bases (k + N0) := hN0 (k + N0) (by omega)
    have hdk : 0 < d (k + N0) := mul_pos (sq_pos_of_pos (hpos _)) hk
    have hVk : 0 < V (k + N0) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
    have ha1 : 0 ≤ |coeff| * d (k + N0) ^ order := mul_nonneg (abs_nonneg _) (pow_nonneg hdk.le _)
    have ha2 : 0 ≤ |P.betaCoeff| * eps (k + N0) * d (k + N0) ^ P.mBeta :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (heps_pos _).le) (pow_nonneg hdk.le _)
    have ha3 : 0 ≤ |P.gammaCoeff| * eps (k + N0) ^ (P.pGamma + 1) :=
      mul_nonneg (abs_nonneg _) (pow_nonneg (heps_pos _).le _)
    have hsum : |coeff| * d (k + N0) ^ order + |P.betaCoeff| * eps (k + N0) * d (k + N0) ^ P.mBeta +
        |P.gammaCoeff| * eps (k + N0) ^ (P.pGamma + 1) = V (k + N0) := rfl
    refine ⟨⟨div_nonneg ha1 hVk.le, (div_le_one hVk).mpr (by linarith)⟩,
      ⟨div_nonneg ha2 hVk.le, (div_le_one hVk).mpr (by linarith)⟩,
      ⟨div_nonneg ha3 hVk.le, (div_le_one hVk).mpr (by linarith)⟩⟩
  obtain ⟨⟨θ1, θ2, θ3⟩, hθ_mem, ψ, hψ_mono, hθ_lim⟩ := hK_cpct.tendsto_subseq hmem
  let φ := fun k => ψ k + N0
  have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N0
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have h1_lim : Tendsto (fun k => t1 (φ k)) atTop (𝓝 θ1) :=
    (continuous_fst.tendsto _).comp hθ_lim
  have h2_lim : Tendsto (fun k => t2 (φ k)) atTop (𝓝 θ2) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hθ_lim
  have h3_lim : Tendsto (fun k => t3 (φ k)) atTop (𝓝 θ3) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp hθ_lim
  have hθ_sum : θ1 + θ2 + θ3 = 1 := by
    have hsum_lim := (h1_lim.add h2_lim).add h3_lim
    have heq1 : (fun k => t1 (φ k) + t2 (φ k) + t3 (φ k)) = fun _ => (1 : ℝ) := by
      funext k
      have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
      have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
      have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
      dsimp only [t1, t2, t3]; rw [← add_div, ← add_div]; exact div_self hVk.ne'
    rw [heq1] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hsign_cancel : (if 0 ≤ coeff then θ1 else -θ1) +
      (if 0 ≤ P.betaCoeff then θ2 else -θ2) +
      (if 0 ≤ P.gammaCoeff then θ3 else -θ3) = 0 := by
    have hst : Tendsto (fun k => (if 0 ≤ coeff then t1 (φ k) else -t1 (φ k)) +
        (if 0 ≤ P.betaCoeff then t2 (φ k) else -t2 (φ k)) +
        (if 0 ≤ P.gammaCoeff then t3 (φ k) else -t3 (φ k))) atTop
        (𝓝 ((if 0 ≤ coeff then θ1 else -θ1) +
            (if 0 ≤ P.betaCoeff then θ2 else -θ2) +
            (if 0 ≤ P.gammaCoeff then θ3 else -θ3))) := by
      refine ((?_ : Tendsto _ _ _).add ?_).add ?_
      · split_ifs; exacts [h1_lim, h1_lim.neg]
      · split_ifs; exacts [h2_lim, h2_lim.neg]
      · split_ifs; exacts [h3_lim, h3_lim.neg]
    have heq : (fun k => (if 0 ≤ coeff then t1 (φ k) else -t1 (φ k)) +
        (if 0 ≤ P.betaCoeff then t2 (φ k) else -t2 (φ k)) +
        (if 0 ≤ P.gammaCoeff then t3 (φ k) else -t3 (φ k))) =
        fun k => P.polyPi (d (φ k)) (eps (φ k)) / V (φ k) := by
      funext k
      have h1 : (if 0 ≤ coeff then t1 (φ k) else -t1 (φ k)) = coeff * d (φ k) ^ order / V (φ k) := by
        dsimp only [t1]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge, neg_div]
      have h2 : (if 0 ≤ P.betaCoeff then t2 (φ k) else -t2 (φ k)) =
          P.betaCoeff * eps (φ k) * d (φ k) ^ P.mBeta / V (φ k) := by
        dsimp only [t2]; split_ifs with h <;>
          simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge, neg_div, neg_mul]
      have h3 : (if 0 ≤ P.gammaCoeff then t3 (φ k) else -t3 (φ k)) =
          P.gammaCoeff * eps (φ k) ^ (P.pGamma + 1) / V (φ k) := by
        dsimp only [t3]; split_ifs with h <;>
          simp [abs_of_nonneg, abs_of_neg, h, lt_of_not_ge, neg_div, neg_mul]
      rw [h1, h2, h3, ← add_div, ← add_div]; rfl
    rw [heq] at hst
    exact tendsto_nhds_unique hst (hcancel.comp hφ_top)
  have hθ1_lt1 : θ1 < 1 := by
    by_contra h; push Not at h
    have h1 : θ1 = 1 := le_antisymm hθ_mem.1.2 h
    have h2 : θ2 = 0 := by linarith [hθ_mem.2.1.1, hθ_mem.2.2.1]
    have h3 : θ3 = 0 := by linarith [hθ_mem.2.1.1, hθ_mem.2.2.1]
    simp only [h1, h2, h3, hc.le, neg_zero] at hsign_cancel; norm_num at hsign_cancel
  have hθ2_lt1 : θ2 < 1 := by
    by_contra h; push Not at h
    have h2 : θ2 = 1 := le_antisymm hθ_mem.2.1.2 h
    have h1 : θ1 = 0 := by linarith [hθ_mem.1.1, hθ_mem.2.2.1]
    have h3 : θ3 = 0 := by linarith [hθ_mem.1.1, hθ_mem.2.2.1]
    simp only [h1, h2, h3, neg_zero] at hsign_cancel
    split_ifs at hsign_cancel <;> norm_num at hsign_cancel
  have hθ3_lt1 : θ3 < 1 := by
    by_contra h; push Not at h
    have h3 : θ3 = 1 := le_antisymm hθ_mem.2.2.2 h
    have h1 : θ1 = 0 := by linarith [hθ_mem.1.1, hθ_mem.2.1.1]
    have h2 : θ2 = 0 := by linarith [hθ_mem.1.1, hθ_mem.2.1.1]
    simp only [h1, h2, h3, neg_zero] at hsign_cancel
    split_ifs at hsign_cancel <;> norm_num at hsign_cancel
  have hB_of_θ2 : 0 < θ2 → P.hasBeta := fun h2p => by
    by_contra hnb
    have hz : (fun k => t2 (φ k)) = fun _ => 0 := by funext k; simp [t2, P.beta_zero_of_not hnb]
    rw [hz] at h2_lim; linarith [tendsto_nhds_unique h2_lim tendsto_const_nhds]
  have hG_of_θ3 : 0 < θ3 → P.hasGamma := fun h3p => by
    by_contra hng
    have hz : (fun k => t3 (φ k)) = fun _ => 0 := by funext k; simp [t3, P.gamma_zero_of_not hng]
    rw [hz] at h3_lim; linarith [tendsto_nhds_unique h3_lim tendsto_const_nhds]
  have hno_ge_23 {α u0 : ℝ} (hu0 : 0 < u0) (hα : 2 / 3 ≤ α)
      (hlim : Tendsto (fun k => d (φ k) / eps (φ k) ^ α) atTop (𝓝 u0)) : False := by
    rcases hα.eq_or_lt with rfl | hgt
    · have hbase_lim : Tendsto (fun k => bases (φ k)) atTop (𝓝 u0) := by
        refine hlim.congr fun k => ?_
        dsimp only [d, eps]
        have he3 : (deltas (φ k) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = deltas (φ k) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (deltas (φ k)) 3, ← Real.rpow_mul (hpos _).le,
            show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [he3, mul_div_cancel_left₀ _ (sq_pos_of_pos (hpos _)).ne']
      exact not_tendsto_nhds_of_tendsto_atTop (hs_top.comp hφ_top) _ hbase_lim
    · have hbd : Tendsto (fun k => bases (φ k) * deltas (φ k) ^ (2 - 3 * α)) atTop (𝓝 u0) := by
        refine hlim.congr fun k => ?_
        dsimp only [d, eps]
        rw [show (deltas (φ k) ^ 3) ^ α = deltas (φ k) ^ (3 * α) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos _).le]; push_cast; ring_nf]
        rw [mul_div_right_comm, show deltas (φ k) ^ 2 = deltas (φ k) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_sub (hpos _)]; ring_nf
      have htop : Tendsto (fun k => bases (φ k) * deltas (φ k) ^ (2 - 3 * α)) atTop atTop :=
        (hs_top.comp hφ_top).atTop_mul_atTop₀ (by
          have hinv : Tendsto (fun k => (deltas (φ k))⁻¹ ^ (-(2 - 3 * α))) atTop atTop :=
            (tendsto_rpow_atTop (by linarith : 0 < -(2 - 3 * α))).comp
              (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hd_0.comp hφ_top) (.of_forall fun k => hpos _)))
          refine hinv.congr fun k => ?_
          rw [Real.inv_rpow (hpos _).le, ← Real.rpow_neg (hpos _).le, neg_neg])
      exact not_tendsto_nhds_of_tendsto_atTop htop _ hbd
  by_cases h1p : 0 < θ1 <;> by_cases h2p : 0 < θ2
  · have hB := hB_of_θ2 h2p
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
    let α := 1 / ((order - P.mBeta : ℕ) : ℝ)
    let u0 := (θ1 / θ2 * (|P.betaCoeff| / |coeff|)) ^ α
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (mul_pos (div_pos h1p h2p)
      (div_pos (abs_pos.mpr (P.beta_ne_of_has hB)) (abs_pos.mpr hc.ne'))) _
    have hu0_pow : u0 ^ (order - P.mBeta) = θ1 / θ2 * (|P.betaCoeff| / |coeff|) := by
      dsimp only [u0, α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
    have hu_lim : Tendsto (fun k => d (φ k) / eps (φ k) ^ α) atTop (𝓝 u0) := by
      have hpow_lim : Tendsto (fun k => d (φ k) ^ order / (eps (φ k) * d (φ k) ^ P.mBeta)) atTop
          (𝓝 (u0 ^ (order - P.mBeta))) := by
        rw [hu0_pow]
        refine ((h1_lim.div h2_lim h2p.ne').mul_const (|P.betaCoeff| / |coeff|)).congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        dsimp only [Pi.div_apply, t1, t2]
        field_simp [hVk.ne', (abs_pos.mpr hc.ne').ne', (abs_pos.mpr (P.beta_ne_of_has hB)).ne',
          (heps_pos _).ne', (pow_pos hdk P.mBeta).ne']
      have hrp := (Real.continuousAt_rpow_const (u0 ^ (order - P.mBeta)) α
        (Or.inl (pow_pos hu0_pos _).ne')).tendsto.comp hpow_lim
      have hval : (u0 ^ (order - P.mBeta)) ^ α = u0 := by
        dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu0_pos.le,
          mul_one_div_cancel hdiff_pos.ne', Real.rpow_one]
      rw [hval] at hrp
      refine hrp.congr fun k => ?_
      have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
      have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
      have hek : 0 < eps (φ k) := heps_pos _
      simp only [Function.comp_apply]
      rw [show d (φ k) ^ order / (eps (φ k) * d (φ k) ^ P.mBeta) = d (φ k) ^ (order - P.mBeta) / eps (φ k) by
        rw [show d (φ k) ^ order = d (φ k) ^ (order - P.mBeta) * d (φ k) ^ P.mBeta by
          rw [← pow_add, show order - P.mBeta + P.mBeta = order by omega]]
        field_simp [hek.ne', (pow_pos hdk P.mBeta).ne'],
        Real.div_rpow (pow_nonneg hdk.le _) hek.le, ← Real.rpow_natCast (d (φ k)),
        ← Real.rpow_mul hdk.le, show ((order - P.mBeta : ℕ) : ℝ) * α = 1 by
          dsimp [α]; exact mul_one_div_cancel hdiff_pos.ne', Real.rpow_one]
    have hu0_eq_t12 : |coeff| * u0 ^ order = θ1 / θ2 * (|P.betaCoeff| * u0 ^ P.mBeta) := by
      rw [show u0 ^ order = u0 ^ (order - P.mBeta) * u0 ^ P.mBeta by
        rw [← pow_add, show order - P.mBeta + P.mBeta = order by omega], hu0_pow]
      field_simp [(abs_pos.mpr hc.ne').ne']
    have h12_sgn : (if 0 ≤ coeff then |coeff| else -|coeff|) * u0 ^ order +
        (if 0 ≤ P.betaCoeff then |P.betaCoeff| else -|P.betaCoeff|) * u0 ^ P.mBeta =
        ((if 0 ≤ coeff then θ1 else -θ1) + (if 0 ≤ P.betaCoeff then θ2 else -θ2)) / θ2 *
          (|P.betaCoeff| * u0 ^ P.mBeta) := by
      by_cases h2s : 0 ≤ P.betaCoeff <;>
        simp only [hc.le, h2s, ↓reduceIte, hu0_eq_t12] <;> field_simp [h2p.ne']
    have hc_eq : coeff = if 0 ≤ coeff then |coeff| else -|coeff| := by
      by_cases h : 0 ≤ coeff <;> simp [h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    have hb_eq : P.betaCoeff = if 0 ≤ P.betaCoeff then |P.betaCoeff| else -|P.betaCoeff| := by
      by_cases h : 0 ≤ P.betaCoeff <;> simp [h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    by_cases h3p : 0 < θ3
    · have hG := hG_of_θ3 h3p
      have hratio_3 : Tendsto (fun k => eps (φ k) ^ ((P.pGamma + 1 : ℝ) - α * (order : ℝ))) atTop
          (𝓝 (|coeff| * u0 ^ order / |P.gammaCoeff| * (θ3 / θ1))) := by
        have hlim := ((h3_lim.div h1_lim h1p.ne').mul (hu_lim.pow order)).mul_const (|coeff| / |P.gammaCoeff|)
        rw [show θ3 / θ1 * u0 ^ order * (|coeff| / |P.gammaCoeff|) =
          |coeff| * u0 ^ order / |P.gammaCoeff| * (θ3 / θ1) by ring] at hlim
        refine hlim.congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        have hek : 0 < eps (φ k) := heps_pos _
        dsimp only [Pi.div_apply, t3, t1]
        rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
          Real.rpow_sub hek, show (P.pGamma + 1 : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
        field_simp [hVk.ne', (abs_pos.mpr hc.ne').ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
          (pow_pos hdk order).ne', (Real.rpow_pos_of_pos hek _).ne']
      have hexp0 : (P.pGamma + 1 : ℝ) - α * (order : ℝ) = 0 := by
        by_contra hne
        have hpos_lim : 0 < |coeff| * u0 ^ order / |P.gammaCoeff| * (θ3 / θ1) :=
          mul_pos (div_pos (mul_pos (abs_pos.mpr hc.ne') (pow_pos hu0_pos _))
            (abs_pos.mpr (P.gamma_ne_of_has hG))) (div_pos h3p h1p)
        have heps0 : Tendsto (fun k => eps (φ k)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [eps] using (hd_0.comp hφ_top).pow 3) (.of_forall fun k => heps_pos _)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have htop : Tendsto (fun k => eps (φ k) ^ ((P.pGamma + 1 : ℝ) - α * (order : ℝ))) atTop atTop :=
            ((tendsto_rpow_atTop (by linarith : 0 < -((P.pGamma + 1 : ℝ) - α * (order : ℝ)))).comp
              (tendsto_inv_nhdsGT_zero.comp heps0)).congr fun k => by
                simp only [Function.comp_apply, Real.inv_rpow (heps_pos _).le, ← Real.rpow_neg (heps_pos _).le, neg_neg]
          exact not_tendsto_nhds_of_tendsto_atTop htop _ hratio_3
        · have hz : Tendsto (fun k => eps (φ k) ^ ((P.pGamma + 1 : ℝ) - α * (order : ℝ))) atTop (𝓝 0) := by
            have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hgt.le)).tendsto.comp
              (heps0.mono_right nhdsWithin_le_nhds)
            rw [Real.zero_rpow hgt.ne'] at h
            exact h.congr fun _ => rfl
          linarith [tendsto_nhds_unique hratio_3 hz]
      have hres_nat : P.mBeta = P.pGamma * (order - P.mBeta) := by
        have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
        have h1 : ((P.pGamma : ℝ) + 1) * ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) := by
          dsimp only [α] at hexp0; field_simp [hdiff_pos.ne'] at hexp0; linarith
        have h2 : (P.mBeta : ℝ) = (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by linarith
        exact_mod_cast h2
      obtain ⟨e, heα, _, he1, he2, he3⟩ := P.edge_123 hB hG hres_nat
      refine ⟨e, u0, φ, hu0_pos, ?_, hφ_mono, by rwa [heα]⟩
      unfold NewtonEdge.poly; simp only [he1, he2, he3, ↓reduceIte]
      have h3_val : |P.gammaCoeff| = θ3 / θ2 * (|P.betaCoeff| * u0 ^ P.mBeta) := by
        have h1r := tendsto_nhds_unique hratio_3 (by simp only [hexp0, Real.rpow_zero]; exact tendsto_const_nhds)
        have h1r' : |P.gammaCoeff| = |coeff| * u0 ^ order * (θ3 / θ1) := by
          rw [div_mul_eq_mul_div, div_eq_iff (abs_pos.mpr (P.gamma_ne_of_has hG)).ne'] at h1r
          rw [← one_mul |P.gammaCoeff|, ← h1r]
        rw [h1r', hu0_eq_t12]; field_simp [h1p.ne', h2p.ne']
      have hg_eq : P.gammaCoeff = (if 0 ≤ P.gammaCoeff then θ3 else -θ3) / θ2 * (|P.betaCoeff| * u0 ^ P.mBeta) := by
        by_cases h : 0 ≤ P.gammaCoeff
        · rw [ite_eq_left h, ← abs_of_nonneg h, h3_val]
        · rw [ite_eq_right h]; have hn := lt_of_not_ge h
          rw [show P.gammaCoeff = -|P.gammaCoeff| by rw [abs_of_neg hn, neg_neg], h3_val]; ring
      calc coeff * u0 ^ order + P.betaCoeff * u0 ^ P.mBeta + P.gammaCoeff
          = (if 0 ≤ coeff then |coeff| else -|coeff|) * u0 ^ order +
              (if 0 ≤ P.betaCoeff then |P.betaCoeff| else -|P.betaCoeff|) * u0 ^ P.mBeta +
              (if 0 ≤ P.gammaCoeff then θ3 else -θ3) / θ2 * (|P.betaCoeff| * u0 ^ P.mBeta) := by
            rw [← hc_eq, ← hb_eq, ← hg_eq]
        _ = ((if 0 ≤ coeff then θ1 else -θ1) + (if 0 ≤ P.betaCoeff then θ2 else -θ2) +
                (if 0 ≤ P.gammaCoeff then θ3 else -θ3)) / θ2 * (|P.betaCoeff| * u0 ^ P.mBeta) := by
            rw [h12_sgn]; ring
        _ = 0 := by rw [hsign_cancel, zero_div, zero_mul]
    · have hθ3z : θ3 = 0 := le_antisymm (le_of_not_gt h3p) hθ_mem.2.2.1
      have hcond3 : ¬ P.hasGamma ∨ P.mBeta < P.pGamma * (order - P.mBeta) := by
        by_cases hG : P.hasGamma
        · right
          have hlim3 : Tendsto (fun k => eps (φ k) ^ ((P.pGamma + 1 : ℝ) - α * (order : ℝ))) atTop (𝓝 0) := by
            have hlim := ((h3_lim.div h1_lim h1p.ne').mul (hu_lim.pow order)).mul_const (|coeff| / |P.gammaCoeff|)
            rw [hθ3z, zero_div, zero_mul, zero_mul] at hlim
            refine hlim.congr fun k => ?_
            have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
            have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
            have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
            have hek : 0 < eps (φ k) := heps_pos _
            dsimp only [Pi.div_apply, t3, t1]
            rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
              Real.rpow_sub hek, show (P.pGamma + 1 : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) by push_cast; rfl,
              Real.rpow_natCast]
            field_simp [hVk.ne', (abs_pos.mpr hc.ne').ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
              (pow_pos hdk order).ne', (Real.rpow_pos_of_pos hek _).ne']
          have hexp_pos : 0 < (P.pGamma + 1 : ℝ) - α * (order : ℝ) := by
            by_contra hle; push Not at hle
            have hge1 : ∀ᶠ k in atTop, 1 ≤ eps (φ k) ^ ((P.pGamma + 1 : ℝ) - α * (order : ℝ)) := by
              filter_upwards [(hd_0.comp hφ_top).eventually (Iic_mem_nhds zero_lt_one)] with k hk
              exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (heps_pos _) (pow_le_one₀ (hpos _).le hk) hle
            linarith [ge_of_tendsto hlim3 hge1]
          have h1 : (order : ℝ) < ((P.pGamma : ℝ) + 1) * ((order - P.mBeta : ℕ) : ℝ) := by
            dsimp only [α] at hexp_pos; field_simp [hdiff_pos.ne'] at hexp_pos; linarith
          have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
          exact_mod_cast (by linarith : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ))
        · exact Or.inl hG
      obtain ⟨e, heα, _, he1, he2, he3⟩ := P.edge_12 hB hcond3
      refine ⟨e, u0, φ, hu0_pos, ?_, hφ_mono, by rwa [heα]⟩
      unfold NewtonEdge.poly; simp only [he1, he2, he3, Bool.false_eq_true, ↓reduceIte, add_zero]
      calc coeff * u0 ^ order + P.betaCoeff * u0 ^ P.mBeta
          = (if 0 ≤ coeff then |coeff| else -|coeff|) * u0 ^ order +
              (if 0 ≤ P.betaCoeff then |P.betaCoeff| else -|P.betaCoeff|) * u0 ^ P.mBeta := by
            rw [← hc_eq, ← hb_eq]
        _ = ((if 0 ≤ coeff then θ1 else -θ1) + (if 0 ≤ P.betaCoeff then θ2 else -θ2)) / θ2 *
              (|P.betaCoeff| * u0 ^ P.mBeta) := h12_sgn
        _ = 0 := by
            simp only [hθ3z, neg_zero, add_zero, ite_self] at hsign_cancel
            rw [hsign_cancel, zero_div, zero_mul]
  · have hθ2z : θ2 = 0 := le_antisymm (le_of_not_gt h2p) hθ_mem.2.1.1
    have h3p : 0 < θ3 := by linarith [hθ_sum, hθ1_lt1]
    have hG := hG_of_θ3 h3p
    have hp := P.pGamma_spec hG
    have hn_pos : (0 : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : 0 < order)
    let α := (P.pGamma + 1 : ℝ) / (order : ℝ)
    let u0 := (θ1 / θ3 * (|P.gammaCoeff| / |coeff|)) ^ ((order : ℝ)⁻¹)
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (mul_pos (div_pos h1p h3p)
      (div_pos (abs_pos.mpr (P.gamma_ne_of_has hG)) (abs_pos.mpr hc.ne'))) _
    have hu0_pow : u0 ^ order = θ1 / θ3 * (|P.gammaCoeff| / |coeff|) := by
      dsimp only [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    have hu_lim : Tendsto (fun k => d (φ k) / eps (φ k) ^ α) atTop (𝓝 u0) := by
      have hpow_lim : Tendsto (fun k => (d (φ k) / eps (φ k) ^ α) ^ order) atTop (𝓝 (u0 ^ order)) := by
        rw [hu0_pow]
        refine ((h1_lim.div h3_lim h3p.ne').mul_const (|P.gammaCoeff| / |coeff|)).congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        have hek : 0 < eps (φ k) := heps_pos _
        dsimp only [Pi.div_apply, t1, t3]
        rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
          show α * (order : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) by dsimp [α]; push_cast; field_simp [hn_pos.ne'],
          Real.rpow_natCast]
        field_simp [hVk.ne', (abs_pos.mpr hc.ne').ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
          (pow_pos hek _).ne']
      have hrp := (Real.continuousAt_rpow_const (u0 ^ order) ((order : ℝ)⁻¹)
        (Or.inl (pow_pos hu0_pos _).ne')).tendsto.comp hpow_lim
      rw [show (u0 ^ order) ^ ((order : ℝ)⁻¹) = u0 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]] at hrp
      refine hrp.congr fun k => ?_
      have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
      have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
      have hnn : 0 ≤ d (φ k) / eps (φ k) ^ α := div_nonneg hdk.le (Real.rpow_pos_of_pos (heps_pos _) _).le
      simp only [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    have hα_lt : 3 * (P.pGamma + 1) < 2 * order := by
      have hlt : α < 2 / 3 := lt_of_not_ge fun hge => hno_ge_23 hu0_pos hge hu_lim
      exact_mod_cast (by dsimp [α] at hlt; rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)] at hlt; linarith :
        3 * ((P.pGamma : ℝ) + 1) < 2 * (order : ℝ))
    have hcond2 : ¬ P.hasBeta ∨ P.pGamma * (order - P.mBeta) < P.mBeta := by
      by_cases hB : P.hasBeta
      · right
        have hm := P.mBeta_add_two_le_of_hasBeta hB
        have hlim2 : Tendsto (fun k => eps (φ k) ^ (1 + α * (P.mBeta : ℝ) - (P.pGamma + 1 : ℝ))) atTop (𝓝 0) := by
          have hlim := ((h2_lim.div h3_lim h3p.ne').div (hu_lim.pow P.mBeta) (pow_pos hu0_pos _).ne').mul_const
            (|P.gammaCoeff| / |P.betaCoeff|)
          rw [hθ2z, zero_div, zero_div, zero_mul] at hlim
          refine hlim.congr fun k => ?_
          have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
          have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
          have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
          have hek : 0 < eps (φ k) := heps_pos _
          dsimp only [Pi.div_apply, t2, t3]
          rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
            Real.rpow_sub hek, Real.rpow_add hek, Real.rpow_one,
            show (P.pGamma + 1 : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          field_simp [hVk.ne', (abs_pos.mpr (P.beta_ne_of_has hB)).ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
            (pow_pos hdk _).ne', (pow_pos hek _).ne', (Real.rpow_pos_of_pos hek _).ne']
        have hexp_pos : 0 < 1 + α * (P.mBeta : ℝ) - (P.pGamma + 1 : ℝ) := by
          by_contra hle; push Not at hle
          have hge1 : ∀ᶠ k in atTop, 1 ≤ eps (φ k) ^ (1 + α * (P.mBeta : ℝ) - (P.pGamma + 1 : ℝ)) := by
            filter_upwards [(hd_0.comp hφ_top).eventually (Iic_mem_nhds zero_lt_one)] with k hk
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (heps_pos _) (pow_le_one₀ (hpos _).le hk) hle
          linarith [ge_of_tendsto hlim2 hge1]
        have h1 : (P.pGamma : ℝ) * (order : ℝ) < ((P.pGamma : ℝ) + 1) * (P.mBeta : ℝ) := by
          dsimp only [α] at hexp_pos; field_simp [hn_pos.ne'] at hexp_pos; linarith
        exact_mod_cast (by rw [Nat.cast_sub (by omega : P.mBeta ≤ order)]; linarith :
          (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) < (P.mBeta : ℝ))
      · exact Or.inl hB
    obtain ⟨e, heα, _, he1, he2, he3⟩ := P.edge_13 hG hcond2 hα_lt
    refine ⟨e, u0, φ, hu0_pos, ?_, hφ_mono, by rwa [heα]⟩
    unfold NewtonEdge.poly; simp only [he1, he2, he3, Bool.false_eq_true, ↓reduceIte, add_zero]
    simp only [hθ2z, neg_zero, add_zero, ite_self, hc.le, ↓reduceIte] at hsign_cancel
    have hγn : P.gammaCoeff < 0 := by
      by_contra hge; push Not at hge; simp only [hge, ↓reduceIte] at hsign_cancel; linarith
    simp only [not_le.mpr hγn, ↓reduceIte] at hsign_cancel
    have heq13 : θ1 = θ3 := by linarith
    rw [hu0_pow, heq13, div_self h3p.ne', one_mul, abs_of_pos hc, abs_of_neg hγn]; field_simp [hc.ne']; ring
  · have hθ1z : θ1 = 0 := le_antisymm (le_of_not_gt h1p) hθ_mem.1.1
    have h3p : 0 < θ3 := by linarith [hθ_sum, hθ2_lt1]
    have hB := hB_of_θ2 h2p
    have hG := hG_of_θ3 h3p
    have hp := P.pGamma_spec hG
    have hm_le := P.mBeta_add_two_le_of_hasBeta hB
    have hm_pos_nat : 0 < P.mBeta := by
      by_contra hmz
      have hm0 : P.mBeta = 0 := by omega
      have hlim_z : Tendsto (fun k => eps (φ k) ^ P.pGamma) atTop (𝓝 (θ3 / θ2 * (|P.betaCoeff| / |P.gammaCoeff|))) := by
        refine ((h3_lim.div h2_lim h2p.ne').mul_const (|P.betaCoeff| / |P.gammaCoeff|)).congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        dsimp only [Pi.div_apply, t3, t2]; rw [hm0, pow_zero, mul_one, pow_succ]
        field_simp [hVk.ne', (abs_pos.mpr (P.beta_ne_of_has hB)).ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
          (heps_pos _).ne']
      have hz : Tendsto (fun k => eps (φ k) ^ P.pGamma) atTop (𝓝 0) := by
        simpa [eps, zero_pow (by omega : P.pGamma ≠ 0)] using ((hd_0.comp hφ_top).pow 3).pow P.pGamma
      have hpos_r : 0 < θ3 / θ2 * (|P.betaCoeff| / |P.gammaCoeff|) :=
        mul_pos (div_pos h3p h2p) (div_pos (abs_pos.mpr (P.beta_ne_of_has hB)) (abs_pos.mpr (P.gamma_ne_of_has hG)))
      linarith [tendsto_nhds_unique hlim_z hz]
    have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := by exact_mod_cast hm_pos_nat
    let α := (P.pGamma : ℝ) / (P.mBeta : ℝ)
    let u0 := (θ2 / θ3 * (|P.gammaCoeff| / |P.betaCoeff|)) ^ ((P.mBeta : ℝ)⁻¹)
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (mul_pos (div_pos h2p h3p)
      (div_pos (abs_pos.mpr (P.gamma_ne_of_has hG)) (abs_pos.mpr (P.beta_ne_of_has hB)))) _
    have hu0_pow : u0 ^ P.mBeta = θ2 / θ3 * (|P.gammaCoeff| / |P.betaCoeff|) := by
      dsimp only [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
    have hu_lim : Tendsto (fun k => d (φ k) / eps (φ k) ^ α) atTop (𝓝 u0) := by
      have hpow_lim : Tendsto (fun k => (d (φ k) / eps (φ k) ^ α) ^ P.mBeta) atTop (𝓝 (u0 ^ P.mBeta)) := by
        rw [hu0_pow]
        refine ((h2_lim.div h3_lim h3p.ne').mul_const (|P.gammaCoeff| / |P.betaCoeff|)).congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        have hek : 0 < eps (φ k) := heps_pos _
        dsimp only [Pi.div_apply, t2, t3]
        rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
          show α * (P.mBeta : ℝ) = (P.pGamma : ℝ) by dsimp [α]; field_simp [hm_pos.ne'],
          Real.rpow_natCast, pow_succ]
        field_simp [hVk.ne', (abs_pos.mpr (P.beta_ne_of_has hB)).ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
          (pow_pos hek _).ne']
      have hrp := (Real.continuousAt_rpow_const (u0 ^ P.mBeta) ((P.mBeta : ℝ)⁻¹)
        (Or.inl (pow_pos hu0_pos _).ne')).tendsto.comp hpow_lim
      rw [show (u0 ^ P.mBeta) ^ ((P.mBeta : ℝ)⁻¹) = u0 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0_pos.le, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]] at hrp
      refine hrp.congr fun k => ?_
      have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
      have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
      have hnn : 0 ≤ d (φ k) / eps (φ k) ^ α := div_nonneg hdk.le (Real.rpow_pos_of_pos (heps_pos _) _).le
      simp only [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
        mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    have hα_lt : 3 * P.pGamma < 2 * P.mBeta := by
      have hlt : α < 2 / 3 := lt_of_not_ge fun hge => hno_ge_23 hu0_pos hge hu_lim
      exact_mod_cast (by dsimp [α] at hlt; rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)] at hlt; linarith :
        3 * (P.pGamma : ℝ) < 2 * (P.mBeta : ℝ))
    have hcond1 : P.mBeta < P.pGamma * (order - P.mBeta) := by
      have hlim1 : Tendsto (fun k => eps (φ k) ^ (α * (order : ℝ) - (P.pGamma + 1 : ℝ))) atTop (𝓝 0) := by
        have hlim := ((h1_lim.div h3_lim h3p.ne').div (hu_lim.pow order) (pow_pos hu0_pos _).ne').mul_const
          (|P.gammaCoeff| / |coeff|)
        rw [hθ1z, zero_div, zero_div, zero_mul] at hlim
        refine hlim.congr fun k => ?_
        have hk : 0 < bases (φ k) := hN0 (φ k) (Nat.le_add_left N0 (ψ k))
        have hdk : 0 < d (φ k) := mul_pos (sq_pos_of_pos (hpos _)) hk
        have hVk : 0 < V (φ k) := P.scaleV_pos hc.ne' hdk (heps_pos _).le
        have hek : 0 < eps (φ k) := heps_pos _
        dsimp only [Pi.div_apply, t1, t3]
        rw [div_pow, ← Real.rpow_natCast (eps (φ k) ^ α), ← Real.rpow_mul hek.le,
          Real.rpow_sub hek, show (P.pGamma + 1 : ℝ) = ((P.pGamma + 1 : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
        field_simp [hVk.ne', (abs_pos.mpr hc.ne').ne', (abs_pos.mpr (P.gamma_ne_of_has hG)).ne',
          (pow_pos hdk _).ne', (pow_pos hek _).ne', (Real.rpow_pos_of_pos hek _).ne']
      have hexp_pos : 0 < α * (order : ℝ) - (P.pGamma + 1 : ℝ) := by
        by_contra hle; push Not at hle
        have hge1 : ∀ᶠ k in atTop, 1 ≤ eps (φ k) ^ (α * (order : ℝ) - (P.pGamma + 1 : ℝ)) := by
          filter_upwards [(hd_0.comp hφ_top).eventually (Iic_mem_nhds zero_lt_one)] with k hk
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (heps_pos _) (pow_le_one₀ (hpos _).le hk) hle
        linarith [ge_of_tendsto hlim1 hge1]
      have h1 : ((P.pGamma : ℝ) + 1) * (P.mBeta : ℝ) < (P.pGamma : ℝ) * (order : ℝ) := by
        dsimp only [α] at hexp_pos; field_simp [hm_pos.ne'] at hexp_pos; linarith
      exact_mod_cast (by rw [Nat.cast_sub (by omega : P.mBeta ≤ order)]; linarith :
        (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ))
    obtain ⟨e, heα, _, he1, he2, he3⟩ := P.edge_23 hB hG hcond1 hα_lt
    refine ⟨e, u0, φ, hu0_pos, ?_, hφ_mono, by rwa [heα]⟩
    unfold NewtonEdge.poly; simp only [he1, he2, he3, Bool.false_eq_true, ↓reduceIte, zero_add]
    simp only [hθ1z, neg_zero, zero_add, ite_self] at hsign_cancel
    have hb_opp : (0 ≤ P.betaCoeff ∧ P.gammaCoeff < 0) ∨ (P.betaCoeff < 0 ∧ 0 ≤ P.gammaCoeff) := by
      by_cases h2s : 0 ≤ P.betaCoeff <;> by_cases h3s : 0 ≤ P.gammaCoeff <;>
        simp only [h2s, h3s, ↓reduceIte] at hsign_cancel
      · linarith
      · exact Or.inl ⟨h2s, lt_of_not_ge h3s⟩
      · exact Or.inr ⟨lt_of_not_ge h2s, h3s⟩
      · linarith
    rcases hb_opp with ⟨hbp, hgn⟩ | ⟨hbn, hgp⟩
    · simp only [hbp, not_le.mpr hgn, ↓reduceIte] at hsign_cancel
      rw [hu0_pow, show θ2 = θ3 by linarith, div_self h3p.ne', one_mul, abs_of_nonneg hbp, abs_of_neg hgn]
      field_simp [(P.beta_ne_of_has hB)]; ring
    · simp only [not_le.mpr hbn, hgp, ↓reduceIte] at hsign_cancel
      rw [hu0_pow, show θ2 = θ3 by linarith, div_self h3p.ne', one_mul, abs_of_neg hbn, abs_of_nonneg hgp]
      field_simp [(P.beta_ne_of_has hB)]; ring
  · exfalso
    have hθ1z : θ1 = 0 := le_antisymm (le_of_not_gt h1p) hθ_mem.1.1
    have hθ2z : θ2 = 0 := le_antisymm (le_of_not_gt h2p) hθ_mem.2.1.1
    linarith [hθ_sum, hθ3_lt1]

/-- Two-maxima structural theorem (Section 7.1): if `b₀ > 0` and some active edge `e` has a
positive root with `B_α'(u₀) > 0` or multiplicity `2`, then all three terms are active with
`0 < m < n`, `β < 0`, `γ > 0`, `3p < 2m`, `logIdx = (0, p+1)`, `logCoeff = γ`, `logNu = 3(p+1)`,
and `m ≤ p * (n - m)`. -/
theorem two_maxima_structure (hc : 0 < coeff) (hb0 : 0 < P.logCoeff)
    (e : NewtonEdge order coeff P) (u0 : ℝ) (hu0 : 0 < u0)
    (hz : e.poly u0 = 0) (hup : 0 < deriv e.poly u0 ∨ deriv e.poly u0 = 0) :
    2 ≤ order ∧ P.hasBeta ∧ P.hasGamma ∧ 0 < P.mBeta ∧ P.mBeta < order ∧
    P.betaCoeff < 0 ∧ 0 < P.gammaCoeff ∧ 3 * P.pGamma < 2 * P.mBeta ∧
    P.logI = 0 ∧ P.logJ = P.pGamma + 1 ∧ P.logNu = 3 * (P.pGamma + 1) ∧
    P.logCoeff = P.gammaCoeff ∧ P.mBeta ≤ P.pGamma * (order - P.mBeta) := by
  have htwo := e.two_terms
  have hrc := e.roots_classified hc
  by_cases hall : e.has1 = true ∧ e.has2 = true ∧ e.has3 = true
  · obtain ⟨h1, h2, h3⟩ := hall
    obtain ⟨hm0, hmn, hB, hG, _⟩ := hrc.1 ⟨h1, h2, h3⟩
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have hres_r : (P.mBeta : ℝ) = (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by
      have ha1 := e.h1_eq h1; have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2
      have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
      have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
      have hα : e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) := by
        rw [hdiff_eq]; exact eq_one_div_of_mul_eq_one_left (by linarith)
      rw [hα] at ha1; field_simp [hdiff_pos.ne'] at ha1; rw [hdiff_eq, ← ha3] at ha1; nlinarith [hdiff_eq, ha1]
    have hres : P.mBeta = P.pGamma * (order - P.mBeta) := by exact_mod_cast hres_r
    have hp := P.pGamma_spec hG
    have h3p : 3 * P.pGamma < 2 * P.mBeta := by
      have : P.pGamma * 2 ≤ P.pGamma * (order - P.mBeta) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hlogC : P.logCoeff = P.gammaCoeff := by simp only [logCoeff, ite_eq_left hB, ite_eq_left (And.intro hG h3p)]
    have hγp : 0 < P.gammaCoeff := hlogC ▸ hb0
    have hβn : P.betaCoeff < 0 := by
      by_contra hge; push Not at hge
      have : 0 < e.poly u0 := by unfold NewtonEdge.poly; simp only [h1, h2, h3, ↓reduceIte]; positivity
      linarith
    exact ⟨by omega, hB, hG, hm0, hmn, hβn, hγp, h3p,
      by simp only [logI, ite_eq_left hB, ite_eq_left (And.intro hG h3p)],
      by simp only [logJ, ite_eq_left hB, ite_eq_left (And.intro hG h3p)],
      by simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left (And.intro hG h3p)]; omega,
      hlogC, hres.le⟩
  · obtain hno | ⟨u', _, hz', hall', hdn', _, h2s⟩ := hrc.2 hall
    · exact (hno u0 hu0 hz).elim
    have hu_eq : u0 = u' := (hall' u0 hu0).mp hz
    subst hu_eq
    cases h1 : e.has1 <;> cases h2 : e.has2 <;> cases h3 : e.has3 <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at htwo hall
    · omega
    · omega
    · omega
    · exfalso
      have hB := (e.h2_eq h2).1; have hG := (e.h3_eq h3).1
      have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2; have hp := P.pGamma_spec hG
      have hp1 : (1 : ℝ) ≤ (P.pGamma : ℝ) := by exact_mod_cast hp.1
      have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := pos_of_mul_pos_right (by linarith : 0 < e.alpha * (P.mBeta : ℝ)) e.alpha_pos.le
      have h3p : 3 * P.pGamma < 2 * P.mBeta := by
        exact_mod_cast (by nlinarith [e.alpha_lt, show e.alpha * (P.mBeta : ℝ) = (P.pGamma : ℝ) by linarith] :
          3 * (P.pGamma : ℝ) < 2 * (P.mBeta : ℝ))
      have hlogC : P.logCoeff = P.gammaCoeff := by unfold logCoeff; rw [ite_eq_left hB, ite_eq_left ⟨hG, h3p⟩]
      have hγp : 0 < P.gammaCoeff := hlogC ▸ hb0
      have hβn : P.betaCoeff < 0 := by
        by_contra hge; push Not at hge
        unfold NewtonEdge.poly at hz; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, zero_add] at hz
        nlinarith [pow_pos hu0 P.mBeta]
      nlinarith [h2s h1, hup.resolve_right hdn']
    · omega
    · exfalso
      have hG := (e.h3_eq h3).1; have ha1 := e.h1_eq h1; have ha3 := (e.h3_eq h3).2
      have hp := P.pGamma_spec hG
      have hn_pos : (0 : ℝ) < (order : ℝ) := pos_of_mul_pos_right (by linarith [e.hAlpha_pos] : 0 < e.alpha * (order : ℝ)) e.alpha_pos.le
      have h3p_n : 3 * (P.pGamma + 1) < 2 * order := by
        exact_mod_cast (by nlinarith [e.alpha_lt] : 3 * ((P.pGamma : ℝ) + 1) < 2 * (order : ℝ))
      have hγn : P.gammaCoeff < 0 := by
        unfold NewtonEdge.poly at hz; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, add_zero] at hz
        nlinarith [pow_pos hu0 order]
      by_cases hB : P.hasBeta
      · have hgt : P.pGamma * (order - P.mBeta) < P.mBeta := by
          have hm := P.mBeta_add_two_le_of_hasBeta hB
          have h2g := (e.h2_gt h2).resolve_left (not_not.mpr hB)
          have h1 : (P.pGamma : ℝ) * (order : ℝ) < ((P.pGamma : ℝ) + 1) * (P.mBeta : ℝ) := by
            nlinarith [show e.alpha * (order : ℝ) = (P.pGamma : ℝ) + 1 by linarith]
          exact_mod_cast (by rw [Nat.cast_sub (by omega : P.mBeta ≤ order)]; linarith :
            (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) < (P.mBeta : ℝ))
        have hm := P.mBeta_add_two_le_of_hasBeta hB
        have h3pm : 3 * P.pGamma < 2 * P.mBeta := by
          have : P.pGamma * 2 ≤ P.pGamma * (order - P.mBeta) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hlogC : P.logCoeff = P.gammaCoeff := by unfold logCoeff; rw [ite_eq_left hB, ite_eq_left ⟨hG, h3pm⟩]
        linarith [hlogC ▸ hb0]
      · have hlogC : P.logCoeff = P.gammaCoeff := by unfold logCoeff; rw [ite_eq_right hB, ite_eq_left ⟨hG, h3p_n⟩]
        linarith [hlogC ▸ hb0]
    · have hB := (e.h2_eq h2).1
      have hm := P.mBeta_add_two_le_of_hasBeta hB
      have hβn : P.betaCoeff < 0 := by
        unfold NewtonEdge.poly at hz; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, add_zero] at hz
        nlinarith [pow_pos hu0 order, pow_pos hu0 P.mBeta]
      have hG3p : P.hasGamma ∧ 3 * P.pGamma < 2 * P.mBeta := by
        by_contra hno
        have hlogC : P.logCoeff = P.betaCoeff := by unfold logCoeff; rw [ite_eq_left hB, ite_eq_right hno]
        linarith [hlogC ▸ hb0]
      have hG := hG3p.1; have h3p := hG3p.2; have hp := P.pGamma_spec hG
      have hlogC : P.logCoeff = P.gammaCoeff := by unfold logCoeff; rw [ite_eq_left hB, ite_eq_left hG3p]
      have hγp : 0 < P.gammaCoeff := hlogC ▸ hb0
      have hm0 : 0 < P.mBeta := by omega
      have hlt_r : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by
        have ha1 := e.h1_eq h1; have ha2 := (e.h2_eq h2).2
        have h3g := (e.h3_gt h3).resolve_left (not_not.mpr hG)
        have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
        have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
        have hα : e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) :=
          eq_one_div_of_mul_eq_one_left (by rw [hdiff_eq]; linarith)
        rw [hα] at ha1; field_simp [hdiff_pos.ne'] at ha1; rw [hdiff_eq] at ha1 ⊢; nlinarith
      exact ⟨by omega, hB, hG, hm0, by omega, hβn, hγp, h3p,
        by simp only [logI, ite_eq_left hB, ite_eq_left hG3p],
        by simp only [logJ, ite_eq_left hB, ite_eq_left hG3p],
        by simp only [logNu, logI, logJ, ite_eq_left hB, ite_eq_left hG3p]; omega,
        hlogC, by exact_mod_cast hlt_r.le⟩
    · exact (hall ⟨trivial, trivial, trivial⟩).elim

/-- Canonical list of all active lower Newton polygon edges of `P.polyPi` (length at most `2`). -/
def activeEdges (P : PeriodPolyData order coeff) : List (NewtonEdge order coeff P) :=
  if h1 : P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta) then
    [(P.edge_123 h1.1 h1.2.1 h1.2.2).choose]
  else if h2 : P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta) then
    if h23 : 3 * P.pGamma < 2 * P.mBeta then
      [(P.edge_12 h2.1 (Or.inr h2.2.2)).choose, (P.edge_23 h2.1 h2.2.1 h2.2.2 h23).choose]
    else
      [(P.edge_12 h2.1 (Or.inr h2.2.2)).choose]
  else if h3 : P.hasBeta ∧ ¬ P.hasGamma then
    [(P.edge_12 h3.1 (Or.inl h3.2)).choose]
  else if h4 : P.hasGamma ∧ (¬ P.hasBeta ∨ P.pGamma * (order - P.mBeta) < P.mBeta) ∧
      3 * (P.pGamma + 1) < 2 * order then
    [(P.edge_13 h4.1 h4.2.1 h4.2.2).choose]
  else []

theorem activeEdges_length_le_two : P.activeEdges.length ≤ 2 := by
  unfold activeEdges; split_ifs <;> simp

/-- Every `NewtonEdge` of `P` has the same exponent, weight, and active terms as some element of
`P.activeEdges`. -/
theorem activeEdges_complete (e : NewtonEdge order coeff P) :
    ∃ e' ∈ P.activeEdges, e'.alpha = e.alpha ∧ e'.hAlpha = e.hAlpha ∧
      e'.has1 = e.has1 ∧ e'.has2 = e.has2 ∧ e'.has3 = e.has3 := by
  have htwo := e.two_terms
  cases h1 : e.has1 <;> cases h2 : e.has2 <;> cases h3 : e.has3 <;>
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at htwo
  · omega
  · omega
  · omega
  · have hB := (e.h2_eq h2).1; have hG := (e.h3_eq h3).1
    have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2
    have h1g := e.h1_gt h1; have hp := P.pGamma_spec hG
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := by
      have : 0 < e.alpha * (P.mBeta : ℝ) := by
        have hp1 : (1 : ℝ) ≤ (P.pGamma : ℝ) := by exact_mod_cast hp.1
        linarith
      exact pos_of_mul_pos_right this e.alpha_pos.le
    have hα : e.alpha = (P.pGamma : ℝ) / (P.mBeta : ℝ) := by
      rw [eq_div_iff hm_pos.ne']; linarith
    have hhh : e.hAlpha = (P.pGamma + 1 : ℝ) := ha3.symm
    have h3p : 3 * P.pGamma < 2 * P.mBeta := by
      have h : e.alpha < 2 / 3 := e.alpha_lt
      rw [hα, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)] at h
      exact_mod_cast (by linarith : 3 * (P.pGamma : ℝ) < 2 * (P.mBeta : ℝ))
    have hlt_nat : P.mBeta < P.pGamma * (order - P.mBeta) := by
      rw [hα, hhh] at h1g
      have h1' : ((P.pGamma : ℝ) + 1) * (P.mBeta : ℝ) < (P.pGamma : ℝ) * (order : ℝ) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hm_pos] at h1g; linarith
      have h2' : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order : ℝ) - (P.mBeta : ℝ)) := by linarith
      exact_mod_cast (by rwa [← Nat.cast_sub (by omega : P.mBeta ≤ order)] at h2' :
        (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ))
    have hc1 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta)) := fun h => by omega
    have hc2 : P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta) := ⟨hB, hG, hlt_nat⟩
    refine ⟨(P.edge_23 hB hG hlt_nat h3p).choose, ?_, ?_⟩
    · unfold activeEdges; rw [dite_eq_right hc1, dite_eq_left hc2, dite_eq_left h3p]; simp
    · obtain ⟨ha, hh, c1, c2, c3⟩ := (P.edge_23 hB hG hlt_nat h3p).choose_spec
      exact ⟨ha.trans hα.symm, hh.trans hhh.symm, c1, c2, c3⟩
  · omega
  · have hG := (e.h3_eq h3).1
    have ha1 := e.h1_eq h1; have ha3 := (e.h3_eq h3).2
    have hn_pos : (0 : ℝ) < (order : ℝ) :=
      pos_of_mul_pos_right (by linarith [e.hAlpha_pos] : 0 < e.alpha * (order : ℝ)) e.alpha_pos.le
    have hα : e.alpha = (P.pGamma + 1 : ℝ) / (order : ℝ) := by
      rw [eq_div_iff hn_pos.ne']; linarith
    have hhh : e.hAlpha = (P.pGamma + 1 : ℝ) := ha3.symm
    have h3p : 3 * (P.pGamma + 1) < 2 * order := by
      have h : e.alpha < 2 / 3 := e.alpha_lt
      rw [hα, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)] at h
      exact_mod_cast (by linarith : 3 * ((P.pGamma : ℝ) + 1) < 2 * (order : ℝ))
    have hcond : ¬ P.hasBeta ∨ P.pGamma * (order - P.mBeta) < P.mBeta := by
      by_cases hB : P.hasBeta
      · right
        have hm := P.mBeta_add_two_le_of_hasBeta hB
        have h2g := (e.h2_gt h2).resolve_left (not_not.mpr hB)
        rw [hα, hhh] at h2g
        have h1' : (P.pGamma : ℝ) * (order : ℝ) < ((P.pGamma : ℝ) + 1) * (P.mBeta : ℝ) := by
          have : (P.pGamma : ℝ) < (P.pGamma + 1 : ℝ) / (order : ℝ) * (P.mBeta : ℝ) := by linarith
          rw [div_mul_eq_mul_div, lt_div_iff₀ hn_pos] at this; linarith
        exact_mod_cast (by rw [Nat.cast_sub (by omega : P.mBeta ≤ order)]; linarith :
          (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) < (P.mBeta : ℝ))
      · exact Or.inl hB
    have hc1 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta)) := by
      intro h; rcases hcond with hnB | hlt
      · exact hnB h.1
      · omega
    have hc2 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta)) := by
      intro h; rcases hcond with hnB | hlt
      · exact hnB h.1
      · omega
    have hc3 : ¬ (P.hasBeta ∧ ¬ P.hasGamma) := fun h => h.2 hG
    have hc4 : P.hasGamma ∧ (¬ P.hasBeta ∨ P.pGamma * (order - P.mBeta) < P.mBeta) ∧
        3 * (P.pGamma + 1) < 2 * order := ⟨hG, hcond, h3p⟩
    refine ⟨(P.edge_13 hG hcond h3p).choose, ?_, ?_⟩
    · unfold activeEdges; rw [dite_eq_right hc1, dite_eq_right hc2, dite_eq_right hc3, dite_eq_left hc4]; simp
    · obtain ⟨ha, hh, c1, c2, c3⟩ := (P.edge_13 hG hcond h3p).choose_spec
      exact ⟨ha.trans hα.symm, hh.trans hhh.symm, c1, c2, c3⟩
  · have hB := (e.h2_eq h2).1
    have ha1 := e.h1_eq h1; have ha2 := (e.h2_eq h2).2
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have hdiff_pos : (0 : ℝ) < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
    have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
    have hα : e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) := by
      rw [eq_div_iff hdiff_pos.ne', hdiff_eq]; linarith
    have hhh : e.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) := by
      rw [← ha1, hα]; ring
    have hcond : ¬ P.hasGamma ∨ P.mBeta < P.pGamma * (order - P.mBeta) := by
      by_cases hG : P.hasGamma
      · right
        have h3g := (e.h3_gt h3).resolve_left (not_not.mpr hG)
        rw [hhh, div_lt_iff₀ hdiff_pos] at h3g
        have : (P.mBeta : ℝ) < (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ) := by
          rw [hdiff_eq] at h3g ⊢; linarith
        exact_mod_cast this
      · exact Or.inl hG
    refine ⟨(P.edge_12 hB hcond).choose, ?_, ?_⟩
    · unfold activeEdges
      rcases hcond with hnG | hlt
      · have hc1 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta)) := fun h => hnG h.2.1
        have hc2 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta)) := fun h => hnG h.2.1
        rw [dite_eq_right hc1, dite_eq_right hc2, dite_eq_left ⟨hB, hnG⟩]; simp
      · by_cases hG : P.hasGamma
        · have hc1 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta)) := fun h => by omega
          have hc2 : P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta) := ⟨hB, hG, hlt⟩
          rw [dite_eq_right hc1, dite_eq_left hc2]; split_ifs <;> simp
        · have hc1 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta = P.pGamma * (order - P.mBeta)) := fun h => hG h.2.1
          have hc2 : ¬ (P.hasBeta ∧ P.hasGamma ∧ P.mBeta < P.pGamma * (order - P.mBeta)) := fun h => hG h.2.1
          rw [dite_eq_right hc1, dite_eq_right hc2, dite_eq_left ⟨hB, hG⟩]; simp
    · obtain ⟨ha, hh, c1, c2, c3⟩ := (P.edge_12 hB hcond).choose_spec
      exact ⟨ha.trans hα.symm, hh.trans hhh.symm, c1, c2, c3⟩
  · have hB := (e.h2_eq h2).1; have hG := (e.h3_eq h3).1
    have ha1 := e.h1_eq h1; have ha2 := (e.h2_eq h2).2; have ha3 := (e.h3_eq h3).2
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have hdiff_pos : (0 : ℝ) < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
    have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
    have hα : e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) := by
      rw [eq_div_iff hdiff_pos.ne', hdiff_eq]; linarith
    have hhh : e.hAlpha = (P.pGamma + 1 : ℝ) := ha3.symm
    have heq_nat : P.mBeta = P.pGamma * (order - P.mBeta) := by
      have ha1' : (order : ℝ) = ((order - P.mBeta : ℕ) : ℝ) * ((P.pGamma : ℝ) + 1) := by
        rw [hα, hhh] at ha1; field_simp [hdiff_pos.ne'] at ha1; linarith
      exact_mod_cast (by nlinarith [hdiff_eq, ha1'] : (P.mBeta : ℝ) = (P.pGamma : ℝ) * ((order - P.mBeta : ℕ) : ℝ))
    refine ⟨(P.edge_123 hB hG heq_nat).choose, ?_, ?_⟩
    · unfold activeEdges; rw [dite_eq_left ⟨hB, hG, heq_nat⟩]; simp
    · obtain ⟨ha, hh, c1, c2, c3⟩ := (P.edge_123 hB hG heq_nat).choose_spec
      exact ⟨ha.trans hα.symm, hh.trans hhh.symm, c1, c2, c3⟩

/-- Total positive root multiplicity across all active edges is at most `2`, and at most one
positive root has `B_α'(u) ≥ 0` (Proposition 16, final assertion). -/
theorem activeEdges_root_bound (hc : 0 < coeff) :
    (∀ e ∈ P.activeEdges,
      (e.has1 = true ∧ e.has2 = true ∧ e.has3 = true →
        (∀ u > 0, e.poly u ≠ 0) ∨
        (∃ u0 > 0, e.poly u0 = 0 ∧ (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ 0 < deriv e.poly u0) ∨
        (∃ u0 > 0, e.poly u0 = 0 ∧ deriv e.poly u0 = 0 ∧ 0 < deriv (deriv e.poly) u0 ∧
          (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ ∀ u ∈ Ioo 0 u0, 0 < e.poly u) ∨
        (∃ u1 > 0, ∃ u2 > u1, e.poly u1 = 0 ∧ e.poly u2 = 0 ∧
          (∀ u > 0, e.poly u = 0 ↔ u = u1 ∨ u = u2) ∧ deriv e.poly u1 < 0 ∧ 0 < deriv e.poly u2)) ∧
      (¬(e.has1 = true ∧ e.has2 = true ∧ e.has3 = true) →
        (∀ u > 0, e.poly u ≠ 0) ∨
        (∃ u0 > 0, e.poly u0 = 0 ∧ (∀ u > 0, e.poly u = 0 ↔ u = u0) ∧ deriv e.poly u0 ≠ 0))) ∧
    (P.activeEdges.length ≤ 1 ∨
      ∃ e1 e2 : NewtonEdge order coeff P, P.activeEdges = [e1, e2] ∧
        e1.has1 = true ∧ e1.has2 = true ∧ e1.has3 = false ∧
        e2.has1 = false ∧ e2.has2 = true ∧ e2.has3 = true ∧
        e1.alpha < e2.alpha ∧
        (∀ u0 > 0, e1.poly u0 = 0 → 0 < deriv e1.poly u0 ∧ P.betaCoeff < 0) ∧
        (∀ u0 > 0, e2.poly u0 = 0 → P.betaCoeff < 0 → deriv e2.poly u0 < 0)) := by
  constructor
  · intro e _
    have hrc := e.roots_classified hc
    refine ⟨fun h => (hrc.1 h).2.2.2.2, fun h => ?_⟩
    rcases hrc.2 h with hn | ⟨u0, hu0, hz, hall, hdn, _⟩
    · exact Or.inl hn
    · exact Or.inr ⟨u0, hu0, hz, hall, hdn⟩
  · unfold activeEdges
    split_ifs with h1 h2 h23 h3 h4
    · exact Or.inl (by simp)
    · right
      let e12 := (P.edge_12 h2.1 (Or.inr h2.2.2)).choose
      let e23 := (P.edge_23 h2.1 h2.2.1 h2.2.2 h23).choose
      obtain ⟨ha12, _, c12_1, c12_2, c12_3⟩ := (P.edge_12 h2.1 (Or.inr h2.2.2)).choose_spec
      obtain ⟨ha23, _, c23_1, c23_2, c23_3⟩ := (P.edge_23 h2.1 h2.2.1 h2.2.2 h23).choose_spec
      refine ⟨e12, e23, rfl, c12_1, c12_2, c12_3, c23_1, c23_2, c23_3, ?_, ?_, ?_⟩
      · have hm := P.mBeta_add_two_le_of_hasBeta h2.1
        have hdiff_pos : (0 : ℝ) < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
        have h2_nat : P.mBeta < P.pGamma * (order - P.mBeta) := h2.2.2
        have hp := P.pGamma_spec h2.2.1
        have hm_pos : (0 : ℝ) < (P.mBeta : ℝ) := by
          have h3p' : 3 * P.pGamma < 2 * P.mBeta := h23
          exact_mod_cast (by omega : 0 < P.mBeta)
        rw [ha12, ha23, div_lt_div_iff₀ hdiff_pos hm_pos]
        simpa only [one_mul, Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr h2_nat
      · intro u0 hu0 hz
        have hrc := e12.roots_classified hc
        have hnot : ¬(e12.has1 = true ∧ e12.has2 = true ∧ e12.has3 = true) := fun h => by
          rw [c12_3] at h; cases h.2.2
        rcases hrc.2 hnot with hn | ⟨u', _, _, hall, _, h1p, _⟩
        · exact (hn u0 hu0 hz).elim
        · have heq : u0 = u' := (hall u0 hu0).mp hz
          subst heq
          refine ⟨h1p c12_1, ?_⟩
          by_contra hge; push Not at hge
          unfold NewtonEdge.poly at hz
          rw [c12_1, c12_2, c12_3] at hz
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hz
          have : 0 < coeff * u0 ^ order := mul_pos hc (pow_pos hu0 order)
          have : 0 ≤ P.betaCoeff * u0 ^ P.mBeta := mul_nonneg hge (pow_pos hu0 P.mBeta).le
          linarith
      · intro u0 hu0 hz hbn
        have hrc := e23.roots_classified hc
        have hnot : ¬(e23.has1 = true ∧ e23.has2 = true ∧ e23.has3 = true) := fun h => by
          rw [c23_1] at h; cases h.1
        rcases hrc.2 hnot with hn | ⟨u', _, _, hall, _, _, h2s⟩
        · exact (hn u0 hu0 hz).elim
        · have heq : u0 = u' := (hall u0 hu0).mp hz
          subst heq
          nlinarith [h2s c23_1]
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)

end PeriodPolyData

end LongestPeriod.Passage

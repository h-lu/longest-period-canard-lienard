module

public import Canard.BranchHigher
public import Canard.Station
public import Canard.RegularSections

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Branch
open LongestPeriod.Higher

/-! ### Reusable polynomial-scaling and implicit-bound helpers -/

theorem inv_pow_mul_exp_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ N * Real.exp (-x) ≤ (2 * (N + 1) : ℝ) ^ N * Real.exp (-(x / 2)) := by
  have hbase : 0 ≤ x / (2 * (N + 1) : ℝ) := by positivity
  have hlin : x ≤ (2 * (N + 1) : ℝ) * Real.exp (x / (2 * (N + 1) : ℝ)) := by
    have h1 := Real.add_one_le_exp (x / (2 * (N + 1) : ℝ))
    have hpos : (0 : ℝ) < 2 * (N + 1) := by positivity
    have h2 : x / (2 * (N + 1) : ℝ) ≤ Real.exp (x / (2 * (N + 1) : ℝ)) := by linarith
    calc x = (2 * (N + 1) : ℝ) * (x / (2 * (N + 1) : ℝ)) := by field_simp
      _ ≤ (2 * (N + 1) : ℝ) * Real.exp (x / (2 * (N + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
  have hpow : x ^ N ≤ (2 * (N + 1) : ℝ) ^ N * Real.exp ((N : ℝ) / (2 * (N + 1)) * x) := by
    calc x ^ N ≤ ((2 * (N + 1) : ℝ) * Real.exp (x / (2 * (N + 1) : ℝ))) ^ N :=
          pow_le_pow_left₀ hx hlin N
      _ = (2 * (N + 1) : ℝ) ^ N * (Real.exp (x / (2 * (N + 1) : ℝ))) ^ N := by rw [mul_pow]
      _ = (2 * (N + 1) : ℝ) ^ N * Real.exp ((N : ℝ) / (2 * (N + 1)) * x) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hexp_le : (N : ℝ) / (2 * (N + 1)) * x + (-x) ≤ -(x / 2) := by
    have hpos : (0 : ℝ) < 2 * (N + 1) := by positivity
    have hcoef : (N : ℝ) / (2 * (N + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    nlinarith
  calc x ^ N * Real.exp (-x)
      ≤ ((2 * (N + 1) : ℝ) ^ N * Real.exp ((N : ℝ) / (2 * (N + 1)) * x)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 * (N + 1) : ℝ) ^ N * Real.exp ((N : ℝ) / (2 * (N + 1)) * x + (-x)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (2 * (N + 1) : ℝ) ^ N * Real.exp (-(x / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

theorem eps_inv_pow_mul_exp_le (N : ℕ) {c eps : ℝ} (hc : 0 < c) (he : 0 < eps) :
    (1 / eps) ^ N * Real.exp (-(c / eps)) ≤
      ((2 * (N + 1) : ℝ) / c) ^ N * Real.exp (-(c / 2 / eps)) := by
  have hx : 0 ≤ c / eps := div_nonneg hc.le he.le
  have h := inv_pow_mul_exp_le N hx
  have heq : (1 / eps) ^ N = (1 / c) ^ N * (c / eps) ^ N := by
    rw [← mul_pow]; congr 1; field_simp
  rw [heq, mul_assoc]
  calc (1 / c) ^ N * ((c / eps) ^ N * Real.exp (-(c / eps)))
      ≤ (1 / c) ^ N * ((2 * (N + 1) : ℝ) ^ N * Real.exp (-(c / eps / 2))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((2 * (N + 1) : ℝ) / c) ^ N * Real.exp (-(c / 2 / eps)) := by
        rw [← mul_assoc, ← mul_pow, show (1 / c) * (2 * (N + 1) : ℝ) = (2 * (N + 1) : ℝ) / c by ring,
          show c / eps / 2 = c / 2 / eps by ring]

def impPow : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + (k + 1) * impPow k

theorem impPow_le_succ (k : ℕ) : impPow k ≤ impPow (k + 1) := by
  simp only [impPow]
  calc impPow k = 1 * impPow k := (one_mul _).symm
    _ ≤ (k + 1) * impPow k := Nat.mul_le_mul_right _ (Nat.succ_pos k)
    _ ≤ 1 + (k + 1) * impPow k := Nat.le_add_left _ _

theorem implicitConst_scale_le {μ A R : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (hR : 1 ≤ R) (K : ℕ) :
    implicitConst μ (A * R) K ≤ implicitConst μ A K * R ^ impPow K := by
  induction K with
  | zero => simp [implicitConst, impPow]
  | succ k ih =>
    have hCk : 0 ≤ implicitConst μ A k := implicitConst_nonneg k
    have hCk1 : 0 ≤ implicitConst μ A (k + 1) := implicitConst_nonneg (k + 1)
    change max (implicitConst μ (A * R) k)
      ((lowerCount (k + 1) : ℝ) * (A * R) * (1 + implicitConst μ (A * R) k) ^ (k + 1) / μ) ≤ _
    apply max_le
    · calc implicitConst μ (A * R) k
          ≤ implicitConst μ A k * R ^ impPow k := ih
        _ ≤ implicitConst μ A (k + 1) * R ^ impPow (k + 1) :=
            mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR (impPow_le_succ k)) (by positivity) hCk1
    · have h1 : 1 + implicitConst μ (A * R) k ≤ (1 + implicitConst μ A k) * R ^ impPow k := by
        have : 1 ≤ R ^ impPow k := one_le_pow₀ hR
        nlinarith
      have hpow : (1 + implicitConst μ (A * R) k) ^ (k + 1) ≤
          (1 + implicitConst μ A k) ^ (k + 1) * (R ^ impPow k) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by have := implicitConst_nonneg (μ := μ) (M := A * R) k; linarith) h1 _
      calc (lowerCount (k + 1) : ℝ) * (A * R) * (1 + implicitConst μ (A * R) k) ^ (k + 1) / μ
          ≤ (lowerCount (k + 1) : ℝ) * (A * R) *
              ((1 + implicitConst μ A k) ^ (k + 1) * (R ^ impPow k) ^ (k + 1)) / μ := by gcongr
        _ = ((lowerCount (k + 1) : ℝ) * A * (1 + implicitConst μ A k) ^ (k + 1) / μ) *
              R ^ impPow (k + 1) := by
            simp only [impPow, pow_add, pow_one, ← pow_mul]; ring
        _ ≤ implicitConst μ A (k + 1) * R ^ impPow (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

def impDampPow : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2 + impDampPow k

theorem implicitDampedConst_scale_le {μ A Y R : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hR : 1 ≤ R) (K : ℕ) :
    implicitDampedConst μ (A * R) (Y * R) K ≤ implicitDampedConst μ A Y K * R ^ impDampPow K := by
  induction K with
  | zero => simp [implicitDampedConst, impDampPow]
  | succ k ih =>
    have hCk : 0 ≤ implicitDampedConst μ A Y k := implicitDampedConst_nonneg k
    have hCk1 : 0 ≤ implicitDampedConst μ A Y (k + 1) := implicitDampedConst_nonneg (k + 1)
    change max (implicitDampedConst μ (A * R) (Y * R) k)
      ((lowerCount (k + 1) : ℝ) * (1 + Y * R) ^ (k + 1) *
        (1 + A * R * implicitDampedConst μ (A * R) (Y * R) k) / μ) ≤ _
    apply max_le
    · calc implicitDampedConst μ (A * R) (Y * R) k
          ≤ implicitDampedConst μ A Y k * R ^ impDampPow k := ih
        _ ≤ implicitDampedConst μ A Y (k + 1) * R ^ impDampPow (k + 1) :=
            mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR (by simp [impDampPow])) (by positivity) hCk1
    · have h1Y : 1 + Y * R ≤ (1 + Y) * R := by nlinarith
      have hpowY : (1 + Y * R) ^ (k + 1) ≤ (1 + Y) ^ (k + 1) * R ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1Y _
      have h1M : 1 + A * R * implicitDampedConst μ (A * R) (Y * R) k ≤
          (1 + A * implicitDampedConst μ A Y k) * R ^ (1 + impDampPow k) := by
        have h1R : 1 ≤ R ^ (1 + impDampPow k) := one_le_pow₀ hR
        have hterm : A * R * implicitDampedConst μ (A * R) (Y * R) k ≤
            A * implicitDampedConst μ A Y k * R ^ (1 + impDampPow k) := by
          calc A * R * implicitDampedConst μ (A * R) (Y * R) k
              ≤ A * R * (implicitDampedConst μ A Y k * R ^ impDampPow k) := by gcongr
            _ = A * implicitDampedConst μ A Y k * R ^ (1 + impDampPow k) := by
                rw [pow_add, pow_one]; ring
        nlinarith
      calc (lowerCount (k + 1) : ℝ) * (1 + Y * R) ^ (k + 1) *
              (1 + A * R * implicitDampedConst μ (A * R) (Y * R) k) / μ
          ≤ (lowerCount (k + 1) : ℝ) * ((1 + Y) ^ (k + 1) * R ^ (k + 1)) *
              ((1 + A * implicitDampedConst μ A Y k) * R ^ (1 + impDampPow k)) / μ := by
                have hnn : 0 ≤ implicitDampedConst μ (A * R) (Y * R) k := implicitDampedConst_nonneg k
                gcongr
        _ = ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) *
              (1 + A * implicitDampedConst μ A Y k) / μ) * R ^ impDampPow (k + 1) := by
            simp only [impDampPow, pow_add, pow_one]; ring
        _ ≤ implicitDampedConst μ A Y (k + 1) * R ^ impDampPow (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-! ### Reusable implicit bounds from `evalPartial` -/

theorem implicit_general_bound_of_evalPartial_explicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {g : E → ℝ} {p : E} {c μ M : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M)
    (hFy : μ ≤ |evalPartial F [] 1 p (g p)|)
    (hbF : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K → |evalPartial F α β p (g p)| ≤ M * prodNorm α) :
    ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs g p| ≤ implicitConst μ M K * prodNorm vs := by
  induction K with
  | zero => intro _ h1 h2; omega
  | succ k ih =>
    have hprev := ih (fun α β h1 h2 => hbF α β h1 (Nat.le_succ_of_le h2))
    have hCk : 0 ≤ implicitConst μ M k := implicitConst_nonneg k
    intro vs h1 h2
    rcases lt_or_eq_of_le h2 with hlt | heql
    · exact (hprev vs h1 (Nat.lt_succ_iff.mp hlt)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (prodNorm_nonneg vs))
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hzero : dirDeriv vs (fun q => F (q, g q)) p = 0 := by
        rw [(dirDeriv_congr heq).eq_of_nhds, dirDeriv_const c p hne]
      have hdy : deriv (fun w => F (p, w)) (g p) = evalPartial F [] 1 p (g p) := by
        simp [evalPartial, dirDeriv, iteratedDeriv_one]
      have hrel : |evalPartial F [] 1 p (g p)| * |dirDeriv vs g p| = |lowerComp F vs g p| := by
        rw [← abs_mul, lowerComp, hzero, hdy, zero_sub, abs_neg]
      have hlc := lowerComp_bound (M := M) (Y := implicitConst μ M k) hF hg hne hM hCk
        (fun α β ha hb => hbF α β ha (by omega))
        (fun us ha hb => hprev us ha (by omega))
      rw [heql] at hlc
      have hdiv : |dirDeriv vs g p| ≤
          (lowerCount (k + 1) : ℝ) * M * (1 + implicitConst μ M k) ^ (k + 1) / μ * prodNorm vs := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
        exact (mul_le_mul_of_nonneg_right hFy (abs_nonneg _)).trans (hrel.symm ▸ hlc)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (prodNorm_nonneg vs))

theorem implicit_damped_bound_of_evalPartial_explicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {damped : E → Prop} {F : E × ℝ → ℝ} {g : E → ℝ} {p : E} {c μ M Y M_exp : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hMe : 0 ≤ M_exp)
    (hFy : μ ≤ |evalPartial F [] 1 p (g p)|)
    (hbF : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K → |evalPartial F α β p (g p)| ≤ M * prodNorm α)
    (hbFe : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K → hasDamped damped α →
      |evalPartial F α β p (g p)| ≤ M_exp * prodNorm α)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length < K → |dirDeriv us g p| ≤ Y * prodNorm us) :
    ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs g p| ≤ implicitDampedConst μ M Y K * M_exp * prodNorm vs := by
  induction K with
  | zero => intro _ h1 h2 _; omega
  | succ k ih =>
    have hprev := ih
      (fun α β h1 h2 => hbF α β h1 (Nat.le_succ_of_le h2))
      (fun α β h1 h2 hd => hbFe α β h1 (Nat.le_succ_of_le h2) hd)
      (fun us h1 h2 => hbg us h1 (Nat.lt_succ_of_lt h2))
    have hCk : 0 ≤ implicitDampedConst μ M Y k := implicitDampedConst_nonneg k
    intro vs h1 h2 hd
    rcases lt_or_eq_of_le h2 with hlt | heql
    · exact (hprev vs h1 (Nat.lt_succ_iff.mp hlt) hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hMe) (prodNorm_nonneg vs))
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hzero : dirDeriv vs (fun q => F (q, g q)) p = 0 := by
        rw [(dirDeriv_congr heq).eq_of_nhds, dirDeriv_const c p hne]
      have hdy : deriv (fun w => F (p, w)) (g p) = evalPartial F [] 1 p (g p) := by
        simp [evalPartial, dirDeriv, iteratedDeriv_one]
      have hrel : |evalPartial F [] 1 p (g p)| * |dirDeriv vs g p| = |lowerComp F vs g p| := by
        rw [← abs_mul, lowerComp, hzero, hdy, zero_sub, abs_neg]
      have hlc := lowerComp_tagged_bound (damped := damped) (M := M) (Y := Y) (M_exp := M_exp)
        (Y_exp := implicitDampedConst μ M Y k * M_exp)
        hF hg hne hd hM hY hMe (mul_nonneg hCk hMe)
        (fun α β ha hb => hbF α β ha (by omega))
        (fun α β ha hb hda => hbFe α β ha (by omega) hda)
        (fun us ha hb => hbg us ha (by omega))
        (fun us ha hb hdu => hprev us ha (by omega) hdu)
      rw [heql] at hlc
      have hlc' : |lowerComp F vs g p| ≤
          ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) * (1 + M * implicitDampedConst μ M Y k) * M_exp) * prodNorm vs :=
        hlc.trans_eq (by ring)
      have hdiv : |dirDeriv vs g p| ≤
          ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) * (1 + M * implicitDampedConst μ M Y k) / μ) *
            M_exp * prodNorm vs := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hμ]
        exact (mul_le_mul_of_nonneg_right hFy (abs_nonneg _)).trans (hrel.symm ▸ hlc' |>.trans_eq (by ring))
      exact hdiv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hMe) (prodNorm_nonneg vs))

/-! ### Reusable `scaledTimeStep` compact uniform bound helper -/

def stepA (H : (Plane × ℝ) × ℝ → ℝ) (x : (Plane × ℝ) × ℝ) : ℝ :=
  fderiv ℝ H x ((0, 1), 0)

def stepB (H₁ H : (Plane × ℝ) × ℝ → ℝ) (x : (Plane × ℝ) × ℝ) : ℝ :=
  fderiv ℝ H x ((0, 0), 1) * H₁ x

theorem scaledTimeStep_eq_lin (eps : ℝ) (H₁ H : (Plane × ℝ) × ℝ → ℝ) :
    scaledTimeStep eps H₁ H = fun x => eps * stepA H x + stepB H₁ H x := by
  funext x; rfl

theorem compact_scaled_steps_bound {H₁ : (Plane × ℝ) × ℝ → ℝ} {K : Set ((Plane × ℝ) × ℝ)}
    (hK : IsCompact K) (hsm : ∀ x ∈ K, SmoothAt H₁ x) :
    ∃ M ≥ 0, ∀ eps ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ∀ H ∈ ({H₁, scaledTimeStep eps H₁ H₁, scaledTimeStep eps H₁ (scaledTimeStep eps H₁ H₁)} :
        Set ((Plane × ℝ) × ℝ → ℝ)),
      ∀ vs : List ((Plane × ℝ) × ℝ), vs.length ≤ 3 → |dirDeriv vs H x| ≤ M * prodNorm vs := by
  let A₂ := stepA H₁
  let B₂ := stepB H₁ H₁
  let A₃ := stepA A₂
  let B₃a := stepB H₁ A₂
  let B₃b := stepA B₂
  let C₃ := stepB H₁ B₂
  have hA₂ : ∀ x ∈ K, SmoothAt A₂ x := fun x hx => (hsm x hx).fderiv_apply ((0, 1), 0)
  have hB₂ : ∀ x ∈ K, SmoothAt B₂ x := fun x hx => ((hsm x hx).fderiv_apply ((0, 0), 1)).mul (hsm x hx)
  have hA₃ : ∀ x ∈ K, SmoothAt A₃ x := fun x hx => (hA₂ x hx).fderiv_apply ((0, 1), 0)
  have hB₃a : ∀ x ∈ K, SmoothAt B₃a x := fun x hx => ((hA₂ x hx).fderiv_apply ((0, 0), 1)).mul (hsm x hx)
  have hB₃b : ∀ x ∈ K, SmoothAt B₃b x := fun x hx => (hB₂ x hx).fderiv_apply ((0, 1), 0)
  have hC₃ : ∀ x ∈ K, SmoothAt C₃ x := fun x hx => ((hB₂ x hx).fderiv_apply ((0, 0), 1)).mul (hsm x hx)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := smooth_compact_dirDeriv_bound hK hsm 3
  obtain ⟨MA₂, hMA₂_nn, hMA₂⟩ := smooth_compact_dirDeriv_bound hK hA₂ 3
  obtain ⟨MB₂, hMB₂_nn, hMB₂⟩ := smooth_compact_dirDeriv_bound hK hB₂ 3
  obtain ⟨MA₃, hMA₃_nn, hMA₃⟩ := smooth_compact_dirDeriv_bound hK hA₃ 3
  obtain ⟨MB₃a, hMB₃a_nn, hMB₃a⟩ := smooth_compact_dirDeriv_bound hK hB₃a 3
  obtain ⟨MB₃b, hMB₃b_nn, hMB₃b⟩ := smooth_compact_dirDeriv_bound hK hB₃b 3
  obtain ⟨MC₃, hMC₃_nn, hMC₃⟩ := smooth_compact_dirDeriv_bound hK hC₃ 3
  let M := M₁ + MA₂ + MB₂ + MA₃ + MB₃a + MB₃b + MC₃
  refine ⟨M, by positivity, ?_⟩
  intro eps heps x hx H hH vs hvs
  have hH3_eq : ∀ q, q ∈ K →
      dirDeriv vs (scaledTimeStep eps H₁ (scaledTimeStep eps H₁ H₁)) q =
      eps ^ 2 * dirDeriv vs A₃ q + eps * dirDeriv vs B₃a q +
        eps * dirDeriv vs B₃b q + dirDeriv vs C₃ q := by
    intro q hq
    have hev : scaledTimeStep eps H₁ (scaledTimeStep eps H₁ H₁) =ᶠ[𝓝 q]
        fun y => eps ^ 2 * A₃ y + eps * B₃a y + eps * B₃b y + C₃ y := by
      filter_upwards [(hA₂ q hq).eventually, (hB₂ q hq).eventually] with y hA2y hB2y
      unfold scaledTimeStep
      have hdA : HasFDerivAt A₂ (fderiv ℝ A₂ y) y := (hA2y.self.differentiableAt (by simp)).hasFDerivAt
      have hdB : HasFDerivAt B₂ (fderiv ℝ B₂ y) y := (hB2y.self.differentiableAt (by simp)).hasFDerivAt
      have hfd := ((hdA.const_mul eps).fun_add hdB).fderiv
      have h1 := congrArg (fun L => L ((0, 1), 0)) hfd
      have h2 := congrArg (fun L => L ((0, 0), 1)) hfd
      simp only [add_apply, smul_apply, smul_eq_mul] at h1 h2
      change eps * fderiv ℝ (fun z => eps * A₂ z + B₂ z) y ((0, 1), 0) +
          fderiv ℝ (fun z => eps * A₂ z + B₂ z) y ((0, 0), 1) * H₁ y = _
      rw [h1, h2]
      simp only [A₃, B₃a, B₃b, C₃, stepA, stepB]
      ring
    rw [(dirDeriv_congr hev).eq_of_nhds]
    have hsm1 : SmoothAt (fun y => eps ^ 2 * A₃ y) q := (SmoothAt.const _ _).mul (hA₃ q hq)
    have hsm2 : SmoothAt (fun y => eps * B₃a y) q := (SmoothAt.const _ _).mul (hB₃a q hq)
    have hsm3 : SmoothAt (fun y => eps * B₃b y) q := (SmoothAt.const _ _).mul (hB₃b q hq)
    rw [dirDeriv_add ((hsm1.add hsm2).add hsm3) (hC₃ q hq),
      dirDeriv_add (hsm1.add hsm2) hsm3,
      dirDeriv_add hsm1 hsm2,
      dirDeriv_const_mul _ (hA₃ q hq),
      dirDeriv_const_mul _ (hB₃a q hq),
      dirDeriv_const_mul _ (hB₃b q hq)]
  have heps_nn : 0 ≤ eps := heps.1
  have heps_le : eps ≤ 1 := heps.2
  have heps2_le : eps ^ 2 ≤ 1 := by nlinarith
  have hpn := prodNorm_nonneg vs
  rcases hH with rfl | rfl | rfl
  · refine (hM₁ x hx vs hvs).trans ?_
    have : M₁ ≤ M := by unfold M; linarith
    exact mul_le_mul_of_nonneg_right this hpn
  · rw [scaledTimeStep_eq_lin,
      dirDeriv_add ((SmoothAt.const _ _).mul (hA₂ x hx)) (hB₂ x hx),
      dirDeriv_const_mul _ (hA₂ x hx)]
    calc |eps * dirDeriv vs A₂ x + dirDeriv vs B₂ x|
        ≤ eps * |dirDeriv vs A₂ x| + |dirDeriv vs B₂ x| := by
          have := abs_add_le (eps * dirDeriv vs A₂ x) (dirDeriv vs B₂ x)
          rwa [abs_mul, abs_of_nonneg heps_nn] at this
      _ ≤ 1 * (MA₂ * prodNorm vs) + MB₂ * prodNorm vs :=
          add_le_add (mul_le_mul heps_le (hMA₂ x hx vs hvs) (abs_nonneg _) zero_le_one) (hMB₂ x hx vs hvs)
      _ ≤ M * prodNorm vs := by
          have : MA₂ + MB₂ ≤ M := by unfold M; linarith
          nlinarith
  · rw [hH3_eq x hx]
    calc |eps ^ 2 * dirDeriv vs A₃ x + eps * dirDeriv vs B₃a x +
            eps * dirDeriv vs B₃b x + dirDeriv vs C₃ x|
        ≤ (eps ^ 2 * |dirDeriv vs A₃ x| + eps * |dirDeriv vs B₃a x|) +
            (eps * |dirDeriv vs B₃b x| + |dirDeriv vs C₃ x|) := by
          have h1 := abs_add_le (eps ^ 2 * dirDeriv vs A₃ x + eps * dirDeriv vs B₃a x +
            eps * dirDeriv vs B₃b x) (dirDeriv vs C₃ x)
          have h2 := abs_add_le (eps ^ 2 * dirDeriv vs A₃ x + eps * dirDeriv vs B₃a x)
            (eps * dirDeriv vs B₃b x)
          have h3 := abs_add_le (eps ^ 2 * dirDeriv vs A₃ x) (eps * dirDeriv vs B₃a x)
          rw [abs_mul, abs_of_nonneg (sq_nonneg eps)] at h3
          rw [abs_mul, abs_of_nonneg heps_nn] at h2 h3
          linarith
      _ ≤ (1 * (MA₃ * prodNorm vs) + 1 * (MB₃a * prodNorm vs)) +
            (1 * (MB₃b * prodNorm vs) + MC₃ * prodNorm vs) := by
          gcongr
          · exact hMA₃ x hx vs hvs
          · exact hMB₃a x hx vs hvs
          · exact hMB₃b x hx vs hvs
          · exact hMC₃ x hx vs hvs
      _ ≤ M * prodNorm vs := by
          have : MA₃ + MB₃a + MB₃b + MC₃ ≤ M := by unfold M; linarith
          nlinarith

/-! ### Reusable bound on moving inverse-speed integrals -/

theorem moving_inv_speed_bound {speed : ℝ → ℝ} {u : Plane × ℝ → ℝ} {h : Plane → ℝ}
    {p : Plane} {B_h B_u M_inv : ℝ} {K : ℕ}
    (hBh : 0 ≤ B_h) (hBu : 0 ≤ B_u) (hMi : 0 ≤ M_inv)
    (hh : SmoothAt h p)
    (hh0 : |h p| ≤ B_h)
    (hbh : ∀ us : List Plane, 1 ≤ us.length → us.length ≤ K → |dirDeriv us h p| ≤ B_h * prodNorm us)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, SmoothAt u (p, h p * s))
    (hbu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial u α β p (h p * s)| ≤ B_u * prodNorm α)
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, SmoothAt (fun qw : Plane × ℝ => (speed qw.2 - qw.1.2)⁻¹) (p, u (p, h p * s)))
    (hbi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β, α.length + β ≤ K →
      |evalPartial (fun qw : Plane × ℝ => (speed qw.2 - qw.1.2)⁻¹) α β p (u (p, h p * s))| ≤ M_inv * prodNorm α) :
    SmoothAt (fun q => ∫ t in (0 : ℝ)..h q, (speed (u (q, t)) - q.2)⁻¹) p ∧
    ∀ vs : List Plane, vs.length ≤ K →
      |dirDeriv vs (fun q => ∫ t in (0 : ℝ)..h q, (speed (u (q, t)) - q.2)⁻¹) p| ≤
        (2 : ℝ) ^ K * B_h * ((1 + (lowerCount K : ℝ)) * M_inv * (1 +
          (1 + (lowerCount K : ℝ)) * B_u * (1 + B_h) ^ K) ^ K) * prodNorm vs := by
  let invF : Plane × ℝ → ℝ := fun qw => (speed qw.2 - qw.1.2)⁻¹
  let integ : Plane × ℝ → ℝ := fun qs => invF (qs.1, u (qs.1, h qs.1 * qs.2))
  have hsm_int : ∀ s ∈ uIcc (0 : ℝ) 1, SmoothAt integ (p, s) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hgs : SmoothAt (fun qs : Plane × ℝ => (qs.1, h qs.1 * qs.2)) (p, s) :=
      (SmoothAt.of_contDiff contDiff_fst).prodMk
        ((hh.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).mul (SmoothAt.of_contDiff contDiff_snd))
    exact (hinv s hs).comp (f := fun qs : Plane × ℝ => (qs.1, u (qs.1, h qs.1 * qs.2)))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk ((hu s hs).comp (f := fun qs : Plane × ℝ => (qs.1, h qs.1 * qs.2)) hgs))
  have hsm_I : SmoothAt (fun q => ∫ s in (0 : ℝ)..1, integ (q, s)) p := integral_smooth hsm_int
  have hrew : (fun q => ∫ t in (0 : ℝ)..h q, (speed (u (q, t)) - q.2)⁻¹) =
      fun q => h q * ∫ s in (0 : ℝ)..1, integ (q, s) := by
    funext q
    have := moving_integral_eq (f := fun qt : Plane × ℝ => (speed (u qt) - qt.1.2)⁻¹) (a := 0) h q
    simpa only [sub_zero, zero_add, integ, invF] using this
  have hsm_tot : SmoothAt (fun q => ∫ t in (0 : ℝ)..h q, (speed (u (q, t)) - q.2)⁻¹) p := by
    rw [hrew]; exact hh.mul hsm_I
  refine ⟨hsm_tot, fun vs hvs => ?_⟩
  rw [hrew]
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      match m with
      | 0 => simp [lowerCount]
      | n + 1 =>
        change lowerCount (n + 1) ≤ 2 + (n + 3) * lowerCount (n + 1)
        calc lowerCount (n + 1) = 1 * lowerCount (n + 1) := (one_mul _).symm
          _ ≤ (n + 3) * lowerCount (n + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 + (n + 3) * lowerCount (n + 1) := Nat.le_add_left _ _
  set Y_u := (1 + (lowerCount K : ℝ)) * B_u * (1 + B_h) ^ K
  set B_I := (1 + (lowerCount K : ℝ)) * M_inv * (1 + Y_u) ^ K
  have hBI_nn : 0 ≤ B_I := by unfold B_I Y_u; positivity
  have hbh_all : ∀ us : List Plane, us.length ≤ vs.length → |dirDeriv us h p| ≤ B_h * prodNorm us := by
    intro us hus
    by_cases hne : us = []
    · subst hne; simpa [dirDeriv, prodNorm] using hh0
    · exact hbh us (List.length_pos_of_ne_nil hne) (hus.trans hvs)
  have hbI_all : ∀ us : List Plane, us.length ≤ vs.length →
      |dirDeriv us (fun q => ∫ s in (0 : ℝ)..1, integ (q, s)) p| ≤ B_I * prodNorm us := by
    intro us hus
    rw [dirDeriv_integral hsm_int]
    have hcont : ContinuousOn (fun s => |dirDeriv us (fun q => integ (q, s)) p|) (Icc 0 1) := by
      intro s hs
      have h1 : SmoothAt (fun qs : Plane × ℝ => dirDeriv us (fun q => integ (q, qs.2)) qs.1) (p, s) :=
        dirDeriv_time_smooth (hsm_int s (by rwa [uIcc_of_le zero_le_one]))
      exact (h1.self.continuousAt.comp (f := fun σ : ℝ => (p, σ))
        (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, |dirDeriv us (fun q => integ (q, s)) p| ≤ B_I * prodNorm us := by
      intro s hs
      by_cases hne : us = []
      · subst hne
        have h0 := hbi s hs [] 0 (by simp)
        simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one] at h0 ⊢
        refine h0.trans ?_
        have h1 : (1 : ℝ) ≤ 1 + (lowerCount K : ℝ) := by
          have : (0 : ℝ) ≤ (lowerCount K : ℝ) := Nat.cast_nonneg _; linarith
        have h2 : (1 : ℝ) ≤ (1 + Y_u) ^ K := one_le_pow₀ (by unfold Y_u; have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + (lowerCount K : ℝ)) hBu) (pow_nonneg (by linarith : 0 ≤ 1 + B_h) K); linarith)
        have hM_nn : 0 ≤ M_inv := hMi
        calc M_inv = 1 * M_inv * 1 := by ring
          _ ≤ (1 + (lowerCount K : ℝ)) * M_inv * (1 + Y_u) ^ K := by
              apply mul_le_mul (mul_le_mul h1 le_rfl hM_nn (by linarith)) h2 zero_le_one (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (lowerCount K : ℝ)) hM_nn])
      · have hsm_u_comp : SmoothAt (fun q => u (q, h q * s)) p :=
          (hu s hs).comp (f := fun q => (q, h q * s))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (hh.mul (SmoothAt.const s p)))
        have hb_u_comp : ∀ ws : List Plane, 1 ≤ ws.length → ws.length ≤ us.length →
            |dirDeriv ws (fun q => u (q, h q * s)) p| ≤ Y_u * prodNorm ws := by
          intro ws hw1 hw2
          have hne_w : ws ≠ [] := by intro h; simp [h] at hw1
          have hsm_hs : SmoothAt (fun q => h q * s) p := hh.mul (SmoothAt.const s p)
          have hbc := dirDeriv_comp_bound (G := u) (g := fun q => h q * s) (p := p) (vs := ws)
            (M := B_u) (Y := B_h) (hu s hs) hsm_hs hne_w hBu hBh
            (fun α β ha hb => hbu s hs α β ha (by omega))
            (fun zs hz1 hz2 => by
              rw [show (fun q => h q * s) = fun q => s * h q by funext q; ring, dirDeriv_const_mul s hh,
                abs_mul, abs_of_nonneg hs.1]
              calc s * |dirDeriv zs h p| ≤ 1 * (B_h * prodNorm zs) :=
                    mul_le_mul hs.2 (hbh zs hz1 (by omega)) (abs_nonneg _) zero_le_one
                _ = B_h * prodNorm zs := one_mul _)
          refine hbc.trans ?_
          have hlc : (lowerCount ws.length : ℝ) ≤ (lowerCount K : ℝ) := by
            exact_mod_cast hlc_mono (hw2.trans (hus.trans hvs))
          have hpow : (1 + B_h) ^ ws.length ≤ (1 + B_h) ^ K :=
            pow_le_pow_right₀ (by linarith) (hw2.trans (hus.trans hvs))
          have hpn := prodNorm_nonneg ws
          unfold Y_u; gcongr
        have hb_i := dirDeriv_comp_bound (G := invF) (g := fun q => u (q, h q * s)) (p := p) (vs := us)
          (M := M_inv) (Y := Y_u) (hinv s hs) hsm_u_comp hne hMi
          (by unfold Y_u; positivity)
          (fun α β _ hb => hbi s hs α β (by omega))
          (fun ws hw1 hw2 => hb_u_comp ws hw1 hw2)
        refine hb_i.trans ?_
        have hlc : (lowerCount us.length : ℝ) ≤ (lowerCount K : ℝ) := by
          exact_mod_cast hlc_mono (hus.trans hvs)
        have hpow : (1 + Y_u) ^ us.length ≤ (1 + Y_u) ^ K :=
          pow_le_pow_right₀ (by unfold Y_u; have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + (lowerCount K : ℝ)) hBu) (pow_nonneg (by linarith : 0 ≤ 1 + B_h) K); linarith) (hus.trans hvs)
        have hpn := prodNorm_nonneg us
        unfold B_I; gcongr
    have hstep := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (μ := volume)) hpt)
    simpa [intervalIntegral.integral_const] using hstep
  have hprod := dirDeriv_product_bound (vs := vs) hh hsm_I hBh hBI_nn hbh_all hbI_all
  refine hprod.trans ?_
  have hpow2 : (2 : ℝ) ^ vs.length ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hvs
  have hpn := prodNorm_nonneg vs
  gcongr

/-! ### Normalized velocity for `middlePart` and `Station.middle_higher` -/

def middleNormVel (curve speed : ℝ → ℝ) (level : ℝ) (qtw : (Plane × ℝ) × ℝ) : ℝ :=
  (level - qtw.1.2 - curve qtw.2) / (speed qtw.2 - qtw.1.1.2)

theorem middleNormVel_smooth {curve speed : ℝ → ℝ} {level : ℝ} {qtw : (Plane × ℝ) × ℝ}
    (hc : ContDiff ℝ ∞ curve) (hs : ContDiff ℝ ∞ speed) (hpos : 0 < speed qtw.2 - qtw.1.1.2) :
    SmoothAt (middleNormVel curve speed level) qtw := by
  have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < speed x.2 - x.1.1.2} :=
    isOpen_lt continuous_const ((hs.continuous.comp continuous_snd).sub continuous_fst.fst.snd)
  filter_upwards [hopen.mem_nhds hpos] with x hx
  have hne : speed x.2 - x.1.1.2 ≠ 0 := hx.ne'
  unfold middleNormVel
  fun_prop (disch := assumption)

theorem middleNormVel_indep_first {curve speed : ℝ → ℝ} {level : ℝ} {qtw : (Plane × ℝ) × ℝ}
    (hc : ContDiff ℝ ∞ curve) (hs : ContDiff ℝ ∞ speed) (hpos : 0 < speed qtw.2 - qtw.1.1.2)
    {v : Plane} (hv : isFirstDir v) :
    ∀ᶠ q in 𝓝 qtw, fderiv ℝ (middleNormVel curve speed level) q ((v, 0), 0) = 0 := by
  have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < speed x.2 - x.1.1.2} :=
    isOpen_lt continuous_const ((hs.continuous.comp continuous_snd).sub continuous_fst.fst.snd)
  filter_upwards [hopen.mem_nhds hpos] with q hq
  have hsm := middleNormVel_smooth (curve := curve) (speed := speed) (level := level) hc hs hq
  have hconst : (fun τ : ℝ => middleNormVel curve speed level (q + τ • ((v, 0), 0))) =
      fun _ => middleNormVel curve speed level q := by
    funext τ; simp [middleNormVel, hv.1]
  have hline : HasDerivAt (fun τ : ℝ => q + τ • ((v, 0), 0)) ((v, 0), 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (((v, 0), 0) : (Plane × ℝ) × ℝ)).const_add q
  have hfd_q : HasFDerivAt (middleNormVel curve speed level)
      (fderiv ℝ (middleNormVel curve speed level) q) (q + (0 : ℝ) • ((v, 0), 0)) := by
    simpa only [zero_smul, add_zero] using (hsm.self.differentiableAt (by simp)).hasFDerivAt
  have hd' : HasDerivAt (fun τ : ℝ => middleNormVel curve speed level (q + τ • ((v, 0), 0)))
      (fderiv ℝ (middleNormVel curve speed level) q ((v, 0), 0)) 0 := by
    simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
  have hd0 : HasDerivAt (fun τ : ℝ => middleNormVel curve speed level (q + τ • ((v, 0), 0))) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  exact hd'.unique hd0

theorem Station.middle_higher {curve speed : ℝ → ℝ} {cut root level scale initLo initHi : ℝ}
    (station : Station curve speed cut root level)
    (_hscale : 0 ≤ scale)
    (hsub_init : Icc initLo initHi ⊆ Ioo cut station.hi)
    (hinit_gap : ∀ init ∈ Icc initLo initHi, |curve init - level| ≤ gapMargin station.small station.large / 2) :
    ∃ C > 0, ∃ c > 0, ∃ N : ℕ, ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ init ∈ Icc initLo initHi, ∀ bias ∈ Icc (-(scale * eps)) (scale * eps),
        ∃ (paths : Plane → ℝ → ℝ) (stops : Plane → ℝ),
          (∀ᶠ q in 𝓝 (init, bias), station.Run eps q.2 level q.1 (paths q) (stops q)) ∧
          SmoothAt stops (init, bias) ∧
          SmoothAt (fun q => datum curve eps level cut (stops q)) (init, bias) ∧
          SmoothAt (fun q => eps * time speed eps q.2 (stops q) (paths q)) (init, bias) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j stops (init, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => datum curve eps level cut (stops q)) (init, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => eps * time speed eps q.2 (stops q) (paths q)) (init, bias)| ≤ C / eps ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j stops (init, bias)| ≤ C * Real.exp (-(c / eps)) ∧
            |partialXY i j (fun q => datum curve eps level cut (stops q)) (init, bias)| ≤ C * Real.exp (-(c / eps))) := by
  let lo := station.lo
  let hi := station.hi
  let small := station.small
  let large := station.large
  let len := station.length
  let del := station.delay
  let dcy := decay small large
  have hdcy : 0 < dcy := station.box.decay_pos
  have hgm : 0 < gapMargin small large := station.box.gapMargin_pos
  have hdel : 0 < del := station.window.long
  have hlen_pos : 0 < len := hdel.trans station.window.order
  have hmu : 0 < moves small large := station.box.moves_pos
  -- Uniform compact bounds on `H₁, H₂, H₃` and `invSpeed`
  let K_ode : Set ((Plane × ℝ) × ℝ) :=
    ((Icc lo hi ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi
  have hK_ode : IsCompact K_ode :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  let H₁ := middleNormVel curve speed level
  have hH₁_sm : ∀ x ∈ K_ode, SmoothAt H₁ x := fun x hx =>
    middleNormVel_smooth station.box.smooth station.box.regular
      (station.box.speed_pos (abs_le.mpr hx.1.1.2) hx.2)
  obtain ⟨M_H, hMH_nn, hMH⟩ := compact_scaled_steps_bound hK_ode hH₁_sm
  let K_inv : Set (Plane × ℝ) := (Icc lo hi ×ˢ Icc (-small) small) ×ˢ Icc lo hi
  have hK_inv : IsCompact K_inv := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let invF : Plane × ℝ → ℝ := fun qw => (speed qw.2 - qw.1.2)⁻¹
  have hinv_sm : ∀ x ∈ K_inv, SmoothAt invF x := by
    intro x hx
    have hopen : IsOpen {y : Plane × ℝ | 0 < speed y.2 - y.1.2} :=
      isOpen_lt continuous_const ((station.box.regular.continuous.comp continuous_snd).sub continuous_fst.snd)
    filter_upwards [hopen.mem_nhds (station.box.speed_pos (abs_le.mpr hx.1.2) hx.2)] with y hy
    have hne : speed y.2 - y.1.2 ≠ 0 := hy.ne'
    have := station.box.regular
    unfold invF; fun_prop (disch := assumption)
  obtain ⟨M_inv, hMi_nn, hMi⟩ := smooth_compact_dirDeriv_bound hK_inv hinv_sm 3
  -- Explicit eps-independent constants
  let M_rate := 4 * M_H / (3 * dcy)
  have hMr_nn : 0 ≤ M_rate := by positivity
  let Y := contractConst M_rate 1 3
  have hY_nn : 0 ≤ Y := contractConst_nonneg 3
  let Y_d := contractDampedConst M_rate Y 1 3
  have hYd_nn : 0 ≤ Y_d := contractDampedConst_nonneg 3
  let c_raw := 3 / 8 * dcy * del
  have hc_raw : 0 < c_raw := by positivity
  let c_fin := c_raw / 2
  have hc_fin : 0 < c_fin := half_pos hc_raw
  let A_u := odeEvalConst Y M_H
  have hAu_nn : 0 ≤ A_u := odeEvalConst_nonneg Y M_H
  let N_stop := 3 * impPow 3
  have h3_le_Ns : 3 ≤ N_stop := by unfold N_stop; decide
  let C_stop_raw := implicitConst (moves small large) A_u 3
  have hCsr_nn : 0 ≤ C_stop_raw := implicitConst_nonneg 3
  let C_stop := max C_stop_raw (max len 1)
  have hCs_pos : 0 < C_stop := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  let N_damp := 4 + N_stop * impDampPow 3
  let C_damp_pre := implicitDampedConst (moves small large) A_u C_stop_raw 3 * (216 * Y_d * A_u)
  have hCdp_nn : 0 ≤ C_damp_pre :=
    mul_nonneg (implicitDampedConst_nonneg 3) (by positivity)
  let C_damp_exp := C_damp_pre * ((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp
  let N_cost := N_stop + 3 * (3 + 3 * N_stop)
  let Y_u_c := (1 + (lowerCount 3 : ℝ)) * A_u * (1 + C_stop) ^ 3
  let B_I_c := (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u_c) ^ 3
  let C_cost := (2 : ℝ) ^ 3 * C_stop * B_I_c
  let C_all := max (max C_stop C_damp_exp) (max C_cost 1)
  let N_all := max N_cost (N_stop + 1)
  have hC_pos : 0 < C_all := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  refine ⟨C_all, hC_pos, c_fin, hc_fin, N_all, ?_⟩
  have htiny_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ small := by
    have ht0 : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have : Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht0.const_mul (scale + 1)
    exact this.eventually (ge_mem_nhds station.box.positive)
  have hgm_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ dcy * gapMargin small large / 2 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos (mul_pos hdcy hgm)))
  have hle1_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, htiny_ev, hgm_ev, hle1_ev,
    station.box.arrive station.window, station.box.negative_velocity hdel]
    with eps heps_mem htiny hgm_eps he1 harr hneg
  have heps : 0 < eps := heps_mem
  have hR1_ge1 : 1 ≤ 1 / eps := (one_le_div heps).mpr he1
  have hR3_ge1 : 1 ≤ 1 / eps ^ 3 := (one_le_div (pow_pos heps 3)).mpr (pow_le_one₀ heps.le he1)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 1 / eps ^ a ≤ 1 / eps ^ b := fun hab =>
    one_div_le_one_div_of_le (pow_pos heps _) (pow_le_pow_of_le_one heps.le he1 hab)
  intro init hinit bias hbias
  let p : Plane := (init, bias)
  have hbias_lt : |bias| < small :=
    lt_of_le_of_lt ((abs_le.mpr hbias).trans (by linarith : scale * eps ≤ (scale + 1) * eps - eps))
      (by linarith)
  have hinit_oo : init ∈ Ioo cut hi := hsub_init hinit
  have hinit_Icc : init ∈ Icc lo hi := ⟨station.window.inside.1.le.trans hinit_oo.1.le, hinit_oo.2.le⟩
  have hnear_dom : ∀ᶠ q : Plane in 𝓝 p, |q.2| ≤ small ∧ q.1 ∈ Ioc cut hi := by
    have h1 : ∀ᶠ q : Plane in 𝓝 p, |q.2| < small :=
      (continuous_snd.abs.tendsto p).eventually_lt_const hbias_lt
    have h2 : ∀ᶠ q : Plane in 𝓝 p, q.1 ∈ Ioo cut hi :=
      continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hinit_oo)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1.le, hq2.1, hq2.2.le⟩
  have hnear_arr : ∀ᶠ q : Plane in 𝓝 p,
      ∃ path stop, station.Run eps q.2 level q.1 path stop :=
    hnear_dom.mono fun q hq =>
      harr q.2 hq.1 level (by simp [station.window.positive.le]) q.1 hq.2
  -- Extract a local arrival family and smooth it via `smooth_scalar_ode_read`
  classical
  let rawPath (q : Plane) : ℝ → ℝ :=
    if h : ∃ path stop, station.Run eps q.2 level q.1 path stop then h.choose else fun _ => init
  let rawStop (q : Plane) : ℝ :=
    if h : ∃ path stop, station.Run eps q.2 level q.1 path stop then h.choose_spec.choose else del
  have hraw_run : ∀ᶠ q in 𝓝 p, station.Run eps q.2 level q.1 (rawPath q) (rawStop q) := by
    filter_upwards [hnear_arr] with q hq
    simp only [rawPath, rawStop, hq, ↓reduceDIte]
    exact hq.choose_spec.choose_spec
  have hreg_end := station.regular_end (base := p) (paths := rawPath)
    (bias := Prod.snd) (entries := fun _ => level) (initial := Prod.fst) (hits := rawStop)
    (scale := small / eps)
    ⟨by rw [div_mul_cancel₀ _ heps.ne'], fun b hb e ln pth trk t ht => by
      have hbl : |b| ≤ small := by
        simpa only [div_mul_cancel₀ _ heps.ne'] using hb
      exact hneg b hbl e ln pth trk t ht⟩
    heps (by
      filter_upwards [hraw_run, hnear_dom] with q hq hdom
      exact ⟨hq, by rw [div_mul_cancel₀ _ heps.ne']; exact hdom.1, contDiffAt_snd, contDiffAt_const, contDiffAt_fst⟩)
  have hstop_sm : SmoothAt rawStop p := hreg_end.mono fun _ h => h.1
  -- Smooth flow `u (q, t)` agreeing with `rawPath q t` on `[0, len]`
  let zone : Set ScalarRead.Variable := {pt | 0 < speed pt.2.2 - pt.1.1}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt => velocity curve speed eps pt.1.1 pt.1.2 pt.2.1 pt.2.2
  have hzone_open : IsOpen zone :=
    isOpen_lt continuous_const ((station.box.regular.continuous.comp continuous_snd.snd).sub continuous_fst.fst)
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hgood : 0 < speed pt.2.2 - pt.1.1 := hpt
    have := station.box.smooth; have := station.box.regular
    unfold rhsSR velocity
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := positivity)).contDiffWithinAt
  have hraw_start_ev : ∀ᶠ q in 𝓝 p, (fun input => rawPath input 0) =ᶠ[𝓝 q] Prod.fst :=
    (hraw_run.mono fun x hx => hx.start).eventually_nhds
  obtain ⟨u, hu_eq, hu_sm⟩ := smooth_scalar_ode_read (base := p) (params := fun q => (q.2, level))
    (paths := rawPath) (start := 0) (stop := len) (pivot := 0)
    hzone_open hrhs_cd (left_mem_Icc.mpr hlen_pos.le) (by
      filter_upwards [hraw_run, hnear_dom, hraw_start_ev] with q hq hdom h0
      exact ⟨contDiffAt_snd.prodMk contDiffAt_const,
        contDiffAt_fst.congr_of_eventuallyEq h0,
        fun t ht => ⟨station.box.speed_pos hdom.1 (hq.track.bounded ht), hq.track.equation t ht⟩⟩)
  let paths : Plane → ℝ → ℝ := fun q t => u (q, t)
  have hpaths_run : ∀ᶠ q in 𝓝 p, station.Run eps q.2 level q.1 (paths q) (rawStop q) := by
    filter_upwards [hraw_run, hu_eq] with q hq huq
    have heq_on : EqOn (paths q) (rawPath q) (Icc 0 len) := fun t ht => (huq t ht).1
    exact ⟨⟨hq.track.length_nonneg, hq.track.floor, hq.track.ceiling,
      fun t ht => by rw [heq_on ht]; exact hq.track.bounded ht,
      fun t ht => by
        have hd := (huq t ht).2
        have hv : rhsSR ((q.2, level), t, u (q, t)) = velocity curve speed eps q.2 level t (paths q t) := rfl
        exact hd.congr_deriv hv⟩,
      (heq_on (left_mem_Icc.mpr hlen_pos.le)).trans hq.start,
      hq.inside,
      (heq_on ⟨hdel.le.trans hq.inside.1.le, hq.inside.2.le⟩).trans hq.hit,
      fun t ht => by
        rw [heq_on ⟨ht.1, ht.2.le.trans hq.inside.2.le⟩]; exact hq.before t ht,
      fun t ht => by
        rw [heq_on ⟨hdel.le.trans (hq.inside.1.le.trans ht.1.le), ht.2⟩]; exact hq.after t ht⟩
  have hrun_p := hpaths_run.self_of_nhds
  -- Pointwise bounds on `u` via contracting ODE estimates
  let G : (Plane × ℝ) × ℝ → ℝ := fun qtw => H₁ qtw / eps
  let rate : ℝ := 3 / 4 * (dcy / eps)
  have hrate_pos : 0 < rate := by positivity
  have hode_ev : ∀ t ∈ Icc (0 : ℝ) len, ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t := by
    intro t ht
    filter_upwards [hu_eq] with q huq
    have hd := (huq t ht).2
    refine hd.congr_deriv ?_
    simp only [G, H₁, middleNormVel, rhsSR, velocity, div_div]; ring
  have hu_mem_K (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) : ((p, t), u (p, t)) ∈ K_ode :=
    ⟨⟨⟨hinit_Icc, abs_le.mp hbias_lt.le⟩, ht⟩, hrun_p.track.bounded ht⟩
  have hG_sm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) : SmoothAt G ((p, t), u (p, t)) :=
    (hH₁_sm _ (hu_mem_K t ht)).mono fun _ h => h.div_const eps
  have hcontract (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) :
      deriv (fun w => G ((p, t), w)) (u (p, t)) ≤ -rate := by
    have hgap_t : |curve (u (p, t)) - (level - t)| ≤ gapMargin small large := by
      have hd := hrun_p.track.decays station.box heps hbias_lt.le ht
      have h0 : |gap curve level (paths p) 0| ≤ gapMargin small large / 2 := by
        rw [gap, hrun_p.start, sub_zero]; exact hinit_gap init hinit
      have hexp : Real.exp (-(dcy / eps * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (div_pos hdcy heps).le ht.1))
      have heps_t : eps / dcy ≤ gapMargin small large / 2 := by
        rw [div_le_iff₀ hdcy]; linarith
      calc |curve (u (p, t)) - (level - t)|
          = |gap curve level (paths p) t| := rfl
        _ ≤ |gap curve level (paths p) 0| * Real.exp (-(dcy / eps * t)) + eps / dcy := hd
        _ ≤ (gapMargin small large / 2) * 1 + gapMargin small large / 2 :=
            add_le_add (mul_le_mul h0 hexp (Real.exp_pos _).le (half_pos hgm).le) heps_t
        _ = gapMargin small large := by ring
    have heq_f : (fun w => G ((p, t), w)) = fun w => velocity curve speed eps bias level t w := by
      funext w; simp only [G, H₁, middleNormVel, velocity, p, div_div]; ring
    rw [heq_f]
    exact station.box.velocity_contracting heps hbias_lt.le (hrun_p.track.bounded ht) hgap_t
  have hbdG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (α : List Plane) (β : ℕ)
      (_ha : 1 ≤ α.length + β) (hb : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤
      M_rate * rate * prodNorm α := by
    have hsm_sl : SmoothAt (fun qz : Plane × ℝ => H₁ ((qz.1, t), qz.2)) (p, u (p, t)) :=
      (hH₁_sm _ (hu_mem_K t ht)).comp (f := fun qz : Plane × ℝ => ((qz.1, t), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    have hsm_ge : SmoothAt (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) (p, u (p, t)) :=
      (hG_sm t ht).comp (f := fun qz : Plane × ℝ => ((qz.1, t), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    have hmul_eq : (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) =
        fun qz => eps⁻¹ * H₁ ((qz.1, t), qz.2) := by
      funext qz; simp [G, div_eq_inv_mul]
    rw [evalPartial_eq_dirDeriv hsm_ge, hmul_eq,
      dirDeriv_const_mul eps⁻¹ hsm_sl, ← evalPartial_eq_dirDeriv hsm_sl,
      abs_mul, abs_of_pos (inv_pos.mpr heps)]
    have hsl := evalPartial_slice_bound (hH₁_sm _ (hu_mem_K t ht))
      (fun xs hxs => hMH eps ⟨heps.le, he1⟩ _ (hu_mem_K t ht) H₁ (by simp) xs hxs) α β hb
    calc eps⁻¹ * |evalPartial (fun qz : Plane × ℝ => H₁ ((qz.1, t), qz.2)) α β p (u (p, t))|
        ≤ eps⁻¹ * (M_H * prodNorm α) := mul_le_mul_of_nonneg_left hsl (inv_pos.mpr heps).le
      _ = M_rate * rate * prodNorm α := by
          unfold M_rate rate; have := hdcy.ne'; have := heps.ne'; field_simp
  have hbdG_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (α : List Plane) (β : ℕ)
      (_ha : 1 ≤ α.length + β) (_hb : α.length + β ≤ 3) (hd : hasDamped isFirstDir α) :
      evalPartial (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t)) = 0 := by
    rw [evalPartial_eq_dirDeriv (show SmoothAt (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) (p, u (p, t)) from
      (hG_sm t ht).comp (f := fun qz : Plane × ℝ => ((qz.1, t), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd)))]
    obtain ⟨v, hv, hvd⟩ := hd
    have hmem : (v, (0 : ℝ)) ∈ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : Plane), (1 : ℝ)) :=
      List.mem_append_left _ (List.mem_map_of_mem hv)
    refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0)) hmem
      ((hG_sm t ht).comp (f := fun qz : Plane × ℝ => ((qz.1, t), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))) ?_
    have hi := middleNormVel_indep_first (level := level) (qtw := ((p, t), u (p, t)))
      station.box.smooth station.box.regular
      (station.box.speed_pos hbias_lt.le (hrun_p.track.bounded ht)) hvd
    have hcont : ContinuousAt (fun qz : Plane × ℝ => ((qz.1, t), qz.2)) (p, u (p, t)) := by fun_prop
    filter_upwards [hcont.tendsto.eventually hi, hcont.tendsto.eventually (hH₁_sm _ (hu_mem_K t ht)).eventually]
      with qz hiz hsmz
    have hfd_in : HasFDerivAt (fun x : Plane × ℝ => ((x.1, t), x.2))
        (((ContinuousLinearMap.fst ℝ Plane ℝ).prod (0 : Plane × ℝ →L[ℝ] ℝ)).prod
          (ContinuousLinearMap.snd ℝ Plane ℝ)) qz :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const t qz)).prodMk hasFDerivAt_snd
    have hfd_sl := (hsmz.self.differentiableAt (by simp)).hasFDerivAt.comp qz hfd_in
    have hfd := (hfd_sl.const_mul eps⁻¹).fderiv
    have h := congrArg (fun L => L (v, 0)) hfd
    have heq_g : (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) =
        fun x => eps⁻¹ * (H₁ ∘ fun x : Plane × ℝ => ((x.1, t), x.2)) x := by
      funext x; simp [G, div_eq_inv_mul]
    rw [heq_g]
    have h' : (fderiv ℝ (fun y : Plane × ℝ => eps⁻¹ * H₁ ((y.1, t), y.2)) qz) (v, 0) =
        eps⁻¹ * (fderiv ℝ H₁ ((qz.1, t), qz.2)) ((v, 0), 0) := by
      simpa [Function.comp_def] using h
    have h0 : (fderiv ℝ (fun y : Plane × ℝ => eps⁻¹ * H₁ ((y.1, t), y.2)) qz) (v, 0) = 0 := by
      rw [h', hiz, mul_zero]
    simpa only [Function.comp_def] using h0
  have hinit_u_eq : (fun q : Plane => u (q, 0)) =ᶠ[𝓝 p] Prod.fst :=
    hpaths_run.mono fun q hq => hq.start
  have hbInit_u (vs : List Plane) (h1 : 1 ≤ vs.length) (_h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => u (q, 0)) p| ≤ 1 * prodNorm vs := by
    rw [(dirDeriv_congr hinit_u_eq).eq_of_nhds]
    have hfst_d (q : Plane) (w : Plane) : dirDeriv [w] (Prod.fst : Plane → ℝ) q = w.1 := by
      change fderiv ℝ (Prod.fst : Plane → ℝ) q w = w.1
      rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).fderiv]; rfl
    match vs with
    | [] => simp at h1
    | [v] =>
      rw [hfst_d p v]
      simpa [prodNorm] using (norm_fst_le v)
    | v :: w :: rest =>
      have hconst_d : ∀ (r : List Plane) (u₀ : Plane),
          dirDeriv (u₀ :: r) (Prod.fst : Plane → ℝ) = fun _ => dirDeriv (u₀ :: r) (Prod.fst : Plane → ℝ) p := by
        intro r
        induction r with
        | nil => intro u₀; funext q; simp only [hfst_d]
        | cons z zs ih =>
          intro u₀; funext q
          have h0 : dirDeriv (z :: zs) (Prod.fst : Plane → ℝ) =
              Function.const Plane (dirDeriv (z :: zs) (Prod.fst : Plane → ℝ) p) := ih z
          change fderiv ℝ (dirDeriv (z :: zs) (Prod.fst : Plane → ℝ)) q u₀ =
            fderiv ℝ (dirDeriv (z :: zs) (Prod.fst : Plane → ℝ)) p u₀
          rw [h0]; simp [fderiv_const]
      have h0 : dirDeriv (w :: rest) (Prod.fst : Plane → ℝ) =
          Function.const Plane (dirDeriv (w :: rest) (Prod.fst : Plane → ℝ) p) := hconst_d rest w
      change |fderiv ℝ (dirDeriv (w :: rest) (Prod.fst : Plane → ℝ)) p v| ≤ _
      rw [h0]; simp [fderiv_const]; have := prodNorm_nonneg rest; positivity
  -- Apply contracting bounds
  have hbu_all (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => u (q, t)) p| ≤ Y * prodNorm vs :=
    dirDeriv_contracting_bound_explicit hrate_pos hMr_nn hu_sm (fun s hs => hG_sm s hs)
      hode_ev hcontract hbdG hbInit_u t ht vs h1 h2
  have hbu_damp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3)
      (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        Y_d * (1 + rate * t) ^ 3 * Real.exp (-(rate * t)) * prodNorm vs := by
    have := dirDeriv_contracting_damped_explicit (damped := isFirstDir) (a := 0) (b := len) (K := 3)
      hrate_pos hMr_nn hY_nn zero_le_one hu_sm (fun s hs => hG_sm s hs) hode_ev hcontract
      hbdG hbdG_zero (fun s hs us hu1 hu2 => hbu_all s hs us hu1 hu2.le)
      (fun us hu1 hu2 _ => hbInit_u us hu1 hu2) t ht vs h1 h2 hd
    simpa only [sub_zero] using this
  -- Apply `ode_evalPartial_bound_of_scaled`
  let H₂ := scaledTimeStep eps H₁ H₁
  let H₃ := scaledTimeStep eps H₁ H₂
  have hode_nhds (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) len) :
      ∀ᶠ q in 𝓝 p, ∀ᶠ τ in 𝓝 t, HasDerivAt (fun s => u (q, s)) (H₁ ((q, τ), u (q, τ)) / eps) τ := by
    filter_upwards [hu_eq] with q huq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have hd := (huq τ (Ioo_subset_Icc_self hτ)).2
    refine hd.congr_deriv ?_
    simp only [H₁, middleNormVel, rhsSR, velocity, div_div]; ring
  have hbdH_ev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (H : (Plane × ℝ) × ℝ → ℝ)
      (hH : H ∈ ({H₁, H₂, H₃} : Set ((Plane × ℝ) × ℝ → ℝ))) (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => H ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M_H * prodNorm α := by
    have hsmH : SmoothAt H ((p, t), u (p, t)) := by
      rcases hH with rfl | rfl | rfl
      · exact hH₁_sm _ (hu_mem_K t ht)
      · exact scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K t ht)) (hH₁_sm _ (hu_mem_K t ht))
      · exact scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K t ht))
          (scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K t ht)) (hH₁_sm _ (hu_mem_K t ht)))
    exact evalPartial_slice_bound hsmH
      (fun xs hxs => hMH eps ⟨heps.le, he1⟩ _ (hu_mem_K t ht) H hH xs hxs) α β hαβ
  have hi1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (v : Plane) (hv : isFirstDir v) :
      ∀ᶠ q in 𝓝 ((p, t), u (p, t)), fderiv ℝ H₁ q ((v, 0), 0) = 0 :=
    middleNormVel_indep_first station.box.smooth station.box.regular
      (station.box.speed_pos hbias_lt.le (hrun_p.track.bounded ht)) hv
  have hu_ep_oo (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) len) (α : List Plane) (β : ℕ)
      (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial u α β p t| ≤ A_u / eps ^ 3 * prodNorm α := by
    have hsmH1 := hH₁_sm _ (hu_mem_K t (Ioo_subset_Icc_self ht))
    exact (ode_evalPartial_bound_of_scaled (damped := isFirstDir) (Y := Y) (Y_exp := Y) (M := M_H)
      heps he1 hY_nn hY_nn hMH_nn (hu_sm t (Ioo_subset_Icc_self ht))
      hsmH1 (scaledTimeStep_smooth hsmH1 hsmH1)
      (scaledTimeStep_smooth hsmH1 (scaledTimeStep_smooth hsmH1 hsmH1))
      rfl rfl (hode_nhds t ht) (hbdH_ev t (Ioo_subset_Icc_self ht))
      (hi1 t (Ioo_subset_Icc_self ht))
      (fun us hu1 hu2 => hbu_all t (Ioo_subset_Icc_self ht) us hu1 hu2)
      (fun us hu1 hu2 _ => hbu_all t (Ioo_subset_Icc_self ht) us hu1 hu2)).1 α β h1 h2
  have hu_ep_cc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) len) (α : List Plane) (β : ℕ)
      (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial u α β p t| ≤ A_u / eps ^ 3 * prodNorm α := by
    have hcont : ContinuousAt (fun τ : ℝ => |evalPartial u α β p τ|) t :=
      ((evalPartial_smooth (α := α) (β := β) (hu_sm t ht)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).abs
    have hcl : t ∈ closure (Ioo (0 : ℝ) len) := by
      rw [closure_Ioo hlen_pos.ne]; exact ht
    have hnt : (𝓝[Ioo (0 : ℝ) len] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun τ hτ => hu_ep_oo τ hτ α β h1 h2)
  -- Even simpler: `ode_evalPartial_bound_of_scaled` takes `hbue` with `Y_exp := 216 * Y_d * exp(-(c_raw / eps))` at `t = rawStop p`!
  have hstop_in : rawStop p ∈ Ioo del len := hrun_p.inside
  have hstop_oo : rawStop p ∈ Ioo (0 : ℝ) len := ⟨hdel.trans hstop_in.1, hstop_in.2⟩
  have hstop_cc : rawStop p ∈ Icc (0 : ℝ) len := Ioo_subset_Icc_self hstop_oo
  set Y_exp_stop := 216 * Y_d * Real.exp (-(c_raw / eps))
  have hYe_nn : 0 ≤ Y_exp_stop := by unfold Y_exp_stop; positivity
  have hbu_damp_stop (us : List Plane) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) (hdu : hasDamped isFirstDir us) :
      |dirDeriv us (fun q => u (q, rawStop p)) p| ≤ Y_exp_stop * prodNorm us := by
    have hbase := hbu_damp (rawStop p) hstop_cc us hu1 hu2 hdu
    have hx_ge : c_raw / eps ≤ rate * rawStop p / 2 := by
      unfold c_raw rate
      have h1 : del ≤ rawStop p := hstop_in.1.le
      have h2 : 0 ≤ dcy / eps := (div_pos hdcy heps).le
      have h3 : 3 / 8 * dcy * del / eps = 3 / 4 * (dcy / eps) * del / 2 := by ring
      rw [h3]
      nlinarith
    have hpoly := poly_exp_cubic_bound (mul_nonneg hrate_pos.le hstop_cc.1)
    have hexp_le : Real.exp (-(rate * rawStop p / 2)) ≤ Real.exp (-(c_raw / eps)) :=
      Real.exp_le_exp.mpr (neg_le_neg hx_ge)
    have hfactor : Y_d * (1 + rate * rawStop p) ^ 3 * Real.exp (-(rate * rawStop p)) ≤ Y_exp_stop := by
      unfold Y_exp_stop
      calc Y_d * (1 + rate * rawStop p) ^ 3 * Real.exp (-(rate * rawStop p))
          = Y_d * ((1 + rate * rawStop p) ^ 3 * Real.exp (-(rate * rawStop p))) := by ring
        _ ≤ Y_d * (216 * Real.exp (-(rate * rawStop p / 2))) :=
            mul_le_mul_of_nonneg_left hpoly hYd_nn
        _ ≤ Y_d * (216 * Real.exp (-(c_raw / eps))) := by gcongr
        _ = 216 * Y_d * Real.exp (-(c_raw / eps)) := by ring
    exact hbase.trans (mul_le_mul_of_nonneg_right hfactor (prodNorm_nonneg us))
  have hu_ep_stop := ode_evalPartial_bound_of_scaled (damped := isFirstDir)
    (Y := Y) (Y_exp := Y_exp_stop) (M := M_H)
    heps he1 hY_nn hYe_nn hMH_nn (hu_sm _ hstop_cc)
    (hH₁_sm _ (hu_mem_K _ hstop_cc))
    (scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K _ hstop_cc)) (hH₁_sm _ (hu_mem_K _ hstop_cc)))
    (scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K _ hstop_cc))
      (scaledTimeStep_smooth (hH₁_sm _ (hu_mem_K _ hstop_cc)) (hH₁_sm _ (hu_mem_K _ hstop_cc))))
    rfl rfl (hode_nhds _ hstop_oo) (hbdH_ev _ hstop_cc)
    (hi1 _ hstop_cc)
    (fun us hu1 hu2 => hbu_all _ hstop_cc us hu1 hu2)
    hbu_damp_stop
  -- Apply implicit differentiation to `u (q, rawStop q) = cut`
  have heq_cut : ∀ᶠ q in 𝓝 p, u (q, rawStop q) = cut := hpaths_run.mono fun q hq => hq.hit
  have hFy_stop : moves small large ≤ |evalPartial u [] 1 p (rawStop p)| := by
    have hd := (hu_eq.self_of_nhds _ hstop_cc).2
    have h2 : |bias| ≤ small := hbias_lt.le
    have h3 := hneg bias h2 level len (paths p) hrun_p.track (rawStop p) (Ioo_subset_Icc_self hstop_in)
    have hvel : velocity curve speed eps bias level (rawStop p) (paths p (rawStop p)) ≤ -moves small large := h3
    have heq_d : evalPartial u [] 1 p (rawStop p) =
        velocity curve speed eps bias level (rawStop p) (u (p, rawStop p)) := by
      simp only [evalPartial, dirDeriv, iteratedDeriv_one]
      rw [hd.deriv]
    rw [heq_d]
    have hlt_neg : velocity curve speed eps bias level (rawStop p) (u (p, rawStop p)) < 0 :=
      hvel.trans_lt (neg_lt_zero.mpr hmu)
    rw [abs_of_neg hlt_neg]
    exact le_neg.mp hvel
  have hstop_gen_raw (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs rawStop p| ≤ C_stop_raw / eps ^ N_stop * prodNorm vs := by
    have hraw := implicit_general_bound_of_evalPartial_explicit (c := cut) (μ := moves small large)
      (M := A_u * (1 / eps ^ 3)) (K := 3) (hu_sm _ hstop_cc) hstop_sm heq_cut hmu
      (mul_nonneg hAu_nn (by positivity)) hFy_stop
      (fun α β ha hb => (hu_ep_stop.1 α β ha hb).trans_eq (by ring)) vs h1 h2
    have hsc := implicitConst_scale_le (μ := moves small large) (A := A_u) (R := 1 / eps ^ 3)
      hmu hAu_nn hR3_ge1 3
    refine hraw.trans (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs))
    exact hsc.trans_eq (by unfold N_stop; rw [one_div_pow, ← pow_mul]; ring)
  have hstop_gen (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs rawStop p| ≤ C_stop / eps ^ N_stop * prodNorm vs :=
    (hstop_gen_raw vs h1 h2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left ..) (pow_pos heps _).le) (prodNorm_nonneg vs))
  have hstop_damp_pre (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3)
      (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs rawStop p| ≤
        C_damp_pre * ((1 / eps) ^ (3 + N_stop * impDampPow 3) * Real.exp (-(c_raw / eps))) * prodNorm vs := by
    have hraw := implicit_damped_bound_of_evalPartial_explicit (damped := isFirstDir) (c := cut)
      (μ := moves small large) (M := A_u * (1 / eps ^ N_stop)) (Y := C_stop_raw * (1 / eps ^ N_stop))
      (M_exp := A_u / eps ^ 3 * Y_exp_stop) (K := 3)
      (hu_sm _ hstop_cc) hstop_sm heq_cut hmu
      (by positivity) (by positivity) (by positivity) hFy_stop
      (fun α β ha hb => (hu_ep_stop.1 α β ha hb).trans (mul_le_mul_of_nonneg_right
        (by have := hpow_mono h3_le_Ns; calc A_u / eps ^ 3 = A_u * (1 / eps ^ 3) := by ring
          _ ≤ A_u * (1 / eps ^ N_stop) := mul_le_mul_of_nonneg_left this hAu_nn) (prodNorm_nonneg α)))
      (fun α β ha hb hda => hu_ep_stop.2 α β ha hb hda)
      (fun us hu1 hu2 => (hstop_gen_raw us hu1 hu2.le).trans_eq (by ring))
      vs h1 h2 hd
    have hsc := implicitDampedConst_scale_le (μ := moves small large) (A := A_u) (Y := C_stop_raw)
      (R := 1 / eps ^ N_stop) hmu hAu_nn hCsr_nn (by have := hpow_mono h3_le_Ns; linarith) 3
    refine hraw.trans (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs))
    calc implicitDampedConst (moves small large) (A_u * (1 / eps ^ N_stop))
            (C_stop_raw * (1 / eps ^ N_stop)) 3 * (A_u / eps ^ 3 * Y_exp_stop)
        ≤ (implicitDampedConst (moves small large) A_u C_stop_raw 3 *
            (1 / eps ^ N_stop) ^ impDampPow 3) *
            (A_u / eps ^ 3 * (216 * Y_d * Real.exp (-(c_raw / eps)))) := by gcongr
      _ = C_damp_pre * ((1 / eps) ^ (3 + N_stop * impDampPow 3) * Real.exp (-(c_raw / eps))) := by
          unfold C_damp_pre
          rw [one_div_pow, ← pow_mul, pow_add, one_div_pow, one_div_pow]
          ring
  have hstop_damp (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3)
      (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs rawStop p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) * prodNorm vs := by
    refine (hstop_damp_pre vs h1 h2 hd).trans (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs))
    calc C_damp_pre * ((1 / eps) ^ (3 + N_stop * impDampPow 3) * Real.exp (-(c_raw / eps)))
        ≤ C_damp_pre * ((1 / eps) ^ N_damp * Real.exp (-(c_raw / eps))) := by
          have hp : (1 / eps) ^ (3 + N_stop * impDampPow 3) ≤ (1 / eps) ^ N_damp :=
            pow_le_pow_right₀ hR1_ge1 (by unfold N_damp; omega)
          gcongr
      _ ≤ C_damp_pre * (((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp * Real.exp (-(c_raw / 2 / eps))) :=
          mul_le_mul_of_nonneg_left (eps_inv_pow_mul_exp_le N_damp hc_raw heps) hCdp_nn
      _ = C_damp_exp * Real.exp (-(c_fin / eps)) := by unfold C_damp_exp c_fin; ring
  -- Now handle `beforeCost` via `moving_inv_speed_bound`
  have hbefore_eq : (fun q => eps * time speed eps q.2 (rawStop q) (paths q)) =ᶠ[𝓝 p]
      fun q => ∫ t in (0 : ℝ)..rawStop q, (speed (u (q, t)) - q.2)⁻¹ := by
    filter_upwards [hpaths_run] with q _
    unfold time
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ heps.ne', one_mul]
  have hcost_res := moving_inv_speed_bound (speed := speed) (u := u) (h := rawStop) (p := p) (K := 3)
    (B_h := C_stop / eps ^ N_stop) (B_u := A_u / eps ^ 3) (M_inv := M_inv)
    (by positivity) (by positivity) hMi_nn hstop_sm
    (by
      rw [abs_of_pos (hdel.trans hstop_in.1)]
      have hlen_le : len ≤ C_stop := (le_max_left len 1).trans (le_max_right C_stop_raw _)
      have hpow_le : eps ^ N_stop ≤ 1 := pow_le_one₀ heps.le he1
      exact hstop_in.2.le.trans (hlen_le.trans
        ((le_div_iff₀ (pow_pos heps N_stop)).mpr (by nlinarith))))
    hstop_gen
    (fun s hs => hu_sm (rawStop p * s) ⟨mul_nonneg hstop_cc.1 hs.1, by
      have h1 : rawStop p * s ≤ rawStop p * 1 := mul_le_mul_of_nonneg_left hs.2 hstop_cc.1
      linarith [hstop_cc.2]⟩)
    (fun s hs α β ha hb =>
      hu_ep_cc (rawStop p * s) ⟨mul_nonneg hstop_cc.1 hs.1, by
        have h1 : rawStop p * s ≤ rawStop p * 1 := mul_le_mul_of_nonneg_left hs.2 hstop_cc.1
        linarith [hstop_cc.2]⟩ α β ha hb)
    (fun s hs => by
      have ht_cc : rawStop p * s ∈ Icc (0 : ℝ) len :=
        ⟨mul_nonneg hstop_cc.1 hs.1, by
          have h1 : rawStop p * s ≤ rawStop p * 1 := mul_le_mul_of_nonneg_left hs.2 hstop_cc.1
          linarith [hstop_cc.2]⟩
      exact hinv_sm (p, u (p, rawStop p * s)) ⟨⟨hinit_Icc, abs_le.mp hbias_lt.le⟩, hrun_p.track.bounded ht_cc⟩)
    (fun s hs α β hαβ => by
      have ht_cc : rawStop p * s ∈ Icc (0 : ℝ) len :=
        ⟨mul_nonneg hstop_cc.1 hs.1, by
          have h1 : rawStop p * s ≤ rawStop p * 1 := mul_le_mul_of_nonneg_left hs.2 hstop_cc.1
          linarith [hstop_cc.2]⟩
      have hmemK : (p, u (p, rawStop p * s)) ∈ K_inv :=
        ⟨⟨hinit_Icc, abs_le.mp hbias_lt.le⟩, hrun_p.track.bounded ht_cc⟩
      rw [evalPartial_eq_dirDeriv (hinv_sm _ hmemK), ← prodNorm_lift_zero α β]
      exact hMi _ hmemK _ (by simp; exact hαβ))
  have hdatum_sm : SmoothAt (fun q => datum curve eps level cut (rawStop q)) p := by
    have hrew : (fun q => datum curve eps level cut (rawStop q)) =
        fun q => (curve cut - level) / eps + eps⁻¹ * rawStop q := by
      funext q; unfold datum; ring
    rw [hrew]
    exact (SmoothAt.const ((curve cut - level) / eps) p).add ((SmoothAt.const eps⁻¹ p).mul hstop_sm)
  have hcost_sm : SmoothAt (fun q => eps * time speed eps q.2 (rawStop q) (paths q)) p := by
    filter_upwards [hcost_res.1, hbefore_eq.eventually_nhds] with q hq heqq
    exact hq.congr_of_eventuallyEq heqq
  refine ⟨paths, rawStop, hpaths_run, hstop_sm, hdatum_sm, hcost_sm, ?_, ?_⟩
  · intro i j h1 h2
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have h1_s : |partialXY i j rawStop p| ≤ C_stop / eps ^ N_stop := by
      simpa [partialXY, hpn_l] using hstop_gen (partialList i j) (by omega) (by omega)
    have h1_d : |partialXY i j (fun q => datum curve eps level cut (rawStop q)) p| ≤ C_stop / eps ^ (N_stop + 1) := by
      have hrew : (fun q => datum curve eps level cut (rawStop q)) =
          fun q => (curve cut - level) / eps + eps⁻¹ * rawStop q := by
        funext q; unfold datum; ring
      rw [partialXY, hrew, dirDeriv_add (SmoothAt.const _ _) ((SmoothAt.const _ _).mul hstop_sm),
        dirDeriv_const _ _ hne, zero_add, dirDeriv_const_mul _ hstop_sm, abs_mul, abs_of_pos (inv_pos.mpr heps)]
      calc eps⁻¹ * |partialXY i j rawStop p|
          ≤ eps⁻¹ * (C_stop / eps ^ N_stop) := mul_le_mul_of_nonneg_left h1_s (inv_pos.mpr heps).le
        _ = C_stop / eps ^ (N_stop + 1) := by rw [pow_succ]; field_simp
    refine ⟨h1_s.trans ?_, h1_d.trans ?_, ?_⟩
    · calc C_stop / eps ^ N_stop
          ≤ C_all / eps ^ N_stop := div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (pow_pos heps _).le
        _ = C_all * (1 / eps ^ N_stop) := by ring
        _ ≤ C_all * (1 / eps ^ N_all) := mul_le_mul_of_nonneg_left (hpow_mono (show N_stop ≤ N_all by unfold N_all; omega)) hC_pos.le
        _ = C_all / eps ^ N_all := by ring
    · calc C_stop / eps ^ (N_stop + 1)
          ≤ C_all / eps ^ (N_stop + 1) := div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (pow_pos heps _).le
        _ = C_all * (1 / eps ^ (N_stop + 1)) := by ring
        _ ≤ C_all * (1 / eps ^ N_all) := mul_le_mul_of_nonneg_left (hpow_mono (le_max_right N_cost (N_stop + 1))) hC_pos.le
        _ = C_all / eps ^ N_all := by ring
    · rw [partialXY, (dirDeriv_congr hbefore_eq).eq_of_nhds]
      have hcb := hcost_res.2 (partialList i j) (by omega)
      rw [hpn_l, mul_one] at hcb
      refine hcb.trans ?_
      have h1' : 1 + C_stop / eps ^ N_stop ≤ (1 + C_stop) / eps ^ N_stop := by
        have : 1 ≤ 1 / eps ^ N_stop := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
        rw [add_div]; linarith
      have h2' : 1 + (1 + (lowerCount 3 : ℝ)) * (A_u / eps ^ 3) * (1 + C_stop / eps ^ N_stop) ^ 3 ≤
          (1 + Y_u_c) / eps ^ (3 + 3 * N_stop) := by
        have hpow_c : (1 + C_stop / eps ^ N_stop) ^ 3 ≤ (1 + C_stop) ^ 3 / eps ^ (3 * N_stop) := by
          calc (1 + C_stop / eps ^ N_stop) ^ 3 ≤ ((1 + C_stop) / eps ^ N_stop) ^ 3 :=
                pow_le_pow_left₀ (by positivity) h1' 3
            _ = (1 + C_stop) ^ 3 / eps ^ (3 * N_stop) := by rw [div_pow, ← pow_mul, mul_comm N_stop 3]
        have h1_p : 1 ≤ 1 / eps ^ (3 + 3 * N_stop) :=
          (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
        calc 1 + (1 + (lowerCount 3 : ℝ)) * (A_u / eps ^ 3) * (1 + C_stop / eps ^ N_stop) ^ 3
            ≤ 1 / eps ^ (3 + 3 * N_stop) +
                (1 + (lowerCount 3 : ℝ)) * (A_u / eps ^ 3) * ((1 + C_stop) ^ 3 / eps ^ (3 * N_stop)) := by gcongr
          _ = (1 + Y_u_c) / eps ^ (3 + 3 * N_stop) := by unfold Y_u_c; rw [pow_add]; field_simp
      calc (2 : ℝ) ^ 3 * (C_stop / eps ^ N_stop) * ((1 + (lowerCount 3 : ℝ)) * M_inv *
              (1 + (1 + (lowerCount 3 : ℝ)) * (A_u / eps ^ 3) * (1 + C_stop / eps ^ N_stop) ^ 3) ^ 3)
          ≤ (2 : ℝ) ^ 3 * (C_stop / eps ^ N_stop) * ((1 + (lowerCount 3 : ℝ)) * M_inv *
              ((1 + Y_u_c) / eps ^ (3 + 3 * N_stop)) ^ 3) := by gcongr
        _ = C_cost / eps ^ N_cost := by
            unfold C_cost B_I_c N_cost
            rw [div_pow, ← pow_mul, mul_comm (3 + 3 * N_stop) 3, pow_add]
            ring
        _ ≤ C_all / eps ^ N_cost :=
            div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (pow_pos heps _).le
        _ = C_all * (1 / eps ^ N_cost) := by ring
        _ ≤ C_all * (1 / eps ^ N_all) :=
            mul_le_mul_of_nonneg_left (hpow_mono (le_max_left N_cost (N_stop + 1))) hC_pos.le
        _ = C_all / eps ^ N_all := by ring
  · intro i j h1 h2
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have hd_l : hasDamped isFirstDir (partialList i j) := hasDamped_partialList_first h1
    have h1_s : |partialXY i j rawStop p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) := by
      simpa [partialXY, hpn_l] using hstop_damp (partialList i j) (by omega) (by omega) hd_l
    refine ⟨h1_s.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (Real.exp_pos _).le), ?_⟩
    have hrew : (fun q => datum curve eps level cut (rawStop q)) =
        fun q => (curve cut - level) / eps + eps⁻¹ * rawStop q := by
      funext q; unfold datum; ring
    rw [partialXY, hrew,
      dirDeriv_add (SmoothAt.const ((curve cut - level) / eps) p) ((SmoothAt.const eps⁻¹ p).mul hstop_sm),
      dirDeriv_const ((curve cut - level) / eps) p hne, zero_add,
      dirDeriv_const_mul eps⁻¹ hstop_sm, abs_mul, abs_of_pos (inv_pos.mpr heps)]
    have hpre := hstop_damp_pre (partialList i j) (by omega) (by omega) hd_l
    rw [hpn_l, mul_one] at hpre
    calc eps⁻¹ * |dirDeriv (partialList i j) rawStop p|
        ≤ eps⁻¹ * (C_damp_pre * ((1 / eps) ^ (3 + N_stop * impDampPow 3) * Real.exp (-(c_raw / eps)))) :=
          mul_le_mul_of_nonneg_left hpre (inv_pos.mpr heps).le
      _ = C_damp_pre * ((1 / eps) ^ N_damp * Real.exp (-(c_raw / eps))) := by
          have hp : (1 / eps) ^ N_damp = eps⁻¹ * ((1 / eps) ^ 3 * (1 / eps) ^ (N_stop * impDampPow 3)) := by
            rw [← pow_add, show N_damp = (3 + N_stop * impDampPow 3) + 1 by unfold N_damp; omega, pow_succ', one_div]
          rw [hp]; ring
      _ ≤ C_damp_pre * (((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp * Real.exp (-(c_raw / 2 / eps))) :=
          mul_le_mul_of_nonneg_left (eps_inv_pow_mul_exp_le N_damp hc_raw heps) hCdp_nn
      _ = C_damp_exp * Real.exp (-(c_fin / eps)) := by unfold C_damp_exp c_fin; ring
      _ ≤ C_all * Real.exp (-(c_fin / eps)) :=
          mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (Real.exp_pos _).le

theorem Station.middle_higher_root {curve speed : ℝ → ℝ} {cut root level scale : ℝ}
    (station : Station curve speed cut root level) (hscale : 0 ≤ scale) :
    ∃ r > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ, ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ init ∈ Icc (root - r) (root + r), ∀ bias ∈ Icc (-(scale * eps)) (scale * eps),
        ∃ (paths : Plane → ℝ → ℝ) (stops : Plane → ℝ),
          (∀ᶠ q in 𝓝 (init, bias), station.Run eps q.2 level q.1 (paths q) (stops q)) ∧
          SmoothAt stops (init, bias) ∧
          SmoothAt (fun q => datum curve eps level cut (stops q)) (init, bias) ∧
          SmoothAt (fun q => eps * time speed eps q.2 (stops q) (paths q)) (init, bias) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j stops (init, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => datum curve eps level cut (stops q)) (init, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => eps * time speed eps q.2 (stops q) (paths q)) (init, bias)| ≤ C / eps ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j stops (init, bias)| ≤ C * Real.exp (-(c / eps)) ∧
            |partialXY i j (fun q => datum curve eps level cut (stops q)) (init, bias)| ≤ C * Real.exp (-(c / eps))) := by
  have hgm := station.box.gapMargin_pos
  have hnear : ∀ᶠ x in 𝓝 root, x ∈ Ioo cut station.hi ∧ |curve x - level| < gapMargin station.small station.large / 2 :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds station.inner)
      ((station.box.smooth.continuous.tendsto root).sub tendsto_const_nhds |>.abs.eventually_lt_const
        (by rw [station.exactLevel, sub_self, abs_zero]; exact half_pos hgm))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := r₀ / 2
  have hmem (x : ℝ) (hx : x ∈ Icc (root - r) (root + r)) : dist x root < r₀ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, show r = r₀ / 2 from rfl]
  obtain ⟨C, hC, c, hc, N, hev⟩ := station.middle_higher hscale
    (fun x hx => (hball (hmem x hx)).1) (fun x hx => (hball (hmem x hx)).2.le)
  exact ⟨r, half_pos hr₀, C, hC, c, hc, N, hev⟩

end LongestPeriod.Branch

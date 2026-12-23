module

public import Canard.RightBranchHigher
public import Canard.VariationBounds
public import Canard.ClosedPrice
public import Canard.TransmissionShift

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical
namespace LongestPeriod.Passage
open LongestPeriod.Higher LongestPeriod.Branch

/-! ### Forward exponentially damped ODE bound (twin of `dirDeriv_gaussian_damped_explicit`) -/

def forwardDampedConst (B span M Y₀ I₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let Ck := forwardDampedConst B span M Y₀ I₀ k
    max Ck (B * I₀ + B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck)

theorem forwardDampedConst_nonneg (B span M Y₀ I₀ : ℝ) (K : ℕ) :
    0 ≤ forwardDampedConst B span M Y₀ I₀ K := by
  induction K with
  | zero => simp [forwardDampedConst]
  | succ k ih => exact le_trans ih (le_max_left ..)

private theorem rate_and_lowerComp_cont_fwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E} {a b : ℝ} {vs : List E}
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t))) :
    ContinuousOn (fun t => deriv (fun w => G ((p, t), w)) (u (p, t))) (Icc a b) ∧
    ContinuousOn (fun t => lowerComp (fun qz : E × ℝ => G ((qz.1, t), qz.2)) vs (fun q => u (q, t)) p) (Icc a b) := by
  have hr_cont : ContinuousOn (fun t => deriv (fun w => G ((p, t), w)) (u (p, t))) (Icc a b) := by
    intro t ht
    have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG t ht)
    have hcomp : ContinuousAt (fun τ : ℝ => evalPartial G [] 1 (p, τ) (u (p, τ))) t :=
      hs.self.continuousAt.comp (f := fun τ : ℝ => ((p, τ), u (p, τ)))
        ((continuousAt_const.prodMk continuousAt_id).prodMk
          ((hu t ht).self.continuousAt.comp (f := fun τ : ℝ => (p, τ))
            (continuousAt_const.prodMk continuousAt_id)))
    exact (show (fun τ => evalPartial G [] 1 (p, τ) (u (p, τ))) =
      fun τ => deriv (fun w => G ((p, τ), w)) (u (p, τ)) by
      funext τ; simp [evalPartial, dirDeriv, iteratedDeriv_one]) ▸ hcomp.continuousWithinAt
  have hf_cont : ContinuousOn
      (fun t => lowerComp (fun qz : E × ℝ => G ((qz.1, t), qz.2)) vs (fun q => u (q, t)) p) (Icc a b) := by
    intro t ht
    have hpath : ContinuousAt (fun τ : ℝ => (p, τ)) t := continuousAt_const.prodMk continuousAt_id
    have h1 : ContinuousAt (fun τ => dirDeriv vs (fun q => G ((q, τ), u (q, τ))) p) t :=
      (dirDeriv_time_smooth (vs := vs)
        (SmoothAt.comp (g := G) (f := fun qt : E × ℝ => (qt, u qt)) (hG t ht)
          ((SmoothAt.of_contDiff contDiff_id).prodMk (hu t ht)))).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath
    have h2 : ContinuousAt (fun τ => dirDeriv vs (fun q => u (q, τ)) p) t :=
      (dirDeriv_time_smooth (vs := vs) (hu t ht)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath
    exact h1.continuousWithinAt.sub ((hr_cont.continuousWithinAt ht).mul h2.continuousWithinAt)
  exact ⟨hr_cont, hf_cont⟩

def gaussExp2 (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (max (gaussExp2 P k) P) (2 + (k + 1) * P + gaussExp2 P k)

theorem dirDeriv_forward_kernel_damped_explicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {damped : E → Prop} {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {φ : ℝ → ℝ} {a b span R B M Y₀ I₀ : ℝ} {K P : ℕ}
    (_order : a ≤ b) (hspan : b - a ≤ span * R) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hY : 0 ≤ Y₀) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hker : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Real.exp (∫ σ in s..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) ≤ B * Real.exp (-(φ t - φ s)))
    (hbG : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t))| ≤ M * R * prodNorm γ)
    (hbG_zero : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K → hasDamped damped γ →
      evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t)) = 0)
    (hby : ∀ t ∈ Icc a b, ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y₀ * R ^ P * prodNorm us)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * R ^ P * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        forwardDampedConst B span M Y₀ I₀ K * R ^ gaussExp2 P K * Real.exp (-(φ t - φ a)) * prodNorm vs := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  induction K with
  | zero => intro _ _ _ h1 h2 _; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht γ β h1 h2 => hbG t ht γ β h1 (Nat.le_succ_of_le h2))
      (fun t ht γ β h1 h2 hd => hbG_zero t ht γ β h1 (Nat.le_succ_of_le h2) hd)
      (fun t ht us h1 h2 => hby t ht us h1 (Nat.lt_succ_of_lt h2))
      (fun vs h1 h2 hd => hbInit vs h1 (Nat.le_succ_of_le h2) hd)
    set Ck := forwardDampedConst B span M Y₀ I₀ k
    set Nk := gaussExp2 P k
    have hCk : 0 ≤ Ck := forwardDampedConst_nonneg B span M Y₀ I₀ k
    set N := max (max Nk P) (2 + (k + 1) * P + Nk)
    set C := max Ck (B * I₀ + B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck)
    intro t ht vs h1 h2 hd
    rcases lt_or_eq_of_le h2 with hlt | heq
    · have hNk : Nk ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ Ck * R ^ Nk * Real.exp (-(φ t - φ a)) * prodNorm vs :=
            hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt) hd
        _ ≤ C * R ^ N * Real.exp (-(φ t - φ a)) * prodNorm vs := by
            have := prodNorm_nonneg vs; gcongr; exact le_max_left ..
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hode_b := dirDeriv_ode_forward_bound (vs := vs) ht.1 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      obtain ⟨hr_cont, hf_cont⟩ := rate_and_lowerComp_cont_fwd (vs := vs)
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ))
      have hint_r : IntegrableOn (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) (uIcc a t) volume := by
        rw [uIcc_of_le ht.1]; exact hr_cont.integrableOn_compact isCompact_Icc
      have hP : ContinuousOn (fun τ => ∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint_r
        rw [uIcc_of_le ht.1] at hprim
        exact (continuousOn_const.sub hprim).congr fun τ hτ => by
          have h1' := hint_r.mono_set (s := uIcc a τ)
            (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
          have h2' := hint_r.mono_set (s := uIcc τ t)
            (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
          change (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) =
            (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) -
            ∫ σ in a..τ, deriv (fun w => G ((p, σ), w)) (u (p, σ))
          linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
      have hK_cont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) (Icc a t) :=
        (Real.continuous_exp.comp_continuousOn hP).mul hf_cont.abs
      set W := Real.exp (-(φ t - φ a))
      have hW_pos : 0 < W := Real.exp_pos _
      set A := B * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck * R ^ (1 + (k + 1) * P + Nk) * prodNorm vs
      have hterm_pt (τ : ℝ) (hτ : τ ∈ Icc a t) :
          Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤ W * A := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        set Ye := Ck * R ^ Nk * Real.exp (-(φ τ - φ a))
        have hlc := lowerComp_tagged_bound (damped := damped) (M := M * R) (Y := Y₀ * R ^ P)
          (M_exp := 0) (Y_exp := Ye) hsmG hsmU hne hd
          (mul_nonneg hM hR_pos.le) (by positivity) le_rfl (by unfold Ye; positivity)
          (fun γ β ha hb => hbG τ (hsub hτ) γ β ha (heq ▸ hb))
          (fun γ β ha hb hda => by rw [hbG_zero τ (hsub hτ) γ β ha (heq ▸ hb) hda, abs_zero, zero_mul])
          (fun us ha hb => hby τ (hsub hτ) us ha (by omega))
          (fun us ha hb hdu => (hprev τ (hsub hτ) us ha (by omega) hdu).trans_eq (by unfold Ye; ring))
        rw [heq, zero_mul, zero_add] at hlc
        have h1Y : 1 + Y₀ * R ^ P ≤ (1 + Y₀) * R ^ P := by
          have : 1 ≤ R ^ P := one_le_pow₀ hR; nlinarith
        have hpow : (1 + Y₀ * R ^ P) ^ (k + 1) ≤ (1 + Y₀) ^ (k + 1) * (R ^ P) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1Y _
        have hexp_merge : Real.exp (-(φ t - φ τ)) * Real.exp (-(φ τ - φ a)) = W := by
          unfold W; rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
              |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|
            ≤ (B * Real.exp (-(φ t - φ τ))) *
              ((lowerCount (k + 1) : ℝ) * (M * R * (1 + Y₀ * R ^ P) ^ (k + 1) * Ye) * prodNorm vs) :=
              mul_le_mul (hker τ (hsub hτ) t ⟨hτ.2, ht.2⟩) hlc (abs_nonneg _) (by positivity)
          _ ≤ (B * Real.exp (-(φ t - φ τ))) *
              ((lowerCount (k + 1) : ℝ) * (M * R * ((1 + Y₀) ^ (k + 1) * (R ^ P) ^ (k + 1)) * Ye) * prodNorm vs) := by
              have := prodNorm_nonneg vs; gcongr
          _ = (Real.exp (-(φ t - φ τ)) * Real.exp (-(φ τ - φ a))) * A := by
              unfold Ye A
              rw [← pow_mul, pow_add, pow_add, pow_one, mul_comm P (k + 1)]; ring
          _ = W * A := by rw [hexp_merge]
      have hint_le : (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          span * R * A * W := by
        have hstep := intervalIntegral.integral_mono_on ht.1 (hK_cont.intervalIntegrable_of_Icc ht.1)
          (intervalIntegrable_const (μ := volume)) hterm_pt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        have hAnn : 0 ≤ A := by unfold A; have := prodNorm_nonneg vs; positivity
        exact hstep.trans ((mul_le_mul_of_nonneg_right (show t - a ≤ span * R by linarith [ht.2, hspan])
          (mul_nonneg hW_pos.le hAnn)).trans_eq (by ring))
      have hPN : P ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      have hAN : 2 + (k + 1) * P + Nk ≤ N := le_max_right _ _
      have hterm1 : Real.exp (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |dirDeriv vs (fun q => u (q, a)) p| ≤
          B * I₀ * R ^ N * W * prodNorm vs := by
        calc Real.exp (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) * |dirDeriv vs (fun q => u (q, a)) p|
            ≤ (B * W) * (I₀ * R ^ P * prodNorm vs) :=
              mul_le_mul (hker a ⟨le_rfl, _order⟩ t ht) (hbInit vs h1 h2 hd) (abs_nonneg _) (by positivity)
          _ ≤ (B * W) * (I₀ * R ^ N * prodNorm vs) := by have := prodNorm_nonneg vs; gcongr
          _ = B * I₀ * R ^ N * W * prodNorm vs := by ring
      have hterm2 : span * R * A * W ≤
          (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) * R ^ N * W * prodNorm vs := by
        unfold A
        have hpow_le : R ^ (2 + (k + 1) * P + Nk) ≤ R ^ N := pow_le_pow_right₀ hR hAN
        have hpow_eq : R * R ^ (1 + (k + 1) * P + Nk) = R ^ (2 + (k + 1) * P + Nk) := by
          rw [← pow_succ']; congr 1; omega
        calc span * R * (B * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck *
              R ^ (1 + (k + 1) * P + Nk) * prodNorm vs) * W
            = (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              (R * R ^ (1 + (k + 1) * P + Nk)) * W * prodNorm vs := by ring
          _ = (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ (2 + (k + 1) * P + Nk) * W * prodNorm vs := by rw [hpow_eq]
          _ ≤ (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ N * W * prodNorm vs := by
                have hnn : 0 ≤ (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) := by
                  have hspan_nn : 0 ≤ span := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr _order).trans hspan) hR_pos
                  positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le hnn) hW_pos.le) (prodNorm_nonneg vs)
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ B * I₀ * R ^ N * W * prodNorm vs +
            (B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) * R ^ N * W * prodNorm vs :=
            hode_b.trans (add_le_add hterm1 (hint_le.trans hterm2))
        _ = (B * I₀ + B * span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ N * W * prodNorm vs := by ring
        _ ≤ C * R ^ N * W * prodNorm vs :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hW_pos.le)
                (prodNorm_nonneg vs)

/-! ### Compact derivative bounds on normalized fold functions -/

private theorem fold_core_bounds {fast slow : ℝ → ℝ} {fold height lower upper size eta_max b_max : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hsize : 0 < size) (_heta_max : 0 < eta_max)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ a : ℝ, |a| ≤ b_max → 0 < a - slow (fold + z)) :
    ∃ M₀ ≥ 0,
      (∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀) ∧
      (∀ a ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
        ∀ α : List Plane, α.length ≤ 3 →
          |dirDeriv α (fun az : Plane => (az.1 - slow (fold + az.2))⁻¹) (a, z)| ≤ M₀ * prodNorm α) ∧
      (∀ a ∈ Icc (-b_max) b_max, ∀ y ∈ Icc (height - eta_max) (height + eta_max),
        ∀ z ∈ Icc (-size) size, ∀ α : List Sample, α.length ≤ 3 →
          |dirDeriv α (fun ayz : Sample => slopeGradient fast slow ((ayz.1.1, ayz.1.2), fold + ayz.2))
            ((a, y), z)| ≤ M₀ * prodNorm α) ∧
      (∀ a ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
        ∀ α : List Plane, α.length ≤ 3 →
          |dirDeriv α (fun az : Plane => density slow az.1 (fold + az.2)) (a, z)| ≤ M₀ * prodNorm α) := by
  let K₁ : Set ℝ := Icc (-size) size
  let K₂ : Set Plane := Icc (-b_max) b_max ×ˢ Icc (-size) size
  let K₃ : Set Sample := (Icc (-b_max) b_max ×ˢ Icc (height - eta_max) (height + eta_max)) ×ˢ Icc (-size) size
  have hK₁ : IsCompact K₁ := isCompact_Icc
  have hK₂ : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
  have hK₃ : IsCompact K₃ := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hK₁_ne : K₁.Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  have hphi_cd : ContDiff ℝ ∞ (phi fast fold) := shape.phi_smooth
  have hinv_sm : ∀ x ∈ K₂, SmoothAt (fun az : Plane => (az.1 - slow (fold + az.2))⁻¹) x := by
    intro x hx
    have hpos : 0 < x.1 - slow (fold + x.2) := hsp_lb x.2 (abs_le.mpr hx.2) x.1 (abs_le.mpr hx.1)
    have hne_ev : ∀ᶠ az : Plane in 𝓝 x, az.1 - slow (fold + az.2) ≠ 0 :=
      (by have := control.smooth.continuous; fun_prop : Continuous fun az : Plane => az.1 - slow (fold + az.2))
        |>.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hpos.ne')
    filter_upwards [hne_ev] with az haz
    have := control.smooth
    exact (show ContDiffAt ℝ ∞ (fun p : Plane => p.1 - slow (fold + p.2)) az by fun_prop).inv haz
  have hgrad_sm : ∀ x ∈ K₃, SmoothAt (fun ayz : Sample => slopeGradient fast slow ((ayz.1.1, ayz.1.2), fold + ayz.2)) x := by
    intro x hx
    have hpos : 0 < x.1.1 - slow (fold + x.2) := hsp_lb x.2 (abs_le.mpr hx.2) x.1.1 (abs_le.mpr hx.1.1)
    have hne_ev : ∀ᶠ ayz : Sample in 𝓝 x, 0 < ayz.1.1 - slow (fold + ayz.2) :=
      (by have := control.smooth.continuous; fun_prop : Continuous fun ayz : Sample => ayz.1.1 - slow (fold + ayz.2))
        |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [hne_ev] with ayz hayz
    exact (gradient_smooth shape control ((ayz.1.1, ayz.1.2), fold + ayz.2) hayz).comp ayz
      (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
  have hdens_sm : ∀ x ∈ K₂, SmoothAt (fun az : Plane => density slow az.1 (fold + az.2)) x := by
    intro x hx
    have hpos : 0 < x.1 - slow (fold + x.2) := hsp_lb x.2 (abs_le.mpr hx.2) x.1 (abs_le.mpr hx.1)
    have hne_ev : ∀ᶠ az : Plane in 𝓝 x, 0 < az.1 - slow (fold + az.2) :=
      (by have := control.smooth.continuous; fun_prop : Continuous fun az : Plane => az.1 - slow (fold + az.2))
        |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [hne_ev] with az haz
    exact (price_smooth control (point := ((az.1, (0 : ℝ)), fold + az.2)) haz).comp az
      (f := fun q : Plane => ((q.1, (0 : ℝ)), fold + q.2))
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk (contDiffAt_const.add contDiffAt_snd))
  have hphi_bd : ∃ B₀ ≥ 0, ∀ z ∈ K₁, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ B₀ := by
    have hsingle (k : ℕ) : ∃ b ≥ 0, ∀ z ∈ K₁, |iteratedDeriv k (phi fast fold) z| ≤ b := by
      have hcont : ContinuousOn (fun z => |iteratedDeriv k (phi fast fold) z|) K₁ :=
        (hphi_cd.continuous_iteratedDeriv k (by simp)).abs.continuousOn
      obtain ⟨z₀, _, hz₀⟩ := hK₁.exists_isMaxOn hK₁_ne hcont
      exact ⟨|iteratedDeriv k (phi fast fold) z₀|, abs_nonneg _, fun z hz => hz₀ hz⟩
    choose b hb_nn hb using hsingle
    refine ⟨∑ k ∈ Finset.range 4, b k, Finset.sum_nonneg fun k _ => hb_nn k, fun z hz k hk => ?_⟩
    exact (hb k z hz).trans (Finset.single_le_sum (fun m _ => hb_nn m) (Finset.mem_range.mpr (by omega)))
  obtain ⟨B₀, hB₀, hphi⟩ := hphi_bd
  obtain ⟨B₁, hB₁, hinv⟩ := smooth_compact_dirDeriv_bound hK₂ hinv_sm 3
  obtain ⟨B₂, hB₂, hgrad⟩ := smooth_compact_dirDeriv_bound hK₃ hgrad_sm 3
  obtain ⟨B₃, hB₃, hdens⟩ := smooth_compact_dirDeriv_bound hK₂ hdens_sm 3
  let M₀ := max (max B₀ B₁) (max B₂ B₃)
  refine ⟨M₀, le_trans hB₀ ((le_max_left _ _).trans (le_max_left _ _)),
    fun z hz k hk => (hphi z hz k hk).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun a ha z hz α hα => (hinv (a, z) ⟨ha, hz⟩ α hα).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (prodNorm_nonneg α)),
    fun a ha y hy z hz α hα => (hgrad ((a, y), z) ⟨⟨ha, hy⟩, hz⟩ α hα).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (prodNorm_nonneg α)),
    fun a ha z hz α hα => (hdens (a, z) ⟨ha, hz⟩ α hα).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (prodNorm_nonneg α))⟩

private theorem dirDeriv_snd_1d_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {p : E} {y M : ℝ} (_hM : 0 ≤ M) (hf : SmoothAt f y)
    (hbf : ∀ k ≤ 3, |iteratedDeriv k f y| ≤ M)
    (us : List (E × ℝ)) (hu : us.length ≤ 3) :
    |dirDeriv us (fun qz : E × ℝ => f qz.2) (p, y)| ≤ M * prodNorm us := by
  have hpush : ∀ (xs : List (E × ℝ)) (qz : E × ℝ), SmoothAt f qz.2 →
      dirDeriv xs (fun x : E × ℝ => f x.2) qz = (xs.map Prod.snd).prod * iteratedDeriv xs.length f qz.2 := by
    intro xs
    induction xs with
    | nil => intro _ _; simp [dirDeriv]
    | cons v xs ih =>
      intro qz hqz
      have hn : dirDeriv xs (fun x : E × ℝ => f x.2) =ᶠ[𝓝 qz]
          fun x => (xs.map Prod.snd).prod * iteratedDeriv xs.length f x.2 :=
        (continuousAt_snd.tendsto.eventually hqz.eventually).mono fun x hx => ih x hx
      change fderiv ℝ (dirDeriv xs (fun x : E × ℝ => f x.2)) qz v = _
      rw [hn.fderiv_eq]
      have hd_it : HasDerivAt (iteratedDeriv xs.length f) (iteratedDeriv (xs.length + 1) f qz.2) qz.2 := by
        rw [iteratedDeriv_succ]
        have hsm_k : SmoothAt (fun x : ℝ × ℝ => evalPartial (fun y : ℝ × ℝ => f y.2) [] xs.length x.1 x.2) (0, qz.2) :=
          evalPartial_smooth (G := fun y : ℝ × ℝ => f y.2) (α := []) (β := xs.length)
            (SmoothAt.comp (g := f) (f := Prod.snd) (p := ((0 : ℝ), qz.2)) hqz (SmoothAt.of_contDiff contDiff_snd))
        have h1d : ContDiffAt ℝ ∞ (iteratedDeriv xs.length f) qz.2 :=
          hsm_k.self.comp qz.2 (contDiffAt_const.prodMk contDiffAt_id)
        exact (h1d.differentiableAt (by simp)).hasDerivAt
      have hfd := (hd_it.hasFDerivAt.comp qz (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := qz))).const_mul
        (xs.map Prod.snd).prod
      have hval := congrArg (fun L => L v) hfd.fderiv
      simpa only [Function.comp_def, smul_eq_mul, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, List.map_cons, List.prod_cons,
        List.length_cons, mul_assoc, mul_left_comm, mul_comm] using hval
  have hpl : ∀ xs : List (E × ℝ), |(xs.map Prod.snd).prod| ≤ prodNorm xs := by
    intro xs; induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
      exact mul_le_mul (norm_snd_le v) ih (abs_nonneg _) (norm_nonneg v)
  rw [hpush us (p, y) hf, abs_mul]
  exact (mul_le_mul (hpl us) (hbf us.length hu) (abs_nonneg _) (prodNorm_nonneg us)).trans_eq (mul_comm _ _)

private theorem dirDeriv_bias_scale_bound {invF : Plane → ℝ} {p : Plane} {y delta M : ℝ}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hM : 0 ≤ M)
    (hinv_sm : SmoothAt invF (p.2, delta * y))
    (hinv_bd : ∀ α : List Plane, α.length ≤ 3 → |dirDeriv α invF (p.2, delta * y)| ≤ M * prodNorm α)
    (us : List (Plane × ℝ)) (hu : us.length ≤ 3) :
    |dirDeriv us (fun qz : Plane × ℝ => invF (qz.1.2, delta * qz.2)) (p, y)| ≤ M * prodNorm us := by
  let L : Plane × ℝ →L[ℝ] Plane :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
      (delta • ContinuousLinearMap.snd ℝ Plane ℝ)
  have hL_norm (v : Plane × ℝ) : ‖L v‖ ≤ ‖v‖ := by
    change ‖(v.1.2, delta * v.2)‖ ≤ ‖v‖
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (norm_snd_le v.1).trans (norm_fst_le v)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hdelta]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans (norm_snd_le v)
  have hpush : ∀ (xs : List (Plane × ℝ)) (qz : Plane × ℝ), SmoothAt invF (L qz) →
      dirDeriv xs (fun x => invF (L x)) qz = dirDeriv (xs.map L) invF (L qz) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons v xs ih =>
      intro qz hqz
      have hn : dirDeriv xs (fun x => invF (L x)) =ᶠ[𝓝 qz] fun x => dirDeriv (xs.map L) invF (L x) :=
        (L.continuous.continuousAt.tendsto.eventually hqz.eventually).mono fun x hx => ih x hx
      change fderiv ℝ (dirDeriv xs (fun x => invF (L x))) qz v =
        fderiv ℝ (dirDeriv (xs.map L) invF) (L qz) (L v)
      rw [hn.fderiv_eq]
      have hcomp := ((dirDeriv_smooth (vs := xs.map L) hqz).self.differentiableAt (by simp)).hasFDerivAt.comp
        qz L.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using congrArg (fun T => T v) hcomp.fderiv
  have hpn_le : ∀ xs : List (Plane × ℝ), prodNorm (xs.map L) ≤ prodNorm xs := by
    intro xs; induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, prodNorm_cons]
      exact mul_le_mul (hL_norm v) ih (prodNorm_nonneg _) (norm_nonneg v)
  have hL_eq : L (p, y) = (p.2, delta * y) := rfl
  rw [show (fun qz : Plane × ℝ => invF (qz.1.2, delta * qz.2)) = fun qz => invF (L qz) from rfl,
    hpush us (p, y) (hL_eq ▸ hinv_sm), hL_eq]
  exact (hinv_bd (us.map L) (by simp; exact hu)).trans
    (mul_le_mul_of_nonneg_left (hpn_le us) hM)

private theorem dirDeriv_comp_fst_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {p : E} {y : F} {M : ℝ}
    (hM : 0 ≤ M) (hf : SmoothAt f p)
    (hbf : ∀ α : List E, α.length ≤ 3 → |dirDeriv α f p| ≤ M * prodNorm α)
    (us : List (E × F)) (hu : us.length ≤ 3) :
    |dirDeriv us (fun qz : E × F => f qz.1) (p, y)| ≤ M * prodNorm us := by
  have hpush : ∀ (xs : List (E × F)) (qz : E × F), SmoothAt f qz.1 →
      dirDeriv xs (fun x : E × F => f x.1) qz = dirDeriv (xs.map Prod.fst) f qz.1 := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons v xs ih =>
      intro qz hqz
      have hn : dirDeriv xs (fun x : E × F => f x.1) =ᶠ[𝓝 qz] fun x => dirDeriv (xs.map Prod.fst) f x.1 :=
        (continuousAt_fst.tendsto.eventually hqz.eventually).mono fun x hx => ih x hx
      change fderiv ℝ (dirDeriv xs (fun x : E × F => f x.1)) qz v =
        fderiv ℝ (dirDeriv (xs.map Prod.fst) f) qz.1 v.1
      rw [hn.fderiv_eq]
      have hcomp := ((dirDeriv_smooth (vs := xs.map Prod.fst) hqz).self.differentiableAt (by simp)).hasFDerivAt.comp
        qz (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := F) (p := qz))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] using
        congrArg (fun T => T v) hcomp.fderiv
  have hpn_f : ∀ xs : List (E × F), prodNorm (xs.map Prod.fst) ≤ prodNorm xs := by
    intro xs; induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, prodNorm_cons]
      exact mul_le_mul (norm_fst_le v) ih (prodNorm_nonneg _) (norm_nonneg v)
  rw [hpush us (p, y) hf]
  exact (hbf (us.map Prod.fst) (by simp; exact hu)).trans (mul_le_mul_of_nonneg_left (hpn_f us) hM)

private theorem slope_dirDeriv_bound {fast slow : ℝ → ℝ} {fold delta eta a t y size b_max M₀ : ℝ}
    {p : Plane}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta) (hM₀ : 0 ≤ M₀)
    (ha : a ∈ Icc (-b_max) b_max) (ht : |t| ≤ eta / delta ^ 2)
    (hy : |y| ≤ wall (eta / delta ^ 2)) (hzy : |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hsm_slow : ContDiff ℝ ∞ slow) (hsm_phi : ContDiff ℝ ∞ (phi fast fold))
    (hbias_eq : p.2 = a)
    (us : List (Plane × ℝ)) (hu : us.length ≤ 3) :
    |dirDeriv us (fun qz : Plane × ℝ => slope fast slow fold (inner delta qz.1.2) t qz.2) (p, y)| ≤
      64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) * (1 / delta ^ 2) * prodNorm us := by
  let invF : Plane → ℝ := fun bz => (bz.1 - slow (fold + bz.2))⁻¹
  let numF : ℝ → ℝ := fun w => t + w ^ 2 * phi fast fold (delta * w)
  let slF : Plane × ℝ → ℝ := fun qz => numF qz.2 * invF (qz.1.2, delta * qz.2)
  have hrew : (fun qz : Plane × ℝ => slope fast slow fold (inner delta qz.1.2) t qz.2) = slF := by
    funext qz; simp [slF, numF, invF, slope, numerator, speed, inner, div_eq_mul_inv]
  rw [hrew]
  have hpos_sp : 0 < a - slow (fold + delta * y) := hsp_lb (delta * y) hzy a (abs_le.mpr ha)
  have hsm_inv : SmoothAt invF (a, delta * y) := by
    have hne_ev : ∀ᶠ bz : Plane in 𝓝 (a, delta * y), bz.1 - slow (fold + bz.2) ≠ 0 :=
      (by have := hsm_slow.continuous; fun_prop : Continuous fun bz : Plane => bz.1 - slow (fold + bz.2))
        |>.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hpos_sp.ne')
    filter_upwards [hne_ev] with bz hbz
    exact (show ContDiffAt ℝ ∞ (fun p : Plane => p.1 - slow (fold + p.2)) bz by fun_prop).inv hbz
  have hsm_num : SmoothAt numF y := by
    unfold numF
    exact SmoothAt.of_contDiff (show ContDiff ℝ ∞ (fun w : ℝ => t + w ^ 2 * phi fast fold (delta * w)) by fun_prop)
  have hsm_n1 : SmoothAt (fun qz : Plane × ℝ => numF qz.2) (p, y) :=
    hsm_num.comp (f := Prod.snd) (SmoothAt.of_contDiff contDiff_snd)
  have hsm_i1 : SmoothAt (fun qz : Plane × ℝ => invF (qz.1.2, delta * qz.2)) (p, y) := by
    have : (p.2, delta * y) = (a, delta * y) := by rw [hbias_eq]
    exact (this ▸ hsm_inv).comp (f := fun qz : Plane × ℝ => (qz.1.2, delta * qz.2))
      (((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).prodMk
        ((SmoothAt.const delta _).mul (SmoothAt.of_contDiff contDiff_snd)))
  have hsm_sl : SmoothAt slF (p, y) := hsm_n1.mul hsm_i1
  have hphi_chain (k : ℕ) (hk : k ≤ 3) : |iteratedDeriv k (fun w : ℝ => phi fast fold (delta * w)) y| ≤ M₀ := by
    have hmul : iteratedDeriv k (fun w : ℝ => phi fast fold (delta * w)) y =
        delta ^ k * iteratedDeriv k (phi fast fold) (delta * y) := by
      have h := iteratedDeriv_comp_const_mul (n := k) (f := phi fast fold)
        (hsm_phi.of_le (by simp)) delta
      simpa only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] using congrFun h y
    rw [hmul, abs_mul, abs_of_pos (pow_pos hdelta k)]
    exact (mul_le_mul (pow_le_one₀ hdelta.le hd1) (hphi_bd (delta * y) (abs_le.mp hzy) k hk)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M₀)
  have h_et_nn : 0 ≤ eta := by nlinarith [hdelta, hd2]
  have hcap_nn : 0 ≤ eta / delta ^ 2 := by positivity
  have h1_d2 : 1 ≤ 1 / delta ^ 2 := (one_le_div (pow_pos hdelta 2)).mpr (pow_le_one₀ hdelta.le hd1)
  have hsqrt_bd : wall (eta / delta ^ 2) ≤ 3 * (1 + eta) / delta := by
    have hsq : wall (eta / delta ^ 2) ^ 2 ≤ (3 * (1 + eta) / delta) ^ 2 := by
      rw [wall_sq hcap_nn, div_pow, mul_pow, le_div_iff₀ (pow_pos hdelta 2)]
      have h1 : delta ^ 2 * (9 * (1 + eta / delta ^ 2)) = 9 * (delta ^ 2 + eta) := by field_simp
      nlinarith [hd1, hd2, hdelta.le]
    exact le_of_sq_le_sq hsq (by positivity)
  have hy_bd : |y| ≤ 3 * (1 + eta) / delta := hy.trans hsqrt_bd
  have hnum_1d (k : ℕ) (hk : k ≤ 3) :
      |iteratedDeriv k numF y| ≤ 8 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (1 / delta ^ 2) := by
    have hsq_p (m : ℕ) (hm : m ≤ 3) : |iteratedDeriv m (fun w : ℝ => w ^ 2) y| ≤ 12 * (1 + eta) / delta ^ 2 := by
      have hd_pow1 : deriv (fun w : ℝ => w ^ 2) = fun w => 2 * w := by
        funext w
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w) w := by simpa [pow_one] using hasDerivAt_pow 2 w
        exact hp.deriv
      have hd_pow2 : iteratedDeriv 2 (fun w : ℝ => w ^ 2) = fun _ => 2 := by
        funext w; rw [iteratedDeriv_succ, iteratedDeriv_one, hd_pow1]; simp
      have hd_pow3 : iteratedDeriv 3 (fun w : ℝ => w ^ 2) y = 0 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd_pow2]; simp
      match m with
      | 0 =>
        simp only [iteratedDeriv_zero, abs_pow]
        calc |y| ^ 2 ≤ wall (eta / delta ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
          _ = 9 * (1 + eta / delta ^ 2) := wall_sq hcap_nn
          _ = 9 * (delta ^ 2 + eta) / delta ^ 2 := by field_simp
          _ ≤ 12 * (1 + eta) / delta ^ 2 := div_le_div_of_nonneg_right (by nlinarith [hd1, hdelta]) (pow_pos hdelta 2).le
      | 1 =>
        rw [iteratedDeriv_one, hd_pow1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1d : 1 / delta ≤ 1 / delta ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hdelta 2) (by nlinarith [hdelta, hd1])
        calc 2 * |y| ≤ 2 * (3 * (1 + eta) / delta) := mul_le_mul_of_nonneg_left hy_bd (by norm_num)
          _ = 6 * (1 + eta) * (1 / delta) := by ring
          _ ≤ 12 * (1 + eta) * (1 / delta ^ 2) := mul_le_mul (by linarith) h1d (by positivity) (by positivity)
          _ = 12 * (1 + eta) / delta ^ 2 := by ring
      | 2 =>
        rw [hd_pow2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ≤ 12 * (1 + eta) * 1 := by linarith
          _ ≤ 12 * (1 + eta) * (1 / delta ^ 2) := mul_le_mul_of_nonneg_left h1_d2 (by positivity)
          _ = 12 * (1 + eta) / delta ^ 2 := by ring
      | 3 => rw [hd_pow3, abs_zero]; positivity
    have hprod_1d (m : ℕ) (hm : m ≤ 3) :
        |iteratedDeriv m (fun w : ℝ => w ^ 2 * phi fast fold (delta * w)) y| ≤
          8 * (12 * (1 + eta) / delta ^ 2) * M₀ := by
      have hcd_w2 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun w : ℝ => w ^ 2) y :=
        (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ => w ^ 2)).contDiffAt.of_le (by simp)
      have hcd_ph : ContDiffAt ℝ (m : WithTop ℕ∞) (fun w : ℝ => phi fast fold (delta * w)) y :=
        (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ => phi fast fold (delta * w))).contDiffAt.of_le (by simp)
      have heq_l : iteratedDeriv m (fun w : ℝ => w ^ 2 * phi fast fold (delta * w)) y =
          ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * iteratedDeriv r (fun w : ℝ => w ^ 2) y *
              iteratedDeriv (m - r) (fun w : ℝ => phi fast fold (delta * w)) y :=
        iteratedDeriv_mul hcd_w2 hcd_ph
      rw [heq_l]
      have hsum_c : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      have h2m : (2 : ℝ) ^ m ≤ 8 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
      calc |∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * iteratedDeriv r (fun w : ℝ => w ^ 2) y *
                iteratedDeriv (m - r) (fun w : ℝ => phi fast fold (delta * w)) y|
          ≤ ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * |iteratedDeriv r (fun w : ℝ => w ^ 2) y| *
                |iteratedDeriv (m - r) (fun w : ℝ => phi fast fold (delta * w)) y| :=
            (Finset.abs_sum_le_sum_abs ..).trans_eq (Finset.sum_congr rfl fun r _ => by
              simp only [abs_mul, Nat.abs_cast])
        _ ≤ ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * (12 * (1 + eta) / delta ^ 2) * M₀ :=
            Finset.sum_le_sum fun r hr => by
              have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq_p r (hr_le.trans hm)) (Nat.cast_nonneg _))
                (hphi_chain (m - r) (by omega)) (abs_nonneg _) (by positivity)
        _ = (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) * (12 * (1 + eta) / delta ^ 2) * M₀ := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ 8 * (12 * (1 + eta) / delta ^ 2) * M₀ := by
            rw [hsum_c]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m (by positivity)) hM₀
    have hcd_term : ContDiffAt ℝ (k : WithTop ℕ∞) (fun w : ℝ => w ^ 2 * phi fast fold (delta * w)) y :=
      (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ => w ^ 2 * phi fast fold (delta * w))).contDiffAt.of_le (by simp)
    have hadd_1d : iteratedDeriv k numF y =
        iteratedDeriv k (fun _ : ℝ => t) y +
        iteratedDeriv k (fun w : ℝ => w ^ 2 * phi fast fold (delta * w)) y :=
      iteratedDeriv_add contDiffAt_const hcd_term
    rw [hadd_1d]
    have ht_k : |iteratedDeriv k (fun _ : ℝ => t) y| ≤ eta / delta ^ 2 := by
      cases k with
      | zero => simpa using ht
      | succ n => rw [iteratedDeriv_const]; simp; positivity
    refine ((abs_add_le ..).trans (add_le_add ht_k (hprod_1d k hk))).trans ?_
    have hrew_r : eta / delta ^ 2 + 8 * (12 * (1 + eta) / delta ^ 2) * M₀ =
        (eta + 8 * 12 * (1 + eta) * M₀) * (1 / delta ^ 2) := by ring
    rw [hrew_r]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  set Mn := 8 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (1 / delta ^ 2)
  have hMn_nn : 0 ≤ Mn := by unfold Mn; positivity
  have hM1_nn : 0 ≤ M₀ + 1 := by linarith
  have hprod := dirDeriv_product_bound (vs := us) hsm_n1 hsm_i1 hMn_nn hM1_nn
    (fun ws hws => dirDeriv_snd_1d_bound hMn_nn hsm_num hnum_1d ws (by omega))
    (fun ws hws => dirDeriv_bias_scale_bound hdelta hd1 hM1_nn (hbias_eq ▸ hsm_inv)
      (fun γ hγ => (hinv_bd p.2 (hbias_eq ▸ ha) (delta * y) (abs_le.mp hzy) γ hγ).trans
        (mul_le_mul_of_nonneg_right (by linarith) (prodNorm_nonneg γ)))
      ws (by omega))
  have h2p : (2 : ℝ) ^ us.length ≤ 8 :=
    (pow_le_pow_right₀ (by norm_num) hu).trans_eq (by norm_num)
  refine hprod.trans ?_
  calc (2 : ℝ) ^ us.length * Mn * (M₀ + 1) * prodNorm us
      ≤ 8 * Mn * (M₀ + 1) * prodNorm us := by have := prodNorm_nonneg us; gcongr
    _ = 64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) * (1 / delta ^ 2) * prodNorm us := by
        unfold Mn; ring

/-! ### Helper: `dirDeriv` of linear-in-`q` scaled slope `c(q) * slope(t(q, σ), y)` -/

private theorem affine_mul_slope_evalPartial_bound {fast slow : ℝ → ℝ}
    {fold delta eta a y size b_max M₀ C_c : ℝ} {p : Plane}
    {cFn tFn : Plane → ℝ}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta) (hM₀ : 0 ≤ M₀) (hCc : 0 ≤ C_c)
    (ha : a ∈ Icc (-b_max) b_max) (hbias_eq : p.2 = a)
    (hy : |y| ≤ wall (eta / delta ^ 2)) (hzy : |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hsm_slow : ContDiff ℝ ∞ slow) (hsm_phi : ContDiff ℝ ∞ (phi fast fold))
    (hc_sm : SmoothAt cFn p) (ht_sm : SmoothAt tFn p)
    (ht_abs : |tFn p| ≤ eta / delta ^ 2)
    (hc_bd : ∀ α : List Plane, α.length ≤ 3 → |dirDeriv α cFn p| ≤ C_c * (1 / delta ^ 2) * prodNorm α)
    (ht_bd : ∀ α : List Plane, 1 ≤ α.length → α.length ≤ 3 → |dirDeriv α tFn p| ≤ C_c * (1 / delta ^ 2) * prodNorm α)
    (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
    |evalPartial (fun qz : Plane × ℝ => cFn qz.1 * slope fast slow fold (inner delta qz.1.2) (tFn qz.1) qz.2)
        α β p y| ≤
      8 * (C_c * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀)) *
        (1 / delta ^ 4) * prodNorm α := by
  let invF : Plane → ℝ := fun bz => (bz.1 - slow (fold + bz.2))⁻¹
  let slF : Plane × ℝ → ℝ := fun qz => slope fast slow fold (inner delta qz.1.2) (tFn qz.1) qz.2
  have hpos_sp : 0 < a - slow (fold + delta * y) := hsp_lb (delta * y) hzy a (abs_le.mpr ha)
  have hsm_inv : SmoothAt invF (a, delta * y) := by
    have hne_ev : ∀ᶠ bz : Plane in 𝓝 (a, delta * y), bz.1 - slow (fold + bz.2) ≠ 0 :=
      (by have := hsm_slow.continuous; fun_prop : Continuous fun bz : Plane => bz.1 - slow (fold + bz.2))
        |>.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hpos_sp.ne')
    filter_upwards [hne_ev] with bz hbz
    exact (show ContDiffAt ℝ ∞ (fun q : Plane => q.1 - slow (fold + q.2)) bz by fun_prop).inv hbz
  have hsm_i1 : SmoothAt (fun qz : Plane × ℝ => invF (qz.1.2, delta * qz.2)) (p, y) := by
    have : (p.2, delta * y) = (a, delta * y) := by rw [hbias_eq]
    exact (this ▸ hsm_inv).comp (f := fun qz : Plane × ℝ => (qz.1.2, delta * qz.2))
      (((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).prodMk
        ((SmoothAt.const delta _).mul (SmoothAt.of_contDiff contDiff_snd)))
  have hsm_t0 : SmoothAt (fun qz : Plane × ℝ => tFn qz.1) (p, y) :=
    ht_sm.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)
  have hsm_c0 : SmoothAt (fun qz : Plane × ℝ => cFn qz.1) (p, y) :=
    hc_sm.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)
  have hsm_core : SmoothAt (fun qz : Plane × ℝ => slope fast slow fold (inner delta qz.1.2) (tFn p) qz.2) (p, y) := by
    have hrew : (fun qz : Plane × ℝ => slope fast slow fold (inner delta qz.1.2) (tFn p) qz.2) =
        fun qz => (tFn p + qz.2 ^ 2 * phi fast fold (delta * qz.2)) * invF (qz.1.2, delta * qz.2) := by
      funext qz; simp [invF, slope, numerator, speed, inner, div_eq_mul_inv]
    rw [hrew]
    exact (SmoothAt.of_contDiff (by fun_prop)).mul hsm_i1
  have hsm_sl : SmoothAt slF (p, y) := by
    have hrew : slF = fun qz =>
        slope fast slow fold (inner delta qz.1.2) (tFn p) qz.2 +
        (tFn qz.1 - tFn p) * invF (qz.1.2, delta * qz.2) := by
      funext qz; simp [slF, invF, slope, numerator, speed, inner, div_eq_mul_inv]; ring
    rw [hrew]
    exact hsm_core.add ((hsm_t0.sub (SmoothAt.const (tFn p) _)).mul hsm_i1)
  let vs := α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : Plane), (1 : ℝ))
  have hvs_len : vs.length ≤ 3 := by simp [vs]; exact hαβ
  have hpn_vs : prodNorm vs = prodNorm α := prodNorm_lift_zero α β
  have hsl_bd (us : List (Plane × ℝ)) (hu : us.length ≤ 3) :
      |dirDeriv us slF (p, y)| ≤
        (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀) * (1 / delta ^ 2) * prodNorm us := by
    have hrew : slF = fun qz =>
        slope fast slow fold (inner delta qz.1.2) (tFn p) qz.2 +
        (tFn qz.1 - tFn p) * invF (qz.1.2, delta * qz.2) := by
      funext qz; simp [slF, invF, slope, numerator, speed, inner, div_eq_mul_inv]; ring
    rw [hrew, dirDeriv_add hsm_core ((hsm_t0.sub (SmoothAt.const (tFn p) _)).mul hsm_i1)]
    have hpart1 := slope_dirDeriv_bound hdelta hd1 hd2 hM₀ ha ht_abs hy hzy hsp_lb hphi_bd hinv_bd
      hsm_slow hsm_phi hbias_eq us hu
    have hpart2 : |dirDeriv us (fun qz : Plane × ℝ => (tFn qz.1 - tFn p) * invF (qz.1.2, delta * qz.2)) (p, y)| ≤
        8 * C_c * M₀ * (1 / delta ^ 2) * prodNorm us := by
      have hz := dirDeriv_zero_factor_bound (vs := us)
        (hsm_t0.sub (SmoothAt.const (tFn p) _)) hsm_i1 (sub_self _)
        (show 0 ≤ C_c * (1 / delta ^ 2) by positivity) hM₀
        (fun ws hw1 hw2 => by
          rw [dirDeriv_sub hsm_t0 (SmoothAt.const (tFn p) _),
            dirDeriv_const _ _ (by intro h; simp [h] at hw1), sub_zero]
          have hpush : ∀ (xs : List (Plane × ℝ)) (qz : Plane × ℝ), SmoothAt tFn qz.1 →
              dirDeriv xs (fun x : Plane × ℝ => tFn x.1) qz = dirDeriv (xs.map Prod.fst) tFn qz.1 := by
            intro xs; induction xs with
            | nil => intro _ _; rfl
            | cons v xs ih =>
              intro qz hqz
              have hn : dirDeriv xs (fun x : Plane × ℝ => tFn x.1) =ᶠ[𝓝 qz]
                  fun x => dirDeriv (xs.map Prod.fst) tFn x.1 :=
                (continuousAt_fst.tendsto.eventually hqz.eventually).mono fun x hx => ih x hx
              change fderiv ℝ (dirDeriv xs (fun x : Plane × ℝ => tFn x.1)) qz v =
                fderiv ℝ (dirDeriv (xs.map Prod.fst) tFn) qz.1 v.1
              rw [hn.fderiv_eq]
              have hcomp := ((dirDeriv_smooth (vs := xs.map Prod.fst) hqz).self.differentiableAt (by simp)).hasFDerivAt.comp
                qz (hasFDerivAt_fst (𝕜 := ℝ) (E := Plane) (F := ℝ) (p := qz))
              simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] using
                congrArg (fun T => T v) hcomp.fderiv
          have hpn_f : ∀ xs : List (Plane × ℝ), prodNorm (xs.map Prod.fst) ≤ prodNorm xs := by
            intro xs; induction xs with
            | nil => simp [prodNorm]
            | cons v xs ih =>
              simp only [List.map_cons, prodNorm_cons]
              exact mul_le_mul (norm_fst_le v) ih (prodNorm_nonneg _) (norm_nonneg v)
          rw [hpush ws (p, y) ht_sm]
          exact (ht_bd (ws.map Prod.fst) (by simp; exact hw1) (by simp; omega)).trans
            (mul_le_mul_of_nonneg_left (hpn_f ws) (by positivity)))
        (fun ws hw => dirDeriv_bias_scale_bound hdelta hd1 hM₀ (hbias_eq ▸ hsm_inv)
          (fun γ hγ => hinv_bd p.2 (hbias_eq ▸ ha) (delta * y) (abs_le.mp hzy) γ hγ)
          ws (by omega))
      have h2p : (2 : ℝ) ^ us.length ≤ 8 := (pow_le_pow_right₀ (by norm_num) hu).trans_eq (by norm_num)
      refine hz.trans ?_
      have hnn := prodNorm_nonneg us
      calc (2 : ℝ) ^ us.length * (C_c * (1 / delta ^ 2)) * M₀ * prodNorm us
          ≤ 8 * (C_c * (1 / delta ^ 2)) * M₀ * prodNorm us := by gcongr
        _ = 8 * C_c * M₀ * (1 / delta ^ 2) * prodNorm us := by ring
    exact ((abs_add_le ..).trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
  rw [evalPartial_eq_dirDeriv (hsm_c0.mul hsm_sl), ← hpn_vs]
  have hprod := dirDeriv_product_bound (vs := vs) hsm_c0 hsm_sl
    (show 0 ≤ C_c * (1 / delta ^ 2) by positivity)
    (show 0 ≤ (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀) * (1 / delta ^ 2) by
      have : 0 ≤ eta := by nlinarith [hdelta, hd2]
      positivity)
    (fun us hus => dirDeriv_comp_fst_bound (by positivity) hc_sm hc_bd us (by omega))
    (fun us hus => hsl_bd us (by omega))
  have h2p : (2 : ℝ) ^ vs.length ≤ 8 := (pow_le_pow_right₀ (by norm_num) hvs_len).trans_eq (by norm_num)
  have h_et_nn : 0 ≤ eta := by nlinarith [hdelta, hd2]
  have hM_sl_nn : 0 ≤ 64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀ := by positivity
  refine hprod.trans ?_
  calc (2 : ℝ) ^ vs.length * (C_c * (1 / delta ^ 2)) *
          ((64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀) * (1 / delta ^ 2)) * prodNorm vs
      ≤ 8 * (C_c * (1 / delta ^ 2)) *
          ((64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀) * (1 / delta ^ 2)) * prodNorm vs := by
            have := prodNorm_nonneg vs; gcongr
    _ = 8 * (C_c * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * C_c * M₀)) *
          (1 / delta ^ 4) * prodNorm vs := by ring

/-! ### Shared kernel & linear-coefficient helpers for the three crossing segments -/

private theorem dirDeriv_affine_fst_bound {c₀ c₁ : ℝ} {p : Plane} {B : ℝ}
    (h0 : |c₀ + c₁ * p.1| ≤ B) (h1 : |c₁| ≤ B) (hB : 0 ≤ B)
    (α : List Plane) (hα : α.length ≤ 3) :
    |dirDeriv α (fun q : Plane => c₀ + c₁ * q.1) p| ≤ B * prodNorm α := by
  have h1d (q : Plane) (v : Plane) :
      dirDeriv [v] (fun x : Plane => c₀ + c₁ * x.1) q = c₁ * v.1 := by
    change fderiv ℝ (fun x : Plane => c₀ + c₁ * x.1) q v = c₁ * v.1
    have hfd : HasFDerivAt (fun x : Plane => c₀ + c₁ * x.1)
        (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul c₁).const_add c₀
    rw [hfd.fderiv]; rfl
  cases α with
  | nil => simpa [dirDeriv, prodNorm] using h0
  | cons v rest =>
    cases rest with
    | nil =>
      rw [h1d p v, abs_mul, prodNorm_cons, prodNorm, List.map_nil, List.prod_nil, mul_one]
      exact mul_le_mul h1 (norm_fst_le v) (abs_nonneg _) hB
    | cons w rs =>
      have hconst : ∀ (xs : List Plane) (u₀ : Plane),
          dirDeriv (u₀ :: xs) (fun x : Plane => c₀ + c₁ * x.1) =
            Function.const Plane (dirDeriv (u₀ :: xs) (fun x : Plane => c₀ + c₁ * x.1) p) := by
        intro xs; induction xs with
        | nil => intro u₀; funext q; simp only [Function.const_apply, h1d]
        | cons z zs ih =>
          intro u₀; funext q
          change fderiv ℝ (dirDeriv (z :: zs) (fun x : Plane => c₀ + c₁ * x.1)) q u₀ =
            fderiv ℝ (dirDeriv (z :: zs) (fun x : Plane => c₀ + c₁ * x.1)) p u₀
          rw [ih z]; simp [fderiv_const]
      change |fderiv ℝ (dirDeriv (w :: rs) (fun x : Plane => c₀ + c₁ * x.1)) p v| ≤ _
      rw [hconst rs w]; simp only [fderiv_const, Pi.zero_apply, zero_apply, abs_zero]
      exact mul_nonneg hB (prodNorm_nonneg (v :: w :: rs))

private theorem crossing_shot_u {fast slow : ℝ → ℝ}
    {fold height lower upper eta delta base bias size b_max small large M₀ M_rhs : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta)
    (hM₀ : 0 ≤ M₀) (hsmall_pos : 0 < small)
    (hMrhs_eq : M_rhs = 8 * (max eta 1 * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) +
      8 * max eta 1 * M₀)))
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let B : ℝ := 3 * Real.exp (4 * small)
    ∃ u : Plane × ℝ → ℝ,
      (∀ᶠ q in 𝓝 p, ∀ σ ∈ Icc (0 : ℝ) 1, u (q, σ) = shot fast slow fold delta cap q (-q.1 + q.1 * σ)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, SmoothAt u (p, σ)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
        |dirDeriv vs (fun q => u (q, σ)) p| ≤ polyBoundConst B 1 M_rhs 0 3 * R ^ polyExp 3 * prodNorm vs) := by
  intro cap p R B
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hB_ge1 : 1 ≤ B := by
    unfold B
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (4 * small) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by norm_num)
  have hMrhs_nn : 0 ≤ M_rhs := by rw [hMrhs_eq]; positivity
  let zone : Set ScalarRead.Variable := {pt | 0 < pt.1.2 - slow (fold + delta * pt.2.2)}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt =>
    pt.1.1 * slope fast slow fold (inner delta pt.1.2) (-pt.1.1 + pt.1.1 * pt.2.1) pt.2.2
  have hzone_open : IsOpen zone := by
    have := control.smooth.continuous
    exact isOpen_lt continuous_const (by fun_prop)
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hpos : 0 < pt.1.2 - slow (fold + delta * pt.2.2) := hpt
    have := shape.phi_smooth
    have := control.smooth
    unfold rhsSR slope numerator speed inner
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := exact hpos.ne')).contDiffWithinAt
  let rawPath : Plane → ℝ → ℝ := fun q σ => shot fast slow fold delta cap q (-q.1 + q.1 * σ)
  have hdom : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo 1 (cap / 4) ∧ |q.2| < b_max :=
    ((continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := p)).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  have hfam : ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ ∞ id q ∧ ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (q, σ, rawPath q σ) ∈ zone ∧
        HasDerivAt (rawPath q) (rhsSR (q, σ, rawPath q σ)) σ := by
    filter_upwards [hdom, hvars.eventually_nhds] with q hq hq_vars
    have hvar := hq_vars.self_of_nhds
    have hzero_ev : (fun input : Plane => rawPath input 0) =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      hq_vars.mono fun q' hq' => by
        simp only [rawPath, mul_zero, add_zero]
        exact hq'.arc.initial
    refine ⟨contDiffAt_id, contDiffAt_const.congr_of_eventuallyEq hzero_ev, fun σ hσ => ?_⟩
    have hdep : q.1 - q.1 * σ ∈ Icc 0 cap := ⟨by nlinarith [hq.1.1, hσ.2], by nlinarith [hq.1.1, hq.1.2, hσ.1, hσ.2]⟩
    have hlvl : -q.1 + q.1 * σ ∈ Icc (-cap) 0 := ⟨by linarith [hdep.2], by linarith [hdep.1]⟩
    have hbd : |rawPath q σ| ≤ wall cap := by
      have h1 := hvar.arc.above (q.1 - q.1 * σ) hdep
      rw [show -(q.1 - q.1 * σ) = -q.1 + q.1 * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have hpos_sp : 0 < q.2 - slow (fold + delta * rawPath q σ) :=
      hsp_lb (delta * rawPath q σ) (hzy_bd _ hbd) q.2 hq.2.le
    refine ⟨hpos_sp, ?_⟩
    have hlin : HasDerivAt (fun τ : ℝ => -q.1 + q.1 * τ) q.1 σ := by
      simpa using ((hasDerivAt_id' σ).const_mul q.1).const_add (-q.1)
    have hd := (hvar.arc.equation (-q.1 + q.1 * σ) hlvl).comp σ hlin
    simpa only [Function.comp_def, rhsSR, rawPath, mul_comm q.1] using hd
  obtain ⟨u, hu_eq, hu_sm⟩ := smooth_scalar_ode_read hzone_open hrhs_cd (left_mem_Icc.mpr zero_le_one)
    (base := p) (params := id) (paths := rawPath) hfam
  let G : (Plane × ℝ) × ℝ → ℝ := fun qσy => rhsSR (qσy.1.1, qσy.1.2, qσy.2)
  have hu_p_eq : ∀ σ ∈ Icc (0 : ℝ) 1, u (p, σ) = rawPath p σ := fun σ hσ => (hu_eq.self_of_nhds σ hσ).1
  have hvar_p := hvars.self_of_nhds
  have hG_sm (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : SmoothAt G ((p, σ), u (p, σ)) := by
    have hpos : 0 < p.2 - slow (fold + delta * u (p, σ)) := by
      rw [hu_p_eq σ hσ]
      have hdep : base - base * σ ∈ Icc 0 cap := ⟨by nlinarith [hbase.1, hσ.2], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
      have hbd : |rawPath p σ| ≤ wall cap := by
        have h1 := hvar_p.arc.above (base - base * σ) hdep
        rw [show -(base - base * σ) = -base + base * σ by ring] at h1
        exact h1.trans (wall_mono hdep.2)
      exact hsp_lb (delta * rawPath p σ) (hzy_bd _ hbd) bias hbias.le
    have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < x.1.1.2 - slow (fold + delta * x.2)} := by
      have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
    have := shape.phi_smooth
    have := control.smooth
    filter_upwards [hopen.mem_nhds hpos] with x hx
    unfold G rhsSR slope numerator speed inner
    exact show ContDiffAt ℝ ∞ _ x by fun_prop (disch := exact hx.ne')
  have hode (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => u (q, τ)) (G ((q, σ), u (q, σ))) σ :=
    hu_eq.mono fun q hq => (hq σ hσ).2
  have hker (σ₁ : ℝ) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (σ₂ : ℝ) (hσ₂ : σ₂ ∈ Icc σ₁ 1) :
      Real.exp (∫ σ in σ₁..σ₂, deriv (fun w => G ((p, σ), w)) (u (p, σ))) ≤ B := by
    have hdep1 : base - base * σ₁ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hσ₁.2], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ₁.2]⟩
    have hdep2 : base - base * σ₂ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hσ₂.2], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ₂.1, hσ₂.2]⟩
    have hdiff (σ : ℝ) (hσ : σ ∈ Icc σ₁ σ₂) :
        DifferentiableAt ℝ (slope fast slow fold (inner delta bias) (-base + base * σ)) (rawPath p σ) := by
      have hdep : base - base * σ ∈ Icc 0 cap :=
        ⟨by nlinarith [hbase.1, hσ.2, hσ₂.2], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ.1, hσ.2, hσ₂.2]⟩
      have hbd : |rawPath p σ| ≤ wall cap := by
        have h1 := hvar_p.arc.above (base - base * σ) hdep
        rw [show -(base - base * σ) = -base + base * σ by ring] at h1
        exact h1.trans (wall_mono hdep.2)
      have hpos : 0 < bias - slow (fold + delta * rawPath p σ) :=
        hsp_lb (delta * rawPath p σ) (hzy_bd _ hbd) bias hbias.le
      have := shape.phi_smooth
      have := control.smooth
      exact (show ContDiffAt ℝ ∞ (slope fast slow fold (inner delta bias) (-base + base * σ)) (rawPath p σ) by
        unfold slope numerator speed inner; fun_prop (disch := exact hpos.ne')).differentiableAt (by simp)
    have hcongr : (∫ σ in σ₁..σ₂, deriv (fun w => G ((p, σ), w)) (u (p, σ))) =
        ∫ σ in σ₁..σ₂, base * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-base + base * σ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hσ₂.1]
      intro σ hσ
      have hσ_01 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ₁.1.trans hσ.1, hσ.2.trans hσ₂.2⟩
      change deriv (fun w => base * slope fast slow fold (inner delta bias) (-base + base * σ) w) (u (p, σ)) = _
      rw [hu_p_eq σ hσ_01]
      exact deriv_const_mul base (hdiff σ hσ)
    rw [hcongr]
    have hchg : (∫ σ in σ₁..σ₂, base * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-base + base * σ)) =
        ∫ level in (-base + base * σ₁)..(-base + base * σ₂),
          linearRate fast slow fold delta bias (shot fast slow fold delta cap p) level := by
      have := intervalIntegral.smul_integral_comp_mul_add (a := σ₁) (b := σ₂)
        (f := linearRate fast slow fold delta bias (shot fast slow fold delta cap p)) base (-base)
      simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul] at this
      simpa only [add_comm, mul_comm base] using this
    rw [hchg, show -base + base * σ₁ = -(base - base * σ₁) by ring,
      show -base + base * σ₂ = -(base - base * σ₂) by ring]
    have hout : Outward base (base - base * σ₁) (base - base * σ₂) :=
      Or.inr ⟨by nlinarith [hbase.1, hσ₂.1], by nlinarith [hbase.1, hσ₁.1]⟩
    have hprop := hvar_p.propagation _ hdep1 _ hdep2 hout
    refine hprop.trans ?_
    unfold B
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      have := abs_nonneg (depthPower (base - base * σ₂) - depthPower (base - base * σ₁)); nlinarith))
  have hbG (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (α : List Plane) (β : ℕ) (_h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, σ), qz.2)) α β p (u (p, σ))| ≤ M_rhs * R * prodNorm α := by
    have hdep : base - base * σ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hσ.2], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
    have hbd : |u (p, σ)| ≤ wall cap := by
      rw [hu_p_eq σ hσ]
      have h1 := hvar_p.arc.above (base - base * σ) hdep
      rw [show -(base - base * σ) = -base + base * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have h1_d2 : 1 ≤ 1 / delta ^ 2 := (one_le_div (pow_pos hdelta 2)).mpr (pow_le_one₀ hdelta.le hd1)
    have hC_nn : 0 ≤ max eta 1 := le_trans zero_le_one (le_max_right eta 1)
    have hcap_le : cap ≤ max eta 1 * (1 / delta ^ 2) := by
      calc cap = eta * (1 / delta ^ 2) := by unfold cap; ring
        _ ≤ max eta 1 * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
    have h1_le : 1 ≤ max eta 1 * (1 / delta ^ 2) :=
      (le_max_right eta 1).trans (le_mul_of_one_le_right hC_nn h1_d2)
    have haff := affine_mul_slope_evalPartial_bound (p := p) (cFn := fun q : Plane => q.1)
      (tFn := fun q : Plane => -q.1 + q.1 * σ)
      hdelta hd1 hd2 hM₀ hC_nn (abs_le.mp hbias.le) rfl hbd (hzy_bd _ hbd) hsp_lb hphi_bd hinv_bd
      control.smooth shape.phi_smooth (SmoothAt.of_contDiff contDiff_fst)
      (SmoothAt.of_contDiff (by fun_prop))
      (by
        change |-base + base * σ| ≤ cap
        rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hσ.1, hσ.2])
      (fun γ hγ => by
        rw [show (fun q : Plane => q.1) = fun q => 0 + 1 * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := 0) (c₁ := 1) (p := p)
          (by change |0 + 1 * base| ≤ max eta 1 * (1 / delta ^ 2)
              rw [zero_add, one_mul, abs_of_pos (by linarith [hbase.1])]
              linarith [hbase.2, hcap_le])
          (by rw [abs_one]; exact h1_le) (by positivity) γ hγ)
      (fun γ _ hγ => by
        rw [show (fun q : Plane => -q.1 + q.1 * σ) = fun q => 0 + -(1 - σ) * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := 0) (c₁ := -(1 - σ)) (p := p)
          (by change |0 + -(1 - σ) * base| ≤ max eta 1 * (1 / delta ^ 2)
              rw [zero_add, abs_mul, abs_neg, abs_of_nonneg (by linarith [hσ.2]), abs_of_pos (by linarith [hbase.1])]
              calc (1 - σ) * base ≤ 1 * (cap / 4) :=
                    mul_le_mul (by linarith [hσ.1]) hbase.2.le (by linarith [hbase.1]) zero_le_one
                _ ≤ max eta 1 * (1 / delta ^ 2) := by linarith [hcap_le, hcap_nn])
          (by rw [abs_neg, abs_of_nonneg (by linarith [hσ.2])]; linarith [hσ.1, h1_le])
          (by positivity) γ hγ)
      α β h2
    refine haff.trans_eq ?_
    rw [hMrhs_eq]
  have hbInit (vs : List Plane) (h1 : 1 ≤ vs.length) (_h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => u (q, 0)) p| ≤ 0 * R ^ vs.length * prodNorm vs := by
    have h0 : (fun q => u (q, 0)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hu_eq, hvars] with q hq hqv
      rw [(hq 0 (left_mem_Icc.mpr zero_le_one)).1]
      simp only [rawPath, mul_zero, add_zero]
      exact hqv.arc.initial
    rw [(dirDeriv_congr h0).eq_of_nhds, dirDeriv_const _ _ (by intro h; simp [h] at h1), abs_zero]; simp
  have hgen := dirDeriv_forward_bounded_kernel_explicit (u := u) (G := G) (p := p)
    (a := 0) (b := 1) (R := R) (B := B) (L := 1) (M := M_rhs) (I₀ := 0) (K := 3)
    zero_le_one hR_ge1 hB_ge1 zero_le_one (by linarith) hMrhs_nn le_rfl
    hu_sm hG_sm hode hker hbG hbInit
  exact ⟨u, hu_eq.mono fun q hq σ hσ => (hq σ hσ).1, hu_sm, hgen⟩

private theorem crossing_shot_v1 {fast slow : ℝ → ℝ}
    {fold height lower upper eta delta base bias size b_max small large M₀ M_rhs : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta)
    (hM₀ : 0 ≤ M₀) (hsmall_pos : 0 < small)
    (hMrhs_eq : M_rhs = 8 * (max eta 1 * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) +
      8 * max eta 1 * M₀)))
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let B : ℝ := 3 * Real.exp (4 * small)
    ∃ v₁ : Plane × ℝ → ℝ,
      (∀ᶠ q in 𝓝 p, ∀ σ ∈ Icc (0 : ℝ) 1,
        v₁ (q, σ) = shot fast slow fold delta cap q (-q.1 - (cap / 2 - q.1) * σ)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, SmoothAt v₁ (p, σ)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
        |dirDeriv vs (fun q => v₁ (q, σ)) p| ≤ polyBoundConst B 1 M_rhs 0 3 * R ^ polyExp 3 * prodNorm vs) := by
  intro cap p R B
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hB_ge1 : 1 ≤ B := by
    unfold B
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (4 * small) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by norm_num)
  have hMrhs_nn : 0 ≤ M_rhs := by rw [hMrhs_eq]; positivity
  let zone : Set ScalarRead.Variable := {pt | 0 < pt.1.2 - slow (fold + delta * pt.2.2)}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt =>
    -(cap / 2 - pt.1.1) * slope fast slow fold (inner delta pt.1.2)
      (-pt.1.1 - (cap / 2 - pt.1.1) * pt.2.1) pt.2.2
  have hzone_open : IsOpen zone := by
    have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hpos : 0 < pt.1.2 - slow (fold + delta * pt.2.2) := hpt
    have := shape.phi_smooth; have := control.smooth
    unfold rhsSR slope numerator speed inner
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := exact hpos.ne')).contDiffWithinAt
  let rawPath : Plane → ℝ → ℝ := fun q σ =>
    shot fast slow fold delta cap q (-q.1 - (cap / 2 - q.1) * σ)
  have hdom : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo 1 (cap / 4) ∧ |q.2| < b_max :=
    ((continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := p)).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  have hfam : ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ ∞ id q ∧ ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (q, σ, rawPath q σ) ∈ zone ∧
        HasDerivAt (rawPath q) (rhsSR (q, σ, rawPath q σ)) σ := by
    filter_upwards [hdom, hvars.eventually_nhds] with q hq hq_vars
    have hvar := hq_vars.self_of_nhds
    have hzero_ev : (fun input : Plane => rawPath input 0) =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      hq_vars.mono fun q' hq' => by
        simp only [rawPath, mul_zero, sub_zero]
        exact hq'.arc.initial
    refine ⟨contDiffAt_id, contDiffAt_const.congr_of_eventuallyEq hzero_ev, fun σ hσ => ?_⟩
    have hdep : q.1 + (cap / 2 - q.1) * σ ∈ Icc 0 cap :=
      ⟨by nlinarith [hq.1.1, hq.1.2, hσ.1], by nlinarith [hq.1.1, hq.1.2, hσ.1, hσ.2]⟩
    have hlvl : -q.1 - (cap / 2 - q.1) * σ ∈ Icc (-cap) 0 := ⟨by linarith [hdep.2], by linarith [hdep.1]⟩
    have hbd : |rawPath q σ| ≤ wall cap := by
      have h1 := hvar.arc.above (q.1 + (cap / 2 - q.1) * σ) hdep
      rw [show -(q.1 + (cap / 2 - q.1) * σ) = -q.1 - (cap / 2 - q.1) * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have hpos_sp : 0 < q.2 - slow (fold + delta * rawPath q σ) :=
      hsp_lb (delta * rawPath q σ) (hzy_bd _ hbd) q.2 hq.2.le
    refine ⟨hpos_sp, ?_⟩
    have hlin : HasDerivAt (fun τ : ℝ => -q.1 - (cap / 2 - q.1) * τ) (-(cap / 2 - q.1)) σ := by
      have h1 := ((hasDerivAt_id' σ).const_mul (cap / 2 - q.1)).const_sub (-q.1)
      simpa only [mul_one, zero_sub] using h1
    have hd := (hvar.arc.equation (-q.1 - (cap / 2 - q.1) * σ) hlvl).comp σ hlin
    simpa only [Function.comp_def, rhsSR, rawPath, mul_comm (-(cap / 2 - q.1))] using hd
  obtain ⟨v₁, hv_eq, hv_sm⟩ := smooth_scalar_ode_read hzone_open hrhs_cd (left_mem_Icc.mpr zero_le_one)
    (base := p) (params := id) (paths := rawPath) hfam
  let G : (Plane × ℝ) × ℝ → ℝ := fun qσy => rhsSR (qσy.1.1, qσy.1.2, qσy.2)
  have hv_p_eq : ∀ σ ∈ Icc (0 : ℝ) 1, v₁ (p, σ) = rawPath p σ := fun σ hσ => (hv_eq.self_of_nhds σ hσ).1
  have hvar_p := hvars.self_of_nhds
  have hG_sm (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : SmoothAt G ((p, σ), v₁ (p, σ)) := by
    have hpos : 0 < p.2 - slow (fold + delta * v₁ (p, σ)) := by
      rw [hv_p_eq σ hσ]
      have hdep : base + (cap / 2 - base) * σ ∈ Icc 0 cap :=
        ⟨by nlinarith [hbase.1, hbase.2, hσ.1], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
      have hbd : |rawPath p σ| ≤ wall cap := by
        have h1 := hvar_p.arc.above (base + (cap / 2 - base) * σ) hdep
        rw [show -(base + (cap / 2 - base) * σ) = -base - (cap / 2 - base) * σ by ring] at h1
        exact h1.trans (wall_mono hdep.2)
      exact hsp_lb (delta * rawPath p σ) (hzy_bd _ hbd) bias hbias.le
    have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < x.1.1.2 - slow (fold + delta * x.2)} := by
      have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
    have := shape.phi_smooth; have := control.smooth
    filter_upwards [hopen.mem_nhds hpos] with x hx
    unfold G rhsSR slope numerator speed inner
    exact show ContDiffAt ℝ ∞ _ x by fun_prop (disch := exact hx.ne')
  have hode (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => v₁ (q, τ)) (G ((q, σ), v₁ (q, σ))) σ :=
    hv_eq.mono fun q hq => (hq σ hσ).2
  have hker (σ₁ : ℝ) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (σ₂ : ℝ) (hσ₂ : σ₂ ∈ Icc σ₁ 1) :
      Real.exp (∫ σ in σ₁..σ₂, deriv (fun w => G ((p, σ), w)) (v₁ (p, σ))) ≤ B := by
    let c := -(cap / 2 - base)
    have hdep1 : base + (cap / 2 - base) * σ₁ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hbase.2, hσ₁.1], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ₁.2]⟩
    have hdep2 : base + (cap / 2 - base) * σ₂ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ₂.1], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ₂.1, hσ₂.2]⟩
    have hdiff (σ : ℝ) (hσ : σ ∈ Icc σ₁ σ₂) :
        DifferentiableAt ℝ (slope fast slow fold (inner delta bias) (-base + c * σ)) (rawPath p σ) := by
      have hdep : base + (cap / 2 - base) * σ ∈ Icc 0 cap :=
        ⟨by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ.1], by nlinarith [hbase.1, hbase.2, hσ₁.1, hσ.1, hσ.2, hσ₂.2]⟩
      have hbd : |rawPath p σ| ≤ wall cap := by
        have h1 := hvar_p.arc.above (base + (cap / 2 - base) * σ) hdep
        rw [show -(base + (cap / 2 - base) * σ) = -base - (cap / 2 - base) * σ by ring] at h1
        exact h1.trans (wall_mono hdep.2)
      have hpos : 0 < bias - slow (fold + delta * rawPath p σ) :=
        hsp_lb (delta * rawPath p σ) (hzy_bd _ hbd) bias hbias.le
      have := shape.phi_smooth; have := control.smooth
      exact (show ContDiffAt ℝ ∞ (slope fast slow fold (inner delta bias) (-base + c * σ)) (rawPath p σ) by
        unfold slope numerator speed inner; fun_prop (disch := exact hpos.ne')).differentiableAt (by simp)
    have hcongr : (∫ σ in σ₁..σ₂, deriv (fun w => G ((p, σ), w)) (v₁ (p, σ))) =
        ∫ σ in σ₁..σ₂, c * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-base + c * σ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hσ₂.1]
      intro σ hσ
      have hσ_01 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ₁.1.trans hσ.1, hσ.2.trans hσ₂.2⟩
      have hrew_l : -base - (cap / 2 - base) * σ = -base + c * σ := by unfold c; ring
      dsimp only
      change deriv (fun w => c * slope fast slow fold (inner delta bias) (-base - (cap / 2 - base) * σ) w)
        (v₁ (p, σ)) = _
      rw [hrew_l, hv_p_eq σ hσ_01]
      have hraw_eq : rawPath p σ = shot fast slow fold delta cap p (-base + c * σ) := by
        unfold rawPath; rw [hrew_l]
      rw [hraw_eq]
      exact deriv_const_mul c (hraw_eq ▸ hdiff σ hσ)
    rw [hcongr]
    have hchg : (∫ σ in σ₁..σ₂, c * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-base + c * σ)) =
        ∫ level in (-base + c * σ₁)..(-base + c * σ₂),
          linearRate fast slow fold delta bias (shot fast slow fold delta cap p) level := by
      have := intervalIntegral.smul_integral_comp_mul_add (a := σ₁) (b := σ₂)
        (f := linearRate fast slow fold delta bias (shot fast slow fold delta cap p)) c (-base)
      simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul] at this
      simpa only [add_comm, mul_comm c] using this
    rw [hchg, show -base + c * σ₁ = -(base + (cap / 2 - base) * σ₁) by unfold c; ring,
      show -base + c * σ₂ = -(base + (cap / 2 - base) * σ₂) by unfold c; ring]
    have hout : Outward base (base + (cap / 2 - base) * σ₁) (base + (cap / 2 - base) * σ₂) :=
      Or.inl ⟨by nlinarith [hbase.1, hbase.2, hσ₁.1], by nlinarith [hbase.1, hbase.2, hσ₂.1]⟩
    exact (hvar_p.propagation _ hdep1 _ hdep2 hout).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by have := abs_nonneg (depthPower (base + (cap / 2 - base) * σ₂) - depthPower (base + (cap / 2 - base) * σ₁)); nlinarith)))
  have hbG (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (α : List Plane) (β : ℕ) (_h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, σ), qz.2)) α β p (v₁ (p, σ))| ≤ M_rhs * R * prodNorm α := by
    have hdep : base + (cap / 2 - base) * σ ∈ Icc 0 cap :=
      ⟨by nlinarith [hbase.1, hbase.2, hσ.1], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
    have hbd : |v₁ (p, σ)| ≤ wall cap := by
      rw [hv_p_eq σ hσ]
      have h1 := hvar_p.arc.above (base + (cap / 2 - base) * σ) hdep
      rw [show -(base + (cap / 2 - base) * σ) = -base - (cap / 2 - base) * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have h1_d2 : 1 ≤ 1 / delta ^ 2 := (one_le_div (pow_pos hdelta 2)).mpr (pow_le_one₀ hdelta.le hd1)
    have hC_nn : 0 ≤ max eta 1 := le_trans zero_le_one (le_max_right eta 1)
    have hcap_le : cap ≤ max eta 1 * (1 / delta ^ 2) := by
      calc cap = eta * (1 / delta ^ 2) := by unfold cap; ring
        _ ≤ max eta 1 * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
    have h1_le : 1 ≤ max eta 1 * (1 / delta ^ 2) :=
      (le_max_right eta 1).trans (le_mul_of_one_le_right hC_nn h1_d2)
    have haff := affine_mul_slope_evalPartial_bound (p := p)
      (cFn := fun q : Plane => -(cap / 2 - q.1))
      (tFn := fun q : Plane => -q.1 - (cap / 2 - q.1) * σ)
      hdelta hd1 hd2 hM₀ hC_nn (abs_le.mp hbias.le) rfl hbd (hzy_bd _ hbd) hsp_lb hphi_bd hinv_bd
      control.smooth shape.phi_smooth
      (SmoothAt.of_contDiff (by fun_prop)) (SmoothAt.of_contDiff (by fun_prop))
      (by change |-base - (cap / 2 - base) * σ| ≤ cap
          rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hσ.1, hσ.2])
      (fun γ hγ => by
        rw [show (fun q : Plane => -(cap / 2 - q.1)) = fun q => -(cap / 2) + 1 * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := -(cap / 2)) (c₁ := 1) (p := p)
          (by change |-(cap / 2) + 1 * base| ≤ max eta 1 * (1 / delta ^ 2)
              rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hcap_le])
          (by rw [abs_one]; exact h1_le) (by positivity) γ hγ)
      (fun γ _ hγ => by
        rw [show (fun q : Plane => -q.1 - (cap / 2 - q.1) * σ) = fun q => -(cap / 2 * σ) + -(1 - σ) * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := -(cap / 2 * σ)) (c₁ := -(1 - σ)) (p := p)
          (by change |-(cap / 2 * σ) + -(1 - σ) * base| ≤ max eta 1 * (1 / delta ^ 2)
              rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hσ.1, hσ.2, hcap_le])
          (by rw [abs_neg, abs_of_nonneg (by linarith [hσ.2])]; linarith [hσ.1, h1_le])
          (by positivity) γ hγ)
      α β h2
    refine haff.trans_eq ?_; rw [hMrhs_eq]
  have hbInit (vs : List Plane) (h1 : 1 ≤ vs.length) (_h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => v₁ (q, 0)) p| ≤ 0 * R ^ vs.length * prodNorm vs := by
    have h0 : (fun q => v₁ (q, 0)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hv_eq, hvars] with q hq hqv
      rw [(hq 0 (left_mem_Icc.mpr zero_le_one)).1]
      simp only [rawPath, mul_zero, sub_zero]
      exact hqv.arc.initial
    rw [(dirDeriv_congr h0).eq_of_nhds, dirDeriv_const _ _ (by intro h; simp [h] at h1), abs_zero]; simp
  have hgen := dirDeriv_forward_bounded_kernel_explicit (u := v₁) (G := G) (p := p)
    (a := 0) (b := 1) (R := R) (B := B) (L := 1) (M := M_rhs) (I₀ := 0) (K := 3)
    zero_le_one hR_ge1 hB_ge1 zero_le_one (by linarith) hMrhs_nn le_rfl
    hv_sm hG_sm hode hker hbG hbInit
  exact ⟨v₁, hv_eq.mono fun q hq σ hσ => (hq σ hσ).1, hv_sm, hgen⟩

def polyExpP (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (max (polyExpP P k) P) (2 + (k + 1) * polyExpP P k)

theorem dirDeriv_forward_bounded_kernel_P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R B L M I₀ : ℝ} {K P : ℕ}
    (order : a ≤ b) (hR : 1 ≤ R) (hB : 1 ≤ B) (_hL : 0 ≤ L) (hlen : b - a ≤ L * R)
    (hM : 0 ≤ M) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hker : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Real.exp (∫ σ in s..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) ≤ B)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * R * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * R ^ P * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ polyBoundConst B L M I₀ K * R ^ polyExpP P K * prodNorm vs := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction K with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht α β h1 h2 => hbG t ht α β h1 (Nat.le_succ_of_le h2))
      (fun vs h1 h2 => hbInit vs h1 (Nat.le_succ_of_le h2))
    set Ck := polyBoundConst B L M I₀ k
    set Nk := polyExpP P k
    set N := max (max Nk P) (2 + (k + 1) * Nk)
    have hCk : 0 ≤ Ck := polyBoundConst_nonneg B L M I₀ k
    have hNk_le : Nk ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hP_le : P ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hA_le : 2 + (k + 1) * Nk ≤ N := le_max_right _ _
    intro t ht vs h1 h2
    change |dirDeriv vs (fun q => u (q, t)) p| ≤
      max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) * R ^ N * prodNorm vs
    rcases lt_or_eq_of_le h2 with hlt | heq
    · calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ Ck * R ^ Nk * prodNorm vs := hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt)
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ N * prodNorm vs :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR hNk_le) (by positivity) (le_trans hCk (le_max_left ..)))
              (prodNorm_nonneg vs)
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hode_b := dirDeriv_ode_forward_bound (vs := vs) ht.1 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      obtain ⟨hr_cont, hf_cont⟩ := rate_and_lowerComp_cont_fwd (vs := vs)
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ))
      have hint_r : IntegrableOn (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) (uIcc a t) volume := by
        rw [uIcc_of_le ht.1]; exact hr_cont.integrableOn_compact isCompact_Icc
      have hP : ContinuousOn (fun τ => ∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint_r
        rw [uIcc_of_le ht.1] at hprim
        exact (continuousOn_const.sub hprim).congr fun τ hτ => by
          have h1' := hint_r.mono_set (s := uIcc a τ)
            (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
          have h2' := hint_r.mono_set (s := uIcc τ t)
            (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
          change (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) =
            (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) -
            ∫ σ in a..τ, deriv (fun w => G ((p, σ), w)) (u (p, σ))
          linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
      have hK_cont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) (Icc a t) :=
        (Real.continuous_exp.comp_continuousOn hP).mul hf_cont.abs
      set S := (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ (1 + (k + 1) * Nk) * prodNorm vs
      have hf_bound (τ : ℝ) (hτ : τ ∈ Icc a t) :
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤ S := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        have hlc := lowerComp_bound (M := M * R) (Y := Ck * R ^ Nk) hsmG hsmU hne
          (mul_nonneg hM hR_pos.le) (by positivity)
          (fun α β ha hb => hbG τ (hsub hτ) α β ha (heq ▸ hb))
          (fun us ha hb => hprev τ (hsub hτ) us ha (by omega))
        rw [heq] at hlc
        have h1Y : 1 + Ck * R ^ Nk ≤ (1 + Ck) * R ^ Nk := by
          have : 1 ≤ R ^ Nk := one_le_pow₀ hR; nlinarith
        have hpow : (1 + Ck * R ^ Nk) ^ (k + 1) ≤ (1 + Ck) ^ (k + 1) * (R ^ Nk) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1Y _
        calc |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|
            ≤ (lowerCount (k + 1) : ℝ) * (M * R) * (1 + Ck * R ^ Nk) ^ (k + 1) * prodNorm vs := hlc
          _ ≤ (lowerCount (k + 1) : ℝ) * (M * R) * ((1 + Ck) ^ (k + 1) * (R ^ Nk) ^ (k + 1)) * prodNorm vs := by
              have := prodNorm_nonneg vs; gcongr
          _ = S := by unfold S; rw [← pow_mul, pow_add, pow_one, mul_comm Nk (k + 1)]; ring
      have hint_le : (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ N * prodNorm vs := by
        have hstep := intervalIntegral.integral_mono_on ht.1 (hK_cont.intervalIntegrable_of_Icc ht.1)
          (intervalIntegrable_const (μ := volume))
          (fun τ hτ => mul_le_mul (hker τ (hsub hτ) t ⟨hτ.2, ht.2⟩) (hf_bound τ hτ) (abs_nonneg _) (by linarith))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        have hS_nn : 0 ≤ S := by unfold S; have := prodNorm_nonneg vs; positivity
        have hpow_le : R ^ (2 + (k + 1) * Nk) ≤ R ^ N := pow_le_pow_right₀ hR hA_le
        have hpow_eq : R * R ^ (1 + (k + 1) * Nk) = R ^ (2 + (k + 1) * Nk) := by
          rw [← pow_succ']; congr 1; omega
        calc (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
              |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|)
            ≤ (t - a) * (B * S) := hstep
          _ ≤ (L * R) * (B * S) := mul_le_mul_of_nonneg_right (by linarith [ht.2, hlen]) (by positivity)
          _ = B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) *
              (R * R ^ (1 + (k + 1) * Nk)) * prodNorm vs := by unfold S; ring
          _ = B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) *
              R ^ (2 + (k + 1) * Nk) * prodNorm vs := by rw [hpow_eq]
          _ ≤ B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ N * prodNorm vs := by
              have hnn : 0 ≤ B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hnn) (prodNorm_nonneg vs)
      have hterm1 : Real.exp (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |dirDeriv vs (fun q => u (q, a)) p| ≤
          B * I₀ * R ^ N * prodNorm vs := by
        calc Real.exp (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) * |dirDeriv vs (fun q => u (q, a)) p|
            ≤ B * (I₀ * R ^ P * prodNorm vs) :=
              mul_le_mul (hker a ⟨le_rfl, order⟩ t ht) (hbInit vs h1 h2) (abs_nonneg _) (by linarith)
          _ ≤ B * (I₀ * R ^ N * prodNorm vs) := by have := prodNorm_nonneg vs; gcongr
          _ = B * I₀ * R ^ N * prodNorm vs := by ring
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ B * I₀ * R ^ N * prodNorm vs +
            B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ N * prodNorm vs :=
            hode_b.trans (add_le_add hterm1 hint_le)
        _ = (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) * R ^ N * prodNorm vs := by ring
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) * R ^ N * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (prodNorm_nonneg vs)

private theorem crossing_shot_w {fast slow : ℝ → ℝ}
    {fold height lower upper eta delta base bias size b_max small large M₀ M_rhs Y_v : ℝ}
    {v₁ : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta)
    (hM₀ : 0 ≤ M₀) (hsmall_pos : 0 < small) (hYv_nn : 0 ≤ Y_v)
    (hMrhs_eq : M_rhs = 8 * (max eta 1 * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) +
      8 * max eta 1 * M₀)))
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max)
    (hv_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      v₁ (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 - (eta / delta ^ 2 / 2 - q.1) * σ))
    (hv_sm1 : SmoothAt v₁ ((base, bias), 1))
    (hv_bd1 : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => v₁ (q, 1)) (base, bias)| ≤ Y_v * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let B : ℝ := 3 * Real.exp (4 * small)
    let L_w : ℝ := max eta 1
    let P_w : ℕ := polyExpP (polyExp 3) 3
    let Y_w : ℝ := polyBoundConst B L_w M_rhs Y_v 3
    ∃ w : Plane × ℝ → ℝ,
      (∀ᶠ q in 𝓝 p, ∀ τ ∈ Icc (0 : ℝ) (cap / 2), w (q, τ) = shot fast slow fold delta cap q (-cap / 2 - τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) (cap / 2), SmoothAt w (p, τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) (cap / 2), ∀ᶠ q in 𝓝 p,
        HasDerivAt (fun s => w (q, s)) (-slope fast slow fold (inner delta q.2) (-cap / 2 - τ) (w (q, τ))) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) (cap / 2), ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
        |dirDeriv vs (fun q => w (q, τ)) p| ≤ Y_w * R ^ P_w * prodNorm vs) := by
  intro cap p R B L_w P_w Y_w
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hcap_half : 0 ≤ cap / 2 := by linarith
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hB_ge1 : 1 ≤ B := by
    unfold B
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (4 * small) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by norm_num)
  have hMrhs_nn : 0 ≤ M_rhs := by rw [hMrhs_eq]; positivity
  have hLw_nn : 0 ≤ L_w := le_trans zero_le_one (le_max_right eta 1)
  let zone : Set ScalarRead.Variable := {pt | 0 < pt.1.2 - slow (fold + delta * pt.2.2)}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt =>
    -slope fast slow fold (inner delta pt.1.2) (-cap / 2 - pt.2.1) pt.2.2
  have hzone_open : IsOpen zone := by
    have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hpos : 0 < pt.1.2 - slow (fold + delta * pt.2.2) := hpt
    have := shape.phi_smooth; have := control.smooth
    unfold rhsSR slope numerator speed inner
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := exact hpos.ne')).contDiffWithinAt
  let rawPath : Plane → ℝ → ℝ := fun q τ => shot fast slow fold delta cap q (-cap / 2 - τ)
  have hdom : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo 1 (cap / 4) ∧ |q.2| < b_max :=
    ((continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := p)).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  have hv_init_sm : SmoothAt (fun q : Plane => v₁ (q, 1)) p :=
    hv_sm1.comp (f := fun q : Plane => (q, (1 : ℝ)))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const 1 _))
  have hinit_eq : (fun q : Plane => rawPath q 0) =ᶠ[𝓝 p] fun q => v₁ (q, 1) :=
    hv_eq.mono fun q hq => by
      dsimp only
      rw [hq 1 (right_mem_Icc.mpr zero_le_one)]; unfold rawPath; congr 1; ring
  have hfam : ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ ∞ id q ∧ ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q ∧
      ∀ τ ∈ Icc (0 : ℝ) (cap / 2), (q, τ, rawPath q τ) ∈ zone ∧
        HasDerivAt (rawPath q) (rhsSR (q, τ, rawPath q τ)) τ := by
    have hinit_sm_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q :=
      (SmoothAt.congr hv_init_sm hinit_eq.symm).eventually.mono fun q hq => hq.self
    filter_upwards [hdom, hinit_sm_ev, hvars] with q hq hq_sm hvar
    refine ⟨contDiffAt_id, hq_sm, fun τ hτ => ?_⟩
    have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hlvl : -cap / 2 - τ ∈ Icc (-cap) 0 := ⟨by linarith [hdep.2], by linarith [hdep.1]⟩
    have hbd : |rawPath q τ| ≤ wall cap := by
      have h1 := hvar.arc.above (cap / 2 + τ) hdep
      rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have hpos_sp : 0 < q.2 - slow (fold + delta * rawPath q τ) :=
      hsp_lb (delta * rawPath q τ) (hzy_bd _ hbd) q.2 hq.2.le
    refine ⟨hpos_sp, ?_⟩
    have hlin : HasDerivAt (fun s : ℝ => -cap / 2 - s) (-1) τ := by
      simpa using (hasDerivAt_id' τ).const_sub (-cap / 2)
    have hd := (hvar.arc.equation (-cap / 2 - τ) hlvl).comp τ hlin
    simpa only [Function.comp_def, rhsSR, rawPath, mul_neg_one] using hd
  obtain ⟨w, hw_eq, hw_sm⟩ := smooth_scalar_ode_read hzone_open hrhs_cd (left_mem_Icc.mpr hcap_half)
    (base := p) (params := id) (paths := rawPath) hfam
  let G : (Plane × ℝ) × ℝ → ℝ := fun qτy => rhsSR (qτy.1.1, qτy.1.2, qτy.2)
  have hw_p_eq : ∀ τ ∈ Icc (0 : ℝ) (cap / 2), w (p, τ) = rawPath p τ := fun τ hτ => (hw_eq.self_of_nhds τ hτ).1
  have hvar_p := hvars.self_of_nhds
  have hG_sm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) : SmoothAt G ((p, τ), w (p, τ)) := by
    have hpos : 0 < p.2 - slow (fold + delta * w (p, τ)) := by
      rw [hw_p_eq τ hτ]
      have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hbd : |rawPath p τ| ≤ wall cap := by
        have h1 := hvar_p.arc.above (cap / 2 + τ) hdep
        rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1
        exact h1.trans (wall_mono hdep.2)
      exact hsp_lb (delta * rawPath p τ) (hzy_bd _ hbd) bias hbias.le
    have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < x.1.1.2 - slow (fold + delta * x.2)} := by
      have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
    have := shape.phi_smooth; have := control.smooth
    filter_upwards [hopen.mem_nhds hpos] with x hx
    unfold G rhsSR slope numerator speed inner
    exact show ContDiffAt ℝ ∞ _ x by fun_prop (disch := exact hx.ne')
  have hode (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun s => w (q, s)) (G ((q, τ), w (q, τ))) τ :=
    hw_eq.mono fun q hq => (hq τ hτ).2
  have hker (τ₁ : ℝ) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) (cap / 2)) (τ₂ : ℝ) (hτ₂ : τ₂ ∈ Icc τ₁ (cap / 2)) :
      Real.exp (∫ σ in τ₁..τ₂, deriv (fun y => G ((p, σ), y)) (w (p, σ))) ≤ B := by
    have hdep1 : cap / 2 + τ₁ ∈ Icc 0 cap := ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩
    have hdep2 : cap / 2 + τ₂ ∈ Icc 0 cap := ⟨by linarith [hτ₁.1, hτ₂.1], by linarith [hτ₂.2]⟩
    have hcongr : (∫ σ in τ₁..τ₂, deriv (fun y => G ((p, σ), y)) (w (p, σ))) =
        ∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-cap / 2 + (-1) * σ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hτ₂.1]
      intro σ hσ
      have hσ_0 : σ ∈ Icc (0 : ℝ) (cap / 2) := ⟨hτ₁.1.trans hσ.1, hσ.2.trans hτ₂.2⟩
      have hrew_l : -cap / 2 - σ = -cap / 2 + (-1) * σ := by ring
      dsimp only
      change deriv (fun y => -slope fast slow fold (inner delta bias) (-cap / 2 - σ) y) (w (p, σ)) = _
      rw [hrew_l, hw_p_eq σ hσ_0,
        show rawPath p σ = shot fast slow fold delta cap p (-cap / 2 + (-1) * σ) by unfold rawPath; rw [hrew_l]]
      exact (deriv.neg (f := slope fast slow fold (inner delta bias) (-cap / 2 + (-1) * σ))).trans
        (by simp [linearRate])
    rw [hcongr]
    have hchg : (∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-cap / 2 + (-1) * σ)) =
        ∫ level in (-cap / 2 + (-1) * τ₁)..(-cap / 2 + (-1) * τ₂),
          linearRate fast slow fold delta bias (shot fast slow fold delta cap p) level := by
      have := intervalIntegral.smul_integral_comp_mul_add (a := τ₁) (b := τ₂)
        (f := linearRate fast slow fold delta bias (shot fast slow fold delta cap p)) (-1) (-cap / 2)
      simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul] at this
      simpa only [add_comm] using this
    rw [hchg, show -cap / 2 + (-1) * τ₁ = -(cap / 2 + τ₁) by ring,
      show -cap / 2 + (-1) * τ₂ = -(cap / 2 + τ₂) by ring]
    have hout : Outward base (cap / 2 + τ₁) (cap / 2 + τ₂) :=
      Or.inl ⟨by linarith [hbase.2, hτ₁.1], by linarith [hτ₂.1]⟩
    exact (hvar_p.propagation _ hdep1 _ hdep2 hout).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by have := abs_nonneg (depthPower (cap / 2 + τ₂) - depthPower (cap / 2 + τ₁)); nlinarith)))
  have hbG (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) (α : List Plane) (β : ℕ) (_h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (w (p, τ))| ≤ M_rhs * R * prodNorm α := by
    have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hbd : |w (p, τ)| ≤ wall cap := by
      rw [hw_p_eq τ hτ]
      have h1 := hvar_p.arc.above (cap / 2 + τ) hdep
      rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have h1_d2 : 1 ≤ 1 / delta ^ 2 := (one_le_div (pow_pos hdelta 2)).mpr (pow_le_one₀ hdelta.le hd1)
    have h1_le : 1 ≤ L_w * (1 / delta ^ 2) := (le_max_right eta 1).trans (le_mul_of_one_le_right hLw_nn h1_d2)
    have haff := affine_mul_slope_evalPartial_bound (p := p)
      (cFn := fun _ : Plane => (-1 : ℝ)) (tFn := fun _ : Plane => -cap / 2 - τ)
      hdelta hd1 hd2 hM₀ hLw_nn (abs_le.mp hbias.le) rfl hbd (hzy_bd _ hbd) hsp_lb hphi_bd hinv_bd
      control.smooth shape.phi_smooth (SmoothAt.const (-1) _) (SmoothAt.const (-cap / 2 - τ) _)
      (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
      (fun γ hγ => by
        rw [show (fun _ : Plane => (-1 : ℝ)) = fun q => -1 + 0 * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := -1) (c₁ := 0) (p := p)
          (by simpa using h1_le) (by simp; positivity) (by positivity) γ hγ)
      (fun γ h1 _ => by
        rw [dirDeriv_const _ _ (by intro h; simp [h] at h1), abs_zero]; exact mul_nonneg (mul_nonneg hLw_nn (by positivity)) (prodNorm_nonneg γ))
      α β h2
    have haff' : |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (w (p, τ))| ≤
        8 * (L_w * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * L_w * M₀)) *
          (1 / delta ^ 4) * prodNorm α := by
      simpa only [neg_one_mul] using haff
    exact haff'.trans_eq (by rw [hMrhs_eq])
  have hbInit (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => w (q, 0)) p| ≤ Y_v * R ^ polyExp 3 * prodNorm vs := by
    have h0 : (fun q => w (q, 0)) =ᶠ[𝓝 p] fun q => v₁ (q, 1) :=
      Filter.EventuallyEq.trans (hw_eq.mono fun q hq => (hq 0 (left_mem_Icc.mpr hcap_half)).1) hinit_eq
    rw [(dirDeriv_congr h0).eq_of_nhds]
    exact hv_bd1 vs h1 h2
  have hlen : cap / 2 - 0 ≤ L_w * R := by
    have hcap_le : cap / 2 ≤ eta * (1 / delta ^ 2) := by
      have : cap / 2 = (1 / 2) * (eta * (1 / delta ^ 2)) := by unfold cap; ring
      rw [this]; nlinarith [mul_nonneg heta_pos.le (show (0 : ℝ) ≤ 1 / delta ^ 2 by positivity)]
    have hd42 : delta ^ 4 ≤ delta ^ 2 := by
      have hsq : delta ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg delta]
    calc cap / 2 - 0 = cap / 2 := sub_zero _
      _ ≤ eta * (1 / delta ^ 2) := hcap_le
      _ ≤ L_w * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
      _ ≤ L_w * R := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hdelta 4) hd42) hLw_nn
  have hgen := dirDeriv_forward_bounded_kernel_P (u := w) (G := G) (p := p)
    (a := 0) (b := cap / 2) (R := R) (B := B) (L := L_w) (M := M_rhs) (I₀ := Y_v) (K := 3) (P := polyExp 3)
    hcap_half hR_ge1 hB_ge1 hLw_nn hlen hMrhs_nn hYv_nn hw_sm hG_sm hode hker hbG hbInit
  exact ⟨w, hw_eq.mono fun q hq τ hτ => (hq τ hτ).1, hw_sm, hode, hgen⟩

/-! ### Higher-order bounds on `logTransmission`, `transmitted`, `exitDatum`, and `entranceCost` -/

private theorem dirDeriv_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p : E} {Y : ℝ} (hg : SmoothAt g p) (hY : 0 ≤ Y)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length ≤ 3 → |dirDeriv us g p| ≤ Y * prodNorm us)
    (vs : List E) (hv : vs.length ≤ 3) :
    |dirDeriv vs (fun q => Real.exp (g q)) p| ≤
      (1 + (lowerCount 3 : ℝ)) * (1 + Y) ^ 3 * Real.exp (g p) * prodNorm vs := by
  cases vs with
  | nil =>
    simp only [dirDeriv, prodNorm_nil, mul_one, abs_of_pos (Real.exp_pos _)]
    have h1 : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (lowerCount 3)]
    have h2 : (1 : ℝ) ≤ (1 + Y) ^ 3 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le h1 h2)
  | cons v rest =>
    have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
    have hG_sm : SmoothAt (fun qw : E × ℝ => Real.exp qw.2) (p, g p) :=
      SmoothAt.of_contDiff (Real.contDiff_exp.comp contDiff_snd)
    have hbG (α : List E) (β : ℕ) (_h1 : 1 ≤ α.length + β) (_h2 : α.length + β ≤ (v :: rest).length) :
        |evalPartial (fun qw : E × ℝ => Real.exp qw.2) α β p (g p)| ≤ Real.exp (g p) * prodNorm α := by
      cases α with
      | nil =>
        have hit : ∀ k : ℕ, iteratedDeriv k Real.exp = Real.exp := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
        have hev : evalPartial (fun qw : E × ℝ => Real.exp qw.2) [] β p (g p) = Real.exp (g p) := by
          simp only [evalPartial, dirDeriv]
          exact congrFun (hit β) (g p)
        rw [hev, prodNorm_nil, mul_one, abs_of_pos (Real.exp_pos _)]
      | cons a as =>
        have hzero : evalPartial (fun qw : E × ℝ => Real.exp qw.2) (a :: as) β p (g p) = 0 := by
          change dirDeriv (a :: as) (fun q => iteratedDeriv β Real.exp (g p)) p = 0
          exact dirDeriv_const _ _ (List.cons_ne_nil a as)
        rw [hzero, abs_zero]
        exact mul_nonneg (Real.exp_pos _).le (prodNorm_nonneg (a :: as))
    have hcomp := dirDeriv_comp_bound hG_sm hg hne (Real.exp_pos _).le hY hbG
      (fun us hu1 hu2 => hbg us hu1 (hu2.trans hv))
    have hlc_mono : lowerCount (v :: rest).length ≤ lowerCount 3 := by
      have hlen : (v :: rest).length ≤ 3 := hv
      match h : (v :: rest).length with
      | 0 => simp [lowerCount]
      | 1 => simp [lowerCount]
      | 2 => simp [lowerCount]
      | 3 => simp [lowerCount]
      | n + 4 => omega
    have hpow_le : (1 + Y) ^ (v :: rest).length ≤ (1 + Y) ^ 3 := pow_le_pow_right₀ (by linarith) hv
    calc |dirDeriv (v :: rest) (fun q => Real.exp (g q)) p|
        ≤ (1 + (lowerCount (v :: rest).length : ℝ)) * Real.exp (g p) * (1 + Y) ^ (v :: rest).length * prodNorm (v :: rest) := hcomp
      _ ≤ (1 + (lowerCount 3 : ℝ)) * Real.exp (g p) * (1 + Y) ^ 3 * prodNorm (v :: rest) := by
          have := prodNorm_nonneg (v :: rest); have := Real.exp_pos (g p); gcongr
      _ = (1 + (lowerCount 3 : ℝ)) * (1 + Y) ^ 3 * Real.exp (g p) * prodNorm (v :: rest) := by ring

private theorem iteratedDeriv_log_le {x : ℝ} (hx : 0 < x) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 3) :
    |iteratedDeriv k Real.log x| ≤ 2 * (x⁻¹) ^ k := by
  have hd1 : deriv Real.log =ᶠ[𝓝 x] fun t => t⁻¹ :=
    Filter.Eventually.of_forall fun t => Real.deriv_log t
  have hd2 : iteratedDeriv 2 Real.log =ᶠ[𝓝 x] fun t => -(t ^ 2)⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl]
    filter_upwards [hd1.eventuallyEq_nhds, isOpen_Ioi.mem_nhds hx] with t ht hpos
    rw [iteratedDeriv_succ, iteratedDeriv_one, ht.deriv_eq]
    exact (hasDerivAt_inv hpos.ne').deriv
  have hd3 : iteratedDeriv 3 Real.log x = 2 * (x ^ 3)⁻¹ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2.deriv_eq]
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa [pow_one] using hasDerivAt_pow 2 x
    have hinv := (hpow.inv (pow_ne_zero 2 hx.ne')).neg
    refine hinv.deriv.trans ?_
    field_simp
  match k with
  | 0 => omega
  | 1 =>
    rw [iteratedDeriv_one, hd1.eq_of_nhds, pow_one, abs_of_pos (inv_pos.mpr hx)]
    linarith [inv_pos.mpr hx]
  | 2 =>
    rw [hd2.eq_of_nhds, abs_neg, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hx 2))]
    linarith [inv_pos.mpr (pow_pos hx 2)]
  | 3 =>
    rw [hd3, inv_pow, abs_of_pos (by positivity)]
  | n + 4 => omega

private theorem dirDeriv_fst_1d_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ} {p : ℝ} {y : F} {M : ℝ}
    (_hM : 0 ≤ M) (hf : SmoothAt f p)
    (hbf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |iteratedDeriv k f p| ≤ M)
    (us : List (ℝ × F)) (h1 : 1 ≤ us.length) (hu : us.length ≤ 3) :
    |dirDeriv us (fun q : ℝ × F => f q.1) (p, y)| ≤ M * prodNorm us := by
  have hpush : ∀ (xs : List (ℝ × F)) (q : ℝ × F), SmoothAt f q.1 →
      dirDeriv xs (fun x : ℝ × F => f x.1) q = (xs.map Prod.fst).prod * iteratedDeriv xs.length f q.1 := by
    intro xs; induction xs with
    | nil => intro _ _; simp [dirDeriv]
    | cons v xs ih =>
      intro q hq
      have hn : dirDeriv xs (fun x : ℝ × F => f x.1) =ᶠ[𝓝 q]
          fun x => (xs.map Prod.fst).prod * iteratedDeriv xs.length f x.1 :=
        (continuousAt_fst.tendsto.eventually hq.eventually).mono fun x hx => ih x hx
      change fderiv ℝ (dirDeriv xs (fun x : ℝ × F => f x.1)) q v = _
      rw [hn.fderiv_eq]
      have hd_it : HasDerivAt (iteratedDeriv xs.length f) (iteratedDeriv (xs.length + 1) f q.1) q.1 := by
        rw [iteratedDeriv_succ]
        have hsm_k : SmoothAt (fun x : ℝ × ℝ => evalPartial (fun z : ℝ × ℝ => f z.2) [] xs.length x.1 x.2) (0, q.1) :=
          evalPartial_smooth (G := fun z : ℝ × ℝ => f z.2) (α := []) (β := xs.length)
            (SmoothAt.comp (g := f) (f := Prod.snd) (p := ((0 : ℝ), q.1)) hq (SmoothAt.of_contDiff contDiff_snd))
        have h1d : ContDiffAt ℝ ∞ (iteratedDeriv xs.length f) q.1 :=
          hsm_k.self.comp q.1 (contDiffAt_const.prodMk contDiffAt_id)
        exact (h1d.differentiableAt (by simp)).hasDerivAt
      have hfd := (hd_it.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := F) (p := q))).const_mul
        (xs.map Prod.fst).prod
      simpa only [Function.comp_def, smul_eq_mul, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
        List.map_cons, List.prod_cons, List.length_cons, mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun L => L v) hfd.fderiv
  have hpl : ∀ xs : List (ℝ × F), |(xs.map Prod.fst).prod| ≤ prodNorm xs := by
    intro xs; induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
      exact mul_le_mul (norm_fst_le v) ih (abs_nonneg _) (norm_nonneg v)
  rw [hpush us (p, y) hf, abs_mul]
  exact (mul_le_mul (hpl us) (hbf us.length h1 hu) (abs_nonneg _) (prodNorm_nonneg us)).trans_eq (mul_comm _ _)

private theorem dirDeriv_sampleGrad_evalPartial_bound {fast slow : ℝ → ℝ}
    {fold height lower upper eta eta_max delta bias σ size b_max M₀ : ℝ} {p : Plane} {y : ℝ}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (_hd2 : delta ^ 2 ≤ eta) (heta_le : eta ≤ eta_max)
    (hM₀ : 0 ≤ M₀) (hbias_eq : p.2 = bias) (hbias : |bias| ≤ b_max)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hlvl : |-p.1 + p.1 * σ| ≤ eta / delta ^ 2)
    (hzy : |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hgrad_bd : ∀ a ∈ Icc (-b_max) b_max, ∀ h ∈ Icc (height - eta_max) (height + eta_max),
      ∀ z ∈ Icc (-size) size, ∀ α : List Sample, α.length ≤ 3 →
        |dirDeriv α (fun ayz : Sample => slopeGradient fast slow ((ayz.1.1, ayz.1.2), fold + ayz.2))
          ((a, h), z)| ≤ M₀ * prodNorm α)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
    |evalPartial (fun qz : Plane × ℝ =>
        slopeGradient fast slow ((qz.1.2, height + delta ^ 2 * (-qz.1.1 + qz.1.1 * σ)), fold + delta * qz.2))
      α β p y| ≤ M₀ * prodNorm α := by
  let L : Plane × ℝ →L[ℝ] Sample :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
      ((delta ^ 2 * -(1 - σ)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)))).prod
      (delta • ContinuousLinearMap.snd ℝ Plane ℝ)
  let c₀ : Sample := ((0, height), 0)
  let G₃ : Sample → ℝ := fun ayz => slopeGradient fast slow ((ayz.1.1, ayz.1.2), fold + ayz.2)
  have hL_norm (v : Plane × ℝ) : ‖L v‖ ≤ ‖v‖ := by
    change ‖((v.1.2, delta ^ 2 * -(1 - σ) * v.1.1), delta * v.2)‖ ≤ ‖v‖
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ((norm_snd_le v.1).trans (norm_fst_le v)) ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hdelta),
        abs_of_nonneg (by linarith [hσ.2])]
      have hd2_le1 : delta ^ 2 ≤ 1 := by nlinarith
      have hfac : delta ^ 2 * (1 - σ) ≤ 1 := by nlinarith [hσ.1, hσ.2, hd2_le1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfac).trans ((norm_fst_le v.1).trans (norm_fst_le v))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hdelta]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans (norm_snd_le v)
  have haff_eq (qz : Plane × ℝ) :
      ((qz.1.2, height + delta ^ 2 * (-qz.1.1 + qz.1.1 * σ)), fold + delta * qz.2) =
      (( (c₀ + L qz).1.1, (c₀ + L qz).1.2), fold + (c₀ + L qz).2) := by
    simp [c₀, L]; ring
  have hpt_eq : c₀ + L (p, y) = ((bias, height + delta ^ 2 * (-p.1 + p.1 * σ)), fold + delta * y - fold) := by
    simp [c₀, L, hbias_eq]; ring
  have hpt_mem : c₀ + L (p, y) ∈
      (Icc (-b_max) b_max ×ˢ Icc (height - eta_max) (height + eta_max)) ×ˢ Icc (-size) size := by
    rw [hpt_eq, add_sub_cancel_left]
    refine ⟨⟨abs_le.mp hbias, ?_⟩, abs_le.mp hzy⟩
    have hd_abs : |delta ^ 2 * (-p.1 + p.1 * σ)| ≤ eta := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hdelta)]
      calc delta ^ 2 * |-p.1 + p.1 * σ| ≤ delta ^ 2 * (eta / delta ^ 2) :=
            mul_le_mul_of_nonneg_left hlvl (sq_nonneg delta)
        _ = eta := by field_simp
    have hbd := abs_le.mp hd_abs
    constructor <;> linarith [hbd.1, hbd.2, heta_le]
  have hG3_sm : SmoothAt G₃ (c₀ + L (p, y)) := by
    have hpos : 0 < (c₀ + L (p, y)).1.1 - slow (fold + (c₀ + L (p, y)).2) :=
      hsp_lb (c₀ + L (p, y)).2 (abs_le.mpr hpt_mem.2) (c₀ + L (p, y)).1.1 (abs_le.mpr hpt_mem.1.1)
    have hne_ev : ∀ᶠ ayz : Sample in 𝓝 (c₀ + L (p, y)), 0 < ayz.1.1 - slow (fold + ayz.2) :=
      (by have := control.smooth.continuous; fun_prop : Continuous fun ayz : Sample => ayz.1.1 - slow (fold + ayz.2))
        |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [hne_ev] with ayz hayz
    exact (gradient_smooth shape control ((ayz.1.1, ayz.1.2), fold + ayz.2) hayz).comp ayz
      (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
  have hpush : ∀ (xs : List (Plane × ℝ)) (qz : Plane × ℝ), SmoothAt G₃ (c₀ + L qz) →
      dirDeriv xs (fun x => G₃ (c₀ + L x)) qz = dirDeriv (xs.map L) G₃ (c₀ + L qz) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons v xs ih =>
      intro qz hqz
      have hn : dirDeriv xs (fun x => G₃ (c₀ + L x)) =ᶠ[𝓝 qz] fun x => dirDeriv (xs.map L) G₃ (c₀ + L x) :=
        ((continuousAt_const.add L.continuous.continuousAt).tendsto.eventually hqz.eventually).mono fun x hx => ih x hx
      change fderiv ℝ (dirDeriv xs (fun x => G₃ (c₀ + L x))) qz v =
        fderiv ℝ (dirDeriv (xs.map L) G₃) (c₀ + L qz) (L v)
      rw [hn.fderiv_eq]
      have hfd_L : HasFDerivAt (fun x => c₀ + L x) L qz := L.hasFDerivAt.const_add c₀
      have hcomp := ((dirDeriv_smooth (vs := xs.map L) hqz).self.differentiableAt (by simp)).hasFDerivAt.comp qz hfd_L
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using congrArg (fun T => T v) hcomp.fderiv
  have hpn_le : ∀ xs : List (Plane × ℝ), prodNorm (xs.map L) ≤ prodNorm xs := by
    intro xs; induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, prodNorm_cons]
      exact mul_le_mul (hL_norm v) ih (prodNorm_nonneg _) (norm_nonneg v)
  let vs := α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : Plane), (1 : ℝ))
  have hcomp_sm : SmoothAt (fun qz : Plane × ℝ => G₃ (c₀ + L qz)) (p, y) :=
    hG3_sm.comp (f := fun qz => c₀ + L qz) (SmoothAt.of_contDiff (contDiff_const.add L.contDiff))
  have hrew : (fun qz : Plane × ℝ =>
      slopeGradient fast slow ((qz.1.2, height + delta ^ 2 * (-qz.1.1 + qz.1.1 * σ)), fold + delta * qz.2)) =
      fun qz => G₃ (c₀ + L qz) := by
    funext qz; unfold G₃; exact congrArg (slopeGradient fast slow) (haff_eq qz)
  rw [hrew, evalPartial_eq_dirDeriv hcomp_sm, hpush vs (p, y) hG3_sm]
  refine (hgrad_bd _ hpt_mem.1.1 _ hpt_mem.1.2 _ hpt_mem.2 (vs.map L) (by simp [vs]; exact hαβ)).trans ?_
  calc M₀ * prodNorm (vs.map L) ≤ M₀ * prodNorm vs := mul_le_mul_of_nonneg_left (hpn_le vs) hM₀
    _ = M₀ * prodNorm α := by rw [prodNorm_lift_zero]

private theorem dirDeriv_density_evalPartial_bound {slow : ℝ → ℝ}
    {fold lower upper delta bias size b_max M₀ : ℝ} {p : Plane} {y : ℝ}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hM₀ : 0 ≤ M₀)
    (hbias_eq : p.2 = bias) (hbias : |bias| ≤ b_max) (hzy : |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hdens_bd : ∀ a ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun az : Plane => density slow az.1 (fold + az.2)) (a, z)| ≤ M₀ * prodNorm α)
    (control : H2 slow fold lower upper)
    (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
    |evalPartial (fun qz : Plane × ℝ => density slow qz.1.2 (fold + delta * qz.2)) α β p y| ≤
      M₀ * prodNorm α := by
  let D : Plane → ℝ := fun az => density slow az.1 (fold + az.2)
  have hpos : 0 < bias - slow (fold + delta * y) := hsp_lb (delta * y) hzy bias hbias
  have hD_sm : SmoothAt D (bias, delta * y) := by
    have hne_ev : ∀ᶠ az : Plane in 𝓝 (bias, delta * y), 0 < az.1 - slow (fold + az.2) :=
      (by have := control.smooth.continuous; fun_prop : Continuous fun az : Plane => az.1 - slow (fold + az.2))
        |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [hne_ev] with az haz
    exact (price_smooth control (point := ((az.1, (0 : ℝ)), fold + az.2)) haz).comp az
      (f := fun q : Plane => ((q.1, (0 : ℝ)), fold + q.2))
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk (contDiffAt_const.add contDiffAt_snd))
  have hD_sm' : SmoothAt D (p.2, delta * y) := hbias_eq ▸ hD_sm
  let vs := α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : Plane), (1 : ℝ))
  have hsm_comp : SmoothAt (fun qz : Plane × ℝ => D (qz.1.2, delta * qz.2)) (p, y) :=
    hD_sm'.comp (f := fun qz : Plane × ℝ => (qz.1.2, delta * qz.2))
      (((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).prodMk
        ((SmoothAt.const delta _).mul (SmoothAt.of_contDiff contDiff_snd)))
  rw [show (fun qz : Plane × ℝ => density slow qz.1.2 (fold + delta * qz.2)) =
    fun qz => D (qz.1.2, delta * qz.2) from rfl, evalPartial_eq_dirDeriv hsm_comp]
  refine (dirDeriv_bias_scale_bound hdelta hd1 hM₀ hD_sm'
    (fun γ hγ => hdens_bd p.2 (hbias_eq ▸ abs_le.mp hbias) (delta * y) (abs_le.mp hzy) γ hγ)
    vs (by simp [vs]; exact hαβ)).trans_eq ?_
  rw [prodNorm_lift_zero]

private theorem crossing_log_higher {fast slow : ℝ → ℝ}
    {fold height lower upper eta eta_max delta base bias size b_max M₀ Y_u : ℝ}
    {u : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (_hd2 : delta ^ 2 ≤ eta) (heta_le : eta ≤ eta_max)
    (hM₀ : 0 ≤ M₀) (hYu_nn : 0 ≤ Y_u) (hbmax_le : b_max ≤ 1 / 4)
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hsp0 : 1 / 2 ≤ bias - slow fold)
    (hgrad_bd : ∀ a ∈ Icc (-b_max) b_max, ∀ h ∈ Icc (height - eta_max) (height + eta_max),
      ∀ z ∈ Icc (-size) size, ∀ α : List Sample, α.length ≤ 3 →
        |dirDeriv α (fun ayz : Sample => slopeGradient fast slow ((ayz.1.1, ayz.1.2), fold + ayz.2))
          ((a, h), z)| ≤ M₀ * prodNorm α)
    (hboxes : ∀ᶠ a in 𝓝 bias, FoldBox fast slow fold delta a (eta / delta ^ 2))
    (hsp_narrow : delta * wall (eta / delta ^ 2) ≤ -fold)
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max)
    (hu_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      u (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 + q.1 * σ))
    (hu_sm : ∀ σ ∈ Icc (0 : ℝ) 1, SmoothAt u ((base, bias), σ))
    (hu_bd : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => u (q, σ)) (base, bias)| ≤ Y_u * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let P_u : ℕ := polyExp 3
    let C_log : ℝ := 18 + 8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3
    let N_log : ℕ := 3 + 3 * P_u
    SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p ∧
    ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p| ≤
        C_log * R ^ N_log * prodNorm vs := by
  intro cap p R P_u C_log N_log
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) _hd2
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hC_nn : 0 ≤ max eta 1 := le_trans zero_le_one (le_max_right eta 1)
  let intFn : Plane × ℝ → ℝ := fun qσ =>
    qσ.1.1 * slopeGradient fast slow ((qσ.1.2, height + delta ^ 2 * (-qσ.1.1 + qσ.1.1 * qσ.2)), fold + delta * u qσ)
  have hdom : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo 1 (cap / 4) ∧ |q.2| < b_max :=
    ((continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := p)).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  have hlog_eq : (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) =ᶠ[𝓝 p]
      fun q => Real.log q.1 - Real.log (q.2 - slow fold) + (1 / delta) * ∫ σ in (0 : ℝ)..1, intFn (q, σ) := by
    filter_upwards [hu_eq, hdom, continuousAt_snd.tendsto.eventually hboxes] with q hqu hqd hbox
    have hstrip : StripData fast slow fold eta delta q.2 cap :=
      ⟨hbox, hdelta, hsp_narrow, by unfold cap; field_simp, ⟨by linarith [(abs_lt.mp hqd.2).1, hbmax_le], by linarith [(abs_lt.mp hqd.2).2, hbmax_le]⟩⟩
    have hvalid : q.1 ∈ Ioo 0 cap := ⟨by linarith [hqd.1.1], by linarith [hqd.1.1, hqd.1.2]⟩
    have harc := shot_spec shape control hbox (Ioo_subset_Icc_self hvalid)
    have hsc := hstrip.log_scaled harc shape control hvalid
    have hchg : (∫ level in (-q.1)..0,
        slopeGradient fast slow (sample fold height delta q.2 (shot fast slow fold delta cap q) level)) =
        ∫ σ in (0 : ℝ)..1, intFn (q, σ) := by
      have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun level => slopeGradient fast slow (sample fold height delta q.2 (shot fast slow fold delta cap q) level))
        q.1 (-q.1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_neg_cancel, ← intervalIntegral.integral_const_mul] at hsub
      rw [← hsub]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro σ hσ
      dsimp only [intFn, sample]
      rw [show q.1 * σ + -q.1 = -q.1 + q.1 * σ by ring, hqu σ hσ]
    have hlogD : logDrift slow (sample fold height delta q.2 (shot fast slow fold delta cap q) (-q.1)) =
        Real.log (q.2 - slow fold) := by
      have hinit : shot fast slow fold delta cap q (-q.1) = 0 := harc.initial
      simp [logDrift, sample, hinit]
    rw [hlogD, sampleCost, hchg] at hsc
    have hpos3 : delta ^ 3 ≠ 0 := pow_ne_zero 3 hdelta.ne'
    have hmul : delta ^ 3 * logTransmission fast slow fold delta q.2 cap q.1 =
        delta ^ 3 * (Real.log q.1 - Real.log (q.2 - slow fold) + (1 / delta) * ∫ σ in (0 : ℝ)..1, intFn (q, σ)) := by
      rw [hsc]; field_simp
    exact mul_left_cancel₀ hpos3 hmul
  have hint_sm (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : SmoothAt intFn (p, σ) := by
    have hbox := hboxes.self_of_nhds
    have hvalid : base ∈ Ioo 0 cap := ⟨by linarith [hbase.1], by linarith [hbase.1, hbase.2]⟩
    have harc := shot_spec shape control hbox (Ioo_subset_Icc_self hvalid)
    have hdep : base - base * σ ∈ Icc 0 cap := ⟨by nlinarith [hbase.1, hσ.2], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
    have hbd : |u (p, σ)| ≤ wall cap := by
      rw [hu_eq.self_of_nhds σ hσ]
      have h1 := harc.above (base - base * σ) hdep
      rw [show -(base - base * σ) = -base + base * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    have hpos : 0 < p.2 - slow (fold + delta * u (p, σ)) :=
      hsp_lb (delta * u (p, σ)) (hzy_bd _ hbd) bias hbias.le
    have hne_ev : ∀ᶠ qσ : Plane × ℝ in 𝓝 (p, σ), 0 < qσ.1.2 - slow (fold + delta * u qσ) := by
      have hcont : ContinuousAt (fun qσ : Plane × ℝ => qσ.1.2 - slow (fold + delta * u qσ)) (p, σ) :=
        (continuousAt_snd.comp continuousAt_fst).sub
          (control.smooth.continuous.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul (hu_sm σ hσ).self.continuousAt)))
      exact hcont.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    have hgrad_loc : SmoothAt (fun qσ : Plane × ℝ =>
        slopeGradient fast slow ((qσ.1.2, height + delta ^ 2 * (-qσ.1.1 + qσ.1.1 * qσ.2)), fold + delta * u qσ)) (p, σ) := by
      filter_upwards [hne_ev, (hu_sm σ hσ).eventually] with qσ hqpos hqu_sm
      exact (gradient_smooth shape control _ hqpos).comp qσ
        (((contDiffAt_snd.comp qσ contDiffAt_fst).prodMk (by fun_prop)).prodMk (contDiffAt_const.add (contDiffAt_const.mul hqu_sm.self)))
    exact (SmoothAt.of_contDiff (contDiff_fst.comp contDiff_fst)).mul hgrad_loc
  have hlog_pos_sm (x : ℝ) (hx : 0 < x) : SmoothAt Real.log x :=
    SmoothAt.of_contDiffOn isOpen_Ioi (fun y hy => (Real.contDiffAt_log.mpr hy.ne').contDiffWithinAt) hx
  have hlog1_sm : SmoothAt (fun q : Plane => Real.log q.1) p :=
    (hlog_pos_sm p.1 (by change 0 < base; linarith [hbase.1])).comp (f := Prod.fst)
      (SmoothAt.of_contDiff contDiff_fst)
  have hsp0_pos : 0 < bias - slow fold := by linarith [hsp0]
  have hlog2_sm : SmoothAt (fun q : Plane => Real.log (q.2 - slow fold)) p :=
    (hlog_pos_sm (p.2 - slow fold) hsp0_pos).comp (f := fun q : Plane => q.2 - slow fold)
      ((SmoothAt.of_contDiff contDiff_snd).sub (SmoothAt.const (slow fold) _))
  have hint_full_sm : SmoothAt (fun q : Plane => ∫ σ in (0 : ℝ)..1, intFn (q, σ)) p :=
    integral_smooth (by rw [uIcc_of_le zero_le_one]; exact hint_sm)
  have hlog_sm : SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p :=
    ((hlog1_sm.sub hlog2_sm).add ((SmoothAt.const (1 / delta) _).mul hint_full_sm)).congr hlog_eq.symm
  refine ⟨hlog_sm, fun vs h1 h2 => ?_⟩
  rw [(dirDeriv_congr hlog_eq).eq_of_nhds,
    dirDeriv_add (hlog1_sm.sub hlog2_sm) ((SmoothAt.const (1 / delta) _).mul hint_full_sm),
    dirDeriv_sub hlog1_sm hlog2_sm, dirDeriv_const_mul (1 / delta) hint_full_sm,
    dirDeriv_integral (by rw [uIcc_of_le zero_le_one]; exact hint_sm)]
  have hb1 : |dirDeriv vs (fun q : Plane => Real.log q.1) p| ≤ 2 * prodNorm vs := by
    refine dirDeriv_fst_1d_bound (E := ℝ) (F := ℝ) (by norm_num)
      (hlog_pos_sm p.1 (by change 0 < base; linarith [hbase.1]))
      (fun k hk1 hk2 => (iteratedDeriv_log_le (by change 0 < base; linarith [hbase.1]) hk1 hk2).trans ?_)
      vs h1 h2
    have hinv_le1 : base⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbase.1.le
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (inv_nonneg.mpr (by linarith [hbase.1])) hinv_le1)
  have hb2 : |dirDeriv vs (fun q : Plane => Real.log (q.2 - slow fold)) p| ≤ 16 * prodNorm vs := by
    let f2 : ℝ → ℝ := fun a => Real.log (a - slow fold)
    have hf2_sm : SmoothAt f2 p.2 :=
      (hlog_pos_sm (p.2 - slow fold) hsp0_pos).comp (f := fun a : ℝ => a - slow fold)
        ((SmoothAt.of_contDiff contDiff_id).sub (SmoothAt.const (slow fold) _))
    have hswap := dirDeriv_fst_1d_bound (E := ℝ) (F := ℝ) (f := f2) (p := p.2) (y := p.1) (M := 16)
      (by norm_num) hf2_sm
      (fun k hk1 hk2 => by
        have hshift := iteratedDeriv_comp_sub_const (n := k) (f := Real.log) (s := slow fold)
        rw [show f2 = fun a => Real.log (a - slow fold) from rfl, congrFun hshift p.2]
        have _ := _hd2
        have hinv_le2 : (bias - slow fold)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hsp0_pos (by norm_num)]; linarith [hsp0]
        refine (iteratedDeriv_log_le hsp0_pos hk1 hk2).trans ?_
        calc 2 * (bias - slow fold)⁻¹ ^ k ≤ 2 * (2 : ℝ) ^ k := by gcongr
          _ ≤ 2 * (2 : ℝ) ^ 3 := by gcongr; norm_num
          _ = 16 := by norm_num)
      (vs.map Prod.swap) (by simp; exact h1) (by simp; exact h2)
    have hpush : ∀ (xs : List Plane) (q : Plane), SmoothAt f2 q.2 →
        dirDeriv xs (fun x : Plane => f2 x.2) q = dirDeriv (xs.map Prod.swap) (fun x : Plane => f2 x.1) q.swap := by
      intro xs; induction xs with
      | nil => intro q _; rfl
      | cons v xs ih =>
        intro q hq
        have hfn : dirDeriv xs (fun x : Plane => f2 x.2) =ᶠ[𝓝 q]
            fun x : Plane => dirDeriv (xs.map Prod.swap) (fun z : Plane => f2 z.1) x.swap :=
          (continuousAt_snd.tendsto.eventually hq.eventually).mono fun x hx => ih x hx
        change fderiv ℝ (dirDeriv xs (fun x : Plane => f2 x.2)) q v =
          fderiv ℝ (dirDeriv (xs.map Prod.swap) (fun z : Plane => f2 z.1)) q.swap v.swap
        rw [hfn.fderiv_eq]
        have hswap_sm : SmoothAt (dirDeriv (xs.map Prod.swap) (fun z : Plane => f2 z.1)) q.swap :=
          dirDeriv_smooth (hq.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))
        exact congrArg (fun T => T v) ((hswap_sm.self.differentiableAt (by simp)).hasFDerivAt.comp q
          (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt).fderiv
    have hpn_sw : ∀ xs : List Plane, prodNorm (xs.map Prod.swap) = prodNorm xs := by
      intro xs; induction xs with
      | nil => simp [prodNorm]
      | cons v xs ih =>
        simp only [List.map_cons, prodNorm_cons, ih]
        congr 1; simp [Prod.norm_def, max_comm]
    rw [hpush vs p hf2_sm]
    exact hswap.trans_eq (by rw [hpn_sw])
  have hint_pt (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
      |dirDeriv vs (fun q => intFn (q, σ)) p| ≤
        8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (1 + 3 * P_u) * prodNorm vs := by
    have hbox := hboxes.self_of_nhds
    have hvalid : base ∈ Ioo 0 cap := ⟨by linarith [hbase.1], by linarith [hbase.1, hbase.2]⟩
    have harc := shot_spec shape control hbox (Ioo_subset_Icc_self hvalid)
    have hdep : base - base * σ ∈ Icc 0 cap := ⟨by nlinarith [hbase.1, hσ.2], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
    have hbd : |u (p, σ)| ≤ wall cap := by
      rw [hu_eq.self_of_nhds σ hσ]
      have h1 := harc.above (base - base * σ) hdep
      rw [show -(base - base * σ) = -base + base * σ by ring] at h1
      exact h1.trans (wall_mono hdep.2)
    let Gσ : Plane × ℝ → ℝ := fun qy =>
      slopeGradient fast slow ((qy.1.2, height + delta ^ 2 * (-qy.1.1 + qy.1.1 * σ)), fold + delta * qy.2)
    have hGσ_sm : SmoothAt Gσ (p, u (p, σ)) := by
      have hpos : 0 < p.2 - slow (fold + delta * u (p, σ)) :=
        hsp_lb (delta * u (p, σ)) (hzy_bd _ hbd) bias hbias.le
      have hne_ev : ∀ᶠ qy : Plane × ℝ in 𝓝 (p, u (p, σ)), 0 < qy.1.2 - slow (fold + delta * qy.2) :=
        (by have := control.smooth.continuous; fun_prop : Continuous fun qy : Plane × ℝ => qy.1.2 - slow (fold + delta * qy.2))
          |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
      filter_upwards [hne_ev] with qy hqy
      exact (gradient_smooth shape control _ hqy).comp qy
        (((contDiffAt_snd.comp qy contDiffAt_fst).prodMk (by fun_prop)).prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)))
    have huσ_sm : SmoothAt (fun q : Plane => u (q, σ)) p :=
      (hu_sm σ hσ).comp (f := fun q : Plane => (q, σ)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const σ _))
    have hc_bd (us : List Plane) (hu : us.length ≤ 3) :
        |dirDeriv us (fun q : Plane => q.1) p| ≤ max eta 1 * R * prodNorm us := by
      have hcap_le : cap ≤ max eta 1 * R := by
        have hd42 : delta ^ 4 ≤ delta ^ 2 := by
          have : delta ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg delta]
        calc cap = eta * (1 / delta ^ 2) := by unfold cap; ring
          _ ≤ max eta 1 * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
          _ ≤ max eta 1 * R := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hdelta 4) hd42) hC_nn
      have h1_le : 1 ≤ max eta 1 * R := (le_max_right eta 1).trans (le_mul_of_one_le_right hC_nn hR_ge1)
      rw [show (fun q : Plane => q.1) = fun q => 0 + 1 * q.1 by funext q; ring]
      exact dirDeriv_affine_fst_bound (c₀ := 0) (c₁ := 1) (p := p)
        (by change |0 + 1 * base| ≤ _; rw [zero_add, one_mul, abs_of_pos (by linarith [hbase.1])]; linarith [hbase.2, hcap_le])
        (by rw [abs_one]; exact h1_le) (by positivity) us hu
    have hcomp_bd (us : List Plane) (hu : us.length ≤ 3) :
        |dirDeriv us (fun q => Gσ (q, u (q, σ))) p| ≤
          (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (3 * P_u) * prodNorm us := by
      cases us with
      | nil =>
        simp only [dirDeriv, prodNorm_nil, mul_one]
        have hlvl0 : |-p.1 + p.1 * σ| ≤ eta / delta ^ 2 := by
          change |-base + base * σ| ≤ cap
          rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]
        have h0 := dirDeriv_sampleGrad_evalPartial_bound hdelta hd1 _hd2 heta_le hM₀ rfl hbias.le hσ
          hlvl0 (hzy_bd _ hbd) hsp_lb hgrad_bd shape control [] 0 (by simp)
        simp only [evalPartial, dirDeriv, prodNorm_nil, mul_one] at h0
        have h1a : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (lowerCount 3)]
        have h1b : (1 : ℝ) ≤ (1 + Y_u) ^ 3 := one_le_pow₀ (by linarith)
        have h1c : (1 : ℝ) ≤ R ^ (3 * P_u) := one_le_pow₀ hR_ge1
        exact h0.trans (by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1b) h1c))])
      | cons v rest =>
        have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
        have hcomp := dirDeriv_comp_bound (M := M₀) (Y := Y_u * R ^ P_u) hGσ_sm huσ_sm hne hM₀ (by positivity)
          (fun α β _ hb => dirDeriv_sampleGrad_evalPartial_bound hdelta hd1 _hd2 heta_le hM₀ rfl hbias.le hσ
            (by change |-base + base * σ| ≤ cap; rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hσ.1, hσ.2])
            (hzy_bd _ hbd) hsp_lb hgrad_bd shape control α β (hb.trans hu))
          (fun ws hw1 hw2 => hu_bd σ hσ ws hw1 (hw2.trans hu))
        have h1Y : 1 + Y_u * R ^ P_u ≤ (1 + Y_u) * R ^ P_u := by
          have : 1 ≤ R ^ P_u := one_le_pow₀ hR_ge1; nlinarith
        have hlc_mono : lowerCount (v :: rest).length ≤ lowerCount 3 := by
          match h : (v :: rest).length with
          | 0 => simp [lowerCount] | 1 => simp [lowerCount] | 2 => simp [lowerCount] | 3 => simp [lowerCount] | n + 4 => omega
        calc |dirDeriv (v :: rest) (fun q => Gσ (q, u (q, σ))) p|
            ≤ (1 + (lowerCount (v :: rest).length : ℝ)) * M₀ * (1 + Y_u * R ^ P_u) ^ (v :: rest).length * prodNorm (v :: rest) := hcomp
          _ ≤ (1 + (lowerCount 3 : ℝ)) * M₀ * ((1 + Y_u) * R ^ P_u) ^ 3 * prodNorm (v :: rest) := by
              have hpow1 := pow_le_pow_left₀ (by positivity) h1Y (v :: rest).length
              have hbase1 : 1 ≤ (1 + Y_u) * R ^ P_u := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR_ge1)
              have hpow2 := pow_le_pow_right₀ hbase1 hu
              have hlc_r : (lowerCount (v :: rest).length : ℝ) ≤ (lowerCount 3 : ℝ) := by exact_mod_cast hlc_mono
              exact mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) hM₀) (hpow1.trans hpow2) (by positivity) (by positivity))
                (prodNorm_nonneg (v :: rest))
          _ = (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (3 * P_u) * prodNorm (v :: rest) := by
              rw [mul_pow, ← pow_mul, mul_comm P_u 3]; ring
    have hprod := dirDeriv_product_bound (vs := vs) (SmoothAt.of_contDiff contDiff_fst)
      (hGσ_sm.comp (f := fun q => (q, u (q, σ))) ((SmoothAt.of_contDiff contDiff_id).prodMk huσ_sm))
      (by positivity) (by positivity)
      (fun us hus => hc_bd us (hus.trans h2)) (fun us hus => hcomp_bd us (hus.trans h2))
    have h2p : (2 : ℝ) ^ vs.length ≤ 8 := (pow_le_pow_right₀ (by norm_num) h2).trans_eq (by norm_num)
    refine hprod.trans ?_
    calc (2 : ℝ) ^ vs.length * (max eta 1 * R) * ((1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (3 * P_u)) * prodNorm vs
        ≤ 8 * (max eta 1 * R) * ((1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (3 * P_u)) * prodNorm vs := by
            have := prodNorm_nonneg vs; gcongr
      _ = 8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (1 + 3 * P_u) * prodNorm vs := by
            rw [pow_add, pow_one]; ring
  have hint_bd : |∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p| ≤
      8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (1 + 3 * P_u) * prodNorm vs := by
    have hcont : ContinuousOn (fun σ => dirDeriv vs (fun q => intFn (q, σ)) p) (Icc (0 : ℝ) 1) :=
      fun σ hσ => ((dirDeriv_time_smooth (vs := vs) (hint_sm σ hσ)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    calc |∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p|
        ≤ ∫ σ in (0 : ℝ)..1, |dirDeriv vs (fun q => intFn (q, σ)) p| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (1 + 3 * P_u) * prodNorm vs) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const hint_pt
      _ = _ := by simp
  have h1_d_le_R : 1 / delta ≤ R := by
    unfold R; exact one_div_le_one_div_of_le (pow_pos hdelta 4) (by
      have h1 : delta ^ 3 ≤ 1 := pow_le_one₀ hdelta.le hd1
      nlinarith [hdelta, hd1])
  have hR_pow_mul : (1 / delta) * R ^ (1 + 3 * P_u) ≤ R ^ N_log := by
    calc (1 / delta) * R ^ (1 + 3 * P_u) ≤ R * R ^ (1 + 3 * P_u) := mul_le_mul_of_nonneg_right h1_d_le_R (by positivity)
      _ = R ^ (2 + 3 * P_u) := by rw [← pow_succ', show (1 + 3 * P_u) + 1 = 2 + 3 * P_u by omega]
      _ ≤ R ^ N_log := pow_le_pow_right₀ hR_ge1 (by unfold N_log; omega)
  have hRN_ge1 : 1 ≤ R ^ N_log := one_le_pow₀ hR_ge1
  have hterm3 : |(1 / delta) * ∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p| ≤
      8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ N_log * prodNorm vs := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hdelta)]
    calc (1 / delta) * |∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p|
        ≤ (1 / delta) * (8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ (1 + 3 * P_u) * prodNorm vs) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = (8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3) * ((1 / delta) * R ^ (1 + 3 * P_u)) * prodNorm vs := by ring
      _ ≤ (8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3) * R ^ N_log * prodNorm vs := by
          have := prodNorm_nonneg vs; gcongr
  calc |dirDeriv vs (fun q : Plane => Real.log q.1) p - dirDeriv vs (fun q : Plane => Real.log (q.2 - slow fold)) p +
          (1 / delta) * ∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p|
      ≤ (|dirDeriv vs (fun q : Plane => Real.log q.1) p| + |dirDeriv vs (fun q : Plane => Real.log (q.2 - slow fold)) p|) +
          |(1 / delta) * ∫ σ in (0 : ℝ)..1, dirDeriv vs (fun q => intFn (q, σ)) p| :=
          (abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)
    _ ≤ (2 * prodNorm vs + 16 * prodNorm vs) +
          8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ N_log * prodNorm vs :=
          add_le_add (add_le_add hb1 hb2) hterm3
    _ ≤ 18 * R ^ N_log * prodNorm vs +
          8 * max eta 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3 * R ^ N_log * prodNorm vs := by
          have := prodNorm_nonneg vs; nlinarith
    _ = C_log * R ^ N_log * prodNorm vs := by unfold C_log; ring

/-! ### Exponential `s`-damping on `shot ... (-cap)` via `dirDeriv_forward_kernel_damped_explicit` -/

private theorem absorb_delta3_pow (N_d : ℕ) {F c_raw delta gap pnorm : ℝ}
    (hF : 0 ≤ F) (hc : 0 < c_raw) (hdelta : 0 < delta) (hd1 : delta ≤ 1)
    (hgap : c_raw / delta ^ 3 ≤ gap) (hp : 0 ≤ pnorm) :
    F * (1 / delta ^ 4) ^ N_d * Real.exp (-gap) * pnorm ≤
      F * ((2 * (2 * N_d + 1 : ℝ)) / c_raw) ^ (2 * N_d) *
        Real.exp (-(c_raw / 2 / delta ^ 3)) * pnorm := by
  have hpow_abs : (1 / delta ^ 4) ^ N_d ≤ (1 / delta ^ 3) ^ (2 * N_d) := by
    rw [one_div_pow, one_div_pow, ← pow_mul, ← pow_mul]
    exact one_div_le_one_div_of_le (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (by omega))
  have habs := eps_inv_pow_mul_exp_le (2 * N_d) hc (pow_pos hdelta 3)
  have hexp : Real.exp (-gap) ≤ Real.exp (-(c_raw / delta ^ 3)) := Real.exp_le_exp.mpr (by linarith)
  have h1 : F * (1 / delta ^ 4) ^ N_d * Real.exp (-gap) ≤
      F * ((1 / delta ^ 3) ^ (2 * N_d) * Real.exp (-(c_raw / delta ^ 3))) := by
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_abs hF) hexp (Real.exp_pos _).le (by positivity)
  have h2 : F * ((1 / delta ^ 3) ^ (2 * N_d) * Real.exp (-(c_raw / delta ^ 3))) ≤
      F * ((2 * (2 * N_d + 1 : ℝ)) / c_raw) ^ (2 * N_d) * Real.exp (-(c_raw / 2 / delta ^ 3)) := by
    have hmul := mul_le_mul_of_nonneg_left habs hF
    simpa only [mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using hmul
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hp

private theorem crossing_shot_w_damped {fast slow : ℝ → ℝ}
    {fold height lower upper eta delta base bias size b_max small large M₀ M_rhs Y_v Y_w : ℝ}
    {v₁ w : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta)
    (hM₀ : 0 ≤ M₀) (hsmall_pos : 0 < small) (hYv_nn : 0 ≤ Y_v) (hYw_nn : 0 ≤ Y_w)
    (hMrhs_eq : M_rhs = 8 * (max eta 1 * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) +
      8 * max eta 1 * M₀)))
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hphi_bd : ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M₀)
    (hinv_bd : ∀ b ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun bz : Plane => (bz.1 - slow (fold + bz.2))⁻¹) (b, z)| ≤ M₀ * prodNorm α)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max)
    (hv_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      v₁ (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 - (eta / delta ^ 2 / 2 - q.1) * σ))
    (hv_bd1 : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => v₁ (q, 1)) (base, bias)| ≤ Y_v * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs)
    (hw_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2),
      w (q, τ) = shot fast slow fold delta (eta / delta ^ 2) q (-(eta / delta ^ 2) / 2 - τ))
    (hw_sm : ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2), SmoothAt w ((base, bias), τ))
    (hw_ode : ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2), ∀ᶠ q in 𝓝 (base, bias),
      HasDerivAt (fun s => w (q, s)) (-slope fast slow fold (inner delta q.2) (-(eta / delta ^ 2) / 2 - τ) (w (q, τ))) τ)
    (hw_bd : ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2), ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => w (q, τ)) (base, bias)| ≤ Y_w * (1 / delta ^ 4) ^ polyExpP (polyExp 3) 3 * prodNorm vs) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let B : ℝ := 3 * Real.exp (4 * small)
    let L_w : ℝ := max eta 1
    let P_w : ℕ := polyExpP (polyExp 3) 3
    let N_d : ℕ := gaussExp2 P_w 3
    let c_raw : ℝ := small * eta * √eta / 4
    let C_d : ℝ := forwardDampedConst B L_w M_rhs Y_w Y_v 3 * ((2 * (2 * N_d + 1 : ℝ)) / c_raw) ^ (2 * N_d)
    ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs (fun q => shot fast slow fold delta cap q (-cap)) p| ≤
        C_d * Real.exp (-(c_raw / 2 / delta ^ 3)) * prodNorm vs := by
  intro cap p B L_w P_w N_d c_raw C_d vs h1 h2 hd
  let R : ℝ := 1 / delta ^ 4
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hcap_half : 0 ≤ cap / 2 := by linarith
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hB_ge1 : 1 ≤ B := by
    unfold B
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (4 * small) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by norm_num)
  have hMrhs_nn : 0 ≤ M_rhs := by rw [hMrhs_eq]; positivity
  have hLw_nn : 0 ≤ L_w := le_trans zero_le_one (le_max_right eta 1)
  let G : (Plane × ℝ) × ℝ → ℝ := fun qτy =>
    -slope fast slow fold (inner delta qτy.1.1.2) (-cap / 2 - qτy.1.2) qτy.2
  have hvar_p := hvars.self_of_nhds
  have hw_p_eq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) :
      w (p, τ) = shot fast slow fold delta cap p (-cap / 2 - τ) := by
    have h := hw_eq.self_of_nhds τ hτ
    simpa only [cap, p, neg_div] using h
  have hG_sm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) : SmoothAt G ((p, τ), w (p, τ)) := by
    have hpos : 0 < p.2 - slow (fold + delta * w (p, τ)) := by
      rw [hw_p_eq τ hτ]
      have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hbd : |shot fast slow fold delta cap p (-cap / 2 - τ)| ≤ wall cap := by
        have h1' := hvar_p.arc.above (cap / 2 + τ) hdep
        rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1'
        exact h1'.trans (wall_mono hdep.2)
      exact hsp_lb (delta * shot fast slow fold delta cap p (-cap / 2 - τ)) (hzy_bd _ hbd) bias hbias.le
    have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < x.1.1.2 - slow (fold + delta * x.2)} := by
      have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
    have := shape.phi_smooth; have := control.smooth
    filter_upwards [hopen.mem_nhds hpos] with x hx
    unfold G slope numerator speed inner
    exact show ContDiffAt ℝ ∞ _ x by fun_prop (disch := exact hx.ne')
  have hode : ∀ τ ∈ Icc (0 : ℝ) (cap / 2), ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun s => w (q, s)) (G ((q, τ), w (q, τ))) τ := by
    intro τ hτ
    exact (hw_ode τ hτ).mono fun q hq => by
      simpa only [G, cap, neg_div] using hq
  let φ : ℝ → ℝ := fun τ => (small / 2) * depthPower (cap / 2 + τ)
  have hker (τ₁ : ℝ) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) (cap / 2)) (τ₂ : ℝ) (hτ₂ : τ₂ ∈ Icc τ₁ (cap / 2)) :
      Real.exp (∫ σ in τ₁..τ₂, deriv (fun y => G ((p, σ), y)) (w (p, σ))) ≤
        B * Real.exp (-(φ τ₂ - φ τ₁)) := by
    have hdep1 : cap / 2 + τ₁ ∈ Icc 0 cap := ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩
    have hdep2 : cap / 2 + τ₂ ∈ Icc 0 cap := ⟨by linarith [hτ₁.1, hτ₂.1], by linarith [hτ₂.2]⟩
    have hcongr : (∫ σ in τ₁..τ₂, deriv (fun y => G ((p, σ), y)) (w (p, σ))) =
        ∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-cap / 2 + (-1) * σ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hτ₂.1]
      intro σ hσ
      have hσ_0 : σ ∈ Icc (0 : ℝ) (cap / 2) := ⟨hτ₁.1.trans hσ.1, hσ.2.trans hτ₂.2⟩
      have hrew_l : -cap / 2 - σ = -cap / 2 + (-1) * σ := by ring
      dsimp only
      change deriv (fun y => -slope fast slow fold (inner delta bias) (-cap / 2 - σ) y) (w (p, σ)) = _
      rw [hrew_l, hw_p_eq σ hσ_0, hrew_l]
      exact (deriv.neg (f := slope fast slow fold (inner delta bias) (-cap / 2 + (-1) * σ))).trans
        (by simp [linearRate])
    rw [hcongr]
    have hchg : (∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta bias (shot fast slow fold delta cap p) (-cap / 2 + (-1) * σ)) =
        ∫ level in (-cap / 2 + (-1) * τ₁)..(-cap / 2 + (-1) * τ₂),
          linearRate fast slow fold delta bias (shot fast slow fold delta cap p) level := by
      have := intervalIntegral.smul_integral_comp_mul_add (a := τ₁) (b := τ₂)
        (f := linearRate fast slow fold delta bias (shot fast slow fold delta cap p)) (-1) (-cap / 2)
      simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul] at this
      simpa only [add_comm] using this
    rw [hchg, show -cap / 2 + (-1) * τ₁ = -(cap / 2 + τ₁) by ring,
      show -cap / 2 + (-1) * τ₂ = -(cap / 2 + τ₂) by ring]
    have hout : Outward base (cap / 2 + τ₁) (cap / 2 + τ₂) :=
      Or.inl ⟨by linarith [hbase.2, hτ₁.1], by linarith [hτ₂.1]⟩
    have hdp_le : depthPower (cap / 2 + τ₁) ≤ depthPower (cap / 2 + τ₂) :=
      mul_le_mul (by linarith [hτ₂.1]) (Real.sqrt_le_sqrt (by linarith [hτ₂.1])) (Real.sqrt_nonneg _) (by linarith [hτ₁.1, hτ₂.1])
    have habs : |depthPower (cap / 2 + τ₂) - depthPower (cap / 2 + τ₁)| =
        depthPower (cap / 2 + τ₂) - depthPower (cap / 2 + τ₁) := abs_of_nonneg (sub_nonneg.mpr hdp_le)
    refine (hvar_p.propagation _ hdep1 _ hdep2 hout).trans_eq ?_
    rw [habs]; unfold B φ; ring_nf
  have hbG (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) (α : List Plane) (β : ℕ) (_h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (w (p, τ))| ≤ M_rhs * R * prodNorm α := by
    have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hbd : |w (p, τ)| ≤ wall cap := by
      rw [hw_p_eq τ hτ]
      have h1' := hvar_p.arc.above (cap / 2 + τ) hdep
      rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1'
      exact h1'.trans (wall_mono hdep.2)
    have h1_d2 : 1 ≤ 1 / delta ^ 2 := (one_le_div (pow_pos hdelta 2)).mpr (pow_le_one₀ hdelta.le hd1)
    have h1_le : 1 ≤ L_w * (1 / delta ^ 2) := (le_max_right eta 1).trans (le_mul_of_one_le_right hLw_nn h1_d2)
    have haff := affine_mul_slope_evalPartial_bound (p := p)
      (cFn := fun _ : Plane => (-1 : ℝ)) (tFn := fun _ : Plane => -cap / 2 - τ)
      hdelta hd1 hd2 hM₀ hLw_nn (abs_le.mp hbias.le) rfl hbd (hzy_bd _ hbd) hsp_lb hphi_bd hinv_bd
      control.smooth shape.phi_smooth (SmoothAt.const (-1) _) (SmoothAt.const (-cap / 2 - τ) _)
      (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
      (fun γ hγ => by
        rw [show (fun _ : Plane => (-1 : ℝ)) = fun q => -1 + 0 * q.1 by funext q; ring]
        exact dirDeriv_affine_fst_bound (c₀ := -1) (c₁ := 0) (p := p)
          (by simpa using h1_le) (by simp; positivity) (by positivity) γ hγ)
      (fun γ h1' _ => by
        rw [dirDeriv_const _ _ (by intro h; simp [h] at h1'), abs_zero]
        exact mul_nonneg (mul_nonneg hLw_nn (by positivity)) (prodNorm_nonneg γ))
      α β h2
    have haff' : |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (w (p, τ))| ≤
        8 * (L_w * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * L_w * M₀)) *
          (1 / delta ^ 4) * prodNorm α := by
      simpa only [neg_one_mul] using haff
    exact haff'.trans_eq (by rw [hMrhs_eq])
  have hbG_zero (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap / 2)) (γ : List Plane) (β : ℕ)
      (_h1 : 1 ≤ γ.length + β) (_h2 : γ.length + β ≤ 3) (hdγ : hasDamped isFirstDir γ) :
      evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) γ β p (w (p, τ)) = 0 := by
    let fτ : Plane → ℝ := fun ya => -slope fast slow fold (inner delta ya.2) (-cap / 2 - τ) ya.1
    have hpos : 0 < p.2 - slow (fold + delta * w (p, τ)) := by
      rw [hw_p_eq τ hτ]
      have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hbd : |shot fast slow fold delta cap p (-cap / 2 - τ)| ≤ wall cap := by
        have h1' := hvar_p.arc.above (cap / 2 + τ) hdep
        rw [show -(cap / 2 + τ) = -cap / 2 - τ by ring] at h1'
        exact h1'.trans (wall_mono hdep.2)
      exact hsp_lb (delta * shot fast slow fold delta cap p (-cap / 2 - τ)) (hzy_bd _ hbd) bias hbias.le
    have hfτ_sm : SmoothAt fτ (w (p, τ), p.2) := by
      have hopen : IsOpen {ya : Plane | 0 < ya.2 - slow (fold + delta * ya.1)} := by
        have := control.smooth.continuous; exact isOpen_lt continuous_const (by fun_prop)
      have := shape.phi_smooth; have := control.smooth
      filter_upwards [hopen.mem_nhds hpos] with ya hya
      unfold fτ slope numerator speed inner
      exact show ContDiffAt ℝ ∞ _ ya by fun_prop (disch := exact hya.ne')
    exact evalPartial_fst_swap_zero hfτ_sm hdγ
  have hlen : cap / 2 - 0 ≤ L_w * R := by
    have hcap_le : cap / 2 ≤ eta * (1 / delta ^ 2) := by
      have : cap / 2 = (1 / 2) * (eta * (1 / delta ^ 2)) := by unfold cap; ring
      rw [this]; nlinarith [mul_nonneg heta_pos.le (show (0 : ℝ) ≤ 1 / delta ^ 2 by positivity)]
    have hd42 : delta ^ 4 ≤ delta ^ 2 := by
      have hsq : delta ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg delta]
    calc cap / 2 - 0 = cap / 2 := sub_zero _
      _ ≤ eta * (1 / delta ^ 2) := hcap_le
      _ ≤ L_w * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
      _ ≤ L_w * R := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hdelta 4) hd42) hLw_nn
  have hP_le : polyExp 3 ≤ P_w := by
    unfold P_w polyExpP; exact (le_max_right _ _).trans (le_max_left _ _)
  have hbInit (us : List Plane) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) (_ : hasDamped isFirstDir us) :
      |dirDeriv us (fun q => w (q, 0)) p| ≤ Y_v * R ^ P_w * prodNorm us := by
    have h0 : (fun q => w (q, 0)) =ᶠ[𝓝 p] fun q => v₁ (q, 1) := by
      filter_upwards [hw_eq, hv_eq] with q hqw hqv
      rw [hqw 0 (left_mem_Icc.mpr hcap_half), hqv 1 (right_mem_Icc.mpr zero_le_one)]; congr 1; ring
    rw [(dirDeriv_congr h0).eq_of_nhds]
    exact (hv_bd1 us hu1 hu2).trans (by
      have := prodNorm_nonneg us; gcongr)
  have hgen := dirDeriv_forward_kernel_damped_explicit (damped := isFirstDir)
    (u := w) (G := G) (p := p) (φ := φ) (a := 0) (b := cap / 2)
    (span := L_w) (R := R) (B := B) (M := M_rhs) (Y₀ := Y_w) (I₀ := Y_v) (K := 3) (P := P_w)
    hcap_half hlen hR_ge1 hB_ge1 hMrhs_nn hYw_nn hYv_nn hw_sm hG_sm hode hker hbG hbG_zero
    (fun τ hτ us hu1 hu2 => hw_bd τ hτ us hu1 (le_of_lt hu2)) hbInit
  have heq_end : (fun q => shot fast slow fold delta cap q (-cap)) =ᶠ[𝓝 p] fun q => w (q, cap / 2) :=
    hw_eq.mono fun q hq => by
      dsimp only
      rw [hq (cap / 2) (right_mem_Icc.mpr hcap_half)]; congr 1; ring
  rw [(dirDeriv_congr heq_end).eq_of_nhds]
  have hres := hgen (cap / 2) (right_mem_Icc.mpr hcap_half) vs h1 h2 hd
  have hdp_gap : c_raw / delta ^ 3 ≤ φ (cap / 2) - φ 0 := by
    have hsqrt_le : √(cap / 2) ≤ √cap := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_cap : √cap = √eta / delta := by
      unfold cap; rw [Real.sqrt_div heta_pos.le, Real.sqrt_sq hdelta.le]
    have hdp_diff : (cap / 2) * √cap ≤ depthPower cap - depthPower (cap / 2) := by
      change (cap / 2) * √cap ≤ cap * √cap - (cap / 2) * √(cap / 2)
      nlinarith
    have hval : c_raw / delta ^ 3 = (small / 2) * ((cap / 2) * √cap) := by
      unfold c_raw; rw [hsqrt_cap]; unfold cap; ring
    have hφ_diff : φ (cap / 2) - φ 0 = (small / 2) * (depthPower cap - depthPower (cap / 2)) := by
      unfold φ; rw [add_zero, show cap / 2 + cap / 2 = cap by ring]; ring
    rw [hφ_diff, hval]
    exact mul_le_mul_of_nonneg_left hdp_diff (by linarith)
  have hc_raw_pos : 0 < c_raw := by unfold c_raw; positivity
  exact hres.trans (absorb_delta3_pow N_d (forwardDampedConst_nonneg B L_w M_rhs Y_w Y_v 3)
    hc_raw_pos hdelta hd1 hdp_gap (prodNorm_nonneg vs))

/-! ### Higher-order bounds on `transmitted`, `exitDatum`, and `entranceCost` -/

private theorem crossing_exit_higher {fast slow : ℝ → ℝ}
    {fold _height _lower _upper eta delta base bias small large C_log Y_u : ℝ}
    {N_log : ℕ} {u : Plane × ℝ → ℝ}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta)
    (hClog : 0 ≤ C_log) (_hYu : 0 ≤ Y_u)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (_hbias : |bias| < 1 / 4)
    (hu_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      u (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 + q.1 * σ))
    (hu_sm1 : SmoothAt u ((base, bias), 1))
    (hu_bd1 : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => u (q, 1)) (base, bias)| ≤ Y_u * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs)
    (hlog_sm : SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 (eta / delta ^ 2) q.1) (base, bias))
    (hlog_bd : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => logTransmission fast slow fold delta q.2 (eta / delta ^ 2) q.1) (base, bias)| ≤
        C_log * (1 / delta ^ 4) ^ N_log * prodNorm vs) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let C_tr : ℝ := (1 + (lowerCount 3 : ℝ)) * (1 + C_log) ^ 3 * (2 * max eta 1 * Real.exp (4 * small))
    let N_tr : ℕ := 1 + 3 * N_log
    SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p ∧
    SmoothAt (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p ∧
    (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤
        Y_u * R ^ polyExp 3 * prodNorm vs) ∧
    (∀ vs : List Plane, vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p| ≤
        C_tr * R ^ N_tr * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs) ∧
    (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
      |partialXY i j (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤
        C_tr * R ^ N_tr * Real.exp (-(small / 2 * depthPower base))) := by
  intro cap p R C_tr N_tr
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hex_eq : (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) =ᶠ[𝓝 p] fun q => u (q, 1) :=
    hu_eq.mono fun q hq => by
      have := hq 1 (right_mem_Icc.mpr zero_le_one)
      simpa only [exitDatum, mul_one, neg_add_cancel] using this.symm
  have hex_sm : SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p :=
    (hu_sm1.comp (f := fun q : Plane => (q, (1 : ℝ)))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const 1 _))).congr hex_eq.symm
  have htr_eq : (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) =ᶠ[𝓝 p]
      fun q => Real.exp (logTransmission fast slow fold delta q.2 cap q.1) := by
    filter_upwards [hvars] with q hqv
    have hpos := (hqv.peak 0 ⟨le_rfl, hcap_nn⟩).1
    rw [neg_zero] at hpos
    exact (Real.exp_log hpos).symm
  have htr_sm : SmoothAt (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p :=
    ((SmoothAt.of_contDiff Real.contDiff_exp).comp (f := fun q : Plane =>
      logTransmission fast slow fold delta q.2 cap q.1) hlog_sm).congr htr_eq.symm
  have htr_bd (vs : List Plane) (hv : vs.length ≤ 3) :
      |dirDeriv vs (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p| ≤
        C_tr * R ^ N_tr * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs := by
    rw [(dirDeriv_congr htr_eq).eq_of_nhds]
    have hexp := dirDeriv_exp_bound (Y := C_log * R ^ N_log) hlog_sm (by positivity) hlog_bd vs hv
    have hterm := hvars.self_of_nhds.terminal.2
    have hlog_p : Real.exp (logTransmission fast slow fold delta p.2 cap p.1) =
        sensitivity fast slow fold delta bias cap base 0 :=
      (htr_eq.self_of_nhds).symm
    have hbase_le : base ≤ max eta 1 * R := by
      have hd42 : delta ^ 4 ≤ delta ^ 2 := by
        have : delta ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg delta]
      have hcap_le : cap ≤ max eta 1 * R :=
        calc cap = eta * (1 / delta ^ 2) := by unfold cap; ring
          _ ≤ max eta 1 * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (le_max_left eta 1) (by positivity)
          _ ≤ max eta 1 * R := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hdelta 4) hd42)
              (le_trans zero_le_one (le_max_right eta 1))
      linarith [hbase.2, hcap_le]
    have h1Y : 1 + C_log * R ^ N_log ≤ (1 + C_log) * R ^ N_log := by
      have : 1 ≤ R ^ N_log := one_le_pow₀ hR_ge1; nlinarith
    have hpow : (1 + C_log * R ^ N_log) ^ 3 ≤ (1 + C_log) ^ 3 * R ^ (3 * N_log) := by
      calc (1 + C_log * R ^ N_log) ^ 3 ≤ ((1 + C_log) * R ^ N_log) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1Y 3
        _ = (1 + C_log) ^ 3 * R ^ (3 * N_log) := by rw [mul_pow, ← pow_mul, mul_comm N_log 3]
    calc |dirDeriv vs (fun q => Real.exp (logTransmission fast slow fold delta q.2 cap q.1)) p|
        ≤ (1 + (lowerCount 3 : ℝ)) * (1 + C_log * R ^ N_log) ^ 3 *
            sensitivity fast slow fold delta bias cap base 0 * prodNorm vs := by
            have hlog_p' : Real.exp (logTransmission fast slow fold delta bias cap base) =
                sensitivity fast slow fold delta bias cap base 0 := hlog_p
            exact hexp.trans_eq (by rw [hlog_p'])
      _ ≤ (1 + (lowerCount 3 : ℝ)) * ((1 + C_log) ^ 3 * R ^ (3 * N_log)) *
            (2 * (max eta 1 * R) * Real.exp (4 * small) * Real.exp (-(small / 2 * depthPower base))) * prodNorm vs := by
            have h1' : sensitivity fast slow fold delta bias cap base 0 ≤
                2 * (max eta 1 * R) * Real.exp (4 * small) * Real.exp (-(small / 2 * depthPower base)) :=
              hterm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbase_le (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le)
            have hpk := (hvars.self_of_nhds.peak 0 ⟨le_rfl, hcap_nn⟩).1
            rw [neg_zero] at hpk
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left hpow (by linarith [Nat.cast_nonneg (α := ℝ) (lowerCount 3)]))
              h1' hpk.le (by positivity)) (prodNorm_nonneg vs)
      _ = C_tr * R ^ N_tr * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs := by
            unfold C_tr N_tr; rw [pow_add, pow_one]; ring
  refine ⟨hex_sm, htr_sm,
    fun vs h1 h2 => by rw [(dirDeriv_congr hex_eq).eq_of_nhds]; exact hu_bd1 vs h1 h2,
    htr_bd, fun i j hi hij => ?_⟩
  rw [partialXY_eq_swap_head hex_sm hi]
  have hd_eq : dirDeriv [(1, 0)] (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) =ᶠ[𝓝 p]
      fun q => -transmitted fast slow fold delta q.2 cap q.1 := by
    filter_upwards [hex_sm.eventually] with q hq
    have hsl := dirDeriv_fst_slice_eq (r := 1) hq
    change dirDeriv (partialList 1 0) (fun x : Plane => exitDatum fast slow fold delta x.2 cap x.1) q = _
    rw [hsl]
    change fderiv ℝ (fun e : ℝ => exitDatum fast slow fold delta q.2 cap e) q.1 1 = _
    simp only [transmitted, sensitivity, exitDatum]
    rw [show fderiv ℝ (fun e : ℝ => shot fast slow fold delta cap (e, q.2) 0) q.1 1 =
      deriv (fun e : ℝ => shot fast slow fold delta cap (e, q.2) 0) q.1 from rfl, neg_neg]
  rw [(dirDeriv_congr hd_eq).eq_of_nhds,
    show (fun q : Plane => -transmitted fast slow fold delta q.2 cap q.1) =
      fun q => (-1 : ℝ) * transmitted fast slow fold delta q.2 cap q.1 by funext q; ring,
    dirDeriv_const_mul (-1) htr_sm, neg_one_mul, abs_neg]
  have := htr_bd (partialList (i - 1) j) (by rw [partialList_length]; omega)
  rwa [prodNorm_partialList, mul_one] at this

private theorem price_piece_bound {slow : ℝ → ℝ}
    {fold lower upper eta_max delta bias size b_max M₀ Y_f : ℝ} {P_f : ℕ}
    {a b : ℝ} {cFn : Plane → ℝ} {f : Plane × ℝ → ℝ} {p : Plane}
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (hYf : 0 ≤ Y_f)
    (hbias_eq : p.2 = bias) (hbias : |bias| ≤ b_max)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b' : ℝ, |b'| ≤ b_max → 0 < b' - slow (fold + z))
    (hdens_bd : ∀ a' ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun az : Plane => density slow az.1 (fold + az.2)) (a', z)| ≤ M₀ * prodNorm α)
    (control : H2 slow fold lower upper)
    (hc_sm : SmoothAt cFn p)
    (hc_bd : ∀ us : List Plane, us.length ≤ 3 → |dirDeriv us cFn p| ≤ max eta_max 1 * (1 / delta ^ 4) * prodNorm us)
    (hf_sm : ∀ t ∈ Icc a b, SmoothAt f (p, t))
    (hf_zy : ∀ t ∈ Icc a b, |delta * f (p, t)| ≤ size)
    (hf_bd : ∀ t ∈ Icc a b, ∀ us : List Plane, 1 ≤ us.length → us.length ≤ 3 →
      |dirDeriv us (fun q => f (q, t)) p| ≤ Y_f * (1 / delta ^ 4) ^ P_f * prodNorm us) :
    let R : ℝ := 1 / delta ^ 4
    SmoothAt (fun q : Plane => ∫ t in a..b, cFn q * density slow q.2 (fold + delta * f (q, t))) p ∧
    ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => ∫ t in a..b, cFn q * density slow q.2 (fold + delta * f (q, t))) p| ≤
        (b - a) * (8 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3) *
          R ^ (1 + 3 * P_f) * prodNorm vs := by
  intro R
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hCm_nn : 0 ≤ max eta_max 1 := le_trans zero_le_one (le_max_right eta_max 1)
  let intFn : Plane × ℝ → ℝ := fun qt => cFn qt.1 * density slow qt.1.2 (fold + delta * f qt)
  have hint_sm (t : ℝ) (ht : t ∈ Icc a b) : SmoothAt intFn (p, t) := by
    have hpos : 0 < p.2 - slow (fold + delta * f (p, t)) := by
      rw [hbias_eq]; exact hsp_lb (delta * f (p, t)) (hf_zy t ht) bias hbias
    have hne_ev : ∀ᶠ qt : Plane × ℝ in 𝓝 (p, t), 0 < qt.1.2 - slow (fold + delta * f qt) :=
      ((continuousAt_snd.comp continuousAt_fst).sub
        (control.smooth.continuous.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul (hf_sm t ht).self.continuousAt))))
        |>.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
    have hdens_loc : SmoothAt (fun qt : Plane × ℝ => density slow qt.1.2 (fold + delta * f qt)) (p, t) := by
      filter_upwards [hne_ev, (hf_sm t ht).eventually] with qt hqpos hqf
      exact (price_smooth control (point := ((qt.1.2, (0 : ℝ)), fold + delta * f qt)) hqpos).comp qt
        (f := fun x : Plane × ℝ => ((x.1.2, (0 : ℝ)), fold + delta * f x))
        (((contDiffAt_snd.comp qt contDiffAt_fst).prodMk contDiffAt_const).prodMk
          (contDiffAt_const.add (contDiffAt_const.mul hqf.self)))
    exact (hc_sm.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).mul hdens_loc
  have hfull_sm : SmoothAt (fun q : Plane => ∫ t in a..b, intFn (q, t)) p :=
    integral_smooth (by rw [uIcc_of_le hab]; exact hint_sm)
  refine ⟨hfull_sm, fun vs h1 h2 => ?_⟩
  change |dirDeriv vs (fun q : Plane => ∫ t in a..b, intFn (q, t)) p| ≤ _
  rw [dirDeriv_integral (by rw [uIcc_of_le hab]; exact hint_sm)]
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      |dirDeriv vs (fun q => intFn (q, t)) p| ≤
        (8 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3) * R ^ (1 + 3 * P_f) * prodNorm vs := by
    let Dt : Plane × ℝ → ℝ := fun qy => density slow qy.1.2 (fold + delta * qy.2)
    have hpos : 0 < p.2 - slow (fold + delta * f (p, t)) := by
      rw [hbias_eq]; exact hsp_lb (delta * f (p, t)) (hf_zy t ht) bias hbias
    have hDt_sm : SmoothAt Dt (p, f (p, t)) := by
      have hne_ev : ∀ᶠ qy : Plane × ℝ in 𝓝 (p, f (p, t)), 0 < qy.1.2 - slow (fold + delta * qy.2) :=
        (by have := control.smooth.continuous; fun_prop : Continuous fun qy : Plane × ℝ => qy.1.2 - slow (fold + delta * qy.2))
          |>.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)
      filter_upwards [hne_ev] with qy hqy
      exact (price_smooth control (point := ((qy.1.2, (0 : ℝ)), fold + delta * qy.2)) hqy).comp qy
        (f := fun x : Plane × ℝ => ((x.1.2, (0 : ℝ)), fold + delta * x.2))
        (((contDiffAt_snd.comp qy contDiffAt_fst).prodMk contDiffAt_const).prodMk
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)))
    have hft_sm : SmoothAt (fun q : Plane => f (q, t)) p :=
      (hf_sm t ht).comp (f := fun q : Plane => (q, t)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t _))
    have hcomp_bd (us : List Plane) (hu : us.length ≤ 3) :
        |dirDeriv us (fun q => Dt (q, f (q, t))) p| ≤
          (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3 * R ^ (3 * P_f) * prodNorm us := by
      cases us with
      | nil =>
        have h0 := dirDeriv_density_evalPartial_bound hdelta hd1 hM₀ hbias_eq hbias (hf_zy t ht) hsp_lb hdens_bd control [] 0 (by simp)
        simp only [evalPartial, dirDeriv, prodNorm_nil, mul_one] at h0 ⊢
        have h1a : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (lowerCount 3)]
        have h1b : (1 : ℝ) ≤ (1 + Y_f) ^ 3 := one_le_pow₀ (by linarith)
        have h1c : (1 : ℝ) ≤ R ^ (3 * P_f) := one_le_pow₀ hR_ge1
        exact h0.trans (by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1b) h1c))])
      | cons v rest =>
        have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
        have hcomp := dirDeriv_comp_bound (M := M₀) (Y := Y_f * R ^ P_f) hDt_sm hft_sm hne hM₀ (by positivity)
          (fun α β _ hb => dirDeriv_density_evalPartial_bound hdelta hd1 hM₀ hbias_eq hbias (hf_zy t ht) hsp_lb hdens_bd control α β (hb.trans hu))
          (fun ws hw1 hw2 => hf_bd t ht ws hw1 (hw2.trans hu))
        have h1Y : 1 + Y_f * R ^ P_f ≤ (1 + Y_f) * R ^ P_f := by have : 1 ≤ R ^ P_f := one_le_pow₀ hR_ge1; nlinarith
        have hlc_mono : lowerCount (v :: rest).length ≤ lowerCount 3 := by
          match h : (v :: rest).length with
          | 0 => simp [lowerCount] | 1 => simp [lowerCount] | 2 => simp [lowerCount] | 3 => simp [lowerCount] | n + 4 => omega
        calc |dirDeriv (v :: rest) (fun q => Dt (q, f (q, t))) p|
            ≤ (1 + (lowerCount (v :: rest).length : ℝ)) * M₀ * (1 + Y_f * R ^ P_f) ^ (v :: rest).length * prodNorm (v :: rest) := hcomp
          _ ≤ (1 + (lowerCount 3 : ℝ)) * M₀ * ((1 + Y_f) * R ^ P_f) ^ 3 * prodNorm (v :: rest) := by
              have hpow1 := pow_le_pow_left₀ (by positivity) h1Y (v :: rest).length
              have hbase1 : 1 ≤ (1 + Y_f) * R ^ P_f := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR_ge1)
              have hpow2 := pow_le_pow_right₀ hbase1 hu
              have hlc_r : (lowerCount (v :: rest).length : ℝ) ≤ (lowerCount 3 : ℝ) := by exact_mod_cast hlc_mono
              exact mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) hM₀) (hpow1.trans hpow2) (by positivity) (by positivity))
                (prodNorm_nonneg (v :: rest))
          _ = (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3 * R ^ (3 * P_f) * prodNorm (v :: rest) := by
              rw [mul_pow, ← pow_mul, mul_comm P_f 3]; ring
    have hprod := dirDeriv_product_bound (vs := vs) hc_sm
      (hDt_sm.comp (f := fun q => (q, f (q, t))) ((SmoothAt.of_contDiff contDiff_id).prodMk hft_sm))
      (by positivity) (by positivity)
      (fun us hus => hc_bd us (hus.trans h2)) (fun us hus => hcomp_bd us (hus.trans h2))
    have h2p : (2 : ℝ) ^ vs.length ≤ 8 := (pow_le_pow_right₀ (by norm_num) h2).trans_eq (by norm_num)
    refine hprod.trans ?_
    calc (2 : ℝ) ^ vs.length * (max eta_max 1 * R) *
            ((1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3 * R ^ (3 * P_f)) * prodNorm vs
        ≤ 8 * (max eta_max 1 * R) *
            ((1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3 * R ^ (3 * P_f)) * prodNorm vs := by
            have := prodNorm_nonneg vs; gcongr
      _ = (8 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3) * R ^ (1 + 3 * P_f) * prodNorm vs := by
            rw [pow_add, pow_one]; ring
  have hcont : ContinuousOn (fun t => dirDeriv vs (fun q => intFn (q, t)) p) (Icc a b) :=
    fun t ht => ((dirDeriv_time_smooth (vs := vs) (hint_sm t ht)).self.continuousAt.comp
      (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  calc |∫ t in a..b, dirDeriv vs (fun q => intFn (q, t)) p|
      ≤ ∫ t in a..b, |dirDeriv vs (fun q => intFn (q, t)) p| :=
        intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab
    _ ≤ ∫ _ in a..b, ((8 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_f) ^ 3) * R ^ (1 + 3 * P_f) * prodNorm vs) :=
        intervalIntegral.integral_mono_on hab (hcont.abs.intervalIntegrable_of_Icc hab) intervalIntegrable_const hpt
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem crossing_price_higher {fast slow : ℝ → ℝ}
    {fold height lower upper eta eta_max delta base bias size b_max small large M₀ Y_u Y_w : ℝ}
    {u v₁ w : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hdelta : 0 < delta) (hd1 : delta ≤ 1) (hd2 : delta ^ 2 ≤ eta) (heta_le : eta ≤ eta_max)
    (hM₀ : 0 ≤ M₀) (hYu : 0 ≤ Y_u) (hYw : 0 ≤ Y_w) (hbmax_le : b_max ≤ 1 / 4)
    (hzy_bd : ∀ y, |y| ≤ wall (eta / delta ^ 2) → |delta * y| ≤ size)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hdens_bd : ∀ a ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size,
      ∀ α : List Plane, α.length ≤ 3 →
        |dirDeriv α (fun az : Plane => density slow az.1 (fold + az.2)) (a, z)| ≤ M₀ * prodNorm α)
    (hboxes : ∀ᶠ a in 𝓝 bias, FoldBox fast slow fold delta a (eta / delta ^ 2))
    (hsp_narrow : delta * wall (eta / delta ^ 2) ≤ -fold)
    (hvars : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q))
    (hbase : base ∈ Ioo 1 (eta / delta ^ 2 / 4)) (hbias : |bias| < b_max)
    (hu_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      u (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 + q.1 * σ))
    (hu_sm : ∀ σ ∈ Icc (0 : ℝ) 1, SmoothAt u ((base, bias), σ))
    (hu_bd : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => u (q, σ)) (base, bias)| ≤ Y_u * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs)
    (hv_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ σ ∈ Icc (0 : ℝ) 1,
      v₁ (q, σ) = shot fast slow fold delta (eta / delta ^ 2) q (-q.1 - (eta / delta ^ 2 / 2 - q.1) * σ))
    (hv_sm : ∀ σ ∈ Icc (0 : ℝ) 1, SmoothAt v₁ ((base, bias), σ))
    (hv_bd : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => v₁ (q, σ)) (base, bias)| ≤ Y_u * (1 / delta ^ 4) ^ polyExp 3 * prodNorm vs)
    (hw_eq : ∀ᶠ q in 𝓝 (base, bias), ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2),
      w (q, τ) = shot fast slow fold delta (eta / delta ^ 2) q (-(eta / delta ^ 2) / 2 - τ))
    (hw_sm : ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2), SmoothAt w ((base, bias), τ))
    (hw_bd : ∀ τ ∈ Icc (0 : ℝ) (eta / delta ^ 2 / 2), ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => w (q, τ)) (base, bias)| ≤ Y_w * (1 / delta ^ 4) ^ polyExpP (polyExp 3) 3 * prodNorm vs) :
    let cap := eta / delta ^ 2
    let p : Plane := (base, bias)
    let R : ℝ := 1 / delta ^ 4
    let P_w : ℕ := polyExpP (polyExp 3) 3
    let C_pr : ℝ := 24 * max eta_max 1 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + max Y_u Y_w) ^ 3
    let N_pr : ℕ := 1 + 3 * P_w
    SmoothAt (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p ∧
    ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p| ≤
        C_pr * R ^ N_pr * prodNorm vs := by
  intro cap p R P_w C_pr N_pr
  have heta_pos : 0 < eta := lt_of_lt_of_le (sq_pos_of_pos hdelta) hd2
  have hcap_nn : 0 ≤ cap := div_nonneg heta_pos.le (sq_nonneg delta)
  have hcap_half : 0 ≤ cap / 2 := by linarith
  have hR_ge1 : 1 ≤ R := (one_le_div (pow_pos hdelta 4)).mpr (pow_le_one₀ hdelta.le hd1)
  have hCm_nn : 0 ≤ max eta_max 1 := le_trans zero_le_one (le_max_right eta_max 1)
  have hcap_le : cap ≤ max eta_max 1 * R := by
    have hd42 : delta ^ 4 ≤ delta ^ 2 := by
      have : delta ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg delta]
    calc cap = eta * (1 / delta ^ 2) := by unfold cap; ring
      _ ≤ max eta_max 1 * (1 / delta ^ 2) := mul_le_mul_of_nonneg_right (heta_le.trans (le_max_left eta_max 1)) (by positivity)
      _ ≤ max eta_max 1 * R := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hdelta 4) hd42) hCm_nn
  have h1_le : 1 ≤ max eta_max 1 * R := (le_max_right eta_max 1).trans (le_mul_of_one_le_right hCm_nn hR_ge1)
  have hdom : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo 1 (cap / 4) ∧ |q.2| < b_max :=
    ((continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := p)).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  let I₁ : Plane → ℝ := fun q => ∫ σ in (0 : ℝ)..1, q.1 * density slow q.2 (fold + delta * u (q, σ))
  let I₂ : Plane → ℝ := fun q => ∫ σ in (0 : ℝ)..1, (cap / 2 - q.1) * density slow q.2 (fold + delta * v₁ (q, σ))
  let I₃ : Plane → ℝ := fun q => ∫ τ in (0 : ℝ)..(cap / 2), (1 : ℝ) * density slow q.2 (fold + delta * w (q, τ))
  have hboxes_p : ∀ᶠ q : Plane in 𝓝 p, FoldBox fast slow fold delta q.2 cap :=
    (continuousAt_snd (p := p)).eventually hboxes
  have hsplit_eq : (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) =ᶠ[𝓝 p]
      fun q => delta ^ 2 * (I₁ q + I₂ q + I₃ q) := by
    filter_upwards [hu_eq, hv_eq, hw_eq, hdom, hboxes_p] with q hqu hqv hqw hqd hbox
    have hstrip : StripData fast slow fold eta delta q.2 cap :=
      ⟨hbox, hdelta, hsp_narrow, by unfold cap; field_simp,
        ⟨by linarith [(abs_lt.mp hqd.2).1, hbmax_le], by linarith [(abs_lt.mp hqd.2).2, hbmax_le]⟩⟩
    have hvalid : q.1 ∈ Ioo 0 cap := ⟨by linarith [hqd.1.1], by linarith [hqd.1.1, hqd.1.2]⟩
    have harc := shot_spec shape control hbox (Ioo_subset_Icc_self hvalid)
    rw [hstrip.price_eq harc shape control hvalid, sampleCost]
    congr 1
    let g : ℝ → ℝ := fun level => density slow q.2 (fold + delta * shot fast slow fold delta cap q level)
    have hg_cont : ContinuousOn g (Icc (-cap) 0) := by
      have hsc_c := ((priceAt_smooth control).control shape control eta).choose_spec.regular hstrip harc
      exact hsc_c
    have h12 : (∫ level in (-cap)..(-cap / 2), g level) + ∫ level in (-cap / 2)..(-q.1), g level =
        ∫ level in (-cap)..(-q.1), g level :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable)
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith [hqd.1.2])]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2, hqd.1.1]⟩)).intervalIntegrable)
    have h123 : (∫ level in (-cap)..(-q.1), g level) + ∫ level in (-q.1)..0, g level =
        ∫ level in (-cap)..0, g level :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith [hqd.1.2])]; intro x hx; exact ⟨hx.1, by linarith [hx.2, hqd.1.1]⟩)).intervalIntegrable)
        ((hg_cont.mono (by rw [uIcc_of_le (by linarith [hqd.1.1])]; intro x hx; exact ⟨by linarith [hx.1, hqd.1.2], hx.2⟩)).intervalIntegrable)
    have hE1 : (∫ level in (-q.1)..0, g level) = I₁ q := by
      have hs := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g) q.1 (-q.1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_neg_cancel, ← intervalIntegral.integral_const_mul] at hs
      rw [← hs]; apply intervalIntegral.integral_congr; rw [uIcc_of_le zero_le_one]; intro σ hσ
      dsimp only [g]; rw [show q.1 * σ + -q.1 = -q.1 + q.1 * σ by ring, hqu σ hσ]
    have hE2 : (∫ level in (-cap / 2)..(-q.1), g level) = I₂ q := by
      let c := -(cap / 2 - q.1)
      have hs := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g) c (-q.1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, ← intervalIntegral.integral_const_mul] at hs
      rw [show c + -q.1 = -cap / 2 by unfold c; ring, intervalIntegral.integral_symm (-cap / 2) (-q.1)] at hs
      have hneg := congrArg Neg.neg hs
      rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
      rw [← hneg]; apply intervalIntegral.integral_congr; rw [uIcc_of_le zero_le_one]; intro σ hσ
      dsimp only [g]; rw [show c * σ + -q.1 = -q.1 - (cap / 2 - q.1) * σ by unfold c; ring, hqv σ hσ]; unfold c; ring
    have hE3 : (∫ level in (-cap)..(-cap / 2), g level) = I₃ q := by
      have hs := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := cap / 2) (f := g) (-1) (-cap / 2)
      simp only [smul_eq_mul, mul_zero, zero_add, ← intervalIntegral.integral_const_mul] at hs
      rw [show (-1 : ℝ) * (cap / 2) + -cap / 2 = -cap by ring, intervalIntegral.integral_symm (-cap) (-cap / 2)] at hs
      have hneg := congrArg Neg.neg hs
      rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
      rw [← hneg]; apply intervalIntegral.integral_congr; rw [uIcc_of_le hcap_half]; intro τ hτ
      dsimp only [g]; rw [show (-1 : ℝ) * τ + -cap / 2 = -cap / 2 - τ by ring, hqw τ hτ]; ring
    have hL : (∫ level in (-cap)..0, priceAt slow (sample fold height delta q.2 (shot fast slow fold delta cap q) level)) =
        ∫ level in (-cap)..0, g level := by rfl
    rw [hL, ← h123, ← h12, hE1, hE2, hE3]; ring
  have hvar_p := hvars.self_of_nhds
  have hp1 := price_piece_bound (a := 0) (b := 1) (cFn := fun q => q.1) (f := u) (P_f := polyExp 3)
    (Y_f := Y_u) (eta_max := eta_max) hdelta hd1 zero_le_one hM₀ hYu rfl hbias.le hsp_lb hdens_bd control
    (SmoothAt.of_contDiff contDiff_fst)
    (fun us hus => by
      rw [show (fun q : Plane => q.1) = fun q => 0 + 1 * q.1 by funext q; ring]
      exact dirDeriv_affine_fst_bound (c₀ := 0) (c₁ := 1) (p := p)
        (by change |0 + 1 * base| ≤ _; rw [zero_add, one_mul, abs_of_pos (by linarith [hbase.1])]; linarith [hbase.2, hcap_le])
        (by rw [abs_one]; exact h1_le) (by positivity) us hus)
    hu_sm
    (fun σ hσ => by
      rw [hu_eq.self_of_nhds σ hσ]
      have hdep : base - base * σ ∈ Icc 0 cap := ⟨by nlinarith [hbase.1, hσ.2], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
      have h1 := hvar_p.arc.above (base - base * σ) hdep
      rw [show -(base - base * σ) = -base + base * σ by ring] at h1
      exact hzy_bd _ (h1.trans (wall_mono hdep.2)))
    hu_bd
  have hp2 := price_piece_bound (a := 0) (b := 1) (cFn := fun q => cap / 2 - q.1) (f := v₁) (P_f := polyExp 3)
    (Y_f := Y_u) (eta_max := eta_max) hdelta hd1 zero_le_one hM₀ hYu rfl hbias.le hsp_lb hdens_bd control
    (SmoothAt.of_contDiff (by fun_prop))
    (fun us hus => by
      rw [show (fun q : Plane => cap / 2 - q.1) = fun q => cap / 2 + (-1) * q.1 by funext q; ring]
      exact dirDeriv_affine_fst_bound (c₀ := cap / 2) (c₁ := -1) (p := p)
        (by change |cap / 2 + (-1) * base| ≤ _; rw [abs_le]; constructor <;> nlinarith [hbase.1, hbase.2, hcap_le])
        (by rw [abs_neg, abs_one]; exact h1_le) (by positivity) us hus)
    hv_sm
    (fun σ hσ => by
      rw [hv_eq.self_of_nhds σ hσ]
      have hdep : base + (cap / 2 - base) * σ ∈ Icc 0 cap :=
        ⟨by nlinarith [hbase.1, hbase.2, hσ.1], by nlinarith [hbase.1, hbase.2, hσ.1, hσ.2]⟩
      have h1 := hvar_p.arc.above (base + (cap / 2 - base) * σ) hdep
      rw [show -(base + (cap / 2 - base) * σ) = -base - (cap / 2 - base) * σ by ring] at h1
      exact hzy_bd _ (h1.trans (wall_mono hdep.2)))
    hv_bd
  have hp3 := price_piece_bound (a := 0) (b := cap / 2) (cFn := fun _ => (1 : ℝ)) (f := w) (P_f := P_w)
    (Y_f := Y_w) (eta_max := eta_max) hdelta hd1 hcap_half hM₀ hYw rfl hbias.le hsp_lb hdens_bd control
    (SmoothAt.const 1 _)
    (fun us hus => by
      rw [show (fun _ : Plane => (1 : ℝ)) = fun q => 1 + 0 * q.1 by funext q; ring]
      exact dirDeriv_affine_fst_bound (c₀ := 1) (c₁ := 0) (p := p)
        (by simpa [R] using h1_le) (by simp; positivity) (by positivity) us hus)
    hw_sm
    (fun τ hτ => by
      rw [hw_eq.self_of_nhds τ hτ]
      have hdep : cap / 2 + τ ∈ Icc 0 cap := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h1 := hvar_p.arc.above (cap / 2 + τ) hdep
      rw [show -(cap / 2 + τ) = -(eta / delta ^ 2) / 2 - τ by unfold cap; ring] at h1
      exact hzy_bd _ (h1.trans (wall_mono hdep.2)))
    hw_bd
  have hpr_sm : SmoothAt (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p :=
    ((SmoothAt.const (delta ^ 2) _).mul ((hp1.1.add hp2.1).add hp3.1)).congr hsplit_eq.symm
  refine ⟨hpr_sm, fun vs h1 h2 => ?_⟩
  rw [(dirDeriv_congr hsplit_eq).eq_of_nhds,
    dirDeriv_const_mul (delta ^ 2) ((hp1.1.add hp2.1).add hp3.1),
    dirDeriv_add (hp1.1.add hp2.1) hp3.1, dirDeriv_add hp1.1 hp2.1,
    abs_mul, abs_of_pos (sq_pos_of_pos hdelta)]
  have hP_le : polyExp 3 ≤ P_w := by unfold P_w polyExpP; exact (le_max_right _ _).trans (le_max_left _ _)
  have hd2_le1 : delta ^ 2 ≤ 1 := by nlinarith
  have hd2_cap : delta ^ 2 * (cap / 2 - 0) ≤ max eta_max 1 := by
    have heq : delta ^ 2 * (cap / 2 - 0) = eta / 2 := by
      have hdne : delta ^ 2 ≠ 0 := pow_ne_zero 2 hdelta.ne'
      unfold cap; field_simp; ring
    have hnn : 0 ≤ eta := heta_pos.le
    rw [heq]; linarith [heta_le, le_max_left eta_max 1]
  have hY_max_nn : 0 ≤ max Y_u Y_w := le_trans hYu (le_max_left _ _)
  set Base := 8 * max eta_max 1 * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + max Y_u Y_w) ^ 3
  have hBase_nn : 0 ≤ Base := by unfold Base; positivity
  have hb1 : delta ^ 2 * |dirDeriv vs I₁ p| ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
    have h := hp1.2 vs h1 h2
    have hpow : R ^ (1 + 3 * polyExp 3) ≤ R ^ N_pr := pow_le_pow_right₀ hR_ge1 (by unfold N_pr; omega)
    have h1m : 1 ≤ max eta_max 1 := le_max_right eta_max 1
    have hYu_m : (1 + Y_u) ^ 3 ≤ (1 + max Y_u Y_w) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [le_max_left Y_u Y_w]) 3
    calc delta ^ 2 * |dirDeriv vs I₁ p|
        ≤ 1 * (1 * Base * R ^ N_pr * prodNorm vs) := by
          refine mul_le_mul hd2_le1 (h.trans ?_) (abs_nonneg _) zero_le_one
          unfold Base; rw [sub_zero, one_mul, one_mul]
          have := prodNorm_nonneg vs; gcongr
      _ ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
          have := prodNorm_nonneg vs; rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBase_nn h1m) (by positivity)) this
  have hb2 : delta ^ 2 * |dirDeriv vs I₂ p| ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
    have h := hp2.2 vs h1 h2
    have hpow : R ^ (1 + 3 * polyExp 3) ≤ R ^ N_pr := pow_le_pow_right₀ hR_ge1 (by unfold N_pr; omega)
    have h1m : 1 ≤ max eta_max 1 := le_max_right eta_max 1
    have hYu_m : (1 + Y_u) ^ 3 ≤ (1 + max Y_u Y_w) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [le_max_left Y_u Y_w]) 3
    calc delta ^ 2 * |dirDeriv vs I₂ p|
        ≤ 1 * (1 * Base * R ^ N_pr * prodNorm vs) := by
          refine mul_le_mul hd2_le1 (h.trans ?_) (abs_nonneg _) zero_le_one
          unfold Base; rw [sub_zero, one_mul, one_mul]
          have := prodNorm_nonneg vs; gcongr
      _ ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
          have := prodNorm_nonneg vs; rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBase_nn h1m) (by positivity)) this
  have hb3 : delta ^ 2 * |dirDeriv vs I₃ p| ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
    have h := hp3.2 vs h1 h2
    have hYw_m : (1 + Y_w) ^ 3 ≤ (1 + max Y_u Y_w) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [le_max_right Y_u Y_w]) 3
    calc delta ^ 2 * |dirDeriv vs I₃ p|
        ≤ delta ^ 2 * ((cap / 2 - 0) * Base * R ^ N_pr * prodNorm vs) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg delta)
          unfold Base N_pr; have := prodNorm_nonneg vs; gcongr
      _ = (delta ^ 2 * (cap / 2 - 0)) * Base * R ^ N_pr * prodNorm vs := by ring
      _ ≤ max eta_max 1 * Base * R ^ N_pr * prodNorm vs := by
          have := prodNorm_nonneg vs; gcongr
  calc delta ^ 2 * |dirDeriv vs I₁ p + dirDeriv vs I₂ p + dirDeriv vs I₃ p|
      ≤ delta ^ 2 * |dirDeriv vs I₁ p| + delta ^ 2 * |dirDeriv vs I₂ p| + delta ^ 2 * |dirDeriv vs I₃ p| := by
        have htri := (abs_add_le (dirDeriv vs I₁ p + dirDeriv vs I₂ p) (dirDeriv vs I₃ p)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        nlinarith [sq_nonneg delta]
    _ ≤ 3 * (max eta_max 1 * Base * R ^ N_pr * prodNorm vs) := by linarith
    _ = C_pr * R ^ N_pr * prodNorm vs := by unfold C_pr Base; ring

/-! ### Packaged higher-order crossing theorems -/

theorem crossing_higher_of_boxes {fast slow : ℝ → ℝ}
    {fold height lower upper eta size b_max small large : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (heta_pos : 0 < eta) (hsize_pos : 0 < size) (hbmax_le : b_max ≤ 1 / 4) (hsmall_pos : 0 < small)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z)) :
    ∃ C ≥ 0, ∃ c > 0, ∃ N : ℕ,
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 → delta ^ 2 ≤ eta →
        delta * wall (eta / delta ^ 2) ≤ size → delta * wall (eta / delta ^ 2) ≤ -fold →
        ∀ base ∈ Ioo 1 (eta / delta ^ 2 / 4), ∀ bias : ℝ, |bias| < b_max →
          1 / 2 ≤ bias - slow fold →
          (∀ᶠ a in 𝓝 bias, FoldBox fast slow fold delta a (eta / delta ^ 2)) →
          (∀ᶠ q : Plane in 𝓝 (base, bias),
            VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
              (shot fast slow fold delta (eta / delta ^ 2) q)) →
          let cap := eta / delta ^ 2
          let p : Plane := (base, bias)
          let R : ℝ := 1 / delta
          SmoothAt (fun q : Plane => shot fast slow fold delta cap q (-cap)) p ∧
          SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p ∧
          (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
            |dirDeriv vs (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs) ∧
          (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤
              C * Real.exp (-(c / delta ^ 3))) ∧
          (∀ vs : List Plane, vs.length ≤ 3 →
            |dirDeriv vs (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p| ≤
              C * R ^ N * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs) ∧
          (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤
              C * R ^ N * Real.exp (-(small / 2 * depthPower base))) := by
  obtain ⟨M₀, hM₀, hphi_bd, hinv_bd, hgrad_bd, hdens_bd⟩ :=
    fold_core_bounds shape control hsize_pos heta_pos hsp_lb
  let L_w : ℝ := max eta 1
  let B : ℝ := 3 * Real.exp (4 * small)
  let M_rhs : ℝ := 8 * (L_w * (64 * (eta + 12 * (1 + eta)) * (M₀ + 1) * (M₀ + 1) + 8 * L_w * M₀))
  let Y_u : ℝ := polyBoundConst B 1 M_rhs 0 3
  let P_u : ℕ := polyExp 3
  let P_w : ℕ := polyExpP P_u 3
  let Y_w : ℝ := polyBoundConst B L_w M_rhs Y_u 3
  let N_d : ℕ := gaussExp2 P_w 3
  let c_raw : ℝ := small * eta * √eta / 4
  let C_d : ℝ := forwardDampedConst B L_w M_rhs Y_w Y_u 3 * ((2 * (2 * N_d + 1 : ℝ)) / c_raw) ^ (2 * N_d)
  let C_log : ℝ := 18 + 8 * L_w * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + Y_u) ^ 3
  let N_log : ℕ := 3 + 3 * P_u
  let C_tr : ℝ := (1 + (lowerCount 3 : ℝ)) * (1 + C_log) ^ 3 * (2 * L_w * Real.exp (4 * small))
  let N_tr : ℕ := 1 + 3 * N_log
  let C_pr : ℝ := 24 * L_w * L_w * (1 + (lowerCount 3 : ℝ)) * M₀ * (1 + max Y_u Y_w) ^ 3
  let N_pr : ℕ := 1 + 3 * P_w
  let C_all : ℝ := max (max (max Y_u Y_w) (max C_d C_log)) (max C_tr C_pr)
  let N_all : ℕ := 4 * max (max P_u P_w) (max N_log (max N_tr N_pr))
  have hYu_nn : 0 ≤ Y_u := polyBoundConst_nonneg B 1 M_rhs 0 3
  have hYw_nn : 0 ≤ Y_w := polyBoundConst_nonneg B L_w M_rhs Y_u 3
  have hClog_nn : 0 ≤ C_log := by unfold C_log L_w; positivity
  have hCall_nn : 0 ≤ C_all := le_trans hYu_nn (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hc_pos : 0 < c_raw / 2 := by unfold c_raw; positivity
  refine ⟨C_all, hCall_nn, c_raw / 2, hc_pos, N_all, ?_⟩
  intro delta hdelta hd1 hd2 hnarrow_sz hnarrow_f base hbase bias hbias hsp0 hboxes hvars cap p R
  have hR4_eq : (1 / delta ^ 4 : ℝ) = R ^ 4 := by unfold R; rw [one_div_pow]
  have hR_ge1 : 1 ≤ R := (one_le_div hdelta).mpr hd1
  have hbias_q : |bias| < 1 / 4 := lt_of_lt_of_le hbias hbmax_le
  have hzy_bd (y : ℝ) (hy : |y| ≤ wall cap) : |delta * y| ≤ size := by
    rw [abs_mul, abs_of_pos hdelta]
    exact (mul_le_mul_of_nonneg_left hy hdelta.le).trans hnarrow_sz
  obtain ⟨u, hu_eq, hu_sm, hu_bd⟩ := crossing_shot_u shape control hdelta hd1 hd2 hM₀ hsmall_pos rfl
    hzy_bd hsp_lb hphi_bd hinv_bd hvars hbase hbias
  obtain ⟨v₁, hv_eq, hv_sm, hv_bd⟩ := crossing_shot_v1 shape control hdelta hd1 hd2 hM₀ hsmall_pos rfl
    hzy_bd hsp_lb hphi_bd hinv_bd hvars hbase hbias
  obtain ⟨w, hw_eq, hw_sm, hw_ode, hw_bd⟩ := crossing_shot_w shape control hdelta hd1 hd2 hM₀ hsmall_pos hYu_nn rfl
    hzy_bd hsp_lb hphi_bd hinv_bd hvars hbase hbias hv_eq (hv_sm 1 (right_mem_Icc.mpr zero_le_one))
    (hv_bd 1 (right_mem_Icc.mpr zero_le_one))
  have hw_damp := crossing_shot_w_damped shape control hdelta hd1 hd2 hM₀ hsmall_pos hYu_nn hYw_nn rfl
    hzy_bd hsp_lb hphi_bd hinv_bd hvars hbase hbias hv_eq (hv_bd 1 (right_mem_Icc.mpr zero_le_one))
    hw_eq hw_sm hw_ode hw_bd
  obtain ⟨hlog_sm, hlog_bd⟩ := crossing_log_higher shape control hdelta hd1 hd2 le_rfl hM₀ hYu_nn hbmax_le
    hzy_bd hsp_lb hsp0 hgrad_bd hboxes hnarrow_f hbase hbias hu_eq hu_sm hu_bd
  obtain ⟨hex_sm, htr_sm, hex_bd, htr_bd, hex_damp⟩ := crossing_exit_higher
    (_height := height) (_lower := lower) (_upper := upper) hdelta hd1 hd2 hClog_nn hYu_nn
    hvars hbase hbias_q hu_eq (hu_sm 1 (right_mem_Icc.mpr zero_le_one)) (hu_bd 1 (right_mem_Icc.mpr zero_le_one))
    hlog_sm hlog_bd
  obtain ⟨hpr_sm, hpr_bd⟩ := crossing_price_higher shape control hdelta hd1 hd2 le_rfl hM₀ hYu_nn hYw_nn hbmax_le
    hzy_bd hsp_lb hdens_bd hboxes hnarrow_f hvars hbase hbias hu_eq hu_sm hu_bd hv_eq hv_sm hv_bd
    hw_eq hw_sm hw_bd
  have hin_eq : (fun q : Plane => shot fast slow fold delta cap q (-cap)) =ᶠ[𝓝 p] fun q => w (q, cap / 2) :=
    hw_eq.mono fun q hq => by
      dsimp only
      rw [hq (cap / 2) (right_mem_Icc.mpr (by positivity))]; congr 1; ring
  have hin_sm : SmoothAt (fun q : Plane => shot fast slow fold delta cap q (-cap)) p :=
    ((hw_sm (cap / 2) (right_mem_Icc.mpr (by positivity))).comp (f := fun q : Plane => (q, cap / 2))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const (cap / 2) _))).congr hin_eq.symm
  have hpow_le (k : ℕ) (hk : 4 * k ≤ N_all) : (1 / delta ^ 4 : ℝ) ^ k ≤ R ^ N_all := by
    rw [hR4_eq, ← pow_mul]; exact pow_le_pow_right₀ hR_ge1 hk
  have hCu : Y_u ≤ C_all := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCw : Y_w ≤ C_all := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCd : C_d ≤ C_all := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCl : C_log ≤ C_all := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCt : C_tr ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
  have hCp : C_pr ≤ C_all := (le_max_right _ _).trans (le_max_right _ _)
  have hNp_u : 4 * P_u ≤ N_all := Nat.mul_le_mul_left 4 ((le_max_left _ _).trans (le_max_left _ _))
  have hNp_w : 4 * P_w ≤ N_all := Nat.mul_le_mul_left 4 ((le_max_right _ _).trans (le_max_left _ _))
  have hNp_l : 4 * N_log ≤ N_all := Nat.mul_le_mul_left 4 ((le_max_left _ _).trans (le_max_right _ _))
  have hNp_t : 4 * N_tr ≤ N_all := Nat.mul_le_mul_left 4 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hNp_p : 4 * N_pr ≤ N_all := Nat.mul_le_mul_left 4 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨hin_sm, hex_sm, htr_sm, hlog_sm, hpr_sm, ?_, ?_, ?_, ?_⟩
  · intro vs h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(dirDeriv_congr hin_eq).eq_of_nhds]
      exact (hw_bd (cap / 2) (right_mem_Icc.mpr (by positivity)) vs h1 h2).trans (by
        have := prodNorm_nonneg vs; have := hpow_le P_w hNp_w; gcongr)
    · exact (hex_bd vs h1 h2).trans (by
        have := prodNorm_nonneg vs; have := hpow_le P_u hNp_u; gcongr)
    · exact (hlog_bd vs h1 h2).trans (by
        have := prodNorm_nonneg vs; have := hpow_le N_log hNp_l; gcongr)
    · exact (hpr_bd vs h1 h2).trans (by
        have := prodNorm_nonneg vs; have := hpow_le N_pr hNp_p; gcongr)
  · intro i j hi hij
    have h := hw_damp (partialList i j) (by rw [partialList_length]; omega) (by rw [partialList_length]; omega)
      (hasDamped_partialList_first hi)
    rw [prodNorm_partialList, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCd (Real.exp_pos _).le)
  · intro vs hv
    exact (htr_bd vs hv).trans (by
      have := prodNorm_nonneg vs; have := hpow_le N_tr hNp_t; gcongr)
  · intro i j hi hij
    exact (hex_damp i j hi hij).trans (by have := hpow_le N_tr hNp_t; gcongr)

theorem crossing_higher {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∃ small > 0, ∀ eta ∈ Ioc 0 margin, ∃ C ≥ 0, ∃ c > 0, ∃ N : ℕ,
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 → delta ^ 2 ≤ eta →
        ∀ base ∈ Ioo 1 (eta / delta ^ 2 / 4), ∀ bias : ℝ, |bias| < 1 / 4 →
          let cap := eta / delta ^ 2
          let p : Plane := (base, bias)
          let R : ℝ := 1 / delta
          SmoothAt (fun q : Plane => shot fast slow fold delta cap q (-cap)) p ∧
          SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p ∧
          SmoothAt (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p ∧
          (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
            |dirDeriv vs (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
            |dirDeriv vs (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs) ∧
          (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤
              C * Real.exp (-(c / delta ^ 3))) ∧
          (∀ vs : List Plane, vs.length ≤ 3 →
            |dirDeriv vs (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p| ≤
              C * R ^ N * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs) ∧
          (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤
              C * R ^ N * Real.exp (-(small / 2 * depthPower base))) := by
  obtain ⟨m_box, hm_box, hboxes⟩ := fold_boxes_scaled shape control units
  obtain ⟨m_var, hm_var, small, hsmall_pos, large, _hlarge_pos, hvars⟩ := uniform_variation shape control units
  have hslow_cont : ContinuousAt (fun z : ℝ => slow (fold + z)) 0 :=
    control.smooth.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hnear : ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), |slow (fold + z) - (-1)| < 1 / 4 := by
    have h : ContinuousAt (fun z : ℝ => |slow (fold + z) - (-1)|) 0 := (hslow_cont.sub continuousAt_const).abs
    have ht := h.tendsto
    have hv : |slow (fold + 0) - (-1)| = 0 := by
      rw [add_zero, show slow fold = -1 by linarith [units.2]]; norm_num
    rw [hv] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨size0, hsz0, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let size := size0 / 2
  have hsz_pos : 0 < size := half_pos hsz0
  have hsp_lb (z : ℝ) (hz : |z| ≤ size) (b : ℝ) (hb : |b| ≤ 1 / 4) : 1 / 2 ≤ b - slow (fold + z) := by
    have hd : dist z 0 < size0 := by rw [Real.dist_eq, sub_zero]; linarith [hsz0, show size = size0 / 2 from rfl]
    have hs := (abs_lt.mp (hball hd)).2
    have hb1 := (abs_le.mp hb).1
    linarith
  let margin := min (min m_box m_var) (min (size ^ 2 / 18) (fold ^ 2 / 18))
  have hneg_fold : 0 < -fold := neg_pos.mpr shape.negative
  have hmargin_pos : 0 < margin :=
    lt_min (lt_min hm_box hm_var) (lt_min (div_pos (sq_pos_of_pos hsz_pos) (by norm_num))
      (div_pos (by nlinarith [hneg_fold]) (by norm_num)))
  refine ⟨margin, hmargin_pos, small, hsmall_pos, fun eta heta => ?_⟩
  obtain ⟨C, hC, c, hc, N, hmain⟩ := crossing_higher_of_boxes shape control heta.1 hsz_pos le_rfl hsmall_pos
    (fun z hz b hb => by linarith [hsp_lb z hz b hb])
  refine ⟨C, hC, c, hc, N, fun delta hdelta hd1 hd2 base hbase bias hbias => ?_⟩
  have hsq_bd : (delta * wall (eta / delta ^ 2)) ^ 2 ≤ 18 * eta := by
    rw [mul_pow, wall_sq (div_nonneg heta.1.le (sq_nonneg delta))]
    have : delta ^ 2 * (9 * (1 + eta / delta ^ 2)) = 9 * (delta ^ 2 + eta) := by field_simp
    rw [this]; linarith
  have hnarrow_sz : delta * wall (eta / delta ^ 2) ≤ size := by
    have hm1 : eta ≤ size ^ 2 / 18 := heta.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact le_of_sq_le_sq (by linarith) hsz_pos.le
  have hnarrow_f : delta * wall (eta / delta ^ 2) ≤ -fold := by
    have hm2 : eta ≤ fold ^ 2 / 18 := heta.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact le_of_sq_le_sq (by nlinarith) hneg_fold.le
  have hm_b : eta ∈ Ioc 0 m_box := ⟨heta.1, heta.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hm_v : eta ∈ Ioc 0 m_var := ⟨heta.1, heta.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hsp0 : 1 / 2 ≤ bias - slow fold := by
    have := hsp_lb 0 (by simpa using hsz_pos.le) bias hbias.le; simpa using this
  have hbox_ev : ∀ᶠ a in 𝓝 bias, FoldBox fast slow fold delta a (eta / delta ^ 2) :=
    ((continuous_abs.continuousAt (x := bias)).tendsto.eventually (Iio_mem_nhds hbias)).mono fun a ha =>
      hboxes eta hm_b delta a hdelta hd2 (le_of_lt ha)
  have hdom_ev : ∀ᶠ q : Plane in 𝓝 (base, bias), q.1 ∈ Ioo 1 (eta / delta ^ 2 / 4) ∧ |q.2| < 1 / 4 :=
    ((continuousAt_fst (p := (base, bias))).eventually (isOpen_Ioo.mem_nhds hbase)).and
      ((continuousAt_snd (p := (base, bias))).abs.tendsto.eventually (isOpen_Iio.mem_nhds hbias))
  have hvar_ev : ∀ᶠ q : Plane in 𝓝 (base, bias),
      VariationBounds fast slow fold delta q.2 (eta / delta ^ 2) q.1 small large
        (shot fast slow fold delta (eta / delta ^ 2) q) :=
    hdom_ev.mono fun q hq => hvars eta hm_v delta q.2 hdelta hd2 hq.2.le q.1 ⟨hq.1.1.le, hq.1.2.le⟩
  exact hmain delta hdelta hd1 hd2 hnarrow_sz hnarrow_f base hbase bias hbias hsp0 hbox_ev hvar_ev

theorem Assembled.crossing_higher_on_atlas {fast slow : ℝ → ℝ}
    {fold height lower upper : ℝ} {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ small > 0, ∃ C ≥ 0, ∃ c > 0, ∃ N : ℕ,
      ∀ᶠ data in escaping,
        let delta := data.1
        let base := data.2
        let bias := biasAt laps delta base
        let cap := route.eta / delta ^ 2
        let p : Plane := (base, bias)
        let R : ℝ := 1 / delta
        SmoothAt (fun q : Plane => shot fast slow fold delta cap q (-cap)) p ∧
        SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p ∧
        SmoothAt (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p ∧
        SmoothAt (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p ∧
        SmoothAt (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p ∧
        (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
          |dirDeriv vs (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤ C * R ^ N * prodNorm vs ∧
          |dirDeriv vs (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
          |dirDeriv vs (fun q : Plane => logTransmission fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs ∧
          |dirDeriv vs (fun q : Plane => entranceCost fast slow fold delta q.2 cap q.1) p| ≤ C * R ^ N * prodNorm vs) ∧
        (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
          |partialXY i j (fun q : Plane => shot fast slow fold delta cap q (-cap)) p| ≤
            C * Real.exp (-(c / delta ^ 3))) ∧
        (∀ vs : List Plane, vs.length ≤ 3 →
          |dirDeriv vs (fun q : Plane => transmitted fast slow fold delta q.2 cap q.1) p| ≤
            C * R ^ N * Real.exp (-(small / 2 * depthPower base)) * prodNorm vs) ∧
        (∀ i j : ℕ, 1 ≤ i → i + j ≤ 3 →
          |partialXY i j (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) p| ≤
            C * R ^ N * Real.exp (-(small / 2 * depthPower base))) := by
  let eta := route.eta
  have heta_pos : 0 < eta := built.passage.entrance.inside.1
  let size := 4 * √eta
  have hsz_pos : 0 < size := by unfold size; positivity
  have hsz_lt : size < -fold := by
    have := built.passage.entrance.narrow; unfold size
    linarith [Real.sqrt_pos_of_pos heta_pos]
  have hslow_neg (x : ℝ) (hx : x < 0) : slow x < 0 := by
    have hsf : slow fold = -1 := by linarith [units.2]
    obtain ⟨center, _, _, huniq⟩ := control.root 0 ⟨control.lowerNeg.le, control.upperPos.le⟩
    have hc0 : center = 0 := ((huniq 0).mp control.zero).symm
    have hne : slow x ≠ 0 := by
      intro hz; exact hx.ne (((huniq x).mp hz).trans hc0)
    by_contra hge
    push Not at hge
    have hpos : 0 < slow x := lt_of_le_of_ne hge hne.symm
    obtain ⟨z, hz_mem, hz0⟩ := (isPreconnected_Iio (a := (0 : ℝ))).intermediate_value
      shape.negative hx control.smooth.continuous.continuousOn ⟨by linarith, hpos.le⟩
    have hz_lt : z < 0 := hz_mem
    exact hz_lt.ne (((huniq z).mp hz0).trans hc0)
  have hne_Icc : (Icc (fold - size) (fold + size)).Nonempty :=
    nonempty_Icc.mpr (by linarith)
  obtain ⟨x_min, hx_min, hm_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (by have := control.smooth.continuous; fun_prop : Continuous fun x => -slow x).continuousOn
  have hm_sp_pos : 0 < -slow x_min := neg_pos.mpr (hslow_neg x_min (by linarith [hx_min.2, hsz_lt]))
  let b_max : ℝ := min (1 / 4) (-slow x_min / 2)
  have hbmax_pos : 0 < b_max := lt_min (by norm_num) (by linarith)
  have hsp_lb (z : ℝ) (hz : |z| ≤ size) (b : ℝ) (hb : |b| ≤ b_max) : 0 < b - slow (fold + z) := by
    have hz' := abs_le.mp hz
    have h1 : -slow x_min ≤ -slow (fold + z) :=
      hm_min (show fold + z ∈ Icc (fold - size) (fold + size) from ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
    have h2 := (abs_le.mp hb).1
    have h3 : b_max ≤ -slow x_min / 2 := min_le_right _ _
    linarith
  obtain ⟨low, hlow_pos, high, hhigh_pos, hbend⟩ := bend_bounds shape ⟨hsz_pos, hsz_lt⟩
  let small := low / 32
  let large := 6 * high
  have hsmall_pos : 0 < small := by unfold small; positivity
  obtain ⟨C, hC, c, hc, N, hmain⟩ :=
    crossing_higher_of_boxes (large := large) shape control heta_pos hsz_pos (min_le_left _ _) hsmall_pos hsp_lb
  refine ⟨small, hsmall_pos, C, hC, c, hc, N, ?_⟩
  have hd_small : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hd2_small : ∀ᶠ data : Plane in escaping, data.1 ^ 2 ≤ eta / 2 := by
    have ht : Tendsto (fun data : Plane => data.1 ^ 2) escaping (𝓝 0) := by
      have h := ((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2
      simpa only [zero_pow (by decide : 2 ≠ 0)] using h
    exact ht.eventually (Iic_mem_nhds (half_pos heta_pos))
  have hbias_small : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| < b_max := by
    have ht : ∀ᶠ data : Plane in escaping, route.scale * data.1 ^ 3 < b_max := by
      have h : Tendsto (fun data : Plane => route.scale * data.1 ^ 3) escaping (𝓝 0) := by
        simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using
          (tendsto_const_nhds (x := route.scale)).mul ((((tendsto_comap.mono_left inf_le_left :
            Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3))
      exact h.eventually (Iio_mem_nhds hbmax_pos)
    filter_upwards [built.runs, ht] with data hrun hlt
    exact hrun.tiny.trans hlt
  have hbase_gt1 : ∀ᶠ data : Plane in escaping, 1 < data.2 :=
    built.passage.entrance.escape.recedes.eventually_gt_atTop 1
  have hbase_lt : ∀ᶠ data : Plane in escaping, data.2 < eta / data.1 ^ 2 / 4 := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < eta / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < eta / 4)))
    filter_upwards [hd_lt, built.passage.entrance.escape.positive] with data hlt hdpos
    have hd2pos : 0 < data.1 ^ 2 := sq_pos_of_pos hdpos
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ hd2pos]
    linarith
  filter_upwards [built.passage.entrance.escape.positive, hd_small, hd2_small, hbase_gt1, hbase_lt,
    hbias_small, built.near_strips shape control units] with data hdpos hd1 hd2 hb1 hb2 hbias hstrips
  have hd2_eta : data.1 ^ 2 ≤ eta := by linarith
  have hnarrow_sz : data.1 * wall (eta / data.1 ^ 2) ≤ size := by
    apply le_of_sq_le_sq _ hsz_pos.le
    rw [mul_pow, wall_sq (div_nonneg heta_pos.le (sq_nonneg data.1))]
    have heq : data.1 ^ 2 * (9 * (1 + eta / data.1 ^ 2)) = 9 * (data.1 ^ 2 + eta) := by field_simp
    rw [heq]; unfold size; rw [mul_pow, Real.sq_sqrt heta_pos.le]; linarith
  have hnarrow_f : data.1 * wall (eta / data.1 ^ 2) ≤ -fold := hnarrow_sz.trans hsz_lt.le
  have hsp0 : 1 / 2 ≤ biasAt laps data.1 data.2 - slow fold := by
    have hsf : slow fold = -1 := by linarith [units.2]
    have hb_q : |biasAt laps data.1 data.2| ≤ 1 / 4 := hbias.le.trans (min_le_left _ _)
    linarith [(abs_le.mp hb_q).1]
  have hbox_ev : ∀ᶠ a in 𝓝 (biasAt laps data.1 data.2), FoldBox fast slow fold data.1 a (eta / data.1 ^ 2) :=
    hstrips.mono fun _ hs => hs.box
  have hvar_ev : ∀ᶠ q : Plane in 𝓝 (data.2, biasAt laps data.1 data.2),
      VariationBounds fast slow fold data.1 q.2 (eta / data.1 ^ 2) q.1 small large
        (shot fast slow fold data.1 (eta / data.1 ^ 2) q) := by
    filter_upwards [(continuousAt_fst (p := (data.2, biasAt laps data.1 data.2))).eventually (isOpen_Ioo.mem_nhds ⟨hb1, hb2⟩),
      (continuousAt_snd (p := (data.2, biasAt laps data.1 data.2))).eventually hstrips] with q hq1 hqs
    have hmem : q.1 ∈ Ioo 0 (eta / data.1 ^ 2) := ⟨by linarith [hq1.1], by linarith [hq1.1, hq1.2]⟩
    have harc := shot_spec shape control hqs.box (Ioo_subset_Icc_self hmem)
    exact harc.estimates hqs.box shape control hq1.1.le hmem.2
      ⟨harc.response_profile hqs.box shape control hlow_pos hhigh_pos hbend
        (by rw [abs_of_pos hdpos]; exact hnarrow_sz),
        harc.drift_continuous control, fun _ h => harc.drift_bounds hqs.box h⟩
  exact hmain data.1 hdpos hd1 hd2_eta hnarrow_sz hnarrow_f data.2 ⟨hb1, hb2⟩
    (biasAt laps data.1 data.2) hbias hsp0 hbox_ev hvar_ev

end LongestPeriod.Passage
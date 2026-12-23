module

public import Canard.ParametricODE
public import Canard.ImplicitHigher
public import Canard.OuterClosure
public import Canard.JumpFlow
public import Canard.RegularSections
public import Canard.FiberJet

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LongestPeriod.Branch

open Higher

/-! ### Commutation, vanishing, product, composition, and linearity helpers for `dirDeriv` -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dirDeriv_append (xs ys : List E) (f : E → ℝ) (p : E) :
    dirDeriv (xs ++ ys) f p = dirDeriv xs (dirDeriv ys f) p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    change fderiv ℝ (dirDeriv (xs ++ ys) f) p x = fderiv ℝ (dirDeriv xs (dirDeriv ys f)) p x
    have hfun : dirDeriv (xs ++ ys) f = dirDeriv xs (dirDeriv ys f) := funext fun q => ih q
    rw [hfun]

theorem fderiv_swap_general {f : E → ℝ} {p : E} (hf : SmoothAt f p) (u w : E) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p u = fderiv ℝ (fun q => fderiv ℝ f q u) p w := by
  have hd := (hf.self.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsym := hf.self.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u w
  have hfd (a : E) (b : E) : fderiv ℝ (fun q => fderiv ℝ f q a) p b =
      (fderiv ℝ (fderiv ℝ f) p b) a := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    have := congrArg (fun L => L b) h
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using this
  rw [hfd w u, hfd u w, hsym]

theorem dirDeriv_swap_head (u w : E) (ys : List E) {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    dirDeriv (u :: w :: ys) f p = dirDeriv (w :: u :: ys) f p :=
  fderiv_swap_general (dirDeriv_smooth (vs := ys) hf) u w

theorem dirDeriv_cons_append (v : E) (ys : List E) {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    dirDeriv (v :: ys) f p = dirDeriv (ys ++ [v]) f p := by
  induction ys generalizing p with
  | nil => rfl
  | cons w ys ih =>
    rw [dirDeriv_swap_head v w ys hf]
    have hn : dirDeriv (v :: ys) f =ᶠ[𝓝 p] dirDeriv (ys ++ [v]) f :=
      hf.eventually.mono fun q hq => ih hq
    change fderiv ℝ (dirDeriv (v :: ys) f) p w = fderiv ℝ (dirDeriv (ys ++ [v]) f) p w
    rw [hn.fderiv_eq]

theorem dirDeriv_cons_comm (v : E) (ys : List E) {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    dirDeriv (v :: ys) f p = dirDeriv ys (dirDeriv [v] f) p := by
  rw [dirDeriv_cons_append v ys hf, dirDeriv_append]

theorem dirDeriv_eq_of_eq_on_nhds {f g : E → ℝ} {p : E} {vs : List E}
    (h : ∀ᶠ q in 𝓝 p, f q = g q) : dirDeriv vs f p = dirDeriv vs g p :=
  (dirDeriv_congr (show f =ᶠ[𝓝 p] g from h)).eq_of_nhds

theorem dirDeriv_zero_of_single_fderiv_zero {g : E → ℝ} {v : E} {xs : List E}
    (hmem : v ∈ xs) {x : E} (hg : SmoothAt g x)
    (hz : ∀ᶠ y in 𝓝 x, fderiv ℝ g y v = 0) :
    dirDeriv xs g x = 0 := by
  induction xs generalizing g x with
  | nil => simp at hmem
  | cons u xs ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [dirDeriv_cons_comm v xs hg]
      have h0 : dirDeriv [v] g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hz
      rw [(dirDeriv_congr h0).eq_of_nhds]
      by_cases hxs : xs = []
      · subst hxs; rfl
      · exact dirDeriv_const 0 x hxs
    · have hnear : dirDeriv xs g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (hg.eventually.and hz.eventually_nhds).mono fun y ⟨hgy, hzy⟩ => ih hmem' hgy hzy
      change fderiv ℝ (dirDeriv xs g) x u = 0
      rw [hnear.fderiv_eq]; simp

theorem dirDeriv_zero_of_fderiv_zero' {damped : E → Prop} {f : (E × ℝ) × ℝ → ℝ}
    {q : E} {t w : ℝ} (hf : SmoothAt f ((q, t), w))
    (hzero : ∀ v : E, damped v → ∀ᶠ p in 𝓝 ((q, t), w), fderiv ℝ f p ((v, 0), 0) = 0)
    {α : List E} {β : ℕ} (hd : hasDamped damped α) :
    evalPartial (fun qz : E × ℝ => f ((qz.1, t), qz.2)) α β q w = 0 := by
  have hsm : SmoothAt (fun qz : E × ℝ => f ((qz.1, t), qz.2)) (q, w) :=
    hf.comp (f := fun qz : E × ℝ => ((qz.1, t), qz.2))
      (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
        (SmoothAt.of_contDiff contDiff_snd))
  rw [evalPartial_eq_dirDeriv hsm]
  obtain ⟨v, hv, hvd⟩ := hd
  refine dirDeriv_zero_of_single_fderiv_zero
    (v := (v, (0 : ℝ)))
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun u : E => (u, (0 : ℝ))) hv)) hsm ?_
  have hincl : ContinuousAt (fun qz : E × ℝ => ((qz.1, t), qz.2)) (q, w) := by fun_prop
  filter_upwards [hincl.tendsto.eventually hf.eventually,
    hincl.tendsto.eventually (hzero v hvd)] with qz hqzf hqz0
  have hfd : HasFDerivAt (fun x : E × ℝ => ((x.1, t), x.2))
      (((ContinuousLinearMap.fst ℝ E ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ E ℝ)) qz :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const t qz)).prodMk hasFDerivAt_snd
  have hcomp := ((hqzf.self.differentiableAt (by simp)).hasFDerivAt.comp qz hfd).fderiv
  have := congrArg (fun L => L (v, 0)) hcomp
  simpa [Function.comp_def, hqz0] using this

theorem fderiv_swap_dir_indep {f : (E × ℝ) × ℝ → ℝ} {qtw : (E × ℝ) × ℝ}
    {v : E} (hf : SmoothAt f qtw)
    (hzero : ∀ᶠ q in 𝓝 qtw, fderiv ℝ f q ((v, 0), 0) = 0)
    (w : (E × ℝ) × ℝ) :
    ∀ᶠ q in 𝓝 qtw, fderiv ℝ (fun q' => fderiv ℝ f q' w) q ((v, 0), 0) = 0 := by
  filter_upwards [hf.eventually, hzero.eventually_nhds] with q hfq hz
  have hsym := fderiv_swap_general hfq ((v, 0), 0) w
  have hev : (fun q' => fderiv ℝ f q' ((v, 0), 0)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := hz
  change fderiv ℝ (fun q' => fderiv ℝ f q' w) q ((v, 0), 0) = 0
  rw [hsym, hev.fderiv_eq]; simp

theorem dirDeriv_comp_bound {G : E × ℝ → ℝ} {g : E → ℝ} {p : E} {vs : List E}
    {M Y : ℝ} (hG : SmoothAt G (p, g p)) (hg : SmoothAt g p)
    (hne : vs ≠ []) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hbG : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length →
      |evalPartial G α β p (g p)| ≤ M * prodNorm α)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length ≤ vs.length →
      |dirDeriv us g p| ≤ Y * prodNorm us) :
    |dirDeriv vs (fun q => G (q, g q)) p| ≤
      (1 + (lowerCount vs.length : ℝ)) * M * (1 + Y) ^ vs.length * prodNorm vs := by
  have hlc := lowerComp_bound (M := M) (Y := Y) hG hg hne hM hY hbG
    (fun us ha hb => hbg us ha hb.le)
  have hdy : |deriv (fun w => G (p, w)) (g p)| ≤ M := by
    have := hbG [] 1 (by simp) (by simp; exact List.length_pos_of_ne_nil hne)
    simpa [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm] using this
  have htop : |dirDeriv vs g p| ≤ Y * prodNorm vs :=
    hbg vs (List.length_pos_of_ne_nil hne) le_rfl
  have heq : dirDeriv vs (fun q => G (q, g q)) p =
      deriv (fun w => G (p, w)) (g p) * dirDeriv vs g p + lowerComp G vs g p := by
    simp [lowerComp]
  have hYpow : Y ≤ (1 + Y) ^ vs.length :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (List.length_pos_of_ne_nil hne).ne')
  calc |dirDeriv vs (fun q => G (q, g q)) p|
      ≤ |deriv (fun w => G (p, w)) (g p) * dirDeriv vs g p| + |lowerComp G vs g p| := by
        rw [heq]; exact abs_add_le ..
    _ ≤ M * (Y * prodNorm vs) + (lowerCount vs.length : ℝ) * M * (1 + Y) ^ vs.length * prodNorm vs := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hdy htop (abs_nonneg _) hM) hlc
    _ ≤ M * ((1 + Y) ^ vs.length * prodNorm vs) +
        (lowerCount vs.length : ℝ) * M * (1 + Y) ^ vs.length * prodNorm vs := by
        have := prodNorm_nonneg vs; gcongr
    _ = (1 + (lowerCount vs.length : ℝ)) * M * (1 + Y) ^ vs.length * prodNorm vs := by ring

theorem dirDeriv_comp_tagged_bound {damped : E → Prop} {G : E × ℝ → ℝ} {g : E → ℝ} {p : E} {vs : List E}
    {M Y M_exp Y_exp : ℝ} (hG : SmoothAt G (p, g p)) (hg : SmoothAt g p)
    (hne : vs ≠ []) (hd : hasDamped damped vs)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hMe : 0 ≤ M_exp) (hYe : 0 ≤ Y_exp)
    (hbG : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length →
      |evalPartial G α β p (g p)| ≤ M * prodNorm α)
    (hbGe : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length → hasDamped damped α →
      |evalPartial G α β p (g p)| ≤ M_exp * prodNorm α)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length < vs.length →
      |dirDeriv us g p| ≤ Y * prodNorm us)
    (hbge : ∀ us : List E, 1 ≤ us.length → us.length ≤ vs.length → hasDamped damped us →
      |dirDeriv us g p| ≤ Y_exp * prodNorm us) :
    |dirDeriv vs (fun q => G (q, g q)) p| ≤
      (1 + (lowerCount vs.length : ℝ)) * (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs := by
  have hlc := lowerComp_tagged_bound (damped := damped) (M := M) (Y := Y) (M_exp := M_exp) (Y_exp := Y_exp)
    hG hg hne hd hM hY hMe hYe hbG hbGe hbg (fun us ha hb hdu => hbge us ha hb.le hdu)
  have hdy : |deriv (fun w => G (p, w)) (g p)| ≤ M := by
    have := hbG [] 1 (by simp) (by simp; exact List.length_pos_of_ne_nil hne)
    simpa [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm] using this
  have htop : |dirDeriv vs g p| ≤ Y_exp * prodNorm vs :=
    hbge vs (List.length_pos_of_ne_nil hne) le_rfl hd
  have heq : dirDeriv vs (fun q => G (q, g q)) p =
      deriv (fun w => G (p, w)) (g p) * dirDeriv vs g p + lowerComp G vs g p := by
    simp [lowerComp]
  have hone : 1 ≤ (1 + Y) ^ vs.length := one_le_pow₀ (by linarith)
  calc |dirDeriv vs (fun q => G (q, g q)) p|
      ≤ |deriv (fun w => G (p, w)) (g p) * dirDeriv vs g p| + |lowerComp G vs g p| := by
        rw [heq]; exact abs_add_le ..
    _ ≤ M * (Y_exp * prodNorm vs) +
        (lowerCount vs.length : ℝ) * (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hdy htop (abs_nonneg _) hM) (hlc.trans_eq (by ring))
    _ ≤ (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs +
        (lowerCount vs.length : ℝ) * (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs := by
        have hpv := prodNorm_nonneg vs
        apply add_le_add
        · calc M * (Y_exp * prodNorm vs)
              = 1 * (M * Y_exp) * prodNorm vs := by ring
            _ ≤ (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs := by
                apply mul_le_mul_of_nonneg_right _ hpv
                exact mul_le_mul hone (le_add_of_nonneg_left hMe) (mul_nonneg hM hYe) (by positivity)
        · exact le_rfl
    _ = (1 + (lowerCount vs.length : ℝ)) * (1 + Y) ^ vs.length * (M_exp + M * Y_exp) * prodNorm vs := by ring

theorem dirDeriv_product_bound {f g : E → ℝ} {p : E} {vs : List E}
    (hf : SmoothAt f p) (hg : SmoothAt g p)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbf : ∀ us : List E, us.length ≤ vs.length → |dirDeriv us f p| ≤ A * prodNorm us)
    (hbg : ∀ us : List E, us.length ≤ vs.length → |dirDeriv us g p| ≤ B * prodNorm us) :
    |dirDeriv vs (fun q => f q * g q) p| ≤ (2 : ℝ) ^ vs.length * A * B * prodNorm vs := by
  induction vs generalizing f g A B with
  | nil =>
    simp only [dirDeriv, List.length_nil, pow_zero, one_mul, prodNorm, List.map_nil, List.prod_nil, mul_one] at hbf hbg ⊢
    rw [abs_mul]
    have h1 : |f p| ≤ A := by simpa [dirDeriv, prodNorm] using hbf [] le_rfl
    have h2 : |g p| ≤ B := by simpa [dirDeriv, prodNorm] using hbg [] le_rfl
    exact mul_le_mul h1 h2 (abs_nonneg _) hA
  | cons v vs ih =>
    have hd1 : dirDeriv [v] (fun q => f q * g q) =ᶠ[𝓝 p]
        fun q => dirDeriv [v] f q * g q + f q * dirDeriv [v] g q := by
      filter_upwards [hf.eventually, hg.eventually] with q hfq hgq
      change fderiv ℝ (fun x => f x * g x) q v =
        fderiv ℝ f q v * g q + f q * fderiv ℝ g q v
      have h := ((hfq.self.differentiableAt (by simp)).hasFDerivAt.fun_mul
        (hgq.self.differentiableAt (by simp)).hasFDerivAt).fderiv
      simpa [add_comm, mul_comm] using congrArg (fun L => L v) h
    rw [dirDeriv_cons_comm v vs (hf.mul hg), (dirDeriv_congr hd1).eq_of_nhds,
      dirDeriv_add ((dirDeriv_smooth (vs := [v]) hf).mul hg) (hf.mul (dirDeriv_smooth (vs := [v]) hg))]
    have h1 := ih (dirDeriv_smooth (vs := [v]) hf) hg (mul_nonneg hA (norm_nonneg v)) hB
      (fun us hus => by
        rw [← dirDeriv_append]
        have := hbf (us ++ [v]) (by simp; omega)
        simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
      (fun us hus => hbg us (by simp at hus ⊢; omega))
    have h2 := ih hf (dirDeriv_smooth (vs := [v]) hg) hA (mul_nonneg hB (norm_nonneg v))
      (fun us hus => hbf us (by simp at hus ⊢; omega))
      (fun us hus => by
        rw [← dirDeriv_append]
        have := hbg (us ++ [v]) (by simp; omega)
        simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
    calc |dirDeriv vs (fun q => dirDeriv [v] f q * g q) p +
            dirDeriv vs (fun q => f q * dirDeriv [v] g q) p|
        ≤ (2 : ℝ) ^ vs.length * (A * ‖v‖) * B * prodNorm vs +
          (2 : ℝ) ^ vs.length * A * (B * ‖v‖) * prodNorm vs :=
          (abs_add_le ..).trans (add_le_add h1 h2)
      _ = (2 : ℝ) ^ (v :: vs).length * A * B * prodNorm (v :: vs) := by
          simp only [List.length_cons, pow_succ, prodNorm_cons]; ring

theorem dirDeriv_product_tagged_bound {damped : E → Prop} {f g : E → ℝ} {p : E} {vs : List E}
    (hf : SmoothAt f p) (hg : SmoothAt g p)
    {A B Ae Be : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAe : 0 ≤ Ae) (hBe : 0 ≤ Be)
    (hbf : ∀ us : List E, us.length ≤ vs.length → |dirDeriv us f p| ≤ A * prodNorm us)
    (hbg : ∀ us : List E, us.length ≤ vs.length → |dirDeriv us g p| ≤ B * prodNorm us)
    (hbfe : ∀ us : List E, us.length ≤ vs.length → hasDamped damped us → |dirDeriv us f p| ≤ Ae * prodNorm us)
    (hbge : ∀ us : List E, us.length ≤ vs.length → hasDamped damped us → |dirDeriv us g p| ≤ Be * prodNorm us)
    (hd : hasDamped damped vs) :
    |dirDeriv vs (fun q => f q * g q) p| ≤ (2 : ℝ) ^ vs.length * (Ae * B + A * Be) * prodNorm vs := by
  induction vs generalizing f g A B Ae Be with
  | nil => obtain ⟨_, h, _⟩ := hd; simp at h
  | cons v vs ih =>
    have hd1 : dirDeriv [v] (fun q => f q * g q) =ᶠ[𝓝 p]
        fun q => dirDeriv [v] f q * g q + f q * dirDeriv [v] g q := by
      filter_upwards [hf.eventually, hg.eventually] with q hfq hgq
      change fderiv ℝ (fun x => f x * g x) q v =
        fderiv ℝ f q v * g q + f q * fderiv ℝ g q v
      have h := ((hfq.self.differentiableAt (by simp)).hasFDerivAt.fun_mul
        (hgq.self.differentiableAt (by simp)).hasFDerivAt).fderiv
      simpa [add_comm, mul_comm] using congrArg (fun L => L v) h
    rw [dirDeriv_cons_comm v vs (hf.mul hg), (dirDeriv_congr hd1).eq_of_nhds,
      dirDeriv_add ((dirDeriv_smooth (vs := [v]) hf).mul hg) (hf.mul (dirDeriv_smooth (vs := [v]) hg))]
    obtain ⟨w, hw, hwd⟩ := hd
    rcases List.mem_cons.mp hw with rfl | hmem
    · have h1 := dirDeriv_product_bound (vs := vs) (dirDeriv_smooth (vs := [w]) hf) hg (mul_nonneg hAe (norm_nonneg w)) hB
        (fun us hus => by
          rw [← dirDeriv_append]
          have := hbfe (us ++ [w]) (by simp; omega) ⟨w, by simp, hwd⟩
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
        (fun us hus => hbg us (by simp at hus ⊢; omega))
      have h2 := dirDeriv_product_bound (vs := vs) hf (dirDeriv_smooth (vs := [w]) hg) hA (mul_nonneg hBe (norm_nonneg w))
        (fun us hus => hbf us (by simp at hus ⊢; omega))
        (fun us hus => by
          rw [← dirDeriv_append]
          have := hbge (us ++ [w]) (by simp; omega) ⟨w, by simp, hwd⟩
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
      calc |dirDeriv vs (fun q => dirDeriv [w] f q * g q) p +
              dirDeriv vs (fun q => f q * dirDeriv [w] g q) p|
          ≤ (2 : ℝ) ^ vs.length * (Ae * ‖w‖) * B * prodNorm vs +
            (2 : ℝ) ^ vs.length * A * (Be * ‖w‖) * prodNorm vs :=
            (abs_add_le ..).trans (add_le_add h1 h2)
        _ ≤ (2 : ℝ) ^ (w :: vs).length * (Ae * B + A * Be) * prodNorm (w :: vs) := by
            simp only [List.length_cons, pow_succ, prodNorm_cons]
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ vs.length := by positivity
            have hterm : 0 ≤ (Ae * B + A * Be) * (‖w‖ * prodNorm vs) := by
              have := prodNorm_nonneg vs; positivity
            nlinarith
    · have hdvs : hasDamped damped vs := ⟨w, hmem, hwd⟩
      have h1 := ih (dirDeriv_smooth (vs := [v]) hf) hg (mul_nonneg hA (norm_nonneg v)) hB
        (mul_nonneg hAe (norm_nonneg v)) hBe
        (fun us hus => by
          rw [← dirDeriv_append]
          have := hbf (us ++ [v]) (by simp; omega)
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
        (fun us hus => hbg us (by simp at hus ⊢; omega))
        (fun us hus hdu => by
          rw [← dirDeriv_append]
          have := hbfe (us ++ [v]) (by simp; omega) (by obtain ⟨u, hu, hud⟩ := hdu; exact ⟨u, List.mem_append_left _ hu, hud⟩)
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
        (fun us hus hdu => hbge us (by simp at hus ⊢; omega) hdu) hdvs
      have h2 := ih hf (dirDeriv_smooth (vs := [v]) hg) hA (mul_nonneg hB (norm_nonneg v))
        hAe (mul_nonneg hBe (norm_nonneg v))
        (fun us hus => hbf us (by simp at hus ⊢; omega))
        (fun us hus => by
          rw [← dirDeriv_append]
          have := hbg (us ++ [v]) (by simp; omega)
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
        (fun us hus hdu => hbfe us (by simp at hus ⊢; omega) hdu)
        (fun us hus hdu => by
          rw [← dirDeriv_append]
          have := hbge (us ++ [v]) (by simp; omega) (by obtain ⟨u, hu, hud⟩ := hdu; exact ⟨u, List.mem_append_left _ hu, hud⟩)
          simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this) hdvs
      calc |dirDeriv vs (fun q => dirDeriv [v] f q * g q) p +
              dirDeriv vs (fun q => f q * dirDeriv [v] g q) p|
          ≤ (2 : ℝ) ^ vs.length * (Ae * ‖v‖ * B + A * ‖v‖ * Be) * prodNorm vs +
            (2 : ℝ) ^ vs.length * (Ae * B * ‖v‖ + A * Be * ‖v‖) * prodNorm vs := by
            have := (abs_add_le ..).trans (add_le_add h1 h2); linarith only [this]
        _ = (2 : ℝ) ^ (v :: vs).length * (Ae * B + A * Be) * prodNorm (v :: vs) := by
            simp only [List.length_cons, pow_succ, prodNorm_cons]; ring

theorem dirDeriv_abs_le_of_evalPartial {f : E × ℝ → ℝ} {p : E} {z M : ℝ} {K : ℕ}
    (hf : SmoothAt f (p, z)) (hM : 0 ≤ M)
    (hb : ∀ α β, α.length + β ≤ K → |evalPartial f α β p z| ≤ M * prodNorm α) :
    ∀ vs : List (E × ℝ), vs.length ≤ K →
      |dirDeriv vs f (p, z)| ≤ (2 : ℝ) ^ vs.length * M * prodNorm vs := by
  have haux : ∀ (vs : List (E × ℝ)) (α : List E) (β : ℕ), vs.length + α.length + β ≤ K →
      |dirDeriv (vs ++ α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z)| ≤
      (2 : ℝ) ^ vs.length * M * prodNorm vs * prodNorm α := by
    intro vs
    induction vs with
    | nil =>
      intro α β hlen
      simp only [List.nil_append, List.length_nil, pow_zero, one_mul, prodNorm, List.map_nil, List.prod_nil, mul_one]
      rw [← evalPartial_eq_dirDeriv hf]
      exact hb α β (by omega)
    | cons v vs ih =>
      intro α β hlen
      have hv_split : v = (v.1, (0 : ℝ)) + v.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
      have hlin : dirDeriv ((v :: vs) ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z) =
          dirDeriv (vs ++ (v.1 :: α).map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z) +
          v.2 * dirDeriv (vs ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate (β + 1) ((0 : E), (1 : ℝ))) f (p, z) := by
        let tail := vs ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))
        have hstep : dirDeriv (v :: tail) f (p, z) =
            dirDeriv ((v.1, 0) :: tail) f (p, z) + v.2 * dirDeriv (((0 : E), (1 : ℝ)) :: tail) f (p, z) := by
          change fderiv ℝ (dirDeriv tail f) (p, z) v =
            fderiv ℝ (dirDeriv tail f) (p, z) (v.1, 0) +
            v.2 * fderiv ℝ (dirDeriv tail f) (p, z) ((0 : E), (1 : ℝ))
          conv_lhs => rw [hv_split]
          rw [map_add, map_smul, smul_eq_mul]
        have hmove : ∀ (xs ys : List (E × ℝ)) (a q : E × ℝ), SmoothAt f q →
            dirDeriv (a :: (xs ++ ys)) f q = dirDeriv (xs ++ a :: ys) f q := by
          intro xs; induction xs with
          | nil => intro _ _ _ _; rfl
          | cons x xs ihx =>
            intro ys a q hf'
            rw [show (x :: xs) ++ ys = x :: (xs ++ ys) from rfl, dirDeriv_swap_head a x (xs ++ ys) hf']
            have hn : dirDeriv (a :: (xs ++ ys)) f =ᶠ[𝓝 q] dirDeriv (xs ++ a :: ys) f :=
              hf'.eventually.mono fun q' hq' => ihx ys a q' hq'
            change fderiv ℝ (dirDeriv (a :: (xs ++ ys)) f) q x =
              fderiv ℝ (dirDeriv (xs ++ a :: ys) f) q x
            rw [hn.fderiv_eq]
        have h1 : dirDeriv ((v.1, 0) :: tail) f (p, z) =
            dirDeriv (vs ++ (v.1 :: α).map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z) := by
          simpa [tail, List.map_cons, List.append_assoc] using
            hmove vs (α.map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) (v.1, 0) (p, z) hf
        have h2 : dirDeriv (((0 : E), (1 : ℝ)) :: tail) f (p, z) =
            dirDeriv (vs ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate (β + 1) ((0 : E), (1 : ℝ))) f (p, z) := by
          simpa [tail, List.replicate_succ, List.append_assoc] using
            hmove (vs ++ α.map (fun u => (u, (0 : ℝ)))) (List.replicate β ((0 : E), (1 : ℝ))) ((0 : E), (1 : ℝ)) (p, z) hf
        rw [h1, h2] at hstep
        simpa [tail, List.append_assoc] using hstep
      rw [hlin]
      have hb1 := ih (v.1 :: α) β (by simp at hlen ⊢; omega)
      have hb2 := ih α (β + 1) (by simp at hlen ⊢; omega)
      have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
      calc |dirDeriv (vs ++ (v.1 :: α).map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z) +
              v.2 * dirDeriv (vs ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate (β + 1) ((0 : E), (1 : ℝ))) f (p, z)|
          ≤ (2 : ℝ) ^ vs.length * M * prodNorm vs * prodNorm (v.1 :: α) +
            |v.2| * ((2 : ℝ) ^ vs.length * M * prodNorm vs * prodNorm α) := by
            have := abs_add_le
              (dirDeriv (vs ++ (v.1 :: α).map (fun u => (u, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) f (p, z))
              (v.2 * dirDeriv (vs ++ α.map (fun u => (u, (0 : ℝ))) ++ List.replicate (β + 1) ((0 : E), (1 : ℝ))) f (p, z))
            rw [abs_mul] at this
            exact this.trans (add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)))
        _ ≤ (2 : ℝ) ^ vs.length * M * prodNorm vs * (‖v‖ * prodNorm α) +
            ‖v‖ * ((2 : ℝ) ^ vs.length * M * prodNorm vs * prodNorm α) := by
            rw [prodNorm_cons]
            have := prodNorm_nonneg vs; have := prodNorm_nonneg α; gcongr
        _ = (2 : ℝ) ^ (v :: vs).length * M * prodNorm (v :: vs) * prodNorm α := by
            simp only [List.length_cons, pow_succ, prodNorm_cons]; ring
  intro vs hlen
  simpa [prodNorm] using haux vs [] 0 (by omega)

/-- Scaled ODE time-derivative recursion: `∂_t^m u = H_m / eps ^ m` for `m = 1, 2, 3`. -/
def scaledTimeStep (eps : ℝ) (H₁ H : (E × ℝ) × ℝ → ℝ) (qtw : (E × ℝ) × ℝ) : ℝ :=
  eps * fderiv ℝ H qtw ((0, 1), 0) + fderiv ℝ H qtw ((0, 0), 1) * H₁ qtw

theorem scaledTimeStep_smooth {eps : ℝ} {H₁ H : (E × ℝ) × ℝ → ℝ} {qtw : (E × ℝ) × ℝ}
    (h1 : SmoothAt H₁ qtw) (h : SmoothAt H qtw) :
    SmoothAt (scaledTimeStep eps H₁ H) qtw :=
  ((SmoothAt.const eps _).mul (h.fderiv_apply ((0, 1), 0))).add
    ((h.fderiv_apply ((0, 0), 1)).mul h1)

theorem scaledTimeStep_indep_damped {damped : E → Prop} {eps : ℝ} {H₁ H : (E × ℝ) × ℝ → ℝ}
    {qtw : (E × ℝ) × ℝ} (h1 : SmoothAt H₁ qtw) (h : SmoothAt H qtw)
    (hi1 : ∀ v : E, damped v → ∀ᶠ q in 𝓝 qtw, fderiv ℝ H₁ q ((v, 0), 0) = 0)
    (hi : ∀ v : E, damped v → ∀ᶠ q in 𝓝 qtw, fderiv ℝ H q ((v, 0), 0) = 0)
    {v : E} (hv : damped v) :
    ∀ᶠ q in 𝓝 qtw, fderiv ℝ (scaledTimeStep eps H₁ H) q ((v, 0), 0) = 0 := by
  filter_upwards [h1.eventually, h.eventually, hi1 v hv, hi v hv,
    fderiv_swap_dir_indep h (hi v hv) ((0, 1), 0),
    fderiv_swap_dir_indep h (hi v hv) ((0, 0), 1)] with q h1q hq hz1 _ ht hs
  have hd2 := (hq.fderiv_apply ((0, 0), 1)).self.differentiableAt (by simp)
  have hd3 := h1q.self.differentiableAt (by simp)
  have hadd := (((hq.fderiv_apply ((0, 1), 0)).self.differentiableAt (by simp)).hasFDerivAt.const_mul eps |>.fun_add
    (hd2.hasFDerivAt.fun_mul hd3.hasFDerivAt)).fderiv
  have := congrArg (fun L => L ((v, 0), 0)) hadd
  change fderiv ℝ (fun q' => eps * fderiv ℝ H q' ((0, 1), 0) +
    fderiv ℝ H q' ((0, 0), 1) * H₁ q') q ((v, 0), 0) = 0
  have heq : fderiv ℝ (fun q' => eps * fderiv ℝ H q' ((0, 1), 0) +
      fderiv ℝ H q' ((0, 0), 1) * H₁ q') q ((v, 0), 0) =
    eps * fderiv ℝ (fun q' => fderiv ℝ H q' ((0, 1), 0)) q ((v, 0), 0) +
      (fderiv ℝ H q ((0, 0), 1) * fderiv ℝ H₁ q ((v, 0), 0) +
       H₁ q * fderiv ℝ (fun q' => fderiv ℝ H q' ((0, 0), 1)) q ((v, 0), 0)) := by
    simpa [add_apply, smul_apply, smul_eq_mul, add_comm, mul_comm] using this
  rw [heq, ht, hs, hz1]; ring

theorem ode_iteratedDeriv_succ {eps : ℝ} {H₁ H : (E × ℝ) × ℝ → ℝ} {u : E × ℝ → ℝ}
    {q : E} {t : ℝ} {m : ℕ} (he : eps ≠ 0)
    (_h1 : SmoothAt H₁ ((q, t), u (q, t))) (h : SmoothAt H ((q, t), u (q, t)))
    (hode : ∀ᶠ τ in 𝓝 t, HasDerivAt (fun s => u (q, s)) (H₁ ((q, τ), u (q, τ)) / eps) τ)
    (hm : ∀ᶠ τ in 𝓝 t, iteratedDeriv m (fun s => u (q, s)) τ = H ((q, τ), u (q, τ)) / eps ^ m) :
    iteratedDeriv (m + 1) (fun s => u (q, s)) t =
      scaledTimeStep eps H₁ H ((q, t), u (q, t)) / eps ^ (m + 1) := by
  rw [iteratedDeriv_succ, (show iteratedDeriv m (fun s => u (q, s)) =ᶠ[𝓝 t]
      fun τ => H ((q, τ), u (q, τ)) / eps ^ m from hm).deriv_eq]
  have hpath : HasDerivAt (fun τ : ℝ => ((q, τ), u (q, τ)))
      (((0 : E), (1 : ℝ)), H₁ ((q, t), u (q, t)) / eps) t :=
    ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t)).prodMk hode.self_of_nhds
  have hdH := (h.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hpath
  have hdiv := (hdH.div_const (eps ^ m)).deriv
  change deriv (fun τ => (H ∘ fun s => ((q, s), u (q, s))) τ / eps ^ m) t = _
  rw [hdiv]
  have hsplit : (((0 : E), (1 : ℝ)), H₁ ((q, t), u (q, t)) / eps) =
      ((0, 1), 0) + (H₁ ((q, t), u (q, t)) / eps) • ((0, 0), 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  unfold scaledTimeStep
  rw [pow_succ]
  field_simp

def odeEvalConst (Y M : ℝ) : ℝ :=
  max (max Y 1) ((1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ)) * M * (1 + Y) ^ 3)

theorem odeEvalConst_nonneg (Y M : ℝ) : 0 ≤ odeEvalConst Y M :=
  le_trans (le_trans zero_le_one (le_max_right _ _)) (le_max_left _ _)

theorem ode_evalPartial_bound_of_scaled {damped : E → Prop} {u : E × ℝ → ℝ}
    {H₁ H₂ H₃ : (E × ℝ) × ℝ → ℝ} {p : E} {t eps Y Y_exp M : ℝ}
    (he : 0 < eps) (he1 : eps ≤ 1) (hY : 0 ≤ Y) (hYe : 0 ≤ Y_exp) (hM : 0 ≤ M)
    (hu : SmoothAt u (p, t))
    (h1 : SmoothAt H₁ ((p, t), u (p, t)))
    (h2 : SmoothAt H₂ ((p, t), u (p, t)))
    (h3 : SmoothAt H₃ ((p, t), u (p, t)))
    (hH2 : H₂ = scaledTimeStep eps H₁ H₁)
    (hH3 : H₃ = scaledTimeStep eps H₁ H₂)
    (hode : ∀ᶠ q in 𝓝 p, ∀ᶠ τ in 𝓝 t, HasDerivAt (fun s => u (q, s)) (H₁ ((q, τ), u (q, τ)) / eps) τ)
    (hbdH : ∀ H ∈ ({H₁, H₂, H₃} : Set ((E × ℝ) × ℝ → ℝ)), ∀ α β, α.length + β ≤ 3 →
      |evalPartial (fun qz : E × ℝ => H ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * prodNorm α)
    (hi1 : ∀ v : E, damped v → ∀ᶠ q in 𝓝 ((p, t), u (p, t)), fderiv ℝ H₁ q ((v, 0), 0) = 0)
    (hbu : ∀ us : List E, 1 ≤ us.length → us.length ≤ 3 →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y * prodNorm us)
    (hbue : ∀ us : List E, 1 ≤ us.length → us.length ≤ 3 → hasDamped damped us →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y_exp * prodNorm us) :
    (∀ α β, 1 ≤ α.length + β → α.length + β ≤ 3 →
      |evalPartial u α β p t| ≤ odeEvalConst Y M / eps ^ 3 * prodNorm α) ∧
    (∀ α β, 1 ≤ α.length + β → α.length + β ≤ 3 → hasDamped damped α →
      |evalPartial u α β p t| ≤ odeEvalConst Y M / eps ^ 3 * Y_exp * prodNorm α) := by
  have hi2 (v : E) (hv : damped v) := hH2 ▸ scaledTimeStep_indep_damped h1 h1 hi1 hi1 hv
  have hi3 (v : E) (hv : damped v) := hH3 ▸ scaledTimeStep_indep_damped h1 h2 hi1 hi2 hv
  have hsmU : SmoothAt (fun q => u (q, t)) p :=
    hu.comp (f := fun q : E => (q, t)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t p))
  have hpath : ContinuousAt (fun q : E => ((q, t), u (q, t))) p :=
    (continuousAt_id.prodMk continuousAt_const).prodMk hsmU.self.continuousAt
  have hstep_eq (m : ℕ) (Hm : (E × ℝ) × ℝ → ℝ)
      (hHm : SmoothAt Hm ((p, t), u (p, t)))
      (heq_ev : ∀ᶠ q in 𝓝 p, iteratedDeriv m (fun s => u (q, s)) t = Hm ((q, t), u (q, t)) / eps ^ m)
      (α : List E) :
      evalPartial u α m p t = dirDeriv α (fun q => Hm ((q, t), u (q, t))) p / eps ^ m := by
    have hsmHm : SmoothAt (fun q => Hm ((q, t), u (q, t))) p :=
      hHm.comp (f := fun q => ((q, t), u (q, t)))
        (((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t p)).prodMk hsmU)
    rw [evalPartial, (dirDeriv_congr (show (fun q => iteratedDeriv m (fun s => u (q, s)) t) =ᶠ[𝓝 p]
        fun q => Hm ((q, t), u (q, t)) / eps ^ m from heq_ev)).eq_of_nhds,
      show (fun q => Hm ((q, t), u (q, t)) / eps ^ m) = fun q => (eps ^ m)⁻¹ * Hm ((q, t), u (q, t)) by
        funext q; ring,
      dirDeriv_const_mul _ hsmHm, div_eq_inv_mul]
  have heq1 : ∀ᶠ q in 𝓝 p, iteratedDeriv 1 (fun s => u (q, s)) t = H₁ ((q, t), u (q, t)) / eps ^ 1 := by
    filter_upwards [hode] with q hq
    rw [iteratedDeriv_one, pow_one, hq.self_of_nhds.deriv]
  have heq2 : ∀ᶠ q in 𝓝 p, iteratedDeriv 2 (fun s => u (q, s)) t = H₂ ((q, t), u (q, t)) / eps ^ 2 := by
    filter_upwards [hode, hpath.tendsto.eventually h1.eventually] with q hq h1q
    have h1ev : ∀ᶠ τ in 𝓝 t, iteratedDeriv 1 (fun s => u (q, s)) τ = H₁ ((q, τ), u (q, τ)) / eps ^ 1 :=
      hq.eventually_nhds.mono fun τ hτ => by rw [iteratedDeriv_one, pow_one, hτ.self_of_nhds.deriv]
    rw [hH2]
    exact ode_iteratedDeriv_succ he.ne' h1q h1q hq h1ev
  have heq3 : ∀ᶠ q in 𝓝 p, iteratedDeriv 3 (fun s => u (q, s)) t = H₃ ((q, t), u (q, t)) / eps ^ 3 := by
    filter_upwards [hode, hpath.tendsto.eventually h1.eventually,
      hpath.tendsto.eventually h2.eventually,
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hu.eventually] with q hq h1q h2q huq
    have h2ev : ∀ᶠ τ in 𝓝 t, iteratedDeriv 2 (fun s => u (q, s)) τ = H₂ ((q, τ), u (q, τ)) / eps ^ 2 := by
      have hpτ : ContinuousAt (fun τ : ℝ => ((q, τ), u (q, τ))) t :=
        (continuousAt_const.prodMk continuousAt_id).prodMk
          (huq.self.continuousAt.comp (f := fun τ : ℝ => (q, τ)) (continuousAt_const.prodMk continuousAt_id))
      filter_upwards [hq.eventually_nhds, hpτ.tendsto.eventually h1q.eventually] with τ hτ h1τ
      have h1ev : ∀ᶠ s in 𝓝 τ, iteratedDeriv 1 (fun r => u (q, r)) s = H₁ ((q, s), u (q, s)) / eps ^ 1 :=
        hτ.eventually_nhds.mono fun s hs => by rw [iteratedDeriv_one, pow_one, hs.self_of_nhds.deriv]
      rw [hH2]; exact ode_iteratedDeriv_succ he.ne' h1τ h1τ hτ h1ev
    rw [hH3]
    exact ode_iteratedDeriv_succ he.ne' h1q h2q hq h2ev
  have hpow_le (m : ℕ) (hm : m ≤ 3) : 1 / eps ^ m ≤ 1 / eps ^ 3 :=
    one_div_le_one_div_of_le (pow_pos he 3) (pow_le_pow_of_le_one he.le he1 hm)
  have hM_bound (m : ℕ) (hm_le : m ≤ 3) (Hm : (E × ℝ) × ℝ → ℝ)
      (hHm_mem : Hm ∈ ({H₁, H₂, H₃} : Set ((E × ℝ) × ℝ → ℝ)))
      (hHm : SmoothAt Hm ((p, t), u (p, t)))
      (hi : ∀ v : E, damped v → ∀ᶠ q in 𝓝 ((p, t), u (p, t)), fderiv ℝ Hm q ((v, 0), 0) = 0)
      (heq_ev : ∀ᶠ q in 𝓝 p, iteratedDeriv m (fun s => u (q, s)) t = Hm ((q, t), u (q, t)) / eps ^ m)
      (α : List E) (hα : α.length + m ≤ 3) :
      |evalPartial u α m p t| ≤
        (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 / eps ^ 3 * prodNorm α ∧
      (hasDamped damped α →
        |evalPartial u α m p t| ≤
        (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 / eps ^ 3 * Y_exp * prodNorm α) := by
    rw [hstep_eq m Hm hHm heq_ev α, abs_div, abs_of_pos (pow_pos he m)]
    have hsmH : SmoothAt (fun qz : E × ℝ => Hm ((qz.1, t), qz.2)) (p, u (p, t)) :=
      hHm.comp (f := fun qz : E × ℝ => ((qz.1, t), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    by_cases hne : α = []
    · subst hne
      have h0 : |Hm ((p, t), u (p, t))| ≤ M := by
        simpa [evalPartial, dirDeriv, prodNorm] using hbdH Hm hHm_mem [] 0 (by simp)
      refine ⟨?_, fun hd => by obtain ⟨_, hv, _⟩ := hd; simp at hv⟩
      calc |dirDeriv [] (fun q => Hm ((q, t), u (q, t))) p| / eps ^ m
          = |Hm ((p, t), u (p, t))| * (1 / eps ^ m) := by simp [dirDeriv, div_eq_mul_inv]
        _ ≤ M * (1 / eps ^ 3) := mul_le_mul h0 (hpow_le m hm_le) (by positivity) hM
        _ ≤ (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 / eps ^ 3 * prodNorm [] := by
            have h1' : (1 : ℝ) ≤ 1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) := by
              have : (0 : ℝ) ≤ ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) := Nat.cast_nonneg _
              linarith
            have h2' : (1 : ℝ) ≤ (1 + Y) ^ 3 := one_le_pow₀ (by linarith)
            simp only [prodNorm, List.map_nil, List.prod_nil, mul_one, mul_one_div]
            have : M ≤ (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 := by
              calc M = 1 * M * 1 := by ring
                _ ≤ (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 := by
                    gcongr
            exact div_le_div_of_nonneg_right this (pow_pos he 3).le
    · have hl := List.length_pos_of_ne_nil hne
      have hlc_le : (lowerCount α.length : ℝ) ≤
          ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) := by
        norm_cast; exact Finset.le_sup' (f := lowerCount) (Finset.mem_range.mpr (by omega))
      have hY_le : (1 + Y) ^ α.length ≤ (1 + Y) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
      refine ⟨?_, fun hd => ?_⟩
      · have hb := dirDeriv_comp_bound (M := M) (Y := Y) hsmH hsmU hne hM hY
          (fun γ β _ hgb => hbdH Hm hHm_mem γ β (by omega))
          (fun us ha hb => hbu us ha (by omega))
        calc |dirDeriv α (fun q => Hm ((q, t), u (q, t))) p| / eps ^ m
            = |dirDeriv α (fun q => Hm ((q, t), u (q, t))) p| * (1 / eps ^ m) := by ring
          _ ≤ ((1 + (lowerCount α.length : ℝ)) * M * (1 + Y) ^ α.length * prodNorm α) * (1 / eps ^ 3) :=
              mul_le_mul hb (hpow_le m hm_le) (by positivity) (by have := prodNorm_nonneg α; positivity)
          _ ≤ ((1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 * prodNorm α) *
                (1 / eps ^ 3) := by
              have := prodNorm_nonneg α; gcongr
          _ = (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 / eps ^ 3 * prodNorm α := by
              ring
      · have hb := dirDeriv_comp_tagged_bound (damped := damped) (M := M) (Y := Y) (M_exp := 0) (Y_exp := Y_exp)
          hsmH hsmU hne hd hM hY le_rfl hYe
          (fun γ β _ hgb => hbdH Hm hHm_mem γ β (by omega))
          (fun γ β _ _ hdg => by
            rw [dirDeriv_zero_of_fderiv_zero' hHm hi hdg, abs_zero, zero_mul])
          (fun us ha hb => hbu us ha (by omega))
          (fun us ha hb hdu => hbue us ha (by omega) hdu)
        rw [zero_add] at hb
        calc |dirDeriv α (fun q => Hm ((q, t), u (q, t))) p| / eps ^ m
            = |dirDeriv α (fun q => Hm ((q, t), u (q, t))) p| * (1 / eps ^ m) := by ring
          _ ≤ ((1 + (lowerCount α.length : ℝ)) * (1 + Y) ^ α.length * (M * Y_exp) * prodNorm α) * (1 / eps ^ 3) :=
              mul_le_mul hb (hpow_le m hm_le) (by positivity) (by have := prodNorm_nonneg α; positivity)
          _ ≤ ((1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * (1 + Y) ^ 3 * (M * Y_exp) * prodNorm α) *
                (1 / eps ^ 3) := by
              have := prodNorm_nonneg α; gcongr
          _ = (1 + ((Finset.range 4).sup' ⟨0, by simp⟩ lowerCount : ℕ) : ℝ) * M * (1 + Y) ^ 3 / eps ^ 3 *
                Y_exp * prodNorm α := by ring
  constructor
  · intro α β ha hb
    match β with
    | 0 =>
      have h0 : |evalPartial u α 0 p t| ≤ Y * prodNorm α := by
        simpa [evalPartial, dirDeriv] using hbu α (by omega) (by omega)
      have hY_le : Y ≤ odeEvalConst Y M / eps ^ 3 := by
        have h1' : 1 ≤ 1 / eps ^ 3 := (one_le_div (pow_pos he 3)).mpr (pow_le_one₀ he.le he1)
        calc Y ≤ odeEvalConst Y M := (le_max_left _ _).trans (le_max_left _ _)
          _ ≤ odeEvalConst Y M * (1 / eps ^ 3) := le_mul_of_one_le_right (odeEvalConst_nonneg Y M) h1'
          _ = odeEvalConst Y M / eps ^ 3 := by ring
      exact h0.trans (mul_le_mul_of_nonneg_right hY_le (prodNorm_nonneg α))
    | 1 =>
      exact (hM_bound 1 (by omega) H₁ (by simp) h1 hi1 heq1 α (by omega)).1.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le)
          (prodNorm_nonneg α))
    | 2 =>
      exact (hM_bound 2 (by omega) H₂ (by simp) h2 hi2 heq2 α (by omega)).1.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le)
          (prodNorm_nonneg α))
    | 3 =>
      exact (hM_bound 3 le_rfl H₃ (by simp) h3 hi3 heq3 α (by omega)).1.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le)
          (prodNorm_nonneg α))
  · intro α β ha hb hd
    match β with
    | 0 =>
      have h0 : |evalPartial u α 0 p t| ≤ Y_exp * prodNorm α := by
        simpa [evalPartial, dirDeriv] using hbue α (by omega) (by omega) hd
      have h1_le : 1 ≤ odeEvalConst Y M / eps ^ 3 := by
        have h1' : 1 ≤ 1 / eps ^ 3 := (one_le_div (pow_pos he 3)).mpr (pow_le_one₀ he.le he1)
        calc (1 : ℝ) ≤ odeEvalConst Y M := (le_max_right _ _).trans (le_max_left _ _)
          _ ≤ odeEvalConst Y M * (1 / eps ^ 3) := le_mul_of_one_le_right (odeEvalConst_nonneg Y M) h1'
          _ = odeEvalConst Y M / eps ^ 3 := by ring
      exact h0.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hYe h1_le) (prodNorm_nonneg α))
    | 1 =>
      exact (hM_bound 1 (by omega) H₁ (by simp) h1 hi1 heq1 α (by omega)).2 hd |>.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le) hYe)
          (prodNorm_nonneg α))
    | 2 =>
      exact (hM_bound 2 (by omega) H₂ (by simp) h2 hi2 heq2 α (by omega)).2 hd |>.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le) hYe)
          (prodNorm_nonneg α))
    | 3 =>
      exact (hM_bound 3 le_rfl H₃ (by simp) h3 hi3 heq3 α (by omega)).2 hd |>.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos he 3).le) hYe)
          (prodNorm_nonneg α))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem moving_integral_eq {f : E × ℝ → ℝ} {a : ℝ} (h : E → ℝ) (q : E) :
    (∫ t in a..h q, f (q, t)) = (h q - a) * ∫ s in (0 : ℝ)..1, f (q, a + (h q - a) * s) := by
  have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun t => f (q, t)) (h q - a) a
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul, sub_add_cancel] at this
  have hcomm : (∫ s in (0 : ℝ)..1, f (q, (h q - a) * s + a)) =
      ∫ s in (0 : ℝ)..1, f (q, a + (h q - a) * s) :=
    intervalIntegral.integral_congr fun s _ => by rw [add_comm]
  rw [hcomm] at this
  exact this.symm

theorem moving_integral_smooth {f : E × ℝ → ℝ} {h : E → ℝ} {p : E} {a : ℝ}
    (hh : SmoothAt h p) (hf : ∀ t ∈ uIcc a (h p), SmoothAt f (p, t)) :
    SmoothAt (fun q => ∫ t in a..h q, f (q, t)) p := by
  have hrew : (fun q => ∫ t in a..h q, f (q, t)) =
      fun q => (h q - a) * ∫ s in (0 : ℝ)..1, f (q, a + (h q - a) * s) :=
    funext fun q => moving_integral_eq h q
  rw [hrew]
  refine (hh.sub (SmoothAt.const a p)).mul
    (integral_smooth (f := fun qs : E × ℝ => f (qs.1, a + (h qs.1 - a) * qs.2)) fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  have hmem : a + (h p - a) * s ∈ uIcc a (h p) := by
    rcases le_total a (h p) with hle | hge
    · rw [uIcc_of_le hle]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · rw [uIcc_of_ge hge]; exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  exact (hf _ hmem).comp (f := fun qs : E × ℝ => (qs.1, a + (h qs.1 - a) * qs.2))
    ((SmoothAt.of_contDiff contDiff_fst).prodMk
      ((SmoothAt.const a _).add
        (((hh.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).sub
          (SmoothAt.const a _)).mul (SmoothAt.of_contDiff contDiff_snd))))

theorem poly_exp_cubic_bound {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 3 * Real.exp (-x) ≤ 216 * Real.exp (-(x / 2)) := by
  have hsimp : 1 + x / 6 ≤ Real.exp (x / 6) := by linarith [Real.add_one_le_exp (x / 6)]
  have hlin : 1 + x ≤ 6 * Real.exp (x / 6) := by linarith
  have hcube : (1 + x) ^ 3 ≤ 216 * Real.exp (x / 2) := by
    calc (1 + x) ^ 3 ≤ (6 * Real.exp (x / 6)) ^ 3 := pow_le_pow_left₀ (by linarith) hlin 3
      _ = 216 * (Real.exp (x / 6)) ^ 3 := by ring
      _ = 216 * Real.exp (x / 2) := by rw [← Real.exp_nat_mul]; congr 2; ring
  have he : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + x) ^ 3 * Real.exp (-x) ≤ (216 * Real.exp (x / 2)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hcube (Real.exp_pos _).le
    _ = 216 * Real.exp (-(x / 2)) := by rw [mul_assoc, he]

end Helpers

/-! ### Coordinate partial derivatives on `Plane` -/

def isFirstDir (v : Plane) : Prop := v.2 = 0 ∧ v.1 ≠ 0
def isSecondDir (v : Plane) : Prop := v.1 = 0 ∧ v.2 ≠ 0

def partialList (i j : ℕ) : List Plane :=
  List.replicate i (1, 0) ++ List.replicate j (0, 1)

def partialXY (i j : ℕ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  dirDeriv (partialList i j) f p

theorem partialList_length (i j : ℕ) : (partialList i j).length = i + j := by
  simp [partialList]

theorem prodNorm_partialList (i j : ℕ) : prodNorm (partialList i j) = 1 := by
  rw [partialList, prodNorm_append]
  have h1 : prodNorm (List.replicate i ((1 : ℝ), (0 : ℝ))) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ, prodNorm_cons, Prod.norm_def, ih]
  have h2 : prodNorm (List.replicate j ((0 : ℝ), (1 : ℝ))) = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, prodNorm_cons, Prod.norm_def, ih]
  rw [h1, h2, mul_one]

theorem hasDamped_partialList_first {i j : ℕ} (hi : 1 ≤ i) :
    hasDamped isFirstDir (partialList i j) :=
  ⟨(1, 0), List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl, one_ne_zero⟩

theorem hasDamped_partialList_second {i j : ℕ} (hj : 1 ≤ j) :
    hasDamped isSecondDir (partialList i j) :=
  ⟨(0, 1), List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl, one_ne_zero⟩

/-- Push a `dirDeriv` on `E × ℝ` with fixed second coordinate into `(E × ℝ) × ℝ`. -/
theorem evalPartial_slice_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {q : E} {t w M : ℝ} {K : ℕ}
    (hf : SmoothAt f ((q, t), w))
    (hM : ∀ xs : List ((E × ℝ) × ℝ), xs.length ≤ K → |dirDeriv xs f ((q, t), w)| ≤ M * prodNorm xs)
    (α : List E) (β : ℕ) (hαβ : α.length + β ≤ K) :
    |evalPartial (fun qz : E × ℝ => f ((qz.1, t), qz.2)) α β q w| ≤ M * prodNorm α := by
  let g_fn : E × ℝ → (E × ℝ) × ℝ := fun qz => ((qz.1, t), qz.2)
  let incl : E × ℝ → (E × ℝ) × ℝ := fun vw => ((vw.1, 0), vw.2)
  have hg_sm : SmoothAt (fun qz => f (g_fn qz)) (q, w) :=
    hf.comp (f := g_fn) (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const t _)).prodMk
      (SmoothAt.of_contDiff contDiff_snd))
  rw [evalPartial_eq_dirDeriv hg_sm, ← prodNorm_lift_zero α β]
  have heq_l : ∀ (xs : List (E × ℝ)) (k : (E × ℝ) × ℝ → ℝ) (y : E × ℝ),
      SmoothAt k (g_fn y) → dirDeriv xs (fun qz => k (g_fn qz)) y = dirDeriv (xs.map incl) k (g_fn y) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro k y hky
      have hcy : ContinuousAt g_fn y := by unfold g_fn; fun_prop
      have hn : dirDeriv xs (fun qz => k (g_fn qz)) =ᶠ[𝓝 y] fun z => dirDeriv (xs.map incl) k (g_fn z) :=
        (hcy.tendsto.eventually hky.eventually).mono fun z hz => ih k z hz
      change fderiv ℝ (dirDeriv xs (fun qz => k (g_fn qz))) y x =
        fderiv ℝ (dirDeriv (xs.map incl) k) (g_fn y) (incl x)
      rw [hn.fderiv_eq]
      have hfd : HasFDerivAt g_fn
          (((ContinuousLinearMap.fst ℝ E ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ E ℝ)) y :=
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const t y)).prodMk hasFDerivAt_snd
      have h := ((dirDeriv_smooth (vs := xs.map incl) hky).self.differentiableAt
        (by simp)).hasFDerivAt.comp y hfd
      simpa [incl, Function.comp_def] using congrArg (fun L => L x) h.fderiv
  have hpn (xs : List (E × ℝ)) : prodNorm (xs.map incl) = prodNorm xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [prodNorm_cons, incl, Prod.norm_def, ih]
  rw [heq_l _ _ _ hf, ← hpn]
  exact hM _ (by simp; omega)

/-! ### `Branch.Box` partial bounds and contraction -/

variable {curve speed : ℝ → ℝ} {lo hi small large eps bias entry clock pos cut level delay length radius : ℝ}

def gapMargin (small large : ℝ) : ℝ := small ^ 3 / (4 * large ^ 2)

theorem Box.gapMargin_pos (box : Box curve speed lo hi small large) : 0 < gapMargin small large := by
  have := box.positive; have := box.large_pos; unfold gapMargin; positivity

theorem velocity_deriv_pos (box : Box curve speed lo hi small large) (hpos : 0 < eps)
    (tiny : |bias| ≤ small) (mem : pos ∈ Icc lo hi) :
    deriv (fun x => velocity curve speed eps bias entry clock x) pos =
      -(feedback curve speed bias pos / eps) -
        ((entry - clock - curve pos) / eps) * (deriv speed pos / (speed pos - bias) ^ 2) := by
  have hsp : speed pos - bias ≠ 0 := (box.speed_pos tiny mem).ne'
  have hc : HasDerivAt (fun x => entry - clock - curve x) (-deriv curve pos) pos :=
    (box.toStrip.diff pos).hasDerivAt.const_sub (entry - clock)
  have hs : HasDerivAt (fun x => eps * (speed x - bias)) (eps * deriv speed pos) pos :=
    (((contDiff_infty_iff_deriv.mp box.regular).1 pos).hasDerivAt.sub_const bias).const_mul eps
  have hq := (hc.fun_div hs (mul_ne_zero hpos.ne' hsp)).deriv
  change deriv (fun x => (entry - clock - curve x) / (eps * (speed x - bias))) pos = _
  rw [hq]
  unfold feedback
  field_simp

theorem Box.velocity_contracting (box : Box curve speed lo hi small large) (hpos : 0 < eps)
    (tiny : |bias| ≤ small) (mem : pos ∈ Icc lo hi)
    (hgap : |curve pos - (entry - clock)| ≤ gapMargin small large) :
    deriv (fun x => velocity curve speed eps bias entry clock x) pos ≤
      -(3 / 4 * (decay small large / eps)) := by
  rw [velocity_deriv_pos box hpos tiny mem]
  have hfb := box.feedback_lower tiny mem
  have hsp := (box.rates bias tiny pos mem).1
  have hsp_pos := box.speed_pos tiny mem
  have hch := box.changes pos mem
  have hnum : |entry - clock - curve pos| ≤ gapMargin small large := by rwa [abs_sub_comm]
  have hpert : |((entry - clock - curve pos) / eps) * (deriv speed pos / (speed pos - bias) ^ 2)| ≤
      1 / 4 * (decay small large / eps) := by
    rw [abs_mul, abs_div, abs_of_pos hpos, abs_div, abs_of_pos (sq_pos_of_pos hsp_pos)]
    have h1 : |deriv speed pos| / (speed pos - bias) ^ 2 ≤ large / small ^ 2 :=
      div_le_div₀ box.large_pos.le hch (sq_pos_of_pos box.positive)
        (pow_le_pow_left₀ box.positive.le hsp 2)
    calc |entry - clock - curve pos| / eps * (|deriv speed pos| / (speed pos - bias) ^ 2)
        ≤ (gapMargin small large / eps) * (large / small ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum hpos.le) h1 (by positivity)
            (div_nonneg box.gapMargin_pos.le hpos.le)
      _ = 1 / 4 * (decay small large / eps) := by
          unfold gapMargin decay
          have := box.positive.ne'; have := box.large_pos.ne'
          field_simp
  linarith [div_le_div_of_nonneg_right hfb hpos.le, (abs_le.mp hpert).1]

/-! ### `SmoothAt` for `Driven.endpoint` and `Jump.Channel.chart` -/

theorem driven_endpoint_smoothAt {Param Input State : Type}
    [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
    [NormedAddCommGroup Input] [NormedSpace ℝ Input] [CompleteSpace Input]
    [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
    {field : Param × Input × State → State} {tube : Set (Param × Input × State)}
    {data : Driven.Data Param Input State} {path : ℝ → State}
    (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ field tube)
    (curve : Driven.Curve field tube data path) :
    ∃ terminal : Driven.Data Param Input State → State,
      terminal data = path 1 ∧ SmoothAt terminal data ∧
      ∀ᶠ other in 𝓝 data, ∃ candidate, Driven.Curve field tube other candidate ∧ terminal other = candidate 1 := by
  obtain ⟨reference, solves, agrees⟩ := curve.integrates smooth
  obtain ⟨regularity, invertible⟩ := Driven.regular opened smooth solves.1
  have pos : (∞ : ℕ∞ω) ≠ 0 := by simp
  let solution := regularity.implicitFunction pos invertible
  let last : Driven.Window := ⟨1, zero_le_one, le_rfl⟩
  have hsol_eq : solution data = reference := regularity.implicitFunction_apply_self pos invertible
  have hsol_cd : ContDiffAt ℝ ∞ solution data := regularity.contDiffAt_implicitFunction pos invertible
  have htends : Tendsto (fun other => (other, solution other)) (𝓝 data) (𝓝 (data, reference)) := by
    rw [← hsol_eq]; exact tendsto_id.prodMk_nhds hsol_cd.continuousAt
  have hnear_tube := htends.eventually (Driven.in_tube (pair := (data, reference)) opened solves.1)
  have hnear_res := regularity.eventually_apply_implicitFunction pos invertible
  have hzero : Driven.residual field (data, reference) = 0 :=
    (Driven.residual_zero smooth solves.1).mpr solves
  have hnear_iff := regularity.eventually_apply_eq_iff_implicitFunction pos invertible
  have hsm : SmoothAt solution data := by
    filter_upwards [hnear_tube, hnear_res, htends.eventually hnear_iff.eventually_nhds] with other htube hres hiff
    have hres_other : Driven.residual field (other, solution other) = 0 := hres.trans hzero
    obtain ⟨reg_o, inv_o⟩ := Driven.regular opened smooth htube
    have hcd_o : ContDiffAt ℝ ∞ (reg_o.implicitFunction pos inv_o) other :=
      reg_o.contDiffAt_implicitFunction pos inv_o
    have ht_o : Tendsto (fun x => (x, reg_o.implicitFunction pos inv_o x)) (𝓝 other)
        (𝓝 (other, solution other)) := by
      have hself : reg_o.implicitFunction pos inv_o other = solution other :=
        reg_o.implicitFunction_apply_self pos inv_o
      have hct : Tendsto (reg_o.implicitFunction pos inv_o) (𝓝 other) (𝓝 (solution other)) := by
        have ht := hcd_o.continuousAt.tendsto
        rwa [hself] at ht
      exact tendsto_id.prodMk_nhds hct
    have hsol_o : reg_o.implicitFunction pos inv_o =ᶠ[𝓝 other] solution := by
      filter_upwards [reg_o.eventually_apply_implicitFunction pos inv_o,
        ht_o.eventually hiff] with x hx hiffx
      exact (hiffx.mp (hx.trans (hres_other.trans hzero.symm))).symm
    exact hcd_o.congr_of_eventuallyEq hsol_o.symm
  refine ⟨fun other => solution other last, ?_, ?_, ?_⟩
  · change solution data last = path 1; rw [hsol_eq]; exact agrees last
  · exact hsm.mono fun other ho => (I41.evalCLM (E := State) last).contDiff.contDiffAt.comp other ho
  · filter_upwards [hnear_tube, hnear_res] with other htube hres
    have hint := (Driven.residual_zero smooth htube).mp (hres.trans hzero)
    obtain ⟨candidate, differential, same⟩ := hint.differentiates smooth
    exact ⟨candidate, differential, same last⟩

theorem jump_higher {fast slow : ℝ → ℝ} {fold height lower upper start stop : ℝ}
    (channel : Jump.Channel fast slow height start stop)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ r > 0, ∃ C > 0, ∃ solve : Jump.Params → Plane,
      solve (0, height, 0) = (height, 0) ∧
      SmoothAt solve (0, height, 0) ∧
      (∀ᶠ params in 𝓝 ((0, height, 0) : Jump.Params), Jump.Segment channel params (solve params)) ∧
      ∀ params : Jump.Params, ‖params - (0, height, 0)‖ ≤ r →
        SmoothAt (fun q : Plane => (solve (params.1, q)).1) params.2 ∧
        SmoothAt (fun q : Plane => (solve (params.1, q)).2) params.2 ∧
        ∀ vs : List Plane, vs.length ≤ 3 →
          |dirDeriv vs (fun q : Plane => (solve (params.1, q)).1) params.2| ≤ C * prodNorm vs ∧
          |dirDeriv vs (fun q : Plane => (solve (params.1, q)).2) params.2| ≤ C * prodNorm vs := by
  obtain ⟨terminal, center, smooth, nearby⟩ := driven_endpoint_smoothAt
    (channel.tube_open shape) (channel.smooth shape control) channel.reference
  let solve := terminal ∘ Jump.init start stop
  have hlift : ContDiff ℝ ∞ (Jump.init start stop) := by unfold Jump.init; fun_prop
  have hsm : SmoothAt solve (0, height, 0) :=
    smooth.comp (f := Jump.init start stop) (SmoothAt.of_contDiff hlift)
  have hsm1 : SmoothAt (fun p : Jump.Params => (solve p).1) (0, height, 0) := hsm.mono fun _ h => h.fst
  have hsm2 : SmoothAt (fun p : Jump.Params => (solve p).2) (0, height, 0) := hsm.mono fun _ h => h.snd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hsm1.eventually.and hsm2.eventually)
  let r₀ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hcpt : IsCompact (closedBall ((0, height, 0) : Jump.Params) r₀) := isCompact_closedBall _ _
  have hmem_ball (p : Jump.Params) (hp : p ∈ closedBall ((0, height, 0) : Jump.Params) r₀) :
      dist p (0, height, 0) < r :=
    (mem_closedBall.mp hp).trans_lt (half_lt_self hr)
  obtain ⟨M₁, _, hM₁⟩ := smooth_compact_dirDeriv_bound hcpt (fun p hp => (hball (hmem_ball p hp)).1) 3
  obtain ⟨M₂, _, hM₂⟩ := smooth_compact_dirDeriv_bound hcpt (fun p hp => (hball (hmem_ball p hp)).2) 3
  let C := max (max M₁ M₂) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨r₀, hr₀, C, hC_pos, solve, center, hsm, ?_, ?_⟩
  · filter_upwards [hlift.continuous.continuousAt.tendsto.eventually nearby] with params valid
    obtain ⟨curve, sol, eq⟩ := valid
    change Jump.Segment channel params (terminal (Jump.init start stop params))
    rw [eq]; exact Jump.Channel.translate sol
  · intro params hp
    have hmem : params ∈ closedBall ((0, height, 0) : Jump.Params) r₀ := by
      rwa [mem_closedBall, dist_eq_norm]
    have hs1 : SmoothAt (fun q : Plane => (solve (params.1, q)).1) params.2 :=
      (hball (hmem_ball params hmem)).1.comp (f := fun q : Plane => (params.1, q))
        ((SmoothAt.const params.1 params.2).prodMk (SmoothAt.of_contDiff contDiff_id))
    have hs2 : SmoothAt (fun q : Plane => (solve (params.1, q)).2) params.2 :=
      (hball (hmem_ball params hmem)).2.comp (f := fun q : Plane => (params.1, q))
        ((SmoothAt.const params.1 params.2).prodMk (SmoothAt.of_contDiff contDiff_id))
    refine ⟨hs1, hs2, fun vs hvs => ?_⟩
    have hpush (f : Jump.Params → ℝ) (xs : List Plane) (p : Jump.Params) (hf : SmoothAt f p) :
        dirDeriv xs (fun q : Plane => f (p.1, q)) p.2 =
        dirDeriv (xs.map (fun v => ((0 : ℝ), v))) f p := by
      induction xs generalizing p with
      | nil => rfl
      | cons v xs ih =>
        have hn : dirDeriv xs (fun q' : Plane => f (p.1, q')) =ᶠ[𝓝 p.2]
            fun q => dirDeriv (xs.map (fun w => ((0 : ℝ), w))) f (p.1, q) :=
          ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hf.eventually).mono fun q hq =>
            ih (p.1, q) hq
        change fderiv ℝ (dirDeriv xs (fun q' : Plane => f (p.1, q'))) p.2 v =
          fderiv ℝ (dirDeriv (xs.map (fun w => ((0 : ℝ), w))) f) p (0, v)
        rw [hn.fderiv_eq]
        have hfd : HasFDerivAt (fun q : Plane => (p.1, q))
            ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have h := ((dirDeriv_smooth (vs := xs.map (fun w => ((0 : ℝ), w))) hf).self.differentiableAt
          (by simp)).hasFDerivAt.comp p.2 hfd
        simpa [Function.comp_def] using congrArg (fun L => L v) h.fderiv
    have hpn (xs : List Plane) : prodNorm (xs.map (fun v => ((0 : ℝ), v))) = prodNorm xs := by
      induction xs with
      | nil => rfl
      | cons v xs ih => simp [prodNorm_cons, Prod.norm_def, ih]
    constructor
    · rw [hpush _ vs params (hball (hmem_ball params hmem)).1, ← hpn vs]
      exact (hM₁ params hmem _ (by simp; exact hvs)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (by rw [hpn]; exact prodNorm_nonneg vs))
    · rw [hpush _ vs params (hball (hmem_ball params hmem)).2, ← hpn vs]
      exact (hM₂ params hmem _ (by simp; exact hvs)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (by rw [hpn]; exact prodNorm_nonneg vs))

end LongestPeriod.Branch

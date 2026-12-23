module

public import Canard.DirDeriv

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Higher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem evalPartial_eq_dirDeriv {F : E × ℝ → ℝ} {p : E} {z : ℝ} {α : List E} {β : ℕ}
    (hF : SmoothAt F (p, z)) :
    evalPartial F α β p z = dirDeriv (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) F (p, z) := by
  have hlift (v : E) (f : E × ℝ → ℝ) (hf : SmoothAt f (p, z)) :
      fderiv ℝ (fun q => f (q, z)) p v = fderiv ℝ f (p, z) (v, 0) :=
    fderiv_fst_eq hf.self
  have hα : ∀ (γ : List E) (q : E) (w : ℝ) (g : E × ℝ → ℝ), SmoothAt g (q, w) →
      dirDeriv γ (fun x => g (x, w)) q = dirDeriv (γ.map (fun v => (v, (0 : ℝ)))) g (q, w) := by
    intro γ
    induction γ with
    | nil => intro _ _ _ _; rfl
    | cons v γ ih =>
      intro q w g hg
      have hq_near : ∀ᶠ x in 𝓝 q, SmoothAt g (x, w) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hg.eventually
      have h1 : dirDeriv γ (fun x => g (x, w)) =ᶠ[𝓝 q]
          fun x => dirDeriv (γ.map (fun u => (u, (0 : ℝ)))) g (x, w) :=
        hq_near.mono fun x hx => ih x w g hx
      change fderiv ℝ (dirDeriv γ (fun x => g (x, w))) q v =
        fderiv ℝ (dirDeriv (γ.map (fun u => (u, (0 : ℝ)))) g) (q, w) (v, 0)
      rw [h1.fderiv_eq]
      exact fderiv_fst_eq (dirDeriv_smooth (vs := γ.map (fun u => (u, (0 : ℝ)))) hg).self
  have hβ : ∀ (k : ℕ) (q : E) (w : ℝ), SmoothAt F (q, w) →
      iteratedDeriv k (fun s => F (q, s)) w = dirDeriv (List.replicate k ((0 : E), (1 : ℝ))) F (q, w) := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro q w hq
      have hw_near : ∀ᶠ s in 𝓝 w, SmoothAt F (q, s) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hq.eventually
      have h1 : iteratedDeriv k (fun s => F (q, s)) =ᶠ[𝓝 w]
          fun s => dirDeriv (List.replicate k ((0 : E), (1 : ℝ))) F (q, s) :=
        hw_near.mono fun s hs => ih q s hs
      rw [iteratedDeriv_succ, h1.deriv_eq]
      exact deriv_snd_eq (dirDeriv_smooth (vs := List.replicate k ((0 : E), (1 : ℝ))) hq).self
  have hnear : ∀ᶠ q in 𝓝 p, iteratedDeriv β (fun s => F (q, s)) z =
      dirDeriv (List.replicate β ((0 : E), (1 : ℝ))) F (q, z) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hF.eventually).mono fun q hq => hβ β q z hq
  rw [evalPartial, (dirDeriv_congr hnear).eq_of_nhds,
    hα α p z (dirDeriv (List.replicate β ((0 : E), (1 : ℝ))) F) (dirDeriv_smooth hF)]
  have happ : ∀ (xs ys : List (E × ℝ)) (f : E × ℝ → ℝ),
      dirDeriv xs (dirDeriv ys f) = dirDeriv (xs ++ ys) f := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro ys f; funext q
      change fderiv ℝ (dirDeriv xs (dirDeriv ys f)) q x = fderiv ℝ (dirDeriv (xs ++ ys) f) q x
      rw [ih ys f]
  exact congrFun (happ _ _ F) (p, z)

omit [NormedSpace ℝ E] in
theorem prodNorm_lift_zero (α : List E) (β : ℕ) :
    prodNorm (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) = prodNorm α := by
  rw [prodNorm_append]
  have h1 : prodNorm (α.map (fun v => (v, (0 : ℝ)))) = prodNorm α := by
    induction α with
    | nil => rfl
    | cons v α ih => simp [prodNorm_cons, Prod.norm_def, ih]
  have h2 : prodNorm (List.replicate β ((0 : E), (1 : ℝ))) = 1 := by
    induction β with
    | zero => rfl
    | succ β ih => simp [List.replicate_succ, prodNorm_cons, Prod.norm_def, ih]
  rw [h1, h2, mul_one]

omit [NormedSpace ℝ E] in
theorem hasDamped_lift {damped : E → Prop} {α : List E} {β : ℕ} (hd : hasDamped damped α) :
    hasDamped (fun v : E × ℝ => damped v.1)
      (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))) := by
  obtain ⟨v, hv, hvd⟩ := hd
  exact ⟨(v, 0), List.mem_append_left _ (List.mem_map_of_mem hv), hvd⟩

def implicitConst (μ M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (implicitConst μ M k)
      ((lowerCount (k + 1) : ℝ) * M * (1 + implicitConst μ M k) ^ (k + 1) / μ)

theorem implicitConst_nonneg {μ M : ℝ} (K : ℕ) : 0 ≤ implicitConst μ M K := by
  induction K with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left ..)

theorem implicit_general_bound_explicit {F : E × ℝ → ℝ} {g : E → ℝ} {p : E} {c μ M : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M)
    (hFy : μ ≤ |dirDeriv [(0, 1)] F (p, g p)|)
    (hbF : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs F (p, g p)| ≤ M * prodNorm vs) :
    ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs g p| ≤ implicitConst μ M K * prodNorm vs := by
  induction K with
  | zero => intro _ h1 h2; omega
  | succ k ih =>
    have hprev := ih (fun vs h1 h2 => hbF vs h1 (Nat.le_succ_of_le h2))
    have hCk : 0 ≤ implicitConst μ M k := implicitConst_nonneg k
    intro vs h1 h2
    rcases lt_or_eq_of_le h2 with hlt | heql
    · exact (hprev vs h1 (Nat.lt_succ_iff.mp hlt)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (prodNorm_nonneg vs))
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hzero : dirDeriv vs (fun q => F (q, g q)) p = 0 := by
        rw [(dirDeriv_congr heq).eq_of_nhds, dirDeriv_const c p hne]
      have hdy : deriv (fun w => F (p, w)) (g p) = dirDeriv [(0, 1)] F (p, g p) := by
        rw [dirDeriv, deriv_snd_eq hF.self]; rfl
      have hrel : |dirDeriv [(0, 1)] F (p, g p)| * |dirDeriv vs g p| = |lowerComp F vs g p| := by
        rw [← abs_mul, lowerComp, hzero, hdy, zero_sub, abs_neg]
      have hlc := lowerComp_bound (M := M) (Y := implicitConst μ M k) hF hg hne hM hCk
        (fun α β ha hb => by
          rw [evalPartial_eq_dirDeriv hF, ← prodNorm_lift_zero α β]
          have hlen : (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))).length =
              α.length + β := by simp
          exact hbF _ (by rw [hlen]; omega) (by rw [hlen]; omega))
        (fun us ha hb => hprev us ha (by omega))
      rw [heql] at hlc
      have hdiv : |dirDeriv vs g p| ≤ (lowerCount (k + 1) : ℝ) * M * (1 + implicitConst μ M k) ^ (k + 1) / μ * prodNorm vs := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
        exact (mul_le_mul_of_nonneg_right hFy (abs_nonneg _)).trans (hrel.symm ▸ hlc)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (prodNorm_nonneg vs))

theorem implicit_general_bound {F : E × ℝ → ℝ} {g : E → ℝ} {p : E} {c μ M : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M)
    (hFy : μ ≤ |dirDeriv [(0, 1)] F (p, g p)|)
    (hbF : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs F (p, g p)| ≤ M * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs g p| ≤ C * prodNorm vs :=
  ⟨implicitConst μ M K, implicitConst_nonneg K,
    implicit_general_bound_explicit hF hg heq hμ hM hFy hbF⟩

def implicitDampedConst (μ M Y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (implicitDampedConst μ M Y k)
      ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) * (1 + M * implicitDampedConst μ M Y k) / μ)

theorem implicitDampedConst_nonneg {μ M Y : ℝ} (K : ℕ) : 0 ≤ implicitDampedConst μ M Y K := by
  induction K with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left ..)

theorem implicit_damped_bound_explicit {damped : E → Prop} {F : E × ℝ → ℝ} {g : E → ℝ} {p : E}
    {c μ M Y M_exp : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hMe : 0 ≤ M_exp)
    (hFy : μ ≤ |dirDeriv [(0, 1)] F (p, g p)|)
    (hbF : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs F (p, g p)| ≤ M * prodNorm vs)
    (hbFe : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      hasDamped (fun v : E × ℝ => damped v.1) vs →
      |dirDeriv vs F (p, g p)| ≤ M_exp * prodNorm vs)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us g p| ≤ Y * prodNorm us) :
    ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs g p| ≤ implicitDampedConst μ M Y K * M_exp * prodNorm vs := by
  induction K with
  | zero => intro _ h1 h2 _; omega
  | succ k ih =>
    have hprev := ih
      (fun vs h1 h2 => hbF vs h1 (Nat.le_succ_of_le h2))
      (fun vs h1 h2 hd => hbFe vs h1 (Nat.le_succ_of_le h2) hd)
      (fun us h1 h2 => hbg us h1 (Nat.lt_succ_of_lt h2))
    have hCk : 0 ≤ implicitDampedConst μ M Y k := implicitDampedConst_nonneg k
    intro vs h1 h2 hd
    rcases lt_or_eq_of_le h2 with hlt | heql
    · exact (hprev vs h1 (Nat.lt_succ_iff.mp hlt) hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hMe) (prodNorm_nonneg vs))
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hzero : dirDeriv vs (fun q => F (q, g q)) p = 0 := by
        rw [(dirDeriv_congr heq).eq_of_nhds, dirDeriv_const c p hne]
      have hdy : deriv (fun w => F (p, w)) (g p) = dirDeriv [(0, 1)] F (p, g p) := by
        rw [dirDeriv, deriv_snd_eq hF.self]; rfl
      have hrel : |dirDeriv [(0, 1)] F (p, g p)| * |dirDeriv vs g p| = |lowerComp F vs g p| := by
        rw [← abs_mul, lowerComp, hzero, hdy, zero_sub, abs_neg]
      have hlc := lowerComp_tagged_bound (damped := damped) (M := M) (Y := Y) (M_exp := M_exp)
        (Y_exp := implicitDampedConst μ M Y k * M_exp)
        hF hg hne hd hM hY hMe (mul_nonneg hCk hMe)
        (fun α β ha hb => by
          rw [evalPartial_eq_dirDeriv hF, ← prodNorm_lift_zero α β]
          have hlen : (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))).length =
              α.length + β := by simp
          exact hbF _ (by rw [hlen]; omega) (by rw [hlen]; omega))
        (fun α β ha hb hda => by
          rw [evalPartial_eq_dirDeriv hF, ← prodNorm_lift_zero α β]
          have hlen : (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))).length =
              α.length + β := by simp
          exact hbFe _ (by rw [hlen]; omega) (by rw [hlen]; omega) (hasDamped_lift hda))
        (fun us ha hb => hbg us ha (by omega))
        (fun us ha hb hdu => hprev us ha (by omega) hdu)
      rw [heql] at hlc
      have hlc' : |lowerComp F vs g p| ≤
          ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) * (1 + M * implicitDampedConst μ M Y k) * M_exp) * prodNorm vs :=
        hlc.trans_eq (by ring)
      have hdiv : |dirDeriv vs g p| ≤
          ((lowerCount (k + 1) : ℝ) * (1 + Y) ^ (k + 1) * (1 + M * implicitDampedConst μ M Y k) / μ) * M_exp * prodNorm vs := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hμ]
        exact (mul_le_mul_of_nonneg_right hFy (abs_nonneg _)).trans (hrel.symm ▸ hlc' |>.trans_eq (by ring))
      exact hdiv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hMe) (prodNorm_nonneg vs))

theorem implicit_damped_bound {damped : E → Prop} {F : E × ℝ → ℝ} {g : E → ℝ} {p : E}
    {c μ M Y M_exp : ℝ} {K : ℕ}
    (hF : SmoothAt F (p, g p)) (hg : SmoothAt g p)
    (heq : ∀ᶠ q in 𝓝 p, F (q, g q) = c)
    (hμ : 0 < μ) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hMe : 0 ≤ M_exp)
    (hFy : μ ≤ |dirDeriv [(0, 1)] F (p, g p)|)
    (hbF : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs F (p, g p)| ≤ M * prodNorm vs)
    (hbFe : ∀ vs : List (E × ℝ), 1 ≤ vs.length → vs.length ≤ K →
      hasDamped (fun v : E × ℝ => damped v.1) vs →
      |dirDeriv vs F (p, g p)| ≤ M_exp * prodNorm vs)
    (hbg : ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us g p| ≤ Y * prodNorm us) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs g p| ≤ C * M_exp * prodNorm vs :=
  ⟨implicitDampedConst μ M Y K, implicitDampedConst_nonneg K,
    implicit_damped_bound_explicit hF hg heq hμ hM hY hMe hFy hbF hbFe hbg⟩

/-! ### Exact link between `dirDeriv`, `evalPartial`, and `iteratedFDeriv`, and compact bounds -/

theorem dirDeriv_eq_iteratedFDeriv {f : E → ℝ} {p : E} {vs : List E} (hf : SmoothAt f p) :
    dirDeriv vs f p = iteratedFDeriv ℝ vs.length f p (fun i => vs.get i) := by
  induction vs generalizing p with
  | nil => simp [dirDeriv, iteratedFDeriv_zero_apply]
  | cons v vs ih =>
    have heq : dirDeriv vs f =ᶠ[𝓝 p] fun q => iteratedFDeriv ℝ vs.length f q (fun i => vs.get i) :=
      hf.eventually.mono fun q hq => ih hq
    change fderiv ℝ (dirDeriv vs f) p v =
      iteratedFDeriv ℝ (vs.length + 1) f p (fun i => (v :: vs).get i)
    rw [heq.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ vs.length f) p :=
      (hf.self.iteratedFDeriv_right (m := 1) (i := vs.length) (by simp)).differentiableAt one_ne_zero
    let heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin vs.length => E) ℝ (fun i => vs.get i))
    have hfd : fderiv ℝ (fun q => iteratedFDeriv ℝ vs.length f q (fun i => vs.get i)) p v =
        (fderiv ℝ (iteratedFDeriv ℝ vs.length f) p v) (fun i => vs.get i) := by
      have h := (heval.hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
      have := congrArg (fun L => L v) h
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.apply_apply, heval] using this
    rw [hfd, iteratedFDeriv_succ_apply_left]
    rfl

theorem dirDeriv_abs_le_iteratedFDeriv {f : E → ℝ} {p : E} {vs : List E} (hf : SmoothAt f p) :
    |dirDeriv vs f p| ≤ ‖iteratedFDeriv ℝ vs.length f p‖ * prodNorm vs := by
  rw [dirDeriv_eq_iteratedFDeriv hf]
  calc |iteratedFDeriv ℝ vs.length f p (fun i => vs.get i)|
      = ‖iteratedFDeriv ℝ vs.length f p (fun i => vs.get i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ vs.length f p‖ * ∏ i : Fin vs.length, ‖vs.get i‖ :=
        (iteratedFDeriv ℝ vs.length f p).le_opNorm _
    _ = ‖iteratedFDeriv ℝ vs.length f p‖ * prodNorm vs := by
        congr 1
        induction vs with
        | nil => simp [prodNorm]
        | cons v vs ih =>
          change (∏ i : Fin (vs.length + 1), ‖(v :: vs).get i‖) = prodNorm (v :: vs)
          rw [Fin.prod_univ_succ, prodNorm_cons]
          exact congrArg (‖v‖ * ·) ih

theorem evalPartial_abs_le_iteratedFDeriv {F : E × ℝ → ℝ} {p : E} {z : ℝ} {α : List E} {β : ℕ}
    (hF : SmoothAt F (p, z)) :
    |evalPartial F α β p z| ≤ ‖iteratedFDeriv ℝ (α.length + β) F (p, z)‖ * prodNorm α := by
  rw [evalPartial_eq_dirDeriv hF]
  have h := dirDeriv_abs_le_iteratedFDeriv (vs := α.map (fun v => (v, (0 : ℝ))) ++
    List.replicate β ((0 : E), (1 : ℝ))) hF
  rw [prodNorm_lift_zero] at h
  have hlen : (α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))).length =
      α.length + β := by simp
  rwa [hlen] at h

theorem smooth_compact_dirDeriv_bound {f : E → ℝ} {S : Set E}
    (hS : IsCompact S) (hf : ∀ x ∈ S, SmoothAt f x) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ vs : List E, vs.length ≤ K →
      |dirDeriv vs f x| ≤ M * prodNorm vs := by
  have hbk (k : ℕ) : ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ Mk := by
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ k f x) S := fun x hx =>
      ((hf x hx).self.continuousAt_iteratedFDeriv (by simp : (k : WithTop ℕ∞) ≤ ∞)).continuousWithinAt
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right .., fun x hx => (hB x hx).trans (le_max_left ..)⟩
  choose Mk hMk_nn hMk using hbk
  let M := (Finset.range (K + 1)).sup' ⟨0, by simp⟩ Mk
  have hM_nn : 0 ≤ M := (hMk_nn 0).trans (Finset.le_sup' (f := Mk) (by simp))
  refine ⟨M, hM_nn, fun x hx vs hlen => ?_⟩
  have h1 := dirDeriv_abs_le_iteratedFDeriv (vs := vs) (hf x hx)
  have h2 : ‖iteratedFDeriv ℝ vs.length f x‖ ≤ M :=
    (hMk vs.length x hx).trans (Finset.le_sup' (f := Mk) (Finset.mem_range.mpr (by omega)))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (prodNorm_nonneg vs))

theorem smooth_compact_evalPartial_bound {F : E × ℝ → ℝ} {S : Set (E × ℝ)}
    (hS : IsCompact S) (hF : ∀ q ∈ S, SmoothAt F q) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p z, (p, z) ∈ S → ∀ α : List E, ∀ β : ℕ, α.length + β ≤ K →
      |evalPartial F α β p z| ≤ M * prodNorm α := by
  obtain ⟨M, hM_nn, hM⟩ := smooth_compact_dirDeriv_bound hS hF K
  refine ⟨M, hM_nn, fun p z hpz α β hlen => ?_⟩
  rw [evalPartial_eq_dirDeriv (hF (p, z) hpz), ← prodNorm_lift_zero α β]
  exact hM (p, z) hpz _ (by simp; omega)

end LongestPeriod.Higher
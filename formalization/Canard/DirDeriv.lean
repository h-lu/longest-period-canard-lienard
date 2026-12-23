module

public import Canard.FoldCurvature
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Higher

def SmoothAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (p : X) : Prop :=
  ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SmoothAt.self {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {p : X} (h : SmoothAt f p) :
    ContDiffAt ℝ ∞ f p := h.self_of_nhds

theorem SmoothAt.eventually {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {p : X} (h : SmoothAt f p) :
    ∀ᶠ q in 𝓝 p, SmoothAt f q := h.eventually_nhds

theorem SmoothAt.of_contDiffOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {U : Set X} {p : X}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hp : p ∈ U) : SmoothAt f p :=
  (hU.eventually_mem hp).mono fun _ hq => hf.contDiffAt (hU.mem_nhds hq)

theorem SmoothAt.of_contDiff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {p : X} (hf : ContDiff ℝ ∞ f) :
    SmoothAt f p := .of_forall fun _ => hf.contDiffAt

theorem SmoothAt.const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : Y) (p : X) : SmoothAt (fun _ => c) p :=
  .of_forall fun _ => contDiffAt_const

theorem SmoothAt.add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {p : X}
    (hf : SmoothAt f p) (hg : SmoothAt g p) : SmoothAt (fun q => f q + g q) p :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem SmoothAt.sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {p : X}
    (hf : SmoothAt f p) (hg : SmoothAt g p) : SmoothAt (fun q => f q - g q) p :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem SmoothAt.mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} {p : X}
    (hf : SmoothAt f p) (hg : SmoothAt g p) : SmoothAt (fun q => f q * g q) p :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem SmoothAt.comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {f : X → Y} {p : X} (hg : SmoothAt g (f p)) (hf : SmoothAt f p) :
    SmoothAt (fun q => g (f q)) p :=
  (hf.and (hf.self.continuousAt.tendsto.eventually hg)).mono fun _ h => h.2.comp _ h.1

theorem SmoothAt.prodMk {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : X → Z} {p : X} (hf : SmoothAt f p) (hg : SmoothAt g p) :
    SmoothAt (fun q => (f q, g q)) p :=
  (hf.and hg).mono fun _ h => h.1.prodMk h.2

theorem SmoothAt.fderiv_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {p : X} (v : X) (hf : SmoothAt f p) :
    SmoothAt (fun q => fderiv ℝ f q v) p :=
  hf.mono fun _ h => (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem SmoothAt.congr {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {p : X}
    (hf : SmoothAt f p) (heq : f =ᶠ[𝓝 p] g) : SmoothAt g p :=
  (hf.and heq.eventuallyEq_nhds).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm

def dirDeriv : List E → (E → ℝ) → E → ℝ
  | [], f, p => f p
  | v :: vs, f, p => fderiv ℝ (dirDeriv vs f) p v

def prodNorm (vs : List E) : ℝ := (vs.map norm).prod

def hasDamped (damped : E → Prop) (vs : List E) : Prop := ∃ v ∈ vs, damped v

omit [NormedSpace ℝ E] in
theorem prodNorm_nonneg (vs : List E) : 0 ≤ prodNorm vs := by
  induction vs with
  | nil => simp [prodNorm]
  | cons v vs ih => simp [prodNorm]; exact mul_nonneg (norm_nonneg v) ih

omit [NormedSpace ℝ E] in
@[simp] theorem prodNorm_nil : prodNorm ([] : List E) = 1 := rfl
omit [NormedSpace ℝ E] in
@[simp] theorem prodNorm_cons (v : E) (vs : List E) : prodNorm (v :: vs) = ‖v‖ * prodNorm vs := rfl
omit [NormedSpace ℝ E] in
@[simp] theorem prodNorm_append (as bs : List E) : prodNorm (as ++ bs) = prodNorm as * prodNorm bs := by
  simp [prodNorm]

theorem dirDeriv_smooth {vs : List E} {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    SmoothAt (dirDeriv vs f) p := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ih.fderiv_apply v

theorem dirDeriv_congr {vs : List E} {f g : E → ℝ} {p : E} (h : f =ᶠ[𝓝 p] g) :
    dirDeriv vs f =ᶠ[𝓝 p] dirDeriv vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    filter_upwards [ih.eventuallyEq_nhds] with q hq
    change fderiv ℝ (dirDeriv vs f) q v = fderiv ℝ (dirDeriv vs g) q v
    rw [hq.fderiv_eq]

theorem dirDeriv_const {vs : List E} (c : ℝ) (p : E) (hne : vs ≠ []) :
    dirDeriv vs (fun _ => c) p = 0 := by
  induction vs generalizing p with
  | nil => exact (hne rfl).elim
  | cons v vs ih =>
    cases vs with
    | nil =>
      change fderiv ℝ (fun _ : E => c) p v = 0
      simp
    | cons w ws =>
      have heq : dirDeriv (w :: ws) (fun _ => c) = fun _ => (0 : ℝ) :=
        funext fun q => ih q (List.cons_ne_nil w ws)
      change fderiv ℝ (dirDeriv (w :: ws) (fun _ => c)) p v = 0
      rw [heq]; simp

theorem dirDeriv_add {vs : List E} {f g : E → ℝ} {p : E}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    dirDeriv vs (fun q => f q + g q) p = dirDeriv vs f p + dirDeriv vs g p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hsf := (dirDeriv_smooth (vs := vs) hf).self
    have hsg := (dirDeriv_smooth (vs := vs) hg).self
    have heq : dirDeriv vs (fun q => f q + g q) =ᶠ[𝓝 p] fun q => dirDeriv vs f q + dirDeriv vs g q :=
      (hf.eventually.and hg.eventually).mono fun _ h => ih h.1 h.2
    change fderiv ℝ (dirDeriv vs (fun q => f q + g q)) p v = _
    rw [heq.fderiv_eq]
    have hadd := ((hsf.differentiableAt (by simp)).hasFDerivAt.add
      (hsg.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (dirDeriv vs f + dirDeriv vs g) p v = _
    rw [hadd]; rfl

theorem dirDeriv_sub {vs : List E} {f g : E → ℝ} {p : E}
    (hf : SmoothAt f p) (hg : SmoothAt g p) :
    dirDeriv vs (fun q => f q - g q) p = dirDeriv vs f p - dirDeriv vs g p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hsf := (dirDeriv_smooth (vs := vs) hf).self
    have hsg := (dirDeriv_smooth (vs := vs) hg).self
    have heq : dirDeriv vs (fun q => f q - g q) =ᶠ[𝓝 p] fun q => dirDeriv vs f q - dirDeriv vs g q :=
      (hf.eventually.and hg.eventually).mono fun _ h => ih h.1 h.2
    change fderiv ℝ (dirDeriv vs (fun q => f q - g q)) p v = _
    rw [heq.fderiv_eq]
    have hsub := ((hsf.differentiableAt (by simp)).hasFDerivAt.sub
      (hsg.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (dirDeriv vs f - dirDeriv vs g) p v = _
    rw [hsub]; rfl

theorem dirDeriv_neg {vs : List E} {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    dirDeriv vs (fun q => -f q) p = -dirDeriv vs f p := by
  have h := dirDeriv_sub (vs := vs) (SmoothAt.const 0 p) hf
  by_cases hne : vs = []
  · subst hne; rfl
  · rw [dirDeriv_const 0 p hne, zero_sub] at h
    simpa only [zero_sub] using h

theorem dirDeriv_const_mul {vs : List E} (c : ℝ) {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    dirDeriv vs (fun q => c * f q) p = c * dirDeriv vs f p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hsf := (dirDeriv_smooth (vs := vs) hf).self
    have heq : dirDeriv vs (fun q => c * f q) =ᶠ[𝓝 p] fun q => c * dirDeriv vs f q :=
      hf.eventually.mono fun _ h => ih h
    change fderiv ℝ (dirDeriv vs (fun q => c * f q)) p v = _
    rw [heq.fderiv_eq]
    have hmul := ((hsf.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
    change fderiv ℝ (fun y => c * dirDeriv vs f y) p v = _
    rw [hmul]; simp [dirDeriv]

theorem dirDeriv_single {f : E → ℝ} {p v : E} (hf : ContDiffAt ℝ ∞ f p) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (dirDeriv [v] f p) 0 := by
  have hg : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using (hf.differentiableAt (by simp)).hasFDerivAt
  have hc := hf0.comp_hasDerivAt 0 hg
  simpa only [Function.comp_def, dirDeriv] using hc

theorem dirDeriv_slice_iteratedDeriv {f : E → ℝ} {p v : E} (k : ℕ) (hf : SmoothAt f p) :
    dirDeriv (List.replicate k v) f p = iteratedDeriv k (fun t : ℝ => f (p + t • v)) 0 := by
  induction k generalizing p with
  | zero => simp [dirDeriv]
  | succ k ih =>
    have hline : ContinuousAt (fun t : ℝ => p + t • v) 0 := by fun_prop
    have heq : (fun t : ℝ => dirDeriv (List.replicate k v) f (p + t • v)) =ᶠ[𝓝 0]
        iteratedDeriv k (fun s : ℝ => f (p + s • v)) := by
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, SmoothAt f (p + t • v) :=
        hline.tendsto.eventually (by simpa using hf.eventually)
      filter_upwards [hnear] with t ht
      rw [ih ht]
      have hshift : (fun s : ℝ => f (p + t • v + s • v)) = (fun s : ℝ => f (p + (s + t) • v)) := by
        funext s; congr 1; rw [add_smul]; abel
      rw [hshift, congrFun (iteratedDeriv_comp_add_const k (fun s => f (p + s • v)) t) 0, zero_add]
    rw [List.replicate_succ, iteratedDeriv_succ]
    have h1 : HasDerivAt (fun t : ℝ => dirDeriv (List.replicate k v) f (p + t • v))
        (fderiv ℝ (dirDeriv (List.replicate k v) f) p v) 0 := by
      simpa [dirDeriv] using dirDeriv_single (v := v) (dirDeriv_smooth (vs := List.replicate k v) hf).self
    exact (h1.congr_of_eventuallyEq heq.symm).deriv.symm

theorem dirDeriv_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (k : ℕ) (hf : SmoothAt f x) :
    dirDeriv (List.replicate k (1 : ℝ)) f x = iteratedDeriv k f x := by
  rw [dirDeriv_slice_iteratedDeriv k hf]
  have heq : (fun t : ℝ => f (x + t • (1 : ℝ))) = fun t => f (t + x) := by
    funext t; congr 1; simp [add_comm]
  rw [heq, congrFun (iteratedDeriv_comp_add_const k f x) 0, zero_add]

theorem dirDeriv_fst_iteratedDeriv {f : Plane → ℝ} {x y : ℝ} (k : ℕ) (hf : SmoothAt f (x, y)) :
    dirDeriv (List.replicate k ((1, 0) : Plane)) f (x, y) = iteratedDeriv k (fun u => f (u, y)) x := by
  rw [dirDeriv_slice_iteratedDeriv k hf]
  have heq : (fun t : ℝ => f ((x, y) + t • (1, 0))) = fun t => f (t + x, y) := by
    funext t; congr 1; ext <;> simp [add_comm]
  rw [heq, congrFun (iteratedDeriv_comp_add_const k (fun u => f (u, y)) x) 0, zero_add]

theorem dirDeriv_snd_iteratedDeriv {f : Plane → ℝ} {x y : ℝ} (k : ℕ) (hf : SmoothAt f (x, y)) :
    dirDeriv (List.replicate k ((0, 1) : Plane)) f (x, y) = iteratedDeriv k (fun u => f (x, u)) y := by
  rw [dirDeriv_slice_iteratedDeriv k hf]
  have heq : (fun t : ℝ => f ((x, y) + t • (0, 1))) = fun t => f (x, t + y) := by
    funext t; congr 1; ext <;> simp [add_comm]
  rw [heq, congrFun (iteratedDeriv_comp_add_const k (fun u => f (x, u)) y) 0, zero_add]

theorem fderiv_swap_dir {H : E × ℝ → ℝ} {p v : E} {z : ℝ} (hH : ContDiffAt ℝ ∞ H (p, z)) :
    fderiv ℝ (fun q => fderiv ℝ H (q, z) (0, 1)) p v =
      fderiv ℝ (fun w => fderiv ℝ H (p, w) (v, 0)) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) (p, z) :=
    (hH.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun x : E => (x, z)) ((ContinuousLinearMap.id ℝ E).prod 0) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const z p)
  have h1 := ((hd.hasFDerivAt.comp p hc).clm_apply
    (hasFDerivAt_const ((0 : E), (1 : ℝ)) p)).fderiv
  have hc2 : HasDerivAt (fun w : ℝ => (p, w)) ((0 : E), (1 : ℝ)) z :=
    (hasDerivAt_const z p).prodMk (hasDerivAt_id' z)
  have h2 := ((hd.hasFDerivAt.comp_hasDerivAt z hc2).clm_apply
    (hasDerivAt_const z ((v, (0 : ℝ)) : E × ℝ))).deriv
  have heq : fderiv ℝ (fun q => fderiv ℝ H (q, z) (0, 1)) p v =
      fderiv ℝ (fderiv ℝ H) (p, z) (v, 0) (0, 1) := by
    change fderiv ℝ (fun y => ((fderiv ℝ H ∘ fun x => (x, z)) y) (0, 1)) p v = _
    rw [h1]; simp
  have heq2 : deriv (fun w => fderiv ℝ H (p, w) (v, 0)) z =
      fderiv ℝ (fderiv ℝ H) (p, z) (0, 1) (v, 0) := by
    change deriv (fun y => ((fderiv ℝ H ∘ Prod.mk p) y) (v, 0)) z = _
    rw [h2]; simp
  rw [heq]
  change _ = deriv (fun w => fderiv ℝ H (p, w) (v, 0)) z
  rw [heq2]
  exact hH.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (v, 0) (0, 1)

theorem fderiv_fst_eq {H : E × ℝ → ℝ} {p v : E} {z : ℝ} (hH : ContDiffAt ℝ ∞ H (p, z)) :
    fderiv ℝ (fun q => H (q, z)) p v = fderiv ℝ H (p, z) (v, 0) := by
  have hc : HasFDerivAt (fun x : E => (x, z)) ((ContinuousLinearMap.id ℝ E).prod 0) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const z p)
  have h1 := ((hH.differentiableAt (by simp)).hasFDerivAt.comp p hc).fderiv
  change fderiv ℝ (H ∘ fun x => (x, z)) p v = _
  rw [h1]; simp

theorem deriv_snd_eq {H : E × ℝ → ℝ} {p : E} {z : ℝ} (hH : ContDiffAt ℝ ∞ H (p, z)) :
    deriv (fun w => H (p, w)) z = fderiv ℝ H (p, z) (0, 1) :=
  ((hH.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))).deriv

def evalPartial (G : E × ℝ → ℝ) (α : List E) (β : ℕ) (p : E) (z : ℝ) : ℝ :=
  dirDeriv α (fun q => iteratedDeriv β (fun w => G (q, w)) z) p

theorem evalPartial_smooth {G : E × ℝ → ℝ} {α : List E} {β : ℕ} {p : E} {z : ℝ}
    (hG : SmoothAt G (p, z)) :
    SmoothAt (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (p, z) := by
  induction β generalizing α with
  | zero =>
    induction α with
    | nil => simpa [evalPartial, dirDeriv] using hG
    | cons v α ih =>
      have heq : (fun qz : E × ℝ => evalPartial G (v :: α) 0 qz.1 qz.2) =ᶠ[𝓝 (p, z)]
          fun qz => fderiv ℝ (fun qz' : E × ℝ => evalPartial G α 0 qz'.1 qz'.2) qz (v, 0) :=
        ih.mono fun _ hqz => fderiv_fst_eq hqz
      exact (ih.fderiv_apply (v, 0)).congr heq.symm
  | succ β ihβ =>
    induction α with
    | nil =>
      have hprev := ihβ (α := [])
      have heq : (fun qz : E × ℝ => evalPartial G [] (β + 1) qz.1 qz.2) =ᶠ[𝓝 (p, z)]
          fun qz => fderiv ℝ (fun qz' : E × ℝ => evalPartial G [] β qz'.1 qz'.2) qz (0, 1) :=
        hprev.mono fun _ hqz => by
          simp only [evalPartial, dirDeriv, iteratedDeriv_succ]
          exact deriv_snd_eq hqz
      exact (hprev.fderiv_apply (0, 1)).congr heq.symm
    | cons v α ihα =>
      have heq : (fun qz : E × ℝ => evalPartial G (v :: α) (β + 1) qz.1 qz.2) =ᶠ[𝓝 (p, z)]
          fun qz => fderiv ℝ (fun qz' : E × ℝ => evalPartial G α (β + 1) qz'.1 qz'.2) qz (v, 0) :=
        ihα.mono fun _ hqz => fderiv_fst_eq hqz
      exact (ihα.fderiv_apply (v, 0)).congr heq.symm

theorem evalPartial_succ_eq_fderiv {G : E × ℝ → ℝ} {α : List E} {β : ℕ} {p : E} {z : ℝ}
    (hG : SmoothAt G (p, z)) :
    evalPartial G α (β + 1) p z =
      fderiv ℝ (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (p, z) (0, 1) := by
  induction α generalizing p z with
  | nil =>
    simp only [evalPartial, dirDeriv, iteratedDeriv_succ]
    exact deriv_snd_eq (evalPartial_smooth (α := []) (β := β) hG).self
  | cons v α ih =>
    have hH := (evalPartial_smooth (α := α) (β := β) hG).self
    have hstep1 : evalPartial G (v :: α) (β + 1) p z =
        fderiv ℝ (fun q => fderiv ℝ (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (q, z) (0, 1)) p v := by
      have hnear : ∀ᶠ q in 𝓝 p, SmoothAt G (q, z) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hG.eventually
      have heq : (fun q => evalPartial G α (β + 1) q z) =ᶠ[𝓝 p]
          fun q => fderiv ℝ (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (q, z) (0, 1) :=
        hnear.mono fun _ hq => ih hq
      change fderiv ℝ (fun q => evalPartial G α (β + 1) q z) p v = _
      rw [heq.fderiv_eq]
    rw [hstep1, fderiv_swap_dir hH]
    have hnear : ∀ᶠ w in 𝓝 z, SmoothAt G (p, w) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hG.eventually
    have hstep2 : (fun w => fderiv ℝ (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (p, w) (v, 0)) =ᶠ[𝓝 z]
        fun w => evalPartial G (v :: α) β p w :=
      hnear.mono fun _ hw => (fderiv_fst_eq (evalPartial_smooth (α := α) (β := β) hw).self).symm
    change deriv (fun w => fderiv ℝ (fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) (p, w) (v, 0)) z = _
    rw [hstep2.deriv_eq]
    exact deriv_snd_eq (evalPartial_smooth (α := v :: α) (β := β) hG).self

theorem evalPartial_comp_fderiv {G : E × ℝ → ℝ} {α : List E} {β : ℕ} {y : E → ℝ} {p v : E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) :
    fderiv ℝ (fun q => evalPartial G α β q (y q)) p v =
      evalPartial G (v :: α) β p (y p) + evalPartial G α (β + 1) p (y p) * dirDeriv [v] y p := by
  have hH := (evalPartial_smooth (α := α) (β := β) hG).self
  have hcomp := ((hH.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk (hy.self.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change fderiv ℝ ((fun qz : E × ℝ => evalPartial G α β qz.1 qz.2) ∘ fun x => (id x, y x)) p v = _
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : (v, fderiv ℝ y p v) = (v, (0 : ℝ)) + (fderiv ℝ y p v) • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm (fderiv ℝ y p v)]
  rw [← fderiv_fst_eq hH, ← evalPartial_succ_eq_fderiv hG]
  rfl

structure CompTerm (E : Type*) where
  alpha : List E
  beta : ℕ
  factors : List (List E)

def stepFactors : E → List (List E) → List (List (List E))
  | _, [] => []
  | v, u :: rest => ((v :: u) :: rest) :: (stepFactors v rest).map (u :: ·)

def stepTerm (v : E) (t : CompTerm E) : List (CompTerm E) :=
  ⟨v :: t.alpha, t.beta, t.factors⟩ ::
  ⟨t.alpha, t.beta + 1, [v] :: t.factors⟩ ::
  (stepFactors v t.factors).map (fun fs => ⟨t.alpha, t.beta, fs⟩)

def lowerTerms : List E → List (CompTerm E)
  | [] => []
  | [v] => [⟨[v], 0, []⟩]
  | v :: w :: ws =>
    ⟨[v], 1, [w :: ws]⟩ :: ⟨[], 2, [[v], w :: ws]⟩ :: (lowerTerms (w :: ws)).flatMap (stepTerm v)

def evalFactors (y : E → ℝ) (p : E) (fs : List (List E)) : ℝ :=
  (fs.map (fun u => dirDeriv u y p)).prod

def evalTerm (G : E × ℝ → ℝ) (y : E → ℝ) (p : E) (t : CompTerm E) : ℝ :=
  evalPartial G t.alpha t.beta p (y p) * evalFactors y p t.factors

def evalTerms (G : E × ℝ → ℝ) (y : E → ℝ) (p : E) (ts : List (CompTerm E)) : ℝ :=
  (ts.map (evalTerm G y p)).sum

def lowerComp (G : E × ℝ → ℝ) (vs : List E) (y : E → ℝ) (p : E) : ℝ :=
  dirDeriv vs (fun q => G (q, y q)) p - deriv (fun w => G (p, w)) (y p) * dirDeriv vs y p

def lowerCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 + (n + 3) * lowerCount (n + 1)

theorem evalFactors_smooth {y : E → ℝ} {p : E} {fs : List (List E)} (hy : SmoothAt y p) :
    SmoothAt (fun q => evalFactors y q fs) p := by
  induction fs with
  | nil => simp [evalFactors]; exact SmoothAt.const 1 p
  | cons w ws ihw =>
    simp only [evalFactors, List.map_cons, List.prod_cons]
    exact (dirDeriv_smooth (vs := w) hy).mul ihw

theorem SmoothAt.comp_pair {G : E × ℝ → ℝ} {y : E → ℝ} {p : E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) : SmoothAt (fun q => G (q, y q)) p := by
  have hp : SmoothAt (fun q : E => (q, y q)) p := (SmoothAt.of_contDiff contDiff_id).prodMk hy
  exact SmoothAt.comp (g := G) (f := fun q : E => (q, y q)) hG hp

theorem evalTerm_smooth {G : E × ℝ → ℝ} {y : E → ℝ} {p : E} {t : CompTerm E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) :
    SmoothAt (fun q => evalTerm G y q t) p :=
  (SmoothAt.comp_pair (evalPartial_smooth hG) hy).mul (evalFactors_smooth hy)

theorem evalTerms_smooth {G : E × ℝ → ℝ} {y : E → ℝ} {p : E} {ts : List (CompTerm E)}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) :
    SmoothAt (fun q => evalTerms G y q ts) p := by
  induction ts with
  | nil => simp [evalTerms]; exact SmoothAt.const 0 p
  | cons t ts ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons]
    exact (evalTerm_smooth hG hy).add ih

theorem fderiv_evalFactors {y : E → ℝ} {p v : E} {fs : List (List E)} (hy : SmoothAt y p) :
    fderiv ℝ (fun q => evalFactors y q fs) p v =
      ((stepFactors v fs).map (evalFactors y p)).sum := by
  induction fs with
  | nil => simp [evalFactors, stepFactors]
  | cons u rest ih =>
    have hu := (dirDeriv_smooth (vs := u) hy).self
    have hr := (evalFactors_smooth (fs := rest) hy).self
    have hmul := ((hu.differentiableAt (by simp)).hasFDerivAt.mul
      (hr.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (dirDeriv u y * fun q => evalFactors y q rest) p v = _
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul,
      stepFactors, List.map_cons, List.map_map, List.sum_cons, Function.comp_def, evalFactors,
      List.prod_cons] at ih ⊢
    rw [ih, List.sum_map_mul_left]
    simp only [dirDeriv]
    rw [show (fun x => (List.map (fun u => dirDeriv u y p) x).prod) = evalFactors y p from rfl]
    ring

theorem fderiv_evalTerm {G : E × ℝ → ℝ} {y : E → ℝ} {p v : E} {t : CompTerm E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) :
    fderiv ℝ (fun q => evalTerm G y q t) p v = evalTerms G y p (stepTerm v t) := by
  have h1 := (SmoothAt.comp_pair (evalPartial_smooth (α := t.alpha) (β := t.beta) hG) hy).self
  have h2 := (evalFactors_smooth (fs := t.factors) hy).self
  have hmul := ((h1.differentiableAt (by simp)).hasFDerivAt.mul
    (h2.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ ((fun q => evalPartial G t.alpha t.beta q (y q)) *
    fun q => evalFactors y q t.factors) p v = _
  rw [hmul]
  have hfE := fderiv_evalFactors (fs := t.factors) (v := v) hy
  simp only [add_apply, smul_apply, smul_eq_mul,
    evalPartial_comp_fderiv hG hy, evalTerms, stepTerm, List.map_cons,
    List.map_map, List.sum_cons, Function.comp_def, evalTerm, evalFactors, List.prod_cons] at hfE ⊢
  rw [hfE, List.sum_map_mul_left,
    show (fun x => (List.map (fun u => dirDeriv u y p) x).prod) = evalFactors y p from rfl]
  ring

theorem evalTerms_append (G : E × ℝ → ℝ) (y : E → ℝ) (p : E) (a b : List (CompTerm E)) :
    evalTerms G y p (a ++ b) = evalTerms G y p a + evalTerms G y p b := by
  simp [evalTerms]

theorem evalTerms_flatMap (G : E × ℝ → ℝ) (y : E → ℝ) (p : E) (v : E) (ts : List (CompTerm E)) :
    evalTerms G y p (ts.flatMap (stepTerm v)) = (ts.map (fun t => evalTerms G y p (stepTerm v t))).sum := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih => simp [List.flatMap_cons, evalTerms_append, ih]

theorem fderiv_evalTerms {G : E × ℝ → ℝ} {y : E → ℝ} {p v : E} {ts : List (CompTerm E)}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) :
    fderiv ℝ (fun q => evalTerms G y q ts) p v = evalTerms G y p (ts.flatMap (stepTerm v)) := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    have h1 := (evalTerm_smooth (t := t) hG hy).self
    have h2 := (evalTerms_smooth (ts := ts) hG hy).self
    have hadd := ((h1.differentiableAt (by simp)).hasFDerivAt.add
      (h2.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((fun q => evalTerm G y q t) + fun q => evalTerms G y q ts) p v = _
    rw [hadd]
    simp only [add_apply, List.flatMap_cons, evalTerms_append]
    rw [fderiv_evalTerm hG hy, ih]

theorem dirDeriv_comp_eq_evalTerms {G : E × ℝ → ℝ} {y : E → ℝ} {p : E} {vs : List E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) (hne : vs ≠ []) :
    dirDeriv vs (fun q => G (q, y q)) p =
      evalPartial G [] 1 p (y p) * dirDeriv vs y p + evalTerms G y p (lowerTerms vs) := by
  induction vs generalizing p with
  | nil => exact (hne rfl).elim
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [dirDeriv, lowerTerms, evalTerms, evalTerm, evalFactors, List.map_cons,
        List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
      have h := evalPartial_comp_fderiv (α := []) (β := 0) (v := v) hG hy
      simp only [evalPartial, dirDeriv, iteratedDeriv_zero] at h ⊢
      linarith
    | cons w ws =>
      have hp : SmoothAt (fun q : E => (q, y q)) p := (SmoothAt.of_contDiff contDiff_id).prodMk hy
      have hcomp_near : ∀ᶠ q in 𝓝 p, SmoothAt G (q, y q) :=
        hp.self.continuousAt.tendsto.eventually hG.eventually
      have hnear : dirDeriv (w :: ws) (fun q => G (q, y q)) =ᶠ[𝓝 p]
          fun q => evalPartial G [] 1 q (y q) * dirDeriv (w :: ws) y q +
            evalTerms G y q (lowerTerms (w :: ws)) :=
        (hcomp_near.and hy.eventually).mono fun _ h => ih h.1 h.2 (List.cons_ne_nil w ws)
      change fderiv ℝ (dirDeriv (w :: ws) (fun q => G (q, y q))) p v = _
      rw [hnear.fderiv_eq]
      have hA := (SmoothAt.comp_pair (evalPartial_smooth (α := []) (β := 1) hG) hy).self
      have hB := (dirDeriv_smooth (vs := w :: ws) hy).self
      have hC := (evalTerms_smooth (ts := lowerTerms (w :: ws)) hG hy).self
      have hadd := (((hA.differentiableAt (by simp)).hasFDerivAt.mul
        (hB.differentiableAt (by simp)).hasFDerivAt).add
        (hC.differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (((fun q => evalPartial G [] 1 q (y q)) * dirDeriv (w :: ws) y) +
        fun q => evalTerms G y q (lowerTerms (w :: ws))) p v = _
      rw [hadd]
      have hfT := fderiv_evalTerms (ts := lowerTerms (w :: ws)) (v := v) hG hy
      simp only [add_apply, smul_apply, smul_eq_mul,
        evalPartial_comp_fderiv hG hy, lowerTerms, evalTerms,
        List.map_cons, List.map_nil, List.sum_cons, evalTerm, evalFactors, List.prod_cons,
        List.prod_nil, mul_one] at hfT ⊢
      rw [hfT]
      simp only [dirDeriv]
      ring

theorem lowerComp_eq_evalTerms {G : E × ℝ → ℝ} {y : E → ℝ} {p : E} {vs : List E}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) (hne : vs ≠ []) :
    lowerComp G vs y p = evalTerms G y p (lowerTerms vs) := by
  unfold lowerComp
  rw [dirDeriv_comp_eq_evalTerms hG hy hne]
  simp only [evalPartial, dirDeriv, iteratedDeriv_one]
  ring

structure GoodLower (damped : E → Prop) (vs : List E) (t : CompTerm E) : Prop where
  order_pos : 1 ≤ t.alpha.length + t.beta
  order_le : t.alpha.length + t.beta ≤ vs.length
  factors_nonempty : ∀ u ∈ t.factors, 1 ≤ u.length
  factors_lt : ∀ u ∈ t.factors, u.length < vs.length
  total_len : t.alpha.length + (t.factors.map List.length).sum = vs.length
  norm_eq : prodNorm t.alpha * (t.factors.map prodNorm).prod = prodNorm vs
  damped_mem : hasDamped damped vs → hasDamped damped t.alpha ∨ ∃ u ∈ t.factors, hasDamped damped u

omit [NormedSpace ℝ E] in
theorem stepFactors_inv {damped : E → Prop} {v : E} {fs gs : List (List E)}
    (hmem : gs ∈ stepFactors v fs) :
    (∀ u ∈ fs, 1 ≤ u.length) → (∀ u ∈ gs, 1 ≤ u.length) ∧
    (∀ m, (∀ u ∈ fs, u.length < m) → ∀ u ∈ gs, u.length < m + 1) ∧
    gs.length = fs.length ∧
    (gs.map List.length).sum = (fs.map List.length).sum + 1 ∧
    (gs.map prodNorm).prod = ‖v‖ * (fs.map prodNorm).prod ∧
    ((damped v ∨ ∃ u ∈ fs, hasDamped damped u) → ∃ u ∈ gs, hasDamped damped u) := by
  induction fs generalizing gs with
  | nil => simp [stepFactors] at hmem
  | cons u rest ih =>
    simp only [stepFactors, List.mem_cons, List.mem_map] at hmem
    intro hne
    rcases hmem with heq | ⟨hs, hsm, heq⟩
    · subst heq
      refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with hw' | hw'
        · rw [hw']; simp
        · exact hne w (List.mem_cons_of_mem u hw')
      · intro m hm w hw
        rcases List.mem_cons.mp hw with hw' | hw'
        · rw [hw']; have := hm u (List.mem_cons_self ..); simp; omega
        · have := hm w (List.mem_cons_of_mem u hw'); omega
      · simp; omega
      · simp; ring
      · intro hd
        rcases hd with hv | ⟨w, hw, hwd⟩
        · exact ⟨v :: u, List.mem_cons_self .., v, List.mem_cons_self .., hv⟩
        · rcases List.mem_cons.mp hw with hw' | hw'
          · rw [hw'] at hwd
            rcases hwd with ⟨x, hx, hxd⟩
            exact ⟨v :: u, List.mem_cons_self .., x, List.mem_cons_of_mem v hx, hxd⟩
          · exact ⟨w, List.mem_cons_of_mem _ hw', hwd⟩
    · subst heq
      have ⟨h1, h2, h3, h4, h5, h6⟩ := ih hsm (fun w hw => hne w (List.mem_cons_of_mem u hw))
      refine ⟨?_, ?_, by simp [h3], by simp [h4]; omega, by simp [h5]; ring, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with hw' | hw'
        · rw [hw']; exact hne u (List.mem_cons_self ..)
        · exact h1 w hw'
      · intro m hm w hw
        rcases List.mem_cons.mp hw with hw' | hw'
        · rw [hw']; have := hm u (List.mem_cons_self ..); omega
        · exact h2 m (fun w' hw' => hm w' (List.mem_cons_of_mem u hw')) w hw'
      · intro hd
        rcases hd with hv | ⟨w, hw, hwd⟩
        · obtain ⟨w', hw', hwd'⟩ := h6 (Or.inl hv)
          exact ⟨w', List.mem_cons_of_mem u hw', hwd'⟩
        · rcases List.mem_cons.mp hw with hw' | hw'
          · rw [hw'] at hwd
            exact ⟨u, List.mem_cons_self .., hwd⟩
          · obtain ⟨w', hw', hwd'⟩ := h6 (Or.inr ⟨w, hw', hwd⟩)
            exact ⟨w', List.mem_cons_of_mem u hw', hwd'⟩

omit [NormedSpace ℝ E] in
theorem lowerTerms_good {damped : E → Prop} {vs : List E} {t : CompTerm E}
    (hmem : t ∈ lowerTerms vs) : GoodLower damped vs t := by
  induction vs generalizing t with
  | nil => simp [lowerTerms] at hmem
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [lowerTerms, List.mem_singleton] at hmem
      subst hmem
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp,
        fun ⟨x, hx, hxd⟩ => Or.inl ⟨x, hx, hxd⟩⟩
    | cons w ws =>
      simp only [lowerTerms, List.mem_cons, List.mem_flatMap] at hmem
      rcases hmem with heq | heq | ⟨t0, ht0, hst⟩
      · subst heq
        refine ⟨by simp, by simp, by simp, by simp, by simp; omega, by simp, ?_⟩
        intro ⟨x, hx, hxd⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl ⟨x, List.mem_cons_self .., hxd⟩
        · exact Or.inr ⟨w :: ws, List.mem_cons_self .., x, hx, hxd⟩
      · subst heq
        refine ⟨by simp, by simp, by simp, by simp, by simp; omega, by simp, ?_⟩
        intro ⟨x, hx, hxd⟩
        rcases List.mem_cons.mp hx with hx' | hx'
        · exact Or.inr ⟨[v], List.mem_cons_self .., v, List.mem_cons_self .., hx' ▸ hxd⟩
        · exact Or.inr ⟨w :: ws, List.mem_cons_of_mem _ (List.mem_cons_self ..), x, hx', hxd⟩
      · have hg := ih ht0
        simp only [stepTerm, List.mem_cons, List.mem_map] at hst
        rcases hst with heq | heq | ⟨fs, hfs, heq⟩
        · subst heq
          refine ⟨by simp; omega, by have := hg.order_le; simp at this ⊢; omega,
            hg.factors_nonempty, fun u hu => by have := hg.factors_lt u hu; simp at this ⊢; omega,
            by have := hg.total_len; simp at this ⊢; omega,
            by calc prodNorm (v :: t0.alpha) * (t0.factors.map prodNorm).prod
                  = ‖v‖ * (prodNorm t0.alpha * (t0.factors.map prodNorm).prod) := by simp; ring
                _ = ‖v‖ * prodNorm (w :: ws) := by rw [hg.norm_eq]
                _ = prodNorm (v :: w :: ws) := rfl, ?_⟩
          intro ⟨x, hx, hxd⟩
          rcases List.mem_cons.mp hx with hx' | hx'
          · exact Or.inl ⟨v, List.mem_cons_self .., hx' ▸ hxd⟩
          · rcases hg.damped_mem ⟨x, hx', hxd⟩ with ⟨a, ha, had⟩ | ⟨u, hu, hud⟩
            · exact Or.inl ⟨a, List.mem_cons_of_mem v ha, had⟩
            · exact Or.inr ⟨u, hu, hud⟩
        · subst heq
          refine ⟨by simp; omega, by have := hg.order_le; simp at this ⊢; omega,
            fun u hu => by
              rcases List.mem_cons.mp hu with hu' | hu'
              · rw [hu']; simp
              · exact hg.factors_nonempty u hu',
            fun u hu => by
              rcases List.mem_cons.mp hu with hu' | hu'
              · rw [hu']; simp
              · have := hg.factors_lt u hu'; simp at this ⊢; omega,
            by have := hg.total_len; simp at this ⊢; omega,
            by calc prodNorm t0.alpha * (([v] :: t0.factors).map prodNorm).prod
                  = ‖v‖ * (prodNorm t0.alpha * (t0.factors.map prodNorm).prod) := by simp; ring
                _ = ‖v‖ * prodNorm (w :: ws) := by rw [hg.norm_eq]
                _ = prodNorm (v :: w :: ws) := rfl, ?_⟩
          intro ⟨x, hx, hxd⟩
          rcases List.mem_cons.mp hx with hx' | hx'
          · exact Or.inr ⟨[v], List.mem_cons_self .., v, List.mem_cons_self .., hx' ▸ hxd⟩
          · rcases hg.damped_mem ⟨x, hx', hxd⟩ with ha | ⟨u, hu, hud⟩
            · exact Or.inl ha
            · exact Or.inr ⟨u, List.mem_cons_of_mem [v] hu, hud⟩
        · subst heq
          have ⟨h1, h2, _, h4, h5, h6⟩ := stepFactors_inv (damped := damped) hfs hg.factors_nonempty
          have hord : t0.alpha.length + t0.beta ≤ (v :: w :: ws).length := by
            have := hg.order_le; simp at this ⊢; omega
          have htot : t0.alpha.length + (fs.map List.length).sum = (v :: w :: ws).length := by
            have := hg.total_len; simp at this h4 ⊢; omega
          have hnm : prodNorm t0.alpha * (fs.map prodNorm).prod = prodNorm (v :: w :: ws) := by
            rw [h5]; calc prodNorm t0.alpha * (‖v‖ * (t0.factors.map prodNorm).prod)
                = ‖v‖ * (prodNorm t0.alpha * (t0.factors.map prodNorm).prod) := by ring
              _ = ‖v‖ * prodNorm (w :: ws) := by rw [hg.norm_eq]
              _ = prodNorm (v :: w :: ws) := rfl
          refine ⟨hg.order_pos, hord, h1, h2 (w :: ws).length hg.factors_lt, htot, hnm, ?_⟩
          intro ⟨x, hx, hxd⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (h6 (Or.inl hxd))
          · rcases hg.damped_mem ⟨x, hx, hxd⟩ with ha | ⟨u, hu, hud⟩
            · exact Or.inl ha
            · exact Or.inr (h6 (Or.inr ⟨u, hu, hud⟩))

omit [NormedSpace ℝ E] in
theorem factors_length_le {t : CompTerm E} {vs : List E} (hg : GoodLower (fun _ => False) vs t) :
    t.factors.length ≤ vs.length := by
  have hsum : ∀ (fs : List (List E)), (∀ u ∈ fs, 1 ≤ u.length) → fs.length ≤ (fs.map List.length).sum := by
    intro fs
    induction fs with
    | nil => simp
    | cons u rest ih =>
      intro h
      have hu := h u (List.mem_cons_self ..)
      have hr := ih (fun w hw => h w (List.mem_cons_of_mem u hw))
      simp; omega
  have := hsum t.factors hg.factors_nonempty
  have := hg.total_len
  omega

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem stepFactors_length {v : E} {fs : List (List E)} :
    (stepFactors v fs).length = fs.length := by
  induction fs with
  | nil => simp [stepFactors]
  | cons u rest ih => simp [stepFactors, ih]

omit [NormedSpace ℝ E] in
theorem lowerTerms_length_le (vs : List E) : (lowerTerms vs).length ≤ lowerCount vs.length := by
  induction vs with
  | nil => simp [lowerTerms, lowerCount]
  | cons v vs ih =>
    cases vs with
    | nil => simp [lowerTerms, lowerCount]
    | cons w ws =>
      simp only [lowerTerms, List.length_cons, List.length_flatMap, lowerCount]
      have hterm : ∀ t ∈ lowerTerms (w :: ws), (stepTerm v t).length ≤ ws.length + 3 := by
        intro t ht
        have hfl := factors_length_le (lowerTerms_good (damped := fun _ => False) ht)
        simp only [stepTerm, List.length_cons, List.length_map, stepFactors_length] at hfl ⊢
        omega
      have hsum : ∀ (ts : List (CompTerm E)), (∀ t ∈ ts, (stepTerm v t).length ≤ ws.length + 3) →
          (ts.map (fun t => (stepTerm v t).length)).sum ≤ (ws.length + 3) * ts.length := by
        intro ts
        induction ts with
        | nil => simp
        | cons t ts iht =>
          intro h
          have h1 := h t (List.mem_cons_self ..)
          have h2 := iht (fun t' ht' => h t' (List.mem_cons_of_mem t ht'))
          simp [mul_add]; omega
      have h1 := hsum _ hterm
      have h2 := Nat.mul_le_mul_left (ws.length + 3) ih
      simp only [List.length_cons] at h2
      omega

theorem evalFactors_plain_bound {y : E → ℝ} {p : E} {m : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hby : ∀ us, 1 ≤ us.length → us.length < m → |dirDeriv us y p| ≤ Y * prodNorm us)
    {fs : List (List E)} (hfs : ∀ u ∈ fs, 1 ≤ u.length ∧ u.length < m) :
    |evalFactors y p fs| ≤ Y ^ fs.length * (fs.map prodNorm).prod := by
  induction fs with
  | nil => simp [evalFactors]
  | cons u rest ih =>
    have hu := hfs u (List.mem_cons_self ..)
    have hr := ih (fun w hw => hfs w (List.mem_cons_of_mem u hw))
    simp only [evalFactors, List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul] at hr ⊢
    calc |dirDeriv u y p| * |(rest.map (fun w => dirDeriv w y p)).prod|
        ≤ (Y * prodNorm u) * (Y ^ rest.length * (rest.map prodNorm).prod) :=
          mul_le_mul (hby u hu.1 hu.2) hr (abs_nonneg _) (mul_nonneg hY (prodNorm_nonneg u))
      _ = Y * Y ^ rest.length * (prodNorm u * (rest.map prodNorm).prod) := by ring

theorem evalFactors_tagged_bound {damped : E → Prop} {y : E → ℝ} {p : E} {m : ℕ} {Y Y_exp : ℝ}
    (hY : 0 ≤ Y) (hYe : 0 ≤ Y_exp)
    (hby : ∀ us, 1 ≤ us.length → us.length < m → |dirDeriv us y p| ≤ Y * prodNorm us)
    (hbye : ∀ us, 1 ≤ us.length → us.length < m → hasDamped damped us →
      |dirDeriv us y p| ≤ Y_exp * prodNorm us)
    {fs : List (List E)} (hfs : ∀ u ∈ fs, 1 ≤ u.length ∧ u.length < m)
    (hd : ∃ u ∈ fs, hasDamped damped u) :
    |evalFactors y p fs| ≤ Y ^ (fs.length - 1) * Y_exp * (fs.map prodNorm).prod := by
  induction fs with
  | nil => simp at hd
  | cons u rest ih =>
    obtain ⟨w, hw, hwd⟩ := hd
    have hu := hfs u (List.mem_cons_self ..)
    have hrest := fun z hz => hfs z (List.mem_cons_of_mem u hz)
    simp only [List.mem_cons] at hw
    simp only [evalFactors, List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel, abs_mul]
    rcases hw with heq | hw
    · subst heq
      calc |dirDeriv w y p| * |(rest.map (fun z => dirDeriv z y p)).prod|
          ≤ (Y_exp * prodNorm w) * (Y ^ rest.length * (rest.map prodNorm).prod) :=
            mul_le_mul (hbye w hu.1 hu.2 hwd) (evalFactors_plain_bound hY hby hrest) (abs_nonneg _)
              (mul_nonneg hYe (prodNorm_nonneg w))
        _ = Y ^ rest.length * Y_exp * (prodNorm w * (rest.map prodNorm).prod) := by ring
    · cases rest with
      | nil => simp at hw
      | cons u2 rest2 =>
        have hih := ih hrest ⟨w, hw, hwd⟩
        simp only [evalFactors, List.length_cons, Nat.add_sub_cancel, pow_succ'] at hih ⊢
        calc |dirDeriv u y p| * |((u2 :: rest2).map (fun z => dirDeriv z y p)).prod|
            ≤ (Y * prodNorm u) * (Y ^ rest2.length * Y_exp * ((u2 :: rest2).map prodNorm).prod) :=
              mul_le_mul (hby u hu.1 hu.2) hih (abs_nonneg _) (mul_nonneg hY (prodNorm_nonneg u))
          _ = Y * Y ^ rest2.length * Y_exp * (prodNorm u * ((u2 :: rest2).map prodNorm).prod) := by ring

theorem lowerComp_bound {G : E × ℝ → ℝ} {y : E → ℝ} {p : E} {vs : List E} {M Y : ℝ}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) (hne : vs ≠ [])
    (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hbG : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length →
      |evalPartial G α β p (y p)| ≤ M * prodNorm α)
    (hby : ∀ us, 1 ≤ us.length → us.length < vs.length →
      |dirDeriv us y p| ≤ Y * prodNorm us) :
    |lowerComp G vs y p| ≤ (lowerCount vs.length : ℝ) * M * (1 + Y) ^ vs.length * prodNorm vs := by
  rw [lowerComp_eq_evalTerms hG hy hne, evalTerms]
  set B := M * (1 + Y) ^ vs.length * prodNorm vs
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hM (pow_nonneg (by linarith) _)) (prodNorm_nonneg vs)
  have hterm : ∀ t ∈ lowerTerms vs, |evalTerm G y p t| ≤ B := by
    intro t ht
    have hg := lowerTerms_good (damped := fun _ => False) ht
    have hfl := factors_length_le hg
    have h1 := hbG t.alpha t.beta hg.order_pos hg.order_le
    have hfac := evalFactors_plain_bound hY hby (fun u hu => ⟨hg.factors_nonempty u hu, hg.factors_lt u hu⟩)
    rw [evalTerm, abs_mul]
    calc |evalPartial G t.alpha t.beta p (y p)| * |evalFactors y p t.factors|
        ≤ (M * prodNorm t.alpha) * (Y ^ t.factors.length * (t.factors.map prodNorm).prod) :=
          mul_le_mul h1 hfac (abs_nonneg _) (mul_nonneg hM (prodNorm_nonneg t.alpha))
      _ = M * Y ^ t.factors.length * (prodNorm t.alpha * (t.factors.map prodNorm).prod) := by ring
      _ = M * Y ^ t.factors.length * prodNorm vs := by rw [hg.norm_eq]
      _ ≤ B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hY (le_add_of_nonneg_left zero_le_one) _).trans
            (pow_le_pow_right₀ (by linarith) hfl)) hM) (prodNorm_nonneg vs)
  have hsum : ∀ (ts : List (CompTerm E)), (∀ t ∈ ts, |evalTerm G y p t| ≤ B) →
      |(ts.map (evalTerm G y p)).sum| ≤ (ts.length : ℝ) * B := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc |evalTerm G y p t + (ts.map (evalTerm G y p)).sum|
          ≤ |evalTerm G y p t| + |(ts.map (evalTerm G y p)).sum| := abs_add_le _ _
        _ ≤ B + (ts.length : ℝ) * B := add_le_add (h t (List.mem_cons_self ..))
            (ih (fun t' ht' => h t' (List.mem_cons_of_mem t ht')))
        _ = ((ts.length : ℝ) + 1) * B := by ring
  calc |((lowerTerms vs).map (evalTerm G y p)).sum|
      ≤ ((lowerTerms vs).length : ℝ) * B := hsum _ hterm
    _ ≤ (lowerCount vs.length : ℝ) * B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lowerTerms_length_le vs)) hB_nn
    _ = (lowerCount vs.length : ℝ) * M * (1 + Y) ^ vs.length * prodNorm vs := by unfold B; ring

theorem lowerComp_tagged_bound {damped : E → Prop} {G : E × ℝ → ℝ} {y : E → ℝ} {p : E}
    {vs : List E} {M Y M_exp Y_exp : ℝ}
    (hG : SmoothAt G (p, y p)) (hy : SmoothAt y p) (hne : vs ≠ [])
    (hd : hasDamped damped vs)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hMe : 0 ≤ M_exp) (hYe : 0 ≤ Y_exp)
    (hbG : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length →
      |evalPartial G α β p (y p)| ≤ M * prodNorm α)
    (hbGe : ∀ α β, 1 ≤ α.length + β → α.length + β ≤ vs.length → hasDamped damped α →
      |evalPartial G α β p (y p)| ≤ M_exp * prodNorm α)
    (hby : ∀ us, 1 ≤ us.length → us.length < vs.length →
      |dirDeriv us y p| ≤ Y * prodNorm us)
    (hbye : ∀ us, 1 ≤ us.length → us.length < vs.length → hasDamped damped us →
      |dirDeriv us y p| ≤ Y_exp * prodNorm us) :
    |lowerComp G vs y p| ≤ (lowerCount vs.length : ℝ) *
      (M_exp * (1 + Y) ^ vs.length + M * (1 + Y) ^ vs.length * Y_exp) * prodNorm vs := by
  rw [lowerComp_eq_evalTerms hG hy hne, evalTerms]
  set B := (M_exp * (1 + Y) ^ vs.length + M * (1 + Y) ^ vs.length * Y_exp) * prodNorm vs
  have hB_nn : 0 ≤ B := mul_nonneg (add_nonneg (mul_nonneg hMe (pow_nonneg (by linarith) _))
    (mul_nonneg (mul_nonneg hM (pow_nonneg (by linarith) _)) hYe)) (prodNorm_nonneg vs)
  have hterm : ∀ t ∈ lowerTerms vs, |evalTerm G y p t| ≤ B := by
    intro t ht
    have hg := lowerTerms_good (damped := damped) ht
    have hfl := factors_length_le (lowerTerms_good (damped := fun _ => False) ht)
    have hsub : ∀ u ∈ t.factors, 1 ≤ u.length ∧ u.length < vs.length :=
      fun u hu => ⟨hg.factors_nonempty u hu, hg.factors_lt u hu⟩
    rw [evalTerm, abs_mul]
    rcases hg.damped_mem hd with ha | hfd
    · have h1 := hbGe t.alpha t.beta hg.order_pos hg.order_le ha
      have h2 := evalFactors_plain_bound hY hby hsub
      have hpow : Y ^ t.factors.length ≤ (1 + Y) ^ vs.length :=
        (pow_le_pow_left₀ hY (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (by linarith) hfl)
      calc |evalPartial G t.alpha t.beta p (y p)| * |evalFactors y p t.factors|
          ≤ (M_exp * prodNorm t.alpha) * (Y ^ t.factors.length * (t.factors.map prodNorm).prod) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hMe (prodNorm_nonneg t.alpha))
        _ = M_exp * Y ^ t.factors.length * (prodNorm t.alpha * (t.factors.map prodNorm).prod) := by ring
        _ = M_exp * Y ^ t.factors.length * prodNorm vs := by rw [hg.norm_eq]
        _ ≤ M_exp * (1 + Y) ^ vs.length * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hMe) (prodNorm_nonneg vs)
        _ ≤ B := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM (pow_nonneg (by linarith) _)) hYe))
            (prodNorm_nonneg vs)
    · have h1 := hbG t.alpha t.beta hg.order_pos hg.order_le
      have h2 := evalFactors_tagged_bound hY hYe hby hbye hsub hfd
      have hpow : Y ^ (t.factors.length - 1) ≤ (1 + Y) ^ vs.length :=
        (pow_le_pow_left₀ hY (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (by linarith) ((Nat.sub_le _ _).trans hfl))
      calc |evalPartial G t.alpha t.beta p (y p)| * |evalFactors y p t.factors|
          ≤ (M * prodNorm t.alpha) * (Y ^ (t.factors.length - 1) * Y_exp * (t.factors.map prodNorm).prod) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hM (prodNorm_nonneg t.alpha))
        _ = M * Y ^ (t.factors.length - 1) * Y_exp * (prodNorm t.alpha * (t.factors.map prodNorm).prod) := by ring
        _ = M * Y ^ (t.factors.length - 1) * Y_exp * prodNorm vs := by rw [hg.norm_eq]
        _ ≤ M * (1 + Y) ^ vs.length * Y_exp * prodNorm vs :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) hYe)
              (prodNorm_nonneg vs)
        _ ≤ B := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hMe (pow_nonneg (by linarith) _)))
            (prodNorm_nonneg vs)
  have hsum : ∀ (ts : List (CompTerm E)), (∀ t ∈ ts, |evalTerm G y p t| ≤ B) →
      |(ts.map (evalTerm G y p)).sum| ≤ (ts.length : ℝ) * B := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc |evalTerm G y p t + (ts.map (evalTerm G y p)).sum|
          ≤ |evalTerm G y p t| + |(ts.map (evalTerm G y p)).sum| := abs_add_le _ _
        _ ≤ B + (ts.length : ℝ) * B := add_le_add (h t (List.mem_cons_self ..))
            (ih (fun t' ht' => h t' (List.mem_cons_of_mem t ht')))
        _ = ((ts.length : ℝ) + 1) * B := by ring
  calc |((lowerTerms vs).map (evalTerm G y p)).sum|
      ≤ ((lowerTerms vs).length : ℝ) * B := hsum _ hterm
    _ ≤ (lowerCount vs.length : ℝ) * B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lowerTerms_length_le vs)) hB_nn
    _ = (lowerCount vs.length : ℝ) *
        (M_exp * (1 + Y) ^ vs.length + M * (1 + Y) ^ vs.length * Y_exp) * prodNorm vs := by
          unfold B; ring

end LongestPeriod.Higher
module

public import Canard.RightBranchHigher
public import Canard.CentralHigher
public import Canard.CrossingHigher
public import Canard.ExitResponse
public import Canard.ReturnResponse
public import Canard.ActionCoordinate
public import Canard.CriticalBalance

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical

/-! ### Section A: Logarithmic derivative operator, mixed partial helpers, and freezing lemmas -/

namespace LongestPeriod.Higher
open LongestPeriod.Branch

def logOp (f : ℝ → ℝ) (s : ℝ) : ℝ := s * deriv f s

@[simp] theorem logOp_zero (f : ℝ → ℝ) (s : ℝ) : logOp^[0] f s = f s := rfl
@[simp] theorem logOp_one (f : ℝ → ℝ) (s : ℝ) : logOp^[1] f s = s * deriv f s := rfl

theorem SmoothAt.logOp {f : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) : SmoothAt (logOp f) s :=
  (SmoothAt.of_contDiff contDiff_id).mul (hf.mono fun _ h => h.derivWithin (by simp))

theorem logOp_two {f : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) :
    logOp^[2] f s = s * deriv f s + s ^ 2 * iteratedDeriv 2 f s := by
  change s * deriv (fun t => t * deriv f t) s = _
  have hd1 : DifferentiableAt ℝ (fun t : ℝ => t) s := differentiableAt_id
  have hd2 : DifferentiableAt ℝ (deriv f) s :=
    (hf.self.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have h := (hd1.hasDerivAt.mul hd2.hasDerivAt).deriv
  rw [show (fun t => t * deriv f t) = (fun t : ℝ => t) * deriv f from rfl, h,
    deriv_id'', iteratedDeriv_succ, iteratedDeriv_one]
  ring

theorem logOp_congr {f g : ℝ → ℝ} {s : ℝ} (h : f =ᶠ[𝓝 s] g) :
    logOp f =ᶠ[𝓝 s] logOp g :=
  h.eventuallyEq_nhds.mono fun _ ht => by simp only [logOp, ht.deriv_eq]

theorem logOp_iter_congr {f g : ℝ → ℝ} {s : ℝ} (h : f =ᶠ[𝓝 s] g) (k : ℕ) :
    logOp^[k] f =ᶠ[𝓝 s] logOp^[k] g := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih => simpa only [Function.iterate_succ_apply] using ih (logOp_congr h)

theorem logOp_add {f g : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) (hg : SmoothAt g s) :
    logOp (fun t => f t + g t) s = logOp f s + logOp g s := by
  unfold logOp
  have h := ((hf.self.differentiableAt (by simp)).hasDerivAt.add
    (hg.self.differentiableAt (by simp)).hasDerivAt).deriv
  change s * deriv (f + g) s = _; rw [h]; ring

theorem logOp_sub {f g : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) (hg : SmoothAt g s) :
    logOp (fun t => f t - g t) s = logOp f s - logOp g s := by
  unfold logOp
  have h := ((hf.self.differentiableAt (by simp)).hasDerivAt.sub
    (hg.self.differentiableAt (by simp)).hasDerivAt).deriv
  change s * deriv (f - g) s = _; rw [h]; ring

theorem logOp_const_mul (c : ℝ) {f : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) :
    logOp (fun t => c * f t) s = c * logOp f s := by
  unfold logOp
  have h := ((hf.self.differentiableAt (by simp)).hasDerivAt.const_mul c).deriv
  rw [h]; ring

theorem logOp_mul {f g : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) (hg : SmoothAt g s) :
    logOp (fun t => f t * g t) s = logOp f s * g s + f s * logOp g s := by
  unfold logOp
  have h := ((hf.self.differentiableAt (by simp)).hasDerivAt.mul
    (hg.self.differentiableAt (by simp)).hasDerivAt).deriv
  change s * deriv (f * g) s = _; rw [h]; ring

theorem logOp_bound_of_iteratedDeriv {f : ℝ → ℝ} {s M : ℝ} (hf : SmoothAt f s)
    (hs1 : 1 ≤ s) (hM : ∀ k ≤ 2, |iteratedDeriv k f s| ≤ M) {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] f s| ≤ 2 * s ^ 2 * M := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  match k with
  | 0 =>
    rw [logOp_zero]
    have h0 := hM 0 (by omega); simp only [iteratedDeriv_zero] at h0
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hs2)]
  | 1 =>
    rw [logOp_one, abs_mul, abs_of_nonneg hs0]
    have h1 := hM 1 (by omega); rw [iteratedDeriv_one] at h1
    have hs_le : s ≤ s ^ 2 := by nlinarith
    calc s * |deriv f s| ≤ s * M := mul_le_mul_of_nonneg_left h1 hs0
      _ ≤ s ^ 2 * M := mul_le_mul_of_nonneg_right hs_le hM0
      _ ≤ 2 * s ^ 2 * M := by nlinarith [mul_nonneg (sq_nonneg s) hM0]
  | 2 =>
    rw [logOp_two hf]
    have h1 := hM 1 (by omega); rw [iteratedDeriv_one] at h1
    have h2 := hM 2 (by omega)
    have hs_le : s ≤ s ^ 2 := by nlinarith
    calc |s * deriv f s + s ^ 2 * iteratedDeriv 2 f s|
        ≤ |s * deriv f s| + |s ^ 2 * iteratedDeriv 2 f s| := abs_add_le ..
      _ = s * |deriv f s| + s ^ 2 * |iteratedDeriv 2 f s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg s)]
      _ ≤ s * M + s ^ 2 * M := add_le_add
          (mul_le_mul_of_nonneg_left h1 hs0) (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))
      _ ≤ 2 * s ^ 2 * M := by nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hs_le)]

theorem actionDeriv_eq_logOp {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hf : DifferentiableAt ℝ f s) :
    Passage.actionDeriv f s = logOp f s / (s * √(2 * s)) := by
  rw [Passage.actionDeriv_eq hs hf, logOp, mul_div_mul_left _ _ hs.ne']

/-! ### Mixed partial permutation and chain helpers -/

private theorem dirDeriv_move_head {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (as bs : List E) (a p : E) {f : E → ℝ} (hf : SmoothAt f p) :
    dirDeriv (as ++ a :: bs) f p = dirDeriv (a :: (as ++ bs)) f p := by
  induction as generalizing p with
  | nil => rfl
  | cons x as ih =>
    have hev : dirDeriv (as ++ a :: bs) f =ᶠ[𝓝 p] dirDeriv (a :: (as ++ bs)) f :=
      hf.eventually.mono fun q hq => ih q hq
    have h1 : dirDeriv (x :: (as ++ a :: bs)) f p =
        dirDeriv (x :: a :: (as ++ bs)) f p := by
      change fderiv ℝ (dirDeriv (as ++ a :: bs) f) p x =
        fderiv ℝ (dirDeriv (a :: (as ++ bs)) f) p x
      rw [hev.fderiv_eq]
    exact h1.trans (dirDeriv_swap_head x a (as ++ bs) hf)

private theorem dirDeriv_append_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xs ys : List E) (f : E → ℝ) :
    dirDeriv xs (dirDeriv ys f) = dirDeriv (xs ++ ys) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext p
    change fderiv ℝ (dirDeriv xs (dirDeriv ys f)) p x = fderiv ℝ (dirDeriv (xs ++ ys) f) p x
    rw [ih]

private theorem dirDeriv_outer_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xs ys zs : List E) {g : E → ℝ} {q : E}
    (hev : ∀ᶠ q' in 𝓝 q, dirDeriv ys g q' = dirDeriv zs g q') :
    dirDeriv (xs ++ ys) g q = dirDeriv (xs ++ zs) g q := by
  rw [← congrFun (dirDeriv_append_fn xs ys g) q, ← congrFun (dirDeriv_append_fn xs zs g) q]
  exact (dirDeriv_congr hev).eq_of_nhds

theorem partialXY_partialXY {f : Plane → ℝ} {p : Plane} (hf : SmoothAt f p) (k l a b : ℕ) :
    partialXY k l (partialXY a b f) p = partialXY (k + a) (l + b) f p := by
  have hmove_zeros : ∀ (m : ℕ) (g : Plane → ℝ) (q : Plane), SmoothAt g q →
      ∀ (r : ℕ), dirDeriv (List.replicate m (0, 1) ++ List.replicate r (1, 0)) g q =
        dirDeriv (List.replicate r (1, 0) ++ List.replicate m (0, 1)) g q := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro g q hg r
      induction r generalizing q with
      | zero => simp
      | succ r ihr =>
        rw [List.replicate_succ, List.cons_append]
        have h2 : dirDeriv (List.replicate m (0, 1) ++ List.replicate (r + 1) (1, 0)) g =ᶠ[𝓝 q]
            dirDeriv ((1, 0) :: (List.replicate m (0, 1) ++ List.replicate r (1, 0))) g :=
          hg.eventually.mono fun q' hq' =>
            dirDeriv_move_head (List.replicate m (0, 1)) (List.replicate r (1, 0)) (1, 0) q' hq'
        have h3 : fderiv ℝ (dirDeriv (List.replicate m (0, 1) ++ List.replicate (r + 1) (1, 0)) g) q (0, 1) =
            dirDeriv ((0, 1) :: (1, 0) :: (List.replicate m (0, 1) ++ List.replicate r (1, 0))) g q := by
          rw [h2.fderiv_eq]; rfl
        rw [show dirDeriv ((0, 1) :: (List.replicate m (0, 1) ++ List.replicate (r + 1) (1, 0))) g q =
          fderiv ℝ (dirDeriv (List.replicate m (0, 1) ++ List.replicate (r + 1) (1, 0)) g) q (0, 1) from rfl, h3]
        rw [dirDeriv_swap_head (0, 1) (1, 0) _ hg]
        have h4 : dirDeriv ((0, 1) :: (List.replicate m (0, 1) ++ List.replicate r (1, 0))) g =ᶠ[𝓝 q]
            dirDeriv (List.replicate r (1, 0) ++ List.replicate (m + 1) (0, 1)) g :=
          hg.eventually.mono fun q' hq' => by
            have := ihr q' hq'
            simpa only [List.replicate_succ, List.cons_append] using this
        change fderiv ℝ (dirDeriv ((0, 1) :: (List.replicate m (0, 1) ++ List.replicate r (1, 0))) g) q (1, 0) = _
        rw [h4.fderiv_eq]
        change dirDeriv ((1, 0) :: (List.replicate r (1, 0) ++ List.replicate (m + 1) (0, 1))) g q = _
        rw [← List.cons_append, ← List.replicate_succ (n := r), List.replicate_succ (n := m)]
  unfold partialXY
  rw [show dirDeriv (partialList k l) (dirDeriv (partialList a b) f) p =
    dirDeriv (partialList k l ++ partialList a b) f p from
    congrFun (dirDeriv_append_fn (partialList k l) (partialList a b) f) p]
  unfold partialList
  rw [List.append_assoc, ← List.append_assoc (List.replicate l (0, 1))]
  have hev_mid : ∀ᶠ q in 𝓝 p,
      dirDeriv (List.replicate l (0, 1) ++ List.replicate a (1, 0) ++ List.replicate b (0, 1)) f q =
      dirDeriv (List.replicate a (1, 0) ++ List.replicate l (0, 1) ++ List.replicate b (0, 1)) f q :=
    hf.eventually.mono fun q hq => by
      rw [← congrFun (dirDeriv_append_fn _ (List.replicate b (0, 1)) f) q,
          ← congrFun (dirDeriv_append_fn _ (List.replicate b (0, 1)) f) q]
      exact hmove_zeros l _ q (dirDeriv_smooth hq) a
  have hmid' : dirDeriv (List.replicate k (1, 0) ++ (List.replicate l (0, 1) ++ (List.replicate a (1, 0) ++ List.replicate b (0, 1)))) f p =
      dirDeriv (List.replicate k (1, 0) ++ (List.replicate a (1, 0) ++ (List.replicate l (0, 1) ++ List.replicate b (0, 1)))) f p := by
    simpa only [List.append_assoc] using dirDeriv_outer_congr (List.replicate k (1, 0)) _ _ hev_mid
  simp only [List.append_assoc] at hmid' ⊢
  rw [hmid', ← List.append_assoc (List.replicate k (1, 0)), ← List.replicate_add,
    ← List.replicate_add]

theorem dirDeriv_eq_partialXY_of_mem {f : Plane → ℝ} {p : Plane} (hf : SmoothAt f p)
    {vs : List Plane} (hvs : ∀ v ∈ vs, v = (1, 0) ∨ v = (0, 1)) :
    dirDeriv vs f p = partialXY (vs.count (1, 0)) (vs.count (0, 1)) f p := by
  induction vs generalizing p with
  | nil => simp [partialXY, partialList, dirDeriv]
  | cons v vs ih =>
    have hrest : ∀ u ∈ vs, u = (1, 0) ∨ u = (0, 1) := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    have hev : dirDeriv vs f =ᶠ[𝓝 p] partialXY (vs.count (1, 0)) (vs.count (0, 1)) f :=
      hf.eventually.mono fun q hq => ih hq hrest
    change fderiv ℝ (dirDeriv vs f) p v = _
    rw [hev.fderiv_eq]
    rcases hvs v List.mem_cons_self with rfl | rfl
    · have hne : ((1, 0) : Plane) ≠ (0, 1) := by intro h; have := congrArg Prod.fst h; norm_num at this
      rw [List.count_cons_self, List.count_cons_of_ne hne]
      have h1 := partialXY_partialXY hf 1 0 (vs.count (1, 0)) (vs.count (0, 1))
      rw [show (1 : ℕ) + vs.count (1, 0) = vs.count (1, 0) + 1 by omega, zero_add] at h1
      exact h1
    · have hne : ((0, 1) : Plane) ≠ (1, 0) := by intro h; have := congrArg Prod.fst h; norm_num at this
      rw [List.count_cons_self, List.count_cons_of_ne hne]
      have h1 := partialXY_partialXY hf 0 1 (vs.count (1, 0)) (vs.count (0, 1))
      rw [show (1 : ℕ) + vs.count (0, 1) = vs.count (0, 1) + 1 by omega, zero_add] at h1
      exact h1

theorem dirDeriv_le_of_partialXY {f : Plane → ℝ} {p : Plane} {M : ℝ} {K : ℕ}
    (hf : SmoothAt f p) (_hM : 0 ≤ M)
    (hbd : ∀ i j, i + j ≤ K → |partialXY i j f p| ≤ M)
    {vs : List Plane} (hlen : vs.length ≤ K) :
    |dirDeriv vs f p| ≤ (2 : ℝ) ^ vs.length * M * prodNorm vs := by
  have haux : ∀ (ws : List Plane) (g : Plane → ℝ) (q : Plane), SmoothAt g q →
      (∀ i j, i + j ≤ ws.length → |partialXY i j g q| ≤ M) →
      |dirDeriv ws g q| ≤ (2 : ℝ) ^ ws.length * M * prodNorm ws := by
    intro ws
    induction ws with
    | nil =>
      intro g q _ hgb
      have h0 := hgb 0 0 le_rfl
      simpa [dirDeriv, partialXY, partialList, prodNorm] using h0
    | cons v ws ih =>
      intro g q hg hgb
      have hmove : dirDeriv (v :: ws) g q = dirDeriv (ws ++ [v]) g q := by
        simpa only [List.append_nil] using (dirDeriv_move_head ws [] v q hg).symm
      rw [hmove, ← congrFun (dirDeriv_append_fn ws [v] g) q]
      have hsplit : dirDeriv [v] g =ᶠ[𝓝 q]
          fun x => v.1 * partialXY 1 0 g x + v.2 * partialXY 0 1 g x := by
        filter_upwards [hg.eventually] with x hx
        have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
        change fderiv ℝ g x v = _
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rw [(dirDeriv_congr hsplit).eq_of_nhds,
        show (fun x => v.1 * partialXY 1 0 g x + v.2 * partialXY 0 1 g x) =
          (fun x => v.1 * dirDeriv [(1, 0)] g x + v.2 * dirDeriv [(0, 1)] g x) from rfl,
        dirDeriv_add ((SmoothAt.const v.1 q).mul (dirDeriv_smooth hg))
          ((SmoothAt.const v.2 q).mul (dirDeriv_smooth hg)),
        dirDeriv_const_mul v.1 (dirDeriv_smooth hg),
        dirDeriv_const_mul v.2 (dirDeriv_smooth hg)]
      have h1 := ih (partialXY 1 0 g) q (dirDeriv_smooth hg)
        (fun i j hij => by rw [partialXY_partialXY hg i j 1 0]; exact hgb (i + 1) j (by rw [List.length_cons]; omega))
      have h2 := ih (partialXY 0 1 g) q (dirDeriv_smooth hg)
        (fun i j hij => by rw [partialXY_partialXY hg i j 0 1]; exact hgb i (j + 1) (by rw [List.length_cons]; omega))
      have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      rw [List.length_cons, pow_succ, prodNorm_cons]
      calc |v.1 * dirDeriv ws (partialXY 1 0 g) q + v.2 * dirDeriv ws (partialXY 0 1 g) q|
          ≤ |v.1| * |dirDeriv ws (partialXY 1 0 g) q| + |v.2| * |dirDeriv ws (partialXY 0 1 g) q| := by
            refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        _ ≤ ‖v‖ * ((2 : ℝ) ^ ws.length * M * prodNorm ws) + ‖v‖ * ((2 : ℝ) ^ ws.length * M * prodNorm ws) :=
            add_le_add (mul_le_mul hv1 h1 (abs_nonneg _) (norm_nonneg v))
              (mul_le_mul hv2 h2 (abs_nonneg _) (norm_nonneg v))
        _ = (2 : ℝ) ^ ws.length * 2 * M * (‖v‖ * prodNorm ws) := by ring
  exact haux vs f p hf (fun i j hij => hbd i j (hij.trans hlen))

theorem dirDeriv_le_of_partialXY_pos {f : Plane → ℝ} {p : Plane} {M : ℝ} {K : ℕ}
    (hf : SmoothAt f p) (hM : 0 ≤ M)
    (hbd : ∀ i j, 1 ≤ i + j → i + j ≤ K → |partialXY i j f p| ≤ M)
    {vs : List Plane} (h1 : 1 ≤ vs.length) (hlen : vs.length ≤ K) :
    |dirDeriv vs f p| ≤ (2 : ℝ) ^ vs.length * M * prodNorm vs := by
  cases vs with
  | nil => simp at h1
  | cons v vs =>
    have hmove : dirDeriv (v :: vs) f p = dirDeriv (vs ++ [v]) f p := by
      simpa only [List.append_nil] using (dirDeriv_move_head vs [] v p hf).symm
    rw [hmove, ← congrFun (dirDeriv_append_fn vs [v] f) p]
    have hsplit : dirDeriv [v] f =ᶠ[𝓝 p]
        fun x => v.1 * partialXY 1 0 f x + v.2 * partialXY 0 1 f x := by
      filter_upwards [hf.eventually] with x hx
      have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
      change fderiv ℝ f x v = _
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
    rw [(dirDeriv_congr hsplit).eq_of_nhds,
      show (fun x => v.1 * partialXY 1 0 f x + v.2 * partialXY 0 1 f x) =
        (fun x => v.1 * dirDeriv [(1, 0)] f x + v.2 * dirDeriv [(0, 1)] f x) from rfl,
      dirDeriv_add ((SmoothAt.const v.1 p).mul (dirDeriv_smooth hf))
        ((SmoothAt.const v.2 p).mul (dirDeriv_smooth hf)),
      dirDeriv_const_mul v.1 (dirDeriv_smooth hf),
      dirDeriv_const_mul v.2 (dirDeriv_smooth hf)]
    have ha := dirDeriv_le_of_partialXY (f := partialXY 1 0 f) (p := p) (M := M) (K := vs.length)
      (dirDeriv_smooth hf) hM
      (fun i j hij => by rw [partialXY_partialXY hf i j 1 0]; exact hbd (i + 1) j (by omega) (by rw [List.length_cons] at hlen; omega))
      le_rfl
    have hb := dirDeriv_le_of_partialXY (f := partialXY 0 1 f) (p := p) (M := M) (K := vs.length)
      (dirDeriv_smooth hf) hM
      (fun i j hij => by rw [partialXY_partialXY hf i j 0 1]; exact hbd i (j + 1) (by omega) (by rw [List.length_cons] at hlen; omega))
      le_rfl
    have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    rw [List.length_cons, pow_succ, prodNorm_cons]
    calc |v.1 * dirDeriv vs (partialXY 1 0 f) p + v.2 * dirDeriv vs (partialXY 0 1 f) p|
        ≤ |v.1| * |dirDeriv vs (partialXY 1 0 f) p| + |v.2| * |dirDeriv vs (partialXY 0 1 f) p| := by
          refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      _ ≤ ‖v‖ * ((2 : ℝ) ^ vs.length * M * prodNorm vs) + ‖v‖ * ((2 : ℝ) ^ vs.length * M * prodNorm vs) :=
          add_le_add (mul_le_mul hv1 ha (abs_nonneg _) (norm_nonneg v))
            (mul_le_mul hv2 hb (abs_nonneg _) (norm_nonneg v))
      _ = (2 : ℝ) ^ vs.length * 2 * M * (‖v‖ * prodNorm vs) := by ring

private theorem dirDeriv_product_bound_mem {f g : Plane → ℝ} {p : Plane} {vs : List Plane} {A B : ℝ}
    (hf : SmoothAt f p) (hg : SmoothAt g p) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hmem : ∀ v ∈ vs, v = (1, 0) ∨ v = (0, 1))
    (hbf : ∀ us : List Plane, us.length ≤ vs.length → (∀ v ∈ us, v = (1, 0) ∨ v = (0, 1)) →
      |dirDeriv us f p| ≤ A * prodNorm us)
    (hbg : ∀ us : List Plane, us.length ≤ vs.length → (∀ v ∈ us, v = (1, 0) ∨ v = (0, 1)) →
      |dirDeriv us g p| ≤ B * prodNorm us) :
    |dirDeriv vs (fun q => f q * g q) p| ≤ (2 : ℝ) ^ vs.length * A * B * prodNorm vs := by
  induction vs generalizing f g with
  | nil =>
    simp only [dirDeriv, List.length_nil, pow_zero, one_mul, prodNorm_nil, mul_one, abs_mul]
    exact mul_le_mul (by simpa [dirDeriv, prodNorm_nil] using hbf [] le_rfl (by simp))
      (by simpa [dirDeriv, prodNorm_nil] using hbg [] le_rfl (by simp)) (abs_nonneg _) hA
  | cons v vs ih =>
    have hv : v = (1, 0) ∨ v = (0, 1) := hmem v List.mem_cons_self
    have hrest : ∀ u ∈ vs, u = (1, 0) ∨ u = (0, 1) := fun u hu => hmem u (List.mem_cons_of_mem v hu)
    have hmul_eq : dirDeriv (v :: vs) (fun q => f q * g q) p =
        dirDeriv vs (fun q => fderiv ℝ f q v * g q) p +
        dirDeriv vs (fun q => f q * fderiv ℝ g q v) p := by
      have hmove : dirDeriv (v :: vs) (fun q => f q * g q) p =
          dirDeriv (vs ++ [v]) (fun q => f q * g q) p := by
        simpa only [List.append_nil] using (dirDeriv_move_head vs [] v p (hf.mul hg)).symm
      rw [hmove, ← congrFun (dirDeriv_append_fn vs [v] (fun q => f q * g q)) p]
      have hhead : dirDeriv [v] (fun q => f q * g q) =ᶠ[𝓝 p]
          fun q => fderiv ℝ f q v * g q + f q * fderiv ℝ g q v := by
        filter_upwards [hf.eventually, hg.eventually] with q hfq hgq
        have h := ((hfq.self.differentiableAt (by simp)).hasFDerivAt.mul
          (hgq.self.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (f * g) q v = _
        rw [h]; simp [add_comm, mul_comm]
      rw [(dirDeriv_congr hhead).eq_of_nhds,
        dirDeriv_add ((hf.fderiv_apply v).mul hg) (hf.mul (hg.fderiv_apply v))]
    rw [hmul_eq]
    have h1 := ih (hf.fderiv_apply v) hg hrest
      (fun us hlen hus => by
        rw [show dirDeriv us (fun q => fderiv ℝ f q v) p = dirDeriv (us ++ [v]) f p from
          congrFun (dirDeriv_append_fn us [v] f) p]
        have h := hbf (us ++ [v]) (by simp; omega) (by
          intro u hu; rcases List.mem_append.mp hu with h' | h'
          · exact hus u h'
          · simp only [List.mem_singleton] at h'; exact h' ▸ hv)
        have hnv : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp [Prod.norm_def]
        simpa [prodNorm_append, prodNorm_cons, hnv] using h)
      (fun us hlen hus => hbg us (Nat.le_succ_of_le hlen) hus)
    have h2 := ih hf (hg.fderiv_apply v) hrest
      (fun us hlen hus => hbf us (Nat.le_succ_of_le hlen) hus)
      (fun us hlen hus => by
        rw [show dirDeriv us (fun q => fderiv ℝ g q v) p = dirDeriv (us ++ [v]) g p from
          congrFun (dirDeriv_append_fn us [v] g) p]
        have h := hbg (us ++ [v]) (by simp; omega) (by
          intro u hu; rcases List.mem_append.mp hu with h' | h'
          · exact hus u h'
          · simp only [List.mem_singleton] at h'; exact h' ▸ hv)
        have hnv : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp [Prod.norm_def]
        simpa [prodNorm_append, prodNorm_cons, hnv] using h)
    have hnv : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp [Prod.norm_def]
    rw [List.length_cons, pow_succ, prodNorm_cons, hnv, one_mul]
    calc |dirDeriv vs (fun q => fderiv ℝ f q v * g q) p +
            dirDeriv vs (fun q => f q * fderiv ℝ g q v) p|
        ≤ (2 : ℝ) ^ vs.length * A * B * prodNorm vs +
            (2 : ℝ) ^ vs.length * A * B * prodNorm vs := (abs_add_le ..).trans (add_le_add h1 h2)
      _ = (2 : ℝ) ^ vs.length * 2 * A * B * prodNorm vs := by ring

private theorem dirDeriv_fst_comp_single_local {f g : Plane → ℝ} {p : Plane}
    (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p) :
    dirDeriv [(1, 0)] (fun q => f (g q, q.2)) =ᶠ[𝓝 p]
      fun q => partialXY 1 0 f (g q, q.2) * dirDeriv [(1, 0)] g q := by
  filter_upwards [hg.eventually,
    (hg.prodMk (SmoothAt.of_contDiff contDiff_snd)).self.continuousAt.tendsto.eventually hf.eventually]
    with q hqg hqf
  have h1 := ((hqg.self.differentiableAt (by simp)).hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have h2 := ((hqf.self.differentiableAt (by simp)).hasFDerivAt.comp q h1).fderiv
  have h3 := congrArg (fun L => L (1, 0)) h2
  change fderiv ℝ (f ∘ fun x : Plane => (g x, (ContinuousLinearMap.snd ℝ ℝ ℝ) x)) q (1, 0) = _
  rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hvec : (fderiv ℝ g q (1, 0), (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0)) =
      fderiv ℝ g q (1, 0) • ((1, 0) : Plane) := by
    ext <;> simp
  rw [hvec, map_smul, smul_eq_mul, mul_comm]; rfl

theorem partialXY_fst_comp_damped_inner {f g : Plane → ℝ} {p : Plane} {M Y E : ℝ}
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hE : 0 ≤ E) (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p)
    (hbf : ∀ k l, 1 ≤ k + l → k + l ≤ 3 → |partialXY k l f (g p, p.2)| ≤ M)
    (hbg : ∀ us : List Plane, 1 ≤ us.length → us.length ≤ 3 → |dirDeriv us g p| ≤ Y * prodNorm us)
    (hbg_d : ∀ k l, 1 ≤ k → k + l ≤ 3 → |partialXY k l g p| ≤ E)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ 3) :
    |partialXY i j (fun q => f (g q, q.2)) p| ≤
      4 * (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 * E := by
  have hsm_h : SmoothAt (fun q => f (g q, q.2)) p :=
    hf.comp (f := fun q : Plane => (g q, q.2)) (hg.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hsm_f1 : SmoothAt (partialXY 1 0 f) (g p, p.2) := dirDeriv_smooth (vs := [(1, 0)]) hf
  have hsm_cf1 : SmoothAt (fun q => partialXY 1 0 f (g q, q.2)) p :=
    hsm_f1.comp (f := fun q : Plane => (g q, q.2)) (hg.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hsm_dg : SmoothAt (dirDeriv [(1, 0)] g) p := dirDeriv_smooth (vs := [(1, 0)]) hg
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => refine ih.trans ?_; cases m with | zero => simp [lowerCount] | succ n => simp [lowerCount]; nlinarith
  have hcomp_bd (us : List Plane) (hu : us.length ≤ 2) :
      |dirDeriv us (fun q => partialXY 1 0 f (g q, q.2)) p| ≤
        (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 * prodNorm us := by
    by_cases hne : us = []
    · subst hne
      have h0 := hbf 1 0 le_rfl (by omega)
      have hlc_nn : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _
      have h1Y : 1 ≤ (1 + Y) ^ 2 := one_le_pow₀ (by linarith)
      simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one]
      calc |partialXY 1 0 f (g p, p.2)| ≤ M := h0
        _ = 1 * M * 1 := by ring
        _ ≤ (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 := by
            have ha := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + (lowerCount 2 : ℝ) by linarith) hM
            have hb := mul_le_mul ha h1Y zero_le_one (by positivity)
            linarith
    · have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => partialXY 1 0 f (qw.2, qw.1.2))
        (g := g) (p := p) (vs := us) (M := M) (Y := Y)
        (hsm_f1.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
          ((SmoothAt.of_contDiff contDiff_snd).prodMk
            ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))))
        hg hne hM hY
        (fun α β _ hαβ => Branch.evalPartial_fst_swap_bound hsm_f1 α β (by
          rw [partialXY_partialXY hf β α.length 1 0]
          exact hbf (β + 1) α.length (by omega) (by omega)))
        (fun ws hw1 hw2 => hbg ws hw1 (by omega))
      refine hbd.trans ?_
      have hlc : (lowerCount us.length : ℝ) ≤ (lowerCount 2 : ℝ) := by exact_mod_cast hlc_mono hu
      have hp : (1 + Y) ^ us.length ≤ (1 + Y) ^ 2 := pow_le_pow_right₀ (by linarith) hu
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hM) hp
        (by positivity) (by have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity))
        (prodNorm_nonneg us)
  rw [Branch.partialXY_eq_swap_head hsm_h hi,
    (dirDeriv_congr (dirDeriv_fst_comp_single_local hf hg)).eq_of_nhds]
  have hmem_pl : ∀ v ∈ partialList (i - 1) j, v = (1, 0) ∨ v = (0, 1) := by
    intro v hv; simp only [partialList, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hprod := dirDeriv_product_bound_mem (vs := partialList (i - 1) j) hsm_cf1 hsm_dg
    (by have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity) hE hmem_pl
    (fun us hus _ => hcomp_bd us (by rw [partialList_length] at hus; omega))
    (fun us hus hmem_u => by
      rw [show dirDeriv us (dirDeriv [(1, 0)] g) p = dirDeriv (us ++ [(1, 0)]) g p from
        congrFun (dirDeriv_append_fn us [(1, 0)] g) p]
      have hmem_all : ∀ v ∈ us ++ [(1, 0)], v = (1, 0) ∨ v = (0, 1) := by
        intro v hv; rcases List.mem_append.mp hv with h | h
        · exact hmem_u v h
        · simp only [List.mem_singleton] at h; left; exact h
      rw [dirDeriv_eq_partialXY_of_mem hg hmem_all]
      have hne_pt : ((1, 0) : Plane) ≠ (0, 1) := by intro h; have := congrArg Prod.fst h; norm_num at this
      have hc1 : 1 ≤ (us ++ [(1, 0)]).count (1, 0) := by
        rw [List.count_append, List.count_cons_self]; omega
      have hclen : ∀ ws : List Plane, (∀ v ∈ ws, v = (1, 0) ∨ v = (0, 1)) →
          ws.count (1, 0) + ws.count (0, 1) = ws.length := by
        intro ws; induction ws with
        | nil => intro _; simp
        | cons w ws ihw =>
          intro hmw
          have hw := hmw w List.mem_cons_self
          have hws := ihw (fun u hu => hmw u (List.mem_cons_of_mem w hu))
          rcases hw with rfl | rfl
          · rw [List.count_cons_self, List.count_cons_of_ne hne_pt, List.length_cons]; omega
          · rw [List.count_cons_of_ne hne_pt.symm, List.count_cons_self, List.length_cons]; omega
      have hcl := hclen (us ++ [(1, 0)]) hmem_all
      have hlen_le : (us ++ [(1, 0)]).length ≤ 3 := by
        rw [List.length_append, List.length_singleton]; rw [partialList_length] at hus; omega
      have hpn_all : ∀ ws : List Plane, (∀ v ∈ ws, v = (1, 0) ∨ v = (0, 1)) → prodNorm ws = 1 := by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons w ws ihw =>
          intro hmw
          have hw : ‖w‖ = 1 := by rcases hmw w List.mem_cons_self with rfl | rfl <;> simp [Prod.norm_def]
          rw [prodNorm_cons, hw, one_mul]; exact ihw (fun u hu => hmw u (List.mem_cons_of_mem w hu))
      rw [hpn_all us hmem_u, mul_one]
      exact hbg_d _ _ hc1 (by omega))
  have hlen : (partialList (i - 1) j).length ≤ 2 := by rw [partialList_length]; omega
  rw [prodNorm_partialList, mul_one] at hprod
  refine hprod.trans ?_
  have h2p : (2 : ℝ) ^ (partialList (i - 1) j).length ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num) hlen).trans_eq (by norm_num)
  have hnn : 0 ≤ (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 * E := by
    have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity
  linarith [mul_le_mul_of_nonneg_right h2p hnn]

theorem partialXY_comp_neg_snd {f : Plane → ℝ} {p : Plane} (hf : SmoothAt f (p.1, -p.2)) (i j : ℕ) :
    partialXY i j (fun q : Plane => f (q.1, -q.2)) p = (-1 : ℝ) ^ j * partialXY i j f (p.1, -p.2) := by
  have hstep : ∀ (vs : List Plane) (g : Plane → ℝ) (q : Plane), SmoothAt g (q.1, -q.2) →
      (∀ v ∈ vs, v = (1, 0) ∨ v = (0, 1)) →
      dirDeriv vs (fun x : Plane => g (x.1, -x.2)) q =
        (-1 : ℝ) ^ vs.count (0, 1) * dirDeriv vs g (q.1, -q.2) := by
    intro vs
    induction vs with
    | nil => intro _ _ _ _; simp [dirDeriv]
    | cons v vs ih =>
      intro g q hg hmem
      have hv := hmem v List.mem_cons_self
      have hrest : ∀ u ∈ vs, u = (1, 0) ∨ u = (0, 1) := fun u hu => hmem u (List.mem_cons_of_mem v hu)
      have hev : dirDeriv vs (fun x : Plane => g (x.1, -x.2)) =ᶠ[𝓝 q]
          fun x : Plane => (-1 : ℝ) ^ vs.count (0, 1) * dirDeriv vs g (x.1, -x.2) := by
        have hcont : ContinuousAt (fun x : Plane => (x.1, -x.2)) q :=
          continuousAt_fst.prodMk continuousAt_snd.neg
        exact (hcont.tendsto.eventually hg.eventually).mono fun x hx => ih g x hx hrest
      change fderiv ℝ (dirDeriv vs (fun x : Plane => g (x.1, -x.2))) q v = _
      rw [hev.fderiv_eq]
      let L : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
      have hdiff_s : DifferentiableAt ℝ (dirDeriv vs g) (q.1, -q.2) :=
        (dirDeriv_smooth hg).self.differentiableAt (by simp)
      have hfL : HasFDerivAt (fun x : Plane => dirDeriv vs g (x.1, -x.2))
          ((fderiv ℝ (dirDeriv vs g) (q.1, -q.2)).comp L) q :=
        hdiff_s.hasFDerivAt.comp q L.hasFDerivAt
      have hsmul := (hfL.const_mul ((-1 : ℝ) ^ vs.count (0, 1))).fderiv
      have h1 := congrArg (fun M => M v) hsmul
      rw [h1, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hne_pt : ((1, 0) : Plane) ≠ (0, 1) := by intro h; have := congrArg Prod.fst h; norm_num at this
      rcases hv with rfl | rfl
      · rw [List.count_cons_of_ne hne_pt]
        have hLv : L (1, 0) = (1, 0) := by simp [L]
        rw [hLv]; rfl
      · rw [List.count_cons_self, pow_succ]
        have hLv : L (0, 1) = -((0, 1) : Plane) := by simp [L]
        rw [hLv, map_neg]; change (-1) ^ vs.count (0, 1) * (-fderiv ℝ (dirDeriv vs g) (q.1, -q.2) (0, 1)) = _
        rw [show dirDeriv ((0, 1) :: vs) g (q.1, -q.2) = fderiv ℝ (dirDeriv vs g) (q.1, -q.2) (0, 1) from rfl]; ring
  have hmem_pl : ∀ v ∈ partialList i j, v = (1, 0) ∨ v = (0, 1) := by
    intro v hv; simp only [partialList, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hcnt : (partialList i j).count (0, 1) = j := by
    have hne : ((1, 0) : Plane) ≠ (0, 1) := by intro h; have := congrArg Prod.fst h; norm_num at this
    rw [partialList, List.count_append, List.count_replicate,
      ite_eq_right (by simp [hne]), List.count_replicate_self, zero_add]
  unfold partialXY
  simpa only [hcnt] using hstep (partialList i j) f p hf hmem_pl

/-! ### 1D diagonal and bias-freezing derivative bounds -/

private theorem deriv_freeze_eq {F : Plane → ℝ} {a : ℝ → ℝ} {s₀ a₀ : ℝ}
    (hF : SmoothAt F (s₀, a₀)) (ha : SmoothAt a s₀) (ha0 : a s₀ = a₀) :
    deriv (fun s => F (s, a s) - F (s, a₀)) =ᶠ[𝓝 s₀]
      fun s => (partialXY 1 0 F (s, a s) - partialXY 1 0 F (s, a₀)) +
        partialXY 0 1 F (s, a s) * deriv a s := by
  have h1 : ∀ᶠ s in 𝓝 s₀, SmoothAt F (s, a s) :=
    ((continuousAt_id.prodMk ha.self.continuousAt).tendsto.eventually (by simpa [ha0] using hF.eventually))
  have h2 : ∀ᶠ s in 𝓝 s₀, SmoothAt F (s, a₀) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hF.eventually
  filter_upwards [h1, h2, ha.eventually] with s hFs hF0 has
  have hd_a := (has.self.differentiableAt (by simp)).hasDerivAt
  have hd_comp : HasDerivAt (fun t => F (t, a t))
      (fderiv ℝ F (s, a s) (1, deriv a s)) s :=
    (hFs.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hd_a)
  have hd_fix : HasDerivAt (fun t => F (t, a₀))
      (fderiv ℝ F (s, a₀) (1, 0)) s :=
    (hF0.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s a₀))
  have hlin : fderiv ℝ F (s, a s) (1, deriv a s) =
      fderiv ℝ F (s, a s) (1, 0) + fderiv ℝ F (s, a s) (0, 1) * deriv a s := by
    have hsplit : ((1, deriv a s) : Plane) = (1, 0) + deriv a s • (0, 1) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]
  change deriv ((fun t => F (t, a t)) - (fun t => F (t, a₀))) s = _
  rw [(hd_comp.sub hd_fix).deriv, hlin]
  change _ = (fderiv ℝ F (s, a s) (1, 0) - fderiv ℝ F (s, a₀) (1, 0)) +
    fderiv ℝ F (s, a s) (0, 1) * deriv a s
  ring

theorem iteratedDeriv_freeze_bias {F : Plane → ℝ} {a : ℝ → ℝ} {s₀ a₀ M E : ℝ}
    (hF : SmoothAt F (s₀, a₀)) (ha : SmoothAt a s₀) (ha0 : a s₀ = a₀)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hFbd : ∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j F (s₀, a₀)| ≤ M)
    (habd : ∀ k, 1 ≤ k → k ≤ 3 → |iteratedDeriv k a s₀| ≤ E)
    {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k (fun s => F (s, a s) - F (s, a₀)) s₀| ≤ 129 * M * E := by
  have hiter_prod_le {f g : ℝ → ℝ} {Af Bg : ℝ} (hf : SmoothAt f s₀) (hg : SmoothAt g s₀)
      (hAf : 0 ≤ Af) (hBg : 0 ≤ Bg) {m : ℕ} (hm : m ≤ 2)
      (hbf : ∀ j ≤ m, |iteratedDeriv j f s₀| ≤ Af)
      (hbg : ∀ j ≤ m, |iteratedDeriv j g s₀| ≤ Bg) :
      |iteratedDeriv m (fun s => f s * g s) s₀| ≤ 4 * Af * Bg := by
    rw [show (fun s => f s * g s) = f * g from rfl,
      iteratedDeriv_mul (hf.self.of_le (by simp)) (hg.self.of_le (by simp))]
    calc |∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * iteratedDeriv j f s₀ * iteratedDeriv (m - j) g s₀|
        ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |iteratedDeriv j f s₀| * |iteratedDeriv (m - j) g s₀| := by
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Af * Bg := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hbf j (by omega)) (Nat.cast_nonneg _))
            (hbg (m - j) (by omega)) (abs_nonneg _) (by positivity)
      _ = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * Af * Bg := by
          simp_rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ m * Af * Bg := by
          rw [show (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) =
            ((∑ j ∈ Finset.range (m + 1), m.choose j : ℕ) : ℝ) by push_cast; rfl,
            Nat.sum_range_choose]; push_cast; rfl
      _ ≤ 4 * Af * Bg := by
          have : (2 : ℝ) ^ m ≤ 4 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
          nlinarith [mul_nonneg hAf hBg]
  have hdiag (G : Plane → ℝ) (hG : SmoothAt G (s₀, a₀)) (K : ℕ) (hK : K ≤ 2)
      (hGbd : ∀ i j, i + j ≤ K → |partialXY i j G (s₀, a₀)| ≤ M) :
      ∀ j ≤ K, |iteratedDeriv j (fun s => G (s, a s)) s₀| ≤ 16 * M := by
    intro j hj
    match j with
    | 0 =>
      simp only [iteratedDeriv_zero, ha0]
      have h0 := hGbd 0 0 (Nat.zero_le _)
      simp only [partialXY, partialList, List.replicate_zero, List.append_nil, dirDeriv] at h0
      linarith
    | 1 =>
      rw [iteratedDeriv_one]
      have hd_a := (ha.self.differentiableAt (by simp)).hasDerivAt
      have hd := (by simpa [ha0] using hG.self.differentiableAt (by simp) : DifferentiableAt ℝ G (s₀, a s₀)).hasFDerivAt.comp_hasDerivAt s₀
        ((hasDerivAt_id s₀).prodMk hd_a)
      have hsplit : ((1, deriv a s₀) : Plane) = (1, 0) + deriv a s₀ • (0, 1) := by ext <;> simp
      rw [show (fun s => G (s, a s)) = G ∘ (fun s => (s, a s)) from rfl,
        (by simpa [ha0] using hd : HasDerivAt _ (fderiv ℝ G (s₀, a₀) (1, deriv a s₀)) s₀).deriv,
        hsplit, map_add, map_smul, smul_eq_mul]
      have h10 : |fderiv ℝ G (s₀, a₀) (1, 0)| ≤ M := hGbd 1 0 (by omega)
      have h01 : |fderiv ℝ G (s₀, a₀) (0, 1)| ≤ M := hGbd 0 1 (by omega)
      have ha1 : |deriv a s₀| ≤ E := by rw [← iteratedDeriv_one]; exact habd 1 le_rfl (by omega)
      calc |fderiv ℝ G (s₀, a₀) (1, 0) + deriv a s₀ * fderiv ℝ G (s₀, a₀) (0, 1)|
          ≤ |fderiv ℝ G (s₀, a₀) (1, 0)| + |deriv a s₀| * |fderiv ℝ G (s₀, a₀) (0, 1)| := by
            rw [← abs_mul]; exact abs_add_le ..
        _ ≤ M + E * M := add_le_add h10 (mul_le_mul ha1 h01 (abs_nonneg _) hE)
        _ ≤ 16 * M := by nlinarith
    | 2 =>
      -- `deriv (s ↦ G (s, a s)) =ᶠ (s ↦ ∂₁ G (s, a s) + ∂₂ G (s, a s) * a'(s))`
      have hG1 : SmoothAt (partialXY 1 0 G) (s₀, a₀) := dirDeriv_smooth hG
      have hG2 : SmoothAt (partialXY 0 1 G) (s₀, a₀) := dirDeriv_smooth hG
      have hdeq : deriv (fun s => G (s, a s)) =ᶠ[𝓝 s₀]
          fun s => partialXY 1 0 G (s, a s) + partialXY 0 1 G (s, a s) * deriv a s := by
        have hnear_G := (continuousAt_id.prodMk ha.self.continuousAt).tendsto.eventually
          (by simpa [ha0] using hG.eventually)
        filter_upwards [hnear_G, ha.eventually] with s hGs has
        have hd_a := (has.self.differentiableAt (by simp)).hasDerivAt
        have hd := (hGs.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk hd_a)
        have hsplit : ((1, deriv a s) : Plane) = (1, 0) + deriv a s • (0, 1) := by ext <;> simp
        rw [show (fun s => G (s, a s)) = G ∘ (fun x => (id x, a x)) from rfl,
          hd.deriv, hsplit, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
      have hstep1 {H : Plane → ℝ} (hH : SmoothAt H (s₀, a₀))
          (hHbd : ∀ i j, i + j ≤ 1 → |partialXY i j H (s₀, a₀)| ≤ M) :
          |deriv (fun s => H (s, a s)) s₀| ≤ 2 * M := by
        have hd_a := (ha.self.differentiableAt (by simp)).hasDerivAt
        have hd : HasDerivAt (fun x => H (x, a x)) (fderiv ℝ H (s₀, a₀) (1, deriv a s₀)) s₀ := by
          have h := (by simpa [ha0] using hH.self.differentiableAt (by simp) :
            DifferentiableAt ℝ H (s₀, a s₀)).hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk hd_a)
          simpa [ha0, Function.comp_def] using h
        have hsplit : ((1, deriv a s₀) : Plane) = (1, 0) + deriv a s₀ • (0, 1) := by ext <;> simp
        rw [hd.deriv, hsplit, map_add, map_smul, smul_eq_mul]
        have h10 : |fderiv ℝ H (s₀, a₀) (1, 0)| ≤ M := hHbd 1 0 (by omega)
        have h01 : |fderiv ℝ H (s₀, a₀) (0, 1)| ≤ M := hHbd 0 1 (by omega)
        have ha1 : |deriv a s₀| ≤ E := by rw [← iteratedDeriv_one]; exact habd 1 le_rfl (by omega)
        calc |fderiv ℝ H (s₀, a₀) (1, 0) + deriv a s₀ * fderiv ℝ H (s₀, a₀) (0, 1)|
            ≤ M + E * M := (abs_add_le ..).trans (add_le_add h10 (by rw [abs_mul]; exact mul_le_mul ha1 h01 (abs_nonneg _) hE))
          _ ≤ 2 * M := by nlinarith
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq]
      have hsm1 : SmoothAt (fun s => partialXY 1 0 G (s, a s)) s₀ :=
        SmoothAt.comp (g := partialXY 1 0 G) (f := fun s => (s, a s)) (by simpa [ha0] using hG1)
          ((SmoothAt.of_contDiff contDiff_id).prodMk ha)
      have hsm2 : SmoothAt (fun s => partialXY 0 1 G (s, a s)) s₀ :=
        SmoothAt.comp (g := partialXY 0 1 G) (f := fun s => (s, a s)) (by simpa [ha0] using hG2)
          ((SmoothAt.of_contDiff contDiff_id).prodMk ha)
      have hsmda : SmoothAt (deriv a) s₀ := ha.mono fun _ h => h.derivWithin (by simp)
      have hsum := ((hsm1.self.differentiableAt (by simp)).hasDerivAt.add
        ((hsm2.self.differentiableAt (by simp)).hasDerivAt.mul (hsmda.self.differentiableAt (by simp)).hasDerivAt)).deriv
      rw [show (fun s => partialXY 1 0 G (s, a s) + partialXY 0 1 G (s, a s) * deriv a s) =
        (fun s => partialXY 1 0 G (s, a s)) + ((fun s => partialXY 0 1 G (s, a s)) * deriv a) from rfl, hsum]
      have hb1 : |deriv (fun s => partialXY 1 0 G (s, a s)) s₀| ≤ 2 * M :=
        hstep1 hG1 (fun i j hij => by rw [partialXY_partialXY hG i j 1 0]; exact hGbd (i + 1) j (by omega))
      have hb2d : |deriv (fun s => partialXY 0 1 G (s, a s)) s₀| ≤ 2 * M :=
        hstep1 hG2 (fun i j hij => by rw [partialXY_partialXY hG i j 0 1]; exact hGbd i (j + 1) (by omega))
      have hb20 : |partialXY 0 1 G (s₀, a s₀)| ≤ M := by rw [ha0]; exact hGbd 0 1 (by omega)
      have hda1 : |deriv a s₀| ≤ E := by rw [← iteratedDeriv_one]; exact habd 1 le_rfl (by omega)
      have hda2 : |deriv (deriv a) s₀| ≤ E := by
        rw [show deriv (deriv a) s₀ = iteratedDeriv 2 a s₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact habd 2 (by omega) (by omega)
      calc |deriv (fun s => partialXY 1 0 G (s, a s)) s₀ +
              (deriv (fun s => partialXY 0 1 G (s, a s)) s₀ * deriv a s₀ +
                partialXY 0 1 G (s₀, a s₀) * deriv (deriv a) s₀)|
          ≤ 2 * M + (2 * M * E + M * E) := by
            refine (abs_add_le ..).trans (add_le_add hb1 ?_)
            refine (abs_add_le ..).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul hb2d hda1 (abs_nonneg _) (by positivity)
            · rw [abs_mul]; exact mul_le_mul hb20 hda2 (abs_nonneg _) hM
        _ ≤ 16 * M := by nlinarith
    | _ + 3 => omega
  match k with
  | 0 => simp [iteratedDeriv_zero, ha0]; positivity
  | k' + 1 =>
    have hk' : k' ≤ 2 := by omega
    have hsm_a_pair : SmoothAt (fun s => (s, a s)) s₀ := (SmoothAt.of_contDiff contDiff_id).prodMk ha
    have hrec (G : Plane → ℝ) (hG : SmoothAt G (s₀, a₀)) (m : ℕ) (hm : m ≤ 2)
        (hGbd : ∀ i j, 1 ≤ i + j → i + j ≤ m + 1 → |partialXY i j G (s₀, a₀)| ≤ M) :
        |iteratedDeriv (m + 1) (fun s => G (s, a s) - G (s, a₀)) s₀| ≤ 129 * M * E := by
      have hm_aux : ∀ (r : ℕ) (H : Plane → ℝ), SmoothAt H (s₀, a₀) → r ≤ 2 →
          (∀ i j, 1 ≤ i + j → i + j ≤ r + 1 → |partialXY i j H (s₀, a₀)| ≤ M) →
          |iteratedDeriv (r + 1) (fun s => H (s, a s) - H (s, a₀)) s₀| ≤
            (if r = 0 then 1 else if r = 1 then 65 else 129) * M * E := by
        intro r
        induction r with
        | zero =>
          intro H hH _ hHbd
          rw [iteratedDeriv_one, (deriv_freeze_eq hH ha ha0).eq_of_nhds, ha0, sub_self, zero_add,
            abs_mul, ← iteratedDeriv_one]
          have h01 := hHbd 0 1 le_rfl (by omega)
          have h1 := habd 1 le_rfl (by omega)
          have := mul_le_mul h01 h1 (abs_nonneg _) hM
          simpa only [↓reduceIte, one_mul] using this
        | succ r ihr =>
          intro H hH hr hHbd
          rw [iteratedDeriv_succ', (deriv_freeze_eq hH ha ha0).iteratedDeriv_eq (r + 1)]
          have hH1 : SmoothAt (partialXY 1 0 H) (s₀, a₀) := dirDeriv_smooth hH
          have hH2 : SmoothAt (partialXY 0 1 H) (s₀, a₀) := dirDeriv_smooth hH
          have hsm1 : SmoothAt (fun s => partialXY 1 0 H (s, a s) - partialXY 1 0 H (s, a₀)) s₀ :=
            (SmoothAt.comp (g := partialXY 1 0 H) (f := fun s => (s, a s)) (by simpa [ha0] using hH1) hsm_a_pair).sub
              (hH1.comp (f := fun s => (s, a₀)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ _)))
          have hsm2 : SmoothAt (fun s => partialXY 0 1 H (s, a s) * deriv a s) s₀ :=
            (SmoothAt.comp (g := partialXY 0 1 H) (f := fun s => (s, a s)) (by simpa [ha0] using hH2) hsm_a_pair).mul
              (ha.mono fun _ h => h.derivWithin (by simp))
          rw [show (fun s => (partialXY 1 0 H (s, a s) - partialXY 1 0 H (s, a₀)) +
              partialXY 0 1 H (s, a s) * deriv a s) =
            (fun s => partialXY 1 0 H (s, a s) - partialXY 1 0 H (s, a₀)) +
            (fun s => partialXY 0 1 H (s, a s) * deriv a s) from rfl]
          have hadd : iteratedDeriv (r + 1)
              ((fun s => partialXY 1 0 H (s, a s) - partialXY 1 0 H (s, a₀)) +
               (fun s => partialXY 0 1 H (s, a s) * deriv a s)) s₀ =
              iteratedDeriv (r + 1) (fun s => partialXY 1 0 H (s, a s) - partialXY 1 0 H (s, a₀)) s₀ +
              iteratedDeriv (r + 1) (fun s => partialXY 0 1 H (s, a s) * deriv a s) s₀ :=
            iteratedDeriv_add (hsm1.self.of_le (by simp)) (hsm2.self.of_le (by simp))
          rw [hadd]
          have hb_rec := ihr (partialXY 1 0 H) hH1 (by omega)
            (fun i j h1 h2 => by rw [partialXY_partialXY hH i j 1 0]; exact hHbd (i + 1) j (by omega) (by omega))
          have hprod := hiter_prod_le
            (SmoothAt.comp (g := partialXY 0 1 H) (f := fun s => (s, a s)) (by simpa [ha0] using hH2) hsm_a_pair)
            (ha.mono fun _ h => h.derivWithin (by simp))
            (by positivity : 0 ≤ 16 * M) hE (m := r + 1) (by omega)
            (fun j hj => hdiag (partialXY 0 1 H) hH2 (r + 1) (by omega)
              (fun i l hil => by
                rw [partialXY_partialXY hH i l 0 1]
                exact hHbd i (l + 1) (by omega) (by omega))
              j hj)
            (fun j hj => by
              rw [show iteratedDeriv j (deriv a) s₀ = iteratedDeriv (j + 1) a s₀ from
                (congrFun iteratedDeriv_succ' s₀).symm]
              exact habd (j + 1) (by omega) (by omega))
          have htri := (abs_add_le ..).trans (add_le_add hb_rec hprod)
          cases r with
          | zero => norm_num at htri ⊢; linarith
          | succ r' =>
            have hr0 : r' = 0 := by omega
            subst hr0
            norm_num at htri ⊢
            linarith
      have h := hm_aux m G hG hm hGbd
      have hle : (if m = 0 then (1 : ℝ) else if m = 1 then 65 else 129) ≤ 129 := by split_ifs <;> norm_num
      exact h.trans (by nlinarith [mul_nonneg hM hE])
    exact hrec F hF k' hk' (fun i j h1 h2 => hFbd i j h1 (by omega))

theorem iteratedDeriv_comp_flat_1d {F : Plane → ℝ} {a : ℝ → ℝ} {s₀ a₀ M E_F E : ℝ}
    (hF : SmoothAt F (s₀, a₀)) (ha : SmoothAt a s₀) (ha0 : a s₀ = a₀)
    (hM : 0 ≤ M) (_hEF : 0 ≤ E_F) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hFbd : ∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j F (s₀, a₀)| ≤ M)
    (hF_flat : ∀ i, 1 ≤ i → i ≤ 3 → |partialXY i 0 F (s₀, a₀)| ≤ E_F)
    (habd : ∀ k, 1 ≤ k → k ≤ 3 → |iteratedDeriv k a s₀| ≤ E)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    |iteratedDeriv k (fun s => F (s, a s)) s₀| ≤ E_F + 129 * M * E := by
  have hsm_c : SmoothAt (fun s => F (s, a s)) s₀ :=
    SmoothAt.comp (g := F) (f := fun s => (s, a s)) (by simpa [ha0] using hF)
      ((SmoothAt.of_contDiff contDiff_id).prodMk ha)
  have hsm_f : SmoothAt (fun s => F (s, a₀)) s₀ :=
    hF.comp (f := fun s => (s, a₀)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ _))
  have hsplit : (fun s => F (s, a s)) = (fun s => F (s, a₀)) + (fun s => F (s, a s) - F (s, a₀)) := by
    funext s; simp
  rw [hsplit, iteratedDeriv_add (hsm_f.self.of_le (by simp)) ((hsm_c.sub hsm_f).self.of_le (by simp))]
  have hfix : iteratedDeriv k (fun s => F (s, a₀)) s₀ = partialXY k 0 F (s₀, a₀) := by
    rw [partialXY, Branch.dirDeriv_fst_slice_eq hF]
    have hrep : ∀ (r : ℕ) (g : ℝ → ℝ) (x : ℝ), dirDeriv (List.replicate r (1 : ℝ)) g x = iteratedDeriv r g x := by
      intro r; induction r with
      | zero => intro _ _; simp [dirDeriv]
      | succ r ih =>
        intro g x; rw [List.replicate_succ, iteratedDeriv_succ]
        change fderiv ℝ (dirDeriv (List.replicate r (1 : ℝ)) g) x 1 = _
        have : dirDeriv (List.replicate r (1 : ℝ)) g = iteratedDeriv r g := funext (ih g)
        rw [this]; rfl
    exact (hrep k (fun e => F (e, a₀)) s₀).symm
  have h1 : |iteratedDeriv k (fun s => F (s, a₀)) s₀| ≤ E_F := by rw [hfix]; exact hF_flat k hk1 hk3
  have h2 := iteratedDeriv_freeze_bias hF ha ha0 hM hE hE1 hFbd habd hk3
  exact (abs_add_le ..).trans (add_le_add h1 h2)

theorem abs_list_prod_eq_prodNorm (α : List ℝ) : |α.prod| = prodNorm α := by
  induction α with
  | nil => simp [prodNorm]
  | cons r α ih => simp [prodNorm_cons, Real.norm_eq_abs, ih, abs_mul]

theorem dirDeriv_real_eq (α : List ℝ) {g : ℝ → ℝ} {x : ℝ} (hg : SmoothAt g x) :
    dirDeriv α g x = α.prod * iteratedDeriv α.length g x := by
  induction α generalizing x with
  | nil => simp [dirDeriv]
  | cons r α ih =>
    have hev : dirDeriv α g =ᶠ[𝓝 x] fun t => α.prod * iteratedDeriv α.length g t :=
      hg.eventually.mono fun t ht => ih ht
    change fderiv ℝ (dirDeriv α g) x r = _
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ (iteratedDeriv α.length g) x := by
      have hcd : ContDiffAt ℝ ∞ (iteratedDeriv α.length g) x := by
        have hrec : ∀ (n : ℕ) (h : ℝ → ℝ), SmoothAt h x → SmoothAt (iteratedDeriv n h) x := by
          intro n; induction n with
          | zero => intro h hh; exact hh
          | succ n ihn =>
            intro h hh
            rw [iteratedDeriv_succ]
            exact (ihn h hh).mono fun _ hy => hy.derivWithin (by simp)
        exact (hrec α.length g hg).self
      exact hcd.differentiableAt (by simp)
    have hfd := (hd.hasDerivAt.const_mul α.prod).hasFDerivAt.fderiv
    have h1 := congrArg (fun L => L r) hfd
    rw [h1, List.prod_cons, List.length_cons, iteratedDeriv_succ]
    simp [mul_left_comm, mul_comm]

theorem evalPartial_real_eq_partialXY {F : Plane → ℝ} {s₀ a₀ : ℝ} (hF : SmoothAt F (s₀, a₀))
    (α : List ℝ) (β : ℕ) :
    |evalPartial F α β s₀ a₀| = |partialXY α.length β F (s₀, a₀)| * prodNorm α := by
  have h1d : SmoothAt (fun s => iteratedDeriv β (fun y => F (s, y)) a₀) s₀ :=
    (evalPartial_smooth (α := []) (β := β) hF).comp (f := fun s : ℝ => (s, a₀))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ _))
  have hrep : ∀ (k : ℕ) (G : Plane → ℝ) (q : Plane), SmoothAt G q →
      iteratedDeriv k (fun s => G (s, q.2)) q.1 = partialXY k 0 G q := by
    intro k G q hG
    rw [partialXY, Branch.dirDeriv_fst_slice_eq hG]
    have h := dirDeriv_real_eq (List.replicate k (1 : ℝ))
      (hG.comp (f := fun s : ℝ => (s, q.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const q.2 _)))
    simpa [List.prod_replicate, List.length_replicate] using h.symm
  have hβ_eq : (fun s => iteratedDeriv β (fun y => F (s, y)) a₀) =ᶠ[𝓝 s₀]
      fun s => partialXY 0 β F (s, a₀) := by
    have hnear := (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hF.eventually
    exact hnear.mono fun s hs => by
      have hsnd : ∀ (m : ℕ) (q : Plane), SmoothAt F q →
          iteratedDeriv m (fun y => F (q.1, y)) q.2 = dirDeriv (List.replicate m (0, 1)) F q := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro q hq
          have hn : ∀ᶠ y in 𝓝 q.2, SmoothAt F (q.1, y) :=
            (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hq.eventually
          have he : iteratedDeriv m (fun y => F (q.1, y)) =ᶠ[𝓝 q.2]
              fun y => dirDeriv (List.replicate m (0, 1)) F (q.1, y) :=
            hn.mono fun y hy => ihm (q.1, y) hy
          rw [iteratedDeriv_succ, he.deriv_eq, List.replicate_succ]
          exact deriv_snd_eq (dirDeriv_smooth hq).self
      simpa [partialXY, partialList] using hsnd β (s, a₀) hs
  have hsm_0b : SmoothAt (partialXY 0 β F) (s₀, a₀) := dirDeriv_smooth hF
  have hlhs : evalPartial F α β s₀ a₀ = α.prod * partialXY α.length β F (s₀, a₀) := by
    rw [evalPartial, dirDeriv_real_eq α h1d, hβ_eq.iteratedDeriv_eq α.length,
      hrep α.length (partialXY 0 β F) (s₀, a₀) hsm_0b, partialXY_partialXY hF α.length 0 0 β,
      add_zero, zero_add]
  rw [hlhs, abs_mul, abs_list_prod_eq_prodNorm, mul_comm]

theorem iteratedDeriv_comp_small_1d {f g : ℝ → ℝ} {z₀ M E : ℝ}
    (hf : SmoothAt f (g z₀)) (hg : SmoothAt g z₀)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hbf : ∀ k, 1 ≤ k → k ≤ 3 → |iteratedDeriv k f (g z₀)| ≤ M)
    (hbg : ∀ k, 1 ≤ k → k ≤ 3 → |iteratedDeriv k g z₀| ≤ E)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    |iteratedDeriv k (fun z => f (g z)) z₀| ≤ 5 * M * E := by
  have hd1_eq : deriv (fun z => f (g z)) =ᶠ[𝓝 z₀] fun z => deriv f (g z) * deriv g z := by
    have hnf := hg.self.continuousAt.tendsto.eventually hf.eventually
    filter_upwards [hnf, hg.eventually] with z hfz hgz
    exact ((hfz.self.differentiableAt (by simp)).hasDerivAt.comp z
      (hgz.self.differentiableAt (by simp)).hasDerivAt).deriv
  have hsm_f' : SmoothAt (deriv f) (g z₀) := hf.mono fun _ h => h.derivWithin (by simp)
  have hsm_g' : SmoothAt (deriv g) z₀ := hg.mono fun _ h => h.derivWithin (by simp)
  have hsm_f'' : SmoothAt (deriv (deriv f)) (g z₀) := hsm_f'.mono fun _ h => h.derivWithin (by simp)
  have hsm_g'' : SmoothAt (deriv (deriv g)) z₀ := hsm_g'.mono fun _ h => h.derivWithin (by simp)
  have hsm_cf' : SmoothAt (fun z => deriv f (g z)) z₀ := hsm_f'.comp hg
  have hsm_cf'' : SmoothAt (fun z => deriv (deriv f) (g z)) z₀ := hsm_f''.comp hg
  have hfb1 : |deriv f (g z₀)| ≤ M := by rw [← iteratedDeriv_one]; exact hbf 1 le_rfl (by omega)
  have hfb2 : |deriv (deriv f) (g z₀)| ≤ M := by
    rw [show deriv (deriv f) (g z₀) = iteratedDeriv 2 f (g z₀) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hbf 2 (by omega) (by omega)
  have hfb3 : |deriv (deriv (deriv f)) (g z₀)| ≤ M := by
    rw [show deriv (deriv (deriv f)) (g z₀) = iteratedDeriv 3 f (g z₀) by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    exact hbf 3 (by omega) (by omega)
  have hgb1 : |deriv g z₀| ≤ E := by rw [← iteratedDeriv_one]; exact hbg 1 le_rfl (by omega)
  have hgb2 : |deriv (deriv g) z₀| ≤ E := by
    rw [show deriv (deriv g) z₀ = iteratedDeriv 2 g z₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hbg 2 (by omega) (by omega)
  have hgb3 : |deriv (deriv (deriv g)) z₀| ≤ E := by
    rw [show deriv (deriv (deriv g)) z₀ = iteratedDeriv 3 g z₀ by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    exact hbg 3 (by omega) (by omega)
  match k with
  | 0 => omega
  | 1 =>
    rw [iteratedDeriv_one, hd1_eq.eq_of_nhds, abs_mul]
    exact (mul_le_mul hfb1 hgb1 (abs_nonneg _) hM).trans (by nlinarith [mul_nonneg hM hE])
  | 2 =>
    have hd2 := ((hsm_cf'.self.differentiableAt (by simp)).hasDerivAt.mul
      (hsm_g'.self.differentiableAt (by simp)).hasDerivAt).deriv
    have hdfc := ((hsm_f'.self.differentiableAt (by simp)).hasDerivAt.comp z₀
      (hg.self.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv_eq,
      show (fun z => deriv f (g z) * deriv g z) = (fun z => deriv f (g z)) * deriv g from rfl,
      hd2, show deriv (fun z => deriv f (g z)) z₀ = deriv (deriv f) (g z₀) * deriv g z₀ from hdfc]
    calc |(deriv (deriv f) (g z₀) * deriv g z₀) * deriv g z₀ + deriv f (g z₀) * deriv (deriv g) z₀|
        ≤ |deriv (deriv f) (g z₀)| * |deriv g z₀| * |deriv g z₀| + |deriv f (g z₀)| * |deriv (deriv g) z₀| := by
          refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> simp [abs_mul]
      _ ≤ M * E * E + M * E := add_le_add
          (mul_le_mul (mul_le_mul hfb2 hgb1 (abs_nonneg _) hM) hgb1 (abs_nonneg _) (by positivity))
          (mul_le_mul hfb1 hgb2 (abs_nonneg _) hM)
      _ ≤ 5 * M * E := by nlinarith [mul_nonneg hM hE]
  | 3 =>
    have hd2_eq : deriv (fun z => deriv f (g z) * deriv g z) =ᶠ[𝓝 z₀]
        fun z => deriv (deriv f) (g z) * (deriv g z) ^ 2 + deriv f (g z) * deriv (deriv g) z := by
      have hnf := hg.self.continuousAt.tendsto.eventually hsm_f'.eventually
      filter_upwards [hnf, hg.eventually] with z hfz hgz
      have hcd := ((hfz.self.differentiableAt (by simp)).hasDerivAt.comp z
        (hgz.self.differentiableAt (by simp)).hasDerivAt)
      have hgd := ((hgz.self.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
      have hm' : deriv (fun t => deriv f (g t) * deriv g t) z =
          deriv (deriv f) (g z) * deriv g z * deriv g z + deriv f (g z) * deriv (deriv g) z :=
        (hcd.mul hgd).deriv
      rw [hm']; ring
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv.deriv_eq, hd2_eq.deriv_eq]
    have hd_f' := ((hsm_f'.self.differentiableAt (by simp)).hasDerivAt.comp z₀
      (hg.self.differentiableAt (by simp)).hasDerivAt)
    have hd_f'' := ((hsm_f''.self.differentiableAt (by simp)).hasDerivAt.comp z₀
      (hg.self.differentiableAt (by simp)).hasDerivAt)
    have hd_g' := (hsm_g'.self.differentiableAt (by simp)).hasDerivAt
    have hd_g'' := (hsm_g''.self.differentiableAt (by simp)).hasDerivAt
    have hd_sq : HasDerivAt (fun z => (deriv g z) ^ 2) (2 * deriv g z₀ * deriv (deriv g) z₀) z₀ :=
      (hd_g'.pow 2).congr_deriv (by ring)
    have hfin := ((hd_f''.mul hd_sq).add (hd_f'.mul hd_g'')).deriv
    change |deriv (fun z => deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z) z₀| ≤ _
    rw [show (fun z => deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z) =
      (deriv (deriv f) ∘ g * fun z => deriv g z ^ 2) + deriv f ∘ g * deriv (deriv g) from rfl, hfin]
    have h1 := mul_le_mul (mul_le_mul hfb3 hgb1 (abs_nonneg _) hM)
      (pow_le_pow_left₀ (abs_nonneg _) hgb1 2) (by positivity) (by positivity)
    have h2 := mul_le_mul (mul_le_mul hfb2 hgb1 (abs_nonneg _) hM) hgb2 (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul hfb1 hgb3 (abs_nonneg _) hM
    have htri : |deriv (deriv (deriv f)) (g z₀) * deriv g z₀ * deriv g z₀ ^ 2 +
        deriv (deriv f) (g z₀) * (2 * deriv g z₀ * deriv (deriv g) z₀) +
        (deriv (deriv f) (g z₀) * deriv g z₀ * deriv (deriv g) z₀ + deriv f (g z₀) * deriv (deriv (deriv g)) z₀)| ≤
        |deriv (deriv (deriv f)) (g z₀)| * |deriv g z₀| * |deriv g z₀| ^ 2 +
        2 * (|deriv (deriv f) (g z₀)| * |deriv g z₀| * |deriv (deriv g) z₀|) +
        (|deriv (deriv f) (g z₀)| * |deriv g z₀| * |deriv (deriv g) z₀| + |deriv f (g z₀)| * |deriv (deriv (deriv g)) z₀|) := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · refine (abs_add_le ..).trans (add_le_add ?_ ?_)
        · simp [abs_mul, abs_pow]
        · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      · refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> simp [abs_mul]
    have hE2 : E ^ 2 ≤ E := by nlinarith
    refine htri.trans ?_
    nlinarith [h1, h2, h3, hE2, mul_nonneg hM hE, mul_nonneg (mul_nonneg hM hE) (sub_nonneg.mpr hE1)]
  | _ + 4 => omega

theorem SmoothAt.neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {p : X}
    (hf : SmoothAt f p) : SmoothAt (fun q => -f q) p :=
  hf.mono fun _ h => h.neg

theorem SmoothAt.deriv {f : ℝ → ℝ} {s : ℝ} (hf : SmoothAt f s) : SmoothAt (deriv f) s :=
  hf.mono fun _ h => h.derivWithin (m := ∞) (by simp)

theorem SmoothAt.inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {p : X}
    (hf : SmoothAt f p) (hne : f p ≠ 0) : SmoothAt (fun q => (f q)⁻¹) p :=
  (hf.and (hf.self.continuousAt.eventually_ne hne)).mono fun _ ⟨h1, h2⟩ => h1.inv h2

theorem logOp_iter_sub {f g : ℝ → ℝ} {s₀ : ℝ} (hf : SmoothAt f s₀) (hg : SmoothAt g s₀)
    {k : ℕ} (hk : k ≤ 2) :
    logOp^[k] (fun s => f s - g s) s₀ = logOp^[k] f s₀ - logOp^[k] g s₀ := by
  match k with
  | 0 => rfl
  | 1 => exact logOp_sub hf hg
  | 2 =>
    have heq : logOp (fun s => f s - g s) =ᶠ[𝓝 s₀] fun s => logOp f s - logOp g s :=
      (hf.eventually.and hg.eventually).mono fun _ ⟨hfs, hgs⟩ => logOp_sub hfs hgs
    change logOp (logOp (fun s => f s - g s)) s₀ = logOp (logOp f) s₀ - logOp (logOp g) s₀
    rw [(logOp_congr heq).eq_of_nhds]
    exact logOp_sub hf.logOp hg.logOp
  | _ + 3 => omega

theorem iteratedDeriv_mul_le2 {f g : ℝ → ℝ} {s₀ A B : ℝ}
    (hf : SmoothAt f s₀) (hg : SmoothAt g s₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_bd : ∀ j ≤ 2, |iteratedDeriv j f s₀| ≤ A)
    (hg_bd : ∀ j ≤ 2, |iteratedDeriv j g s₀| ≤ B)
    {k : ℕ} (hk : k ≤ 2) :
    |iteratedDeriv k (fun s => f s * g s) s₀| ≤ 4 * A * B := by
  have hmul : iteratedDeriv k (fun s => f s * g s) s₀ =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i f s₀ * iteratedDeriv (k - i) g s₀ := by
    have h := iteratedDeriv_mul (x := s₀) (n := k) (hf.self.of_le (by simp)) (hg.self.of_le (by simp))
    change iteratedDeriv k (f * g) s₀ = _
    simpa only [nsmul_eq_mul] using h
  rw [hmul]
  match k with
  | 0 =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self, abs_mul]
    nlinarith [mul_le_mul (hf_bd 0 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA, mul_nonneg hA hB]
  | 1 =>
    rw [show (1 : ℕ) + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    nlinarith [mul_le_mul (hf_bd 0 (by omega)) (hg_bd 1 (by omega)) (abs_nonneg _) hA,
      mul_le_mul (hf_bd 1 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA, mul_nonneg hA hB]
  | 2 =>
    rw [show (2 : ℕ) + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc : (Nat.choose 2 0 : ℝ) = 1 ∧ (Nat.choose 2 1 : ℝ) = 2 ∧ (Nat.choose 2 2 : ℝ) = 1 := by
      norm_num
    rw [hc.1, hc.2.1, hc.2.2, show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      show (2 : ℕ) - 2 = 0 from rfl, one_mul, one_mul]
    have h0 := mul_le_mul (hf_bd 0 (by omega)) (hg_bd 2 (by omega)) (abs_nonneg _) hA
    have h1 := mul_le_mul (hf_bd 1 (by omega)) (hg_bd 1 (by omega)) (abs_nonneg _) hA
    have h2 := mul_le_mul (hf_bd 2 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  | _ + 3 => omega

theorem iteratedDeriv_inv_sqrt2_le2 {s₀ : ℝ} (hs1 : 1 ≤ s₀) :
    SmoothAt (fun s => (2 * √(2 * s))⁻¹) s₀ ∧
      ∀ k ≤ 2, |iteratedDeriv k (fun s => (2 * √(2 * s))⁻¹) s₀| ≤ 1 := by
  have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
  have hrew : (fun s => (2 * √(2 * s))⁻¹) =ᶠ[𝓝 s₀] fun s => (2 * √2)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs0] with s hs
    have hs' : 0 < s := hs
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hs'.le, ← mul_assoc, mul_inv, Real.sqrt_eq_rpow s]
  have hsm_rpow : SmoothAt (fun s : ℝ => (2 * √2)⁻¹ * s ^ (-(1 / 2 : ℝ))) s₀ :=
    (SmoothAt.const _ s₀).mul (SmoothAt.of_contDiffOn isOpen_Ioi
      (fun x hx => (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt) hs0)
  have hsm : SmoothAt (fun s => (2 * √(2 * s))⁻¹) s₀ := hsm_rpow.congr hrew.symm
  have hd1 : deriv (fun s : ℝ => (2 * √2)⁻¹ * s ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 s₀]
      fun s => -(4 * √2)⁻¹ * s ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs0] with s hs
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs)) (p := -(1 / 2 : ℝ))).const_mul (2 * √2)⁻¹).deriv
    rw [hd, show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hd2 : deriv (fun s : ℝ => -(4 * √2)⁻¹ * s ^ (-(3 / 2 : ℝ))) =ᶠ[𝓝 s₀]
      fun s => (3 / (8 * √2)) * s ^ (-(5 / 2 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs0] with s hs
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs)) (p := -(3 / 2 : ℝ))).const_mul (-(4 * √2)⁻¹)).deriv
    rw [hd, show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
  have hsq2_ge1 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hrp_le1 (r : ℝ) (hr : r ≤ 0) : s₀ ^ r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 hr
  refine ⟨hsm, fun k hk => ?_⟩
  rw [hrew.iteratedDeriv_eq k]
  match k with
  | 0 =>
    simp only [iteratedDeriv_zero]
    rw [abs_of_nonneg (by positivity)]
    have h1 : (2 * √2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [hrp_le1 (-(1 / 2 : ℝ)) (by norm_num), Real.rpow_pos_of_pos hs0 (-(1 / 2 : ℝ))]
  | 1 =>
    rw [iteratedDeriv_one, hd1.eq_of_nhds, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have h1 : (4 * √2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [hrp_le1 (-(3 / 2 : ℝ)) (by norm_num), Real.rpow_pos_of_pos hs0 (-(3 / 2 : ℝ))]
  | 2 =>
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, hd2.eq_of_nhds,
      abs_of_nonneg (by positivity)]
    have h1 : 3 / (8 * √2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [hrp_le1 (-(5 / 2 : ℝ)) (by norm_num), Real.rpow_pos_of_pos hs0 (-(5 / 2 : ℝ))]
  | _ + 3 => omega

theorem iteratedDeriv_comp_pair_le2 {H : Plane → ℝ} {f g : ℝ → ℝ} {s₀ M Y : ℝ}
    (hH : SmoothAt H (f s₀, g s₀)) (hf : SmoothAt f s₀) (hg : SmoothAt g s₀)
    (hM : 0 ≤ M) (hY : 1 ≤ Y)
    (hHbd : ∀ i j, i + j ≤ 2 → |partialXY i j H (f s₀, g s₀)| ≤ M)
    (hfg : ∀ k, 1 ≤ k → k ≤ 2 → |iteratedDeriv k f s₀| ≤ Y ∧ |iteratedDeriv k g s₀| ≤ Y)
    {k : ℕ} (hk : k ≤ 2) :
    |iteratedDeriv k (fun s => H (f s, g s)) s₀| ≤ 10 * M * Y ^ 2 := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith
  have hstep1 (G : Plane → ℝ) (hG : SmoothAt G (f s₀, g s₀))
      (hGbd : ∀ i j, i + j ≤ 1 → |partialXY i j G (f s₀, g s₀)| ≤ M) :
      |deriv (fun s => G (f s, g s)) s₀| ≤ 2 * M * Y := by
    have hdf := (hf.self.differentiableAt (by simp)).hasDerivAt
    have hdg := (hg.self.differentiableAt (by simp)).hasDerivAt
    have hd := (hG.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀ (hdf.prodMk hdg)
    have hsp : ((deriv f s₀, deriv g s₀) : Plane) = deriv f s₀ • (1, 0) + deriv g s₀ • (0, 1) := by
      ext <;> simp
    rw [show (fun s => G (f s, g s)) = G ∘ (fun s => (f s, g s)) from rfl, hd.deriv, hsp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hf1 : |deriv f s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).1
    have hg1 : |deriv g s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).2
    have h10 : |fderiv ℝ G (f s₀, g s₀) (1, 0)| ≤ M := hGbd 1 0 (by omega)
    have h01 : |fderiv ℝ G (f s₀, g s₀) (0, 1)| ≤ M := hGbd 0 1 (by omega)
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    nlinarith [mul_le_mul hf1 h10 (abs_nonneg _) hY0, mul_le_mul hg1 h01 (abs_nonneg _) hY0]
  match k with
  | 0 =>
    simp only [iteratedDeriv_zero]
    have h0 := hHbd 0 0 (by omega)
    change |H (f s₀, g s₀)| ≤ M at h0
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hY2)]
  | 1 =>
    rw [iteratedDeriv_one]
    have h1 := hstep1 H hH (fun i j hij => hHbd i j (by omega))
    nlinarith [mul_nonneg hM (sub_nonneg.mpr (show Y ≤ Y ^ 2 by nlinarith))]
  | 2 =>
    have hH1 : SmoothAt (partialXY 1 0 H) (f s₀, g s₀) := dirDeriv_smooth hH
    have hH2 : SmoothAt (partialXY 0 1 H) (f s₀, g s₀) := dirDeriv_smooth hH
    have hdeq : deriv (fun s => H (f s, g s)) =ᶠ[𝓝 s₀]
        fun s => partialXY 1 0 H (f s, g s) * deriv f s + partialXY 0 1 H (f s, g s) * deriv g s := by
      have hn := (hf.self.continuousAt.prodMk hg.self.continuousAt).tendsto.eventually hH.eventually
      filter_upwards [hn, hf.eventually, hg.eventually] with s hHs hfs hgs
      have hd := (hHs.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hfs.self.differentiableAt (by simp)).hasDerivAt.prodMk
          (hgs.self.differentiableAt (by simp)).hasDerivAt)
      have hsp : ((deriv f s, deriv g s) : Plane) = deriv f s • (1, 0) + deriv g s • (0, 1) := by
        ext <;> simp
      rw [show (fun s => H (f s, g s)) = H ∘ (fun s => (f s, g s)) from rfl, hd.deriv, hsp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (deriv f s), mul_comm (deriv g s)]
      rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq]
    have hsm1 : SmoothAt (fun s => partialXY 1 0 H (f s, g s)) s₀ :=
      SmoothAt.comp (g := partialXY 1 0 H) (f := fun s => (f s, g s)) hH1 (hf.prodMk hg)
    have hsm2 : SmoothAt (fun s => partialXY 0 1 H (f s, g s)) s₀ :=
      SmoothAt.comp (g := partialXY 0 1 H) (f := fun s => (f s, g s)) hH2 (hf.prodMk hg)
    have hdf' : SmoothAt (deriv f) s₀ := hf.mono fun _ h => h.derivWithin (by simp)
    have hdg' : SmoothAt (deriv g) s₀ := hg.mono fun _ h => h.derivWithin (by simp)
    have hd := (((hsm1.self.differentiableAt (by simp)).hasDerivAt.mul
        (hdf'.self.differentiableAt (by simp)).hasDerivAt).add
      ((hsm2.self.differentiableAt (by simp)).hasDerivAt.mul
        (hdg'.self.differentiableAt (by simp)).hasDerivAt)).deriv
    rw [show (fun s => partialXY 1 0 H (f s, g s) * deriv f s + partialXY 0 1 H (f s, g s) * deriv g s) =
      ((fun s => partialXY 1 0 H (f s, g s)) * deriv f) + ((fun s => partialXY 0 1 H (f s, g s)) * deriv g) from rfl, hd]
    have hb1d := hstep1 (partialXY 1 0 H) hH1 (fun i j hij => by
      rw [partialXY_partialXY hH i j 1 0]; exact hHbd (i + 1) j (by omega))
    have hb2d := hstep1 (partialXY 0 1 H) hH2 (fun i j hij => by
      rw [partialXY_partialXY hH i j 0 1]; exact hHbd i (j + 1) (by omega))
    have hb10 : |partialXY 1 0 H (f s₀, g s₀)| ≤ M := hHbd 1 0 (by omega)
    have hb20 : |partialXY 0 1 H (f s₀, g s₀)| ≤ M := hHbd 0 1 (by omega)
    have hf1 : |deriv f s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).1
    have hg1 : |deriv g s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).2
    have hf2 : |deriv (deriv f) s₀| ≤ Y := by
      rw [show deriv (deriv f) s₀ = iteratedDeriv 2 f s₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hfg 2 (by omega) (by omega)).1
    have hg2 : |deriv (deriv g) s₀| ≤ Y := by
      rw [show deriv (deriv g) s₀ = iteratedDeriv 2 g s₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hfg 2 (by omega) (by omega)).2
    have htri : |deriv (fun s => partialXY 1 0 H (f s, g s)) s₀ * deriv f s₀ +
        partialXY 1 0 H (f s₀, g s₀) * deriv (deriv f) s₀ +
        (deriv (fun s => partialXY 0 1 H (f s, g s)) s₀ * deriv g s₀ +
        partialXY 0 1 H (f s₀, g s₀) * deriv (deriv g) s₀)| ≤
        |deriv (fun s => partialXY 1 0 H (f s, g s)) s₀| * |deriv f s₀| +
        |partialXY 1 0 H (f s₀, g s₀)| * |deriv (deriv f) s₀| +
        (|deriv (fun s => partialXY 0 1 H (f s, g s)) s₀| * |deriv g s₀| +
        |partialXY 0 1 H (f s₀, g s₀)| * |deriv (deriv g) s₀|) := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;>
        exact (abs_add_le ..).trans (add_le_add (by simp [abs_mul]) (by simp [abs_mul]))
    have hp1 := mul_le_mul hb1d hf1 (abs_nonneg _) (by positivity)
    have hp2 := mul_le_mul hb10 hf2 (abs_nonneg _) hM
    have hp3 := mul_le_mul hb2d hg1 (abs_nonneg _) (by positivity)
    have hp4 := mul_le_mul hb20 hg2 (abs_nonneg _) hM
    nlinarith [htri, hp1, hp2, hp3, hp4, mul_nonneg hM (sub_nonneg.mpr (show Y ≤ Y ^ 2 by nlinarith))]
  | _ + 3 => omega

theorem iteratedDeriv_comp_pair_pos_le2 {H : Plane → ℝ} {f g : ℝ → ℝ} {s₀ M Y : ℝ}
    (hH : SmoothAt H (f s₀, g s₀)) (hf : SmoothAt f s₀) (hg : SmoothAt g s₀)
    (hM : 0 ≤ M) (hY : 1 ≤ Y)
    (hHbd : ∀ i j, 1 ≤ i + j → i + j ≤ 2 → |partialXY i j H (f s₀, g s₀)| ≤ M)
    (hfg : ∀ k, 1 ≤ k → k ≤ 2 → |iteratedDeriv k f s₀| ≤ Y ∧ |iteratedDeriv k g s₀| ≤ Y)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    |iteratedDeriv k (fun s => H (f s, g s)) s₀| ≤ 10 * M * Y ^ 2 := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hstep1 (G : Plane → ℝ) (hG : SmoothAt G (f s₀, g s₀))
      (hGbd : ∀ i j, i + j ≤ 1 → |partialXY i j G (f s₀, g s₀)| ≤ M) :
      |deriv (fun s => G (f s, g s)) s₀| ≤ 2 * M * Y := by
    have hdf := (hf.self.differentiableAt (by simp)).hasDerivAt
    have hdg := (hg.self.differentiableAt (by simp)).hasDerivAt
    have hd := (hG.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀ (hdf.prodMk hdg)
    have hsp : ((deriv f s₀, deriv g s₀) : Plane) = deriv f s₀ • (1, 0) + deriv g s₀ • (0, 1) := by
      ext <;> simp
    rw [show (fun s => G (f s, g s)) = G ∘ (fun s => (f s, g s)) from rfl, hd.deriv, hsp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hf1 : |deriv f s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).1
    have hg1 : |deriv g s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).2
    have h10 : |fderiv ℝ G (f s₀, g s₀) (1, 0)| ≤ M := hGbd 1 0 (by omega)
    have h01 : |fderiv ℝ G (f s₀, g s₀) (0, 1)| ≤ M := hGbd 0 1 (by omega)
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    nlinarith [mul_le_mul hf1 h10 (abs_nonneg _) hY0, mul_le_mul hg1 h01 (abs_nonneg _) hY0]
  match k with
  | 0 => omega
  | 1 =>
    have hdf := (hf.self.differentiableAt (by simp)).hasDerivAt
    have hdg := (hg.self.differentiableAt (by simp)).hasDerivAt
    have hd := (hH.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀ (hdf.prodMk hdg)
    have hsp : ((deriv f s₀, deriv g s₀) : Plane) = deriv f s₀ • (1, 0) + deriv g s₀ • (0, 1) := by
      ext <;> simp
    rw [iteratedDeriv_one, show (fun s => H (f s, g s)) = H ∘ (fun s => (f s, g s)) from rfl,
      hd.deriv, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hf1 : |deriv f s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).1
    have hg1 : |deriv g s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).2
    have h10 : |fderiv ℝ H (f s₀, g s₀) (1, 0)| ≤ M := hHbd 1 0 (by omega) (by omega)
    have h01 : |fderiv ℝ H (f s₀, g s₀) (0, 1)| ≤ M := hHbd 0 1 (by omega) (by omega)
    have hsum : |deriv f s₀ * fderiv ℝ H (f s₀, g s₀) (1, 0) +
        deriv g s₀ * fderiv ℝ H (f s₀, g s₀) (0, 1)| ≤ 2 * M * Y := by
      refine (abs_add_le ..).trans ?_; simp only [abs_mul]
      nlinarith [mul_le_mul hf1 h10 (abs_nonneg _) hY0, mul_le_mul hg1 h01 (abs_nonneg _) hY0]
    nlinarith [mul_nonneg hM (sub_nonneg.mpr (show Y ≤ Y ^ 2 by nlinarith))]
  | 2 =>
    have hH1 : SmoothAt (partialXY 1 0 H) (f s₀, g s₀) := dirDeriv_smooth hH
    have hH2 : SmoothAt (partialXY 0 1 H) (f s₀, g s₀) := dirDeriv_smooth hH
    have hdeq : deriv (fun s => H (f s, g s)) =ᶠ[𝓝 s₀]
        fun s => partialXY 1 0 H (f s, g s) * deriv f s + partialXY 0 1 H (f s, g s) * deriv g s := by
      have hn := (hf.self.continuousAt.prodMk hg.self.continuousAt).tendsto.eventually hH.eventually
      filter_upwards [hn, hf.eventually, hg.eventually] with s hHs hfs hgs
      have hd := (hHs.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hfs.self.differentiableAt (by simp)).hasDerivAt.prodMk
          (hgs.self.differentiableAt (by simp)).hasDerivAt)
      have hsp : ((deriv f s, deriv g s) : Plane) = deriv f s • (1, 0) + deriv g s • (0, 1) := by
        ext <;> simp
      rw [show (fun s => H (f s, g s)) = H ∘ (fun s => (f s, g s)) from rfl, hd.deriv, hsp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (deriv f s), mul_comm (deriv g s)]
      rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq]
    have hsm1 : SmoothAt (fun s => partialXY 1 0 H (f s, g s)) s₀ :=
      SmoothAt.comp (g := partialXY 1 0 H) (f := fun s => (f s, g s)) hH1 (hf.prodMk hg)
    have hsm2 : SmoothAt (fun s => partialXY 0 1 H (f s, g s)) s₀ :=
      SmoothAt.comp (g := partialXY 0 1 H) (f := fun s => (f s, g s)) hH2 (hf.prodMk hg)
    have hdf' : SmoothAt (deriv f) s₀ := hf.mono fun _ h => h.derivWithin (by simp)
    have hdg' : SmoothAt (deriv g) s₀ := hg.mono fun _ h => h.derivWithin (by simp)
    have hd := (((hsm1.self.differentiableAt (by simp)).hasDerivAt.mul
        (hdf'.self.differentiableAt (by simp)).hasDerivAt).add
      ((hsm2.self.differentiableAt (by simp)).hasDerivAt.mul
        (hdg'.self.differentiableAt (by simp)).hasDerivAt)).deriv
    rw [show (fun s => partialXY 1 0 H (f s, g s) * deriv f s + partialXY 0 1 H (f s, g s) * deriv g s) =
      ((fun s => partialXY 1 0 H (f s, g s)) * deriv f) + ((fun s => partialXY 0 1 H (f s, g s)) * deriv g) from rfl, hd]
    have hb1d := hstep1 (partialXY 1 0 H) hH1 (fun i j hij => by
      rw [partialXY_partialXY hH i j 1 0]; exact hHbd (i + 1) j (by omega) (by omega))
    have hb2d := hstep1 (partialXY 0 1 H) hH2 (fun i j hij => by
      rw [partialXY_partialXY hH i j 0 1]; exact hHbd i (j + 1) (by omega) (by omega))
    have hb10 : |partialXY 1 0 H (f s₀, g s₀)| ≤ M := hHbd 1 0 (by omega) (by omega)
    have hb20 : |partialXY 0 1 H (f s₀, g s₀)| ≤ M := hHbd 0 1 (by omega) (by omega)
    have hf1 : |deriv f s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).1
    have hg1 : |deriv g s₀| ≤ Y := by rw [← iteratedDeriv_one]; exact (hfg 1 le_rfl (by omega)).2
    have hf2 : |deriv (deriv f) s₀| ≤ Y := by
      rw [show deriv (deriv f) s₀ = iteratedDeriv 2 f s₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hfg 2 (by omega) (by omega)).1
    have hg2 : |deriv (deriv g) s₀| ≤ Y := by
      rw [show deriv (deriv g) s₀ = iteratedDeriv 2 g s₀ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hfg 2 (by omega) (by omega)).2
    have htri : |deriv (fun s => partialXY 1 0 H (f s, g s)) s₀ * deriv f s₀ +
        partialXY 1 0 H (f s₀, g s₀) * deriv (deriv f) s₀ +
        (deriv (fun s => partialXY 0 1 H (f s, g s)) s₀ * deriv g s₀ +
        partialXY 0 1 H (f s₀, g s₀) * deriv (deriv g) s₀)| ≤
        |deriv (fun s => partialXY 1 0 H (f s, g s)) s₀| * |deriv f s₀| +
        |partialXY 1 0 H (f s₀, g s₀)| * |deriv (deriv f) s₀| +
        (|deriv (fun s => partialXY 0 1 H (f s, g s)) s₀| * |deriv g s₀| +
        |partialXY 0 1 H (f s₀, g s₀)| * |deriv (deriv g) s₀|) := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;>
        exact (abs_add_le ..).trans (add_le_add (by simp [abs_mul]) (by simp [abs_mul]))
    have hp1 := mul_le_mul hb1d hf1 (abs_nonneg _) (by positivity)
    have hp2 := mul_le_mul hb10 hf2 (abs_nonneg _) hM
    have hp3 := mul_le_mul hb2d hg1 (abs_nonneg _) (by positivity)
    have hp4 := mul_le_mul hb20 hg2 (abs_nonneg _) hM
    nlinarith [htri, hp1, hp2, hp3, hp4, mul_nonneg hM (sub_nonneg.mpr (show Y ≤ Y ^ 2 by nlinarith))]
  | _ + 3 => omega

end LongestPeriod.Higher

/-! ### Section B: Local 2D branch, exit, and central assembly on `Atlas route laps` -/

namespace LongestPeriod.Passage
open LongestPeriod.Higher LongestPeriod.Branch

private theorem driven_endpoint_smooth {Param Input State : Type}
    [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
    [NormedAddCommGroup Input] [NormedSpace ℝ Input] [CompleteSpace Input]
    [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
    {field : Param × Input × State → State} {tube : Set (Param × Input × State)}
    {data : Driven.Data Param Input State} {path : ℝ → State}
    (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ field tube)
    (curve : Driven.Curve field tube data path) :
    ∃ terminal : Driven.Data Param Input State → State,
      terminal data = path 1 ∧ SmoothAt terminal data ∧
      ∀ᶠ other in 𝓝 data, ∃ candidate,
        Driven.Curve field tube other candidate ∧ terminal other = candidate 1 := by
  obtain ⟨reference, solves, agrees⟩ := curve.integrates smooth
  obtain ⟨regularity, invertible⟩ := Driven.regular opened smooth solves.1
  have pos : (∞ : ℕ∞ω) ≠ 0 := by simp
  let solution := regularity.implicitFunction pos invertible
  have atCenter : solution data = reference := regularity.implicitFunction_apply_self pos invertible
  have depends : ContDiffAt ℝ ∞ solution data := regularity.contDiffAt_implicitFunction pos invertible
  have satisfies := regularity.eventually_apply_implicitFunction pos invertible
  have unique := regularity.eventually_apply_eq_iff_implicitFunction pos invertible
  have tends : Tendsto (fun other => (other, solution other)) (𝓝 data) (𝓝 (data, reference)) := by
    rw [← atCenter]; exact tendsto_id.prodMk_nhds depends.continuousAt
  have hsol_sm : SmoothAt solution data := by
    filter_upwards [tends.eventually (Driven.in_tube (pair := (data, reference)) opened solves.1),
      tends.eventually unique.eventually_nhds, satisfies] with other inside localUnique eq
    obtain ⟨reg_o, inv_o⟩ := Driven.regular opened smooth inside
    let localSol := reg_o.implicitFunction pos inv_o
    have atO : localSol other = solution other := reg_o.implicitFunction_apply_self pos inv_o
    have locSm : ContDiffAt ℝ ∞ localSol other := reg_o.contDiffAt_implicitFunction pos inv_o
    have close : Tendsto (fun point => (point, localSol point)) (𝓝 other) (𝓝 (other, solution other)) := by
      rw [← atO]; exact tendsto_id.prodMk_nhds locSm.continuousAt
    apply locSm.congr_of_eventuallyEq
    filter_upwards [close.eventually localUnique, reg_o.eventually_apply_implicitFunction pos inv_o]
      with point same eq2
    exact same.mp (eq2.trans eq)
  let last : Driven.Window := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨fun other => solution other last, ?_,
    (SmoothAt.of_contDiff (I41.evalCLM (E := State) last).contDiff).comp hsol_sm, ?_⟩
  · change solution data last = path 1
    rw [atCenter]; exact agrees last
  filter_upwards [tends.eventually (Driven.in_tube (pair := (data, reference)) opened solves.1), satisfies]
    with other inside eq
  have intCurve := (Driven.residual_zero smooth inside).mp
    (eq.trans ((Driven.residual_zero smooth solves.1).mpr solves))
  obtain ⟨candidate, differential, same⟩ := intCurve.differentiates smooth
  exact ⟨candidate, differential, same last⟩

private theorem head_from_pole_smooth {fast slow reference : ℝ → ℝ}
    {fold height lower upper pole cut : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (model : RegularPole reference pole) (inside : cut ∈ Ioo 0 pole) :
    ∃ (size : ℝ) (solve : ExitInput → ℝ × Head.State),
      solve (0, reference 0, 0) = (cut, Head.track reference cut) ∧
      SmoothAt solve (0, reference 0, 0) ∧
      ∀ᶠ input in 𝓝 ((0, reference 0, 0) : ExitInput),
        Hit (Head.field fast slow fold) (Head.tube slow fold) Head.markMap (reference cut) size
          (Head.launch input) (solve input) := by
  obtain ⟨start, neg, hderiv⟩ := model.regular
  obtain ⟨stop, after, before⟩ := exists_between inside.2
  have follows : Follows (fun state => Head.field fast slow fold ((0, 0), state))
      (Head.track reference) (Icc start stop) := by
    intro time mem
    simp only [Head.at_center shape units]
    exact (hderiv time ⟨mem.1, mem.2.trans_lt before⟩).prodMk ((hasDerivAt_id' time).prodMk (hasDerivAt_id' time))
  have safe (time : ℝ) (_ : time ∈ Icc start stop) : ((0, 0), Head.track reference time) ∈ Head.tube slow fold := by
    change 0 < speed slow fold (inner 0 0) (reference time)
    rw [inner, zero_speed units]; norm_num
  have transverse : Head.markMap (Head.field fast slow fold ((0, 0), Head.track reference cut)) ≠ 0 := by
    rw [Head.at_center shape units]
    exact (add_pos_of_pos_of_nonneg inside.1 (by positivity : 0 ≤ reference cut ^ 2 / 2)).ne'
  have zero_in : (0 : ℝ) ∈ Icc start stop := ⟨neg.le, (inside.1.trans after).le⟩
  obtain ⟨past, future, flow, sw⟩ := smooth_window (Head.tube_open control) (Head.field_smooth shape control)
    zero_in safe follows
  let base : Plane × Head.State := ((0, 0), Head.track reference 0)
  let eval : (Plane × Head.State) × ℝ → Head.State := fun pair => flow pair.1 pair.2
  have heval_sm (t : ℝ) (ht : t ∈ Ioo past future) : SmoothAt eval (base, t) := by
    have hnear := sw.nearby
    have hfst : Tendsto (Prod.fst : (Plane × Head.State) × ℝ → Plane × Head.State) (𝓝 (base, t)) (𝓝 base) :=
      continuousAt_fst
    have hsnd : Tendsto (Prod.snd : (Plane × Head.State) × ℝ → ℝ) (𝓝 (base, t)) (𝓝 t) :=
      continuousAt_snd
    filter_upwards [hfst.eventually hnear, hsnd.eventually (isOpen_Ioo.mem_nhds ht)] with pair hp hpt
    exact (hp.2 pair.2 hpt).comp pair (contDiffAt_snd.prodMk contDiffAt_fst)
  have hcut_in : cut ∈ Ioo past future := ⟨(sw.before.trans neg).trans inside.1, after.trans sw.after⟩
  have hsame : eval (base, cut) = Head.track reference cut :=
    sw.center (Ioo_subset_Icc_self ⟨neg.trans inside.1, after⟩)
  have hcond_sm : SmoothAt (fun pair => Head.markMap (eval pair)) (base, cut) :=
    (SmoothAt.of_contDiff Head.markMap.contDiff).comp (heval_sm cut hcut_in)
  have hdiff : HasDerivAt (fun clock => Head.markMap (eval (base, clock)))
      (Head.markMap (Head.field fast slow fold ((0, 0), Head.track reference cut))) cut := by
    have hd := sw.nearby.self_of_nhds.1.2.1 cut hcut_in
    rw [show flow base cut = Head.track reference cut from hsame] at hd
    exact Head.markMap.hasFDerivAt.comp_hasDerivAt cut hd
  obtain ⟨clock, imp⟩ := implicit_section hcond_sm hdiff transverse
  have hclock_sm : SmoothAt clock base := imp.smooth
  let solve : Plane × Head.State → ℝ × Head.State := fun data => (clock data, eval (data, clock data))
  have hsolve_base : solve base = (cut, Head.track reference cut) := by
    change (clock base, eval (base, clock base)) = _
    rw [imp.center, hsame]
  have hsolve_sm : SmoothAt solve base :=
    hclock_sm.prodMk (SmoothAt.comp (g := eval) (f := fun data => (data, clock data))
      (by rw [imp.center]; exact heval_sm cut hcut_in)
      ((SmoothAt.of_contDiff contDiff_id).prodMk hclock_sm))
  obtain ⟨size, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn (HasDerivAt.continuousOn follows)
  have hopen_bd : IsOpen {pair : (Plane × Head.State) × ℝ | SmoothAt eval pair ∧ ‖eval pair‖ < size + 1} :=
    isOpen_iff_mem_nhds.mpr fun pair ⟨hsm, hlt⟩ =>
      hsm.eventually.and (hsm.self.continuousAt.norm.eventually_lt_const hlt)
  have hmem_bd : ∀ t ∈ uIcc (0 : ℝ) stop, SmoothAt eval (base, t) ∧ ‖eval (base, t)‖ < size + 1 := by
    intro t ht
    rw [uIcc_of_le (inside.1.trans after).le] at ht
    refine ⟨heval_sm t ⟨sw.before.trans_le (neg.le.trans ht.1), ht.2.trans_lt sw.after⟩, ?_⟩
    rw [show eval (base, t) = Head.track reference t from sw.center ⟨neg.le.trans ht.1, ht.2⟩]
    exact (bounded t ⟨neg.le.trans ht.1, ht.2⟩).trans_lt (lt_add_one _)
  obtain ⟨r, hr, htube⟩ := tube_ball hopen_bd hmem_bd
  have hinj : ContDiff ℝ ∞ (Head.launch : ExitInput → Plane × Head.State) := by
    unfold Head.launch; fun_prop
  have hlaunch0 : Head.launch (0, reference 0, 0) = base := rfl
  refine ⟨size + 1, solve ∘ Head.launch, hsolve_base,
    SmoothAt.comp (g := solve) (f := Head.launch)
      (by rw [hlaunch0]; exact hsolve_sm) (SmoothAt.of_contDiff hinj), ?_⟩
  have times : Tendsto clock (𝓝 base) (𝓝 cut) := imp.center ▸ hclock_sm.self.continuousAt.tendsto
  have hnear_data : ∀ᶠ data in 𝓝 base,
      Hit (Head.field fast slow fold) (Head.tube slow fold) Head.markMap (reference cut) (size + 1) data (solve data) := by
    filter_upwards [sw.nearby, imp.satisfies, times.eventually (Ioo_mem_nhds inside.1 after),
      Metric.ball_mem_nhds base hr] with data ⟨runs, _⟩ hit range hball
    have sub : Icc 0 (clock data) ⊆ Ioo past future :=
      fun t ht => ⟨(sw.before.trans neg).trans_le ht.1, ht.2.trans_lt (range.2.trans sw.after)⟩
    have sub_s : Icc 0 (clock data) ⊆ Icc past future := fun _ ht => Ioo_subset_Icc_self (sub ht)
    refine ⟨range.1, hit.trans (congrArg Head.markMap hsame), flow data,
      runs.1, rfl, fun _ mem => runs.2.1 _ (sub mem), fun t ht => ⟨runs.2.2 _ (sub_s ht), ?_⟩⟩
    exact (htube data hball t (by rw [uIcc_of_le (inside.1.trans after).le]; exact ⟨ht.1, ht.2.trans range.2.le⟩)).2.le
  exact (hinj.continuous.tendsto (0, reference 0, 0)).eventually (by rwa [hlaunch0])

private theorem exit_chart_smooth {fast slow : ℝ → ℝ} {fold height lower upper radius : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) (positive : 0 < radius)
    (regular : ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift) (initial : ℝ) :
    ∃ (signal : ℝ → ExitBase) (readout : ExitBase × Plane → Plane),
      Continuous signal ∧ SmoothAt readout (signal 0, initial, 0) ∧
      ∀ᶠ input in 𝓝 ((0, initial, 0) : ExitInput),
        ExitMatches fast slow fold radius input (readout (signal input.1, input.2)) := by
  have model := trajectory_pole basis initial
  have hinit : basis.trajectory initial 0 = initial := basis.trajectory_initial initial
  obtain ⟨cut, inside, high⟩ := model.high (max 0 (basis.trajectory initial 0))
  obtain ⟨posMark, above⟩ := max_lt_iff.mp high
  have pos : 0 < cut := inside.1.lt_of_ne (fun same => above.ne (congrArg _ same))
  obtain ⟨size, head, center, headSm, hits⟩ := head_from_pole_smooth shape control units model ⟨pos, inside.2⟩
  obtain ⟨drive, enc⟩ := Tail.encode shape control units positive posMark regular
  obtain ⟨refPath, refCurve⟩ := enc.reference posMark pos
  obtain ⟨terminal, termAt, termSm, termSol⟩ := driven_endpoint_smooth Tail.tube_open Tail.field_smooth refCurve
  let signal := fun delta => (delta, drive delta)
  let base : ExitInput := (0, initial, 0)
  let point : ExitBase × Plane := (signal 0, initial, 0)
  let inputFn := fun arg : ExitBase × Plane => (arg.1.1, arg.2)
  let tail := fun arg : ExitBase × Plane => (arg.2.2, arg.1.2, Head.observe (head (inputFn arg)))
  have hsel : ContDiff ℝ ∞ inputFn := by unfold inputFn; fun_prop
  have hhead_sm : SmoothAt (head ∘ inputFn) point :=
    SmoothAt.comp (g := head) (f := inputFn)
      (by simpa only [hinit] using headSm : SmoothAt head (inputFn point)) (SmoothAt.of_contDiff hsel)
  have hjoint : SmoothAt tail point :=
    SmoothAt.prodMk (SmoothAt.of_contDiff (contDiff_snd.snd))
      (SmoothAt.prodMk (SmoothAt.of_contDiff (contDiff_fst.snd))
        (SmoothAt.prodMk (hhead_sm.mono fun _ (h : ContDiffAt ℝ ∞ _ _) => h.fst)
          (hhead_sm.mono fun _ (h : ContDiffAt ℝ ∞ _ _) => h.snd.snd.snd)))
  have hfirst : tail point = (0, drive 0, cut, cut) := by
    change ((0 : ℝ), drive 0, Head.observe (head (0, initial, 0))) = _
    rw [← hinit, center]; rfl
  have hcont : Continuous signal := continuous_id.prodMk enc.continuous
  have hread_sm : SmoothAt (terminal ∘ tail) point :=
    SmoothAt.comp (g := terminal) (f := tail) (by rw [hfirst]; exact termSm) hjoint
  refine ⟨signal, terminal ∘ tail, hcont, hread_sm, ?_⟩
  have approach : Tendsto (fun data : ExitInput => (signal data.1, data.2)) (𝓝 base) (𝓝 point) :=
    ((hcont.comp continuous_fst).prodMk continuous_snd).tendsto base
  have tiny (value : ℝ) : ∀ᶠ data in 𝓝 base, data.1 * value < radius :=
    (continuous_fst.mul continuous_const |>.tendsto base).eventually_lt_const (by simpa [base] using positive)
  have hits' : ∀ᶠ input in 𝓝 base,
      Hit (Head.field fast slow fold) (Head.tube slow fold) Head.markMap (basis.trajectory initial cut) size
        (Head.launch input) (head input) := by
    simpa only [hinit] using hits
  filter_upwards [hits', tiny (basis.trajectory initial cut), tiny size,
    approach.eventually (hjoint.self.continuousAt.tendsto.eventually (by rw [hfirst]; exact termSol))]
    with data hit small short sol
  obtain ⟨candidate, curve, eq⟩ := sol
  change ExitMatches fast slow fold radius data (terminal (tail (signal data.1, data.2)))
  rw [eq]
  exact Head.paste shape control positive posMark enc hit small short curve

private theorem exit_chart_higher {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ (signal : ℝ → ExitBase) (readout : ExitBase × Plane → Plane) (C_ex : ℝ), 0 < C_ex ∧
      ∀ᶠ data in escaping,
        let delta := data.1
        let bias := biasAt laps delta data.2
        let cap := route.eta / delta ^ 2
        let p_ex : Plane := ((laps data).foldPath 0, bias)
        SmoothAt (fun zb : Plane => (readout (signal delta, zb)).1) p_ex ∧
        SmoothAt (fun zb : Plane => (readout (signal delta, zb)).2) p_ex ∧
        (∀ vs : List Plane, vs.length ≤ 3 →
          |dirDeriv vs (fun zb : Plane => (readout (signal delta, zb)).1) p_ex| ≤ C_ex * prodNorm vs ∧
          |dirDeriv vs (fun zb : Plane => (readout (signal delta, zb)).2) p_ex| ≤ C_ex * prodNorm vs) ∧
        (∀ᶠ s in 𝓝 data.2,
          readout (signal delta, (exitDatum fast slow fold delta (biasAt laps delta s) cap s,
            biasAt laps delta s)) =
          exitPair slow fold delta (biasAt laps delta s) (laps (delta, s)).stop (laps (delta, s)).foldPath) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have hrad_pos : 0 < route.radius := by linarith [route.departure.1]
  have hbox0 := built.zero_exit_box
  obtain ⟨signal, readout, hcont, hsm_r, hrep⟩ :=
    exit_chart_smooth shape control units basis hrad_pos hbox0.phi_pos (Airy.airyX 0)
  let basePt : ExitBase × Plane := (signal 0, Airy.airyX 0, (0 : ℝ))
  have hfst_sm : SmoothAt (fun arg : ExitBase × Plane => (readout arg).1) basePt :=
    hsm_r.mono fun _ h => h.fst
  have hsnd_sm : SmoothAt (fun arg : ExitBase × Plane => (readout arg).2) basePt :=
    hsm_r.mono fun _ h => h.snd
  have hbd_fn (G : ExitBase × Plane → ℝ) (hG : SmoothAt G basePt) :
      ∃ C > 0, ∀ᶠ arg in 𝓝 basePt,
        SmoothAt (fiber G arg.1) arg.2 ∧
        ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs (fiber G arg.1) arg.2| ≤ C * prodNorm vs := by
    have hnorm (k : ℕ) : ∃ Mk ≥ 0, ∀ᶠ arg in 𝓝 basePt, ‖iteratedFDeriv ℝ k (fiber G arg.1) arg.2‖ ≤ Mk := by
      let n := fun arg : ExitBase × Plane => ‖iteratedFDeriv ℝ k (fiber G arg.1) arg.2‖
      have ht := (fiber_jet hG.self k).continuousAt.tendsto.norm
      exact ⟨n basePt + 1, by positivity, (ht.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩
    choose Mk hMk_nn hMk using hnorm
    let C := max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) 1)))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hsm_ev : ∀ᶠ arg in 𝓝 basePt, SmoothAt (fiber G arg.1) arg.2 := by
      filter_upwards [hG.eventually] with arg harg
      exact ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually harg).mono fun p hp =>
        hp.comp p (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨C, hC_pos, ?_⟩
    filter_upwards [hsm_ev, hMk 0, hMk 1, hMk 2, hMk 3] with arg hsm h0 h1 h2 h3
    refine ⟨hsm, fun vs hlen => (dirDeriv_abs_le_iteratedFDeriv hsm).trans ?_⟩
    have hle : ‖iteratedFDeriv ℝ vs.length (fiber G arg.1) arg.2‖ ≤ C := by
      match h : vs.length with
      | 0 => exact h0.trans (le_max_left _ _)
      | 1 => exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      | 2 => exact h2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      | 3 => exact h3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      | n + 4 => omega
    exact mul_le_mul_of_nonneg_right hle (prodNorm_nonneg vs)
  obtain ⟨C1, hC1, hb1⟩ := hbd_fn _ hfst_sm
  obtain ⟨C2, hC2, hb2⟩ := hbd_fn _ hsnd_sm
  let C_ex := max C1 C2
  have hsig_tends : Tendsto (fun data : Plane => (signal data.1, ((laps data).foldPath 0, (laps data).bias)))
      escaping (𝓝 basePt) :=
    ((hcont.tendsto 0).comp built.scale.small).prodMk_nhds
      ((built.initial_response shape control units).approaches.prodMk_nhds built.passage.departure.biasSmall)
  have hin_tends : Tendsto (fun data : Plane => (data.1, ((laps data).foldPath 0, (laps data).bias)))
      escaping (𝓝 (0, Airy.airyX 0, (0 : ℝ))) :=
    built.scale.small.prodMk_nhds
      ((built.initial_response shape control units).approaches.prodMk_nhds built.passage.departure.biasSmall)
  have hrep_ev : ∀ᶠ data in escaping,
      readout (signal data.1, (exitDatum fast slow fold data.1 (biasAt laps data.1 data.2)
        (route.eta / data.1 ^ 2) data.2, biasAt laps data.1 data.2)) =
      exitPair slow fold data.1 (biasAt laps data.1 data.2) (laps data).stop (laps data).foldPath := by
    have hdep := built.passage.departure
    filter_upwards [hin_tends.eventually hrep, built.datum_eq shape control,
      hdep.positive, hdep.boxes, hdep.solutions] with data hch hdeq hpos hbox hsol
    have hdeq' : exitDatum fast slow fold data.1 (biasAt laps data.1 data.2)
        (route.eta / data.1 ^ 2) data.2 = (laps data).foldPath 0 := hdeq
    rw [hdeq']
    exact hch hpos hbox (laps data).stop (laps data).foldPath hsol
  refine ⟨signal, readout, C_ex, lt_max_of_lt_left hC1, ?_⟩
  filter_upwards [hsig_tends.eventually hb1, hsig_tends.eventually hb2, escape_near hrep_ev]
    with data h1 h2 hrep'
  refine ⟨h1.1, h2.1, fun vs hlen => ⟨(h1.2 vs hlen).trans ?_, (h2.2 vs hlen).trans ?_⟩, hrep'⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (prodNorm_nonneg vs)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (prodNorm_nonneg vs)

private theorem middle_piece_on_atlas {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ C > 0, ∃ c > 0, ∃ N : ℕ,
      ∀ᶠ data in escaping,
        let delta := data.1
        let p : Plane := (data.2, biasAt laps delta data.2)
        ∃ (leftEdge beforeCost2D : Plane → ℝ),
          SmoothAt leftEdge p ∧ SmoothAt beforeCost2D p ∧
          (∀ᶠ s in 𝓝 data.2,
            leftEdge (s, biasAt laps delta s) =
              datum (Branch.mirror fast) (delta ^ 3) (height - route.eta) route.cut (laps (delta, s)).first ∧
            beforeCost2D (s, biasAt laps delta s) = (laps (delta, s)).beforeCost slow (fun _ => 1)) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j leftEdge p| ≤ C / delta ^ N ∧
            |partialXY i j beforeCost2D p| ≤ C / delta ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j leftEdge p| ≤ C * Real.exp (-(c / delta ^ 3)) ∧
            |partialXY i j beforeCost2D p| ≤ C * Real.exp (-(c / delta ^ 3))) := by
  obtain ⟨small_cr, _, C_cr, hC_cr, c_cr, hc_cr, N_cr, hcr_ev⟩ :=
    built.crossing_higher_on_atlas shape control units
  obtain ⟨r_M, hrM, C_M, hCM, c_M, hcM, N_M, hM_ev⟩ :=
    route.sections.middlePart.middle_higher_root route.positive.le
  let rootM := -middle fast fold (height - route.eta)
  have hstart_lim : Tendsto (fun data : Plane => -(fold + data.1 * (laps data).foldPath (-(route.eta / data.1 ^ 2))))
      escaping (𝓝 rootM) :=
    (built.passage.entrance.start_limit shape).neg
  have hinit_in : ∀ᶠ data : Plane in escaping,
      -(fold + data.1 * (laps data).foldPath (-(route.eta / data.1 ^ 2))) ∈ Icc (rootM - r_M) (rootM + r_M) :=
    hstart_lim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hbias_in : ∀ᶠ data : Plane in escaping,
      -biasAt laps data.1 data.2 ∈ Icc (-(route.scale * data.1 ^ 3)) (route.scale * data.1 ^ 3) :=
    built.runs.mono fun _ hrun => abs_le.mp (by rw [abs_neg]; exact hrun.tiny.le)
  have hstart_eq : ∀ᶠ data : Plane in escaping,
      shot fast slow fold data.1 (route.eta / data.1 ^ 2) (data.2, biasAt laps data.1 data.2)
        (-(route.eta / data.1 ^ 2)) = (laps data).foldPath (-(route.eta / data.1 ^ 2)) := by
    have enter := built.passage.entrance
    filter_upwards [enter.solutions, enter.boxes, enter.escape.interior] with data arc box valid
    exact arc.shot_eq box shape control valid (left_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hbias_M : ∀ᶠ data : Plane in escaping, route.scale * data.1 ^ 3 ≤ route.sections.middlePart.small := by
    have ht : Tendsto (fun data : Plane => route.scale * data.1 ^ 3) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := route.scale)).mul
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3)
      simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using h
    exact ht.eventually (Iic_mem_nhds route.sections.middlePart.box.positive)
  let C_g : ℝ := (1 + (lowerCount 3 : ℝ)) * C_M * (1 + C_cr) ^ 3
  let N_g : ℕ := 3 * N_M + 3 * N_cr
  let N_d : ℕ := N_M + N_cr
  let C_d : ℝ := 4 * (1 + (lowerCount 2 : ℝ)) * C_M * (1 + C_cr) ^ 2 * C_cr *
    ((2 * (N_d + 1 : ℝ)) / c_cr) ^ N_d
  let C_all : ℝ := max (max C_g C_d) 1
  let c_fin : ℝ := c_cr / 2
  let N_all : ℕ := N_g
  refine ⟨C_all, lt_of_lt_of_le zero_lt_one (le_max_right _ _), c_fin, half_pos hc_cr, N_all, ?_⟩
  have hM_esc := built.scale.cube.eventually hM_ev
  filter_upwards [hcr_ev, hM_esc, hinit_in, hbias_in, hstart_eq, built.scale.positive, hd_le1, hbias_M,
    escape_near hstart_eq, escape_near built.runs, built.projection shape control units]
    with data hcr hM hinit hbias hseq hdelta hd1 hbm hseq_near hruns_near hproj
  let delta := data.1
  let eps := delta ^ 3
  let cap := route.eta / delta ^ 2
  let p : Plane := (data.2, biasAt laps delta data.2)
  have heps : 0 < eps := pow_pos hdelta 3
  have he1 : eps ≤ 1 := pow_le_one₀ hdelta.le hd1
  let initFn : Plane → ℝ := fun q => -(fold + delta * shot fast slow fold delta cap q (-cap))
  have hinit_p : initFn p = -(fold + delta * (laps data).foldPath (-cap)) := by
    simp only [initFn]; rw [hseq]
  obtain ⟨pathsM, stopsM, hrunM, _, hdatM_sm, hcostM_sm, hgenM, _hdampM⟩ :=
    hM (initFn p) (by rwa [hinit_p]) (-p.2) hbias
  let p_M : Plane := (initFn p, -p.2)
  let leftEdge : Plane → ℝ := fun q => datum (Branch.mirror fast) eps (height - route.eta) route.cut (stopsM (initFn q, -q.2))
  let beforeCost2D : Plane → ℝ := fun q => eps * Branch.time (Branch.reverseSpeed slow) eps (-q.2) (stopsM (initFn q, -q.2)) (pathsM (initFn q, -q.2))
  have hinit_sm : SmoothAt initFn p :=
    ((SmoothAt.const fold p).add ((SmoothAt.const delta p).mul hcr.1)).neg
  have hψ_sm : SmoothAt (fun q : Plane => (initFn q, -q.2)) p :=
    hinit_sm.prodMk (SmoothAt.of_contDiff contDiff_snd.neg)
  have hbias_cont : ContinuousAt (biasAt laps delta) data.2 :=
    (hproj.derivative.1.differentiableAt (by simp)).continuousAt
  have hψ_s_tends : Tendsto (fun s => (initFn (s, biasAt laps delta s), -biasAt laps delta s))
      (𝓝 data.2) (𝓝 p_M) :=
    ((hψ_sm.self.continuousAt.tendsto).comp (tendsto_id.prodMk_nhds hbias_cont.tendsto))
  have hagree : ∀ᶠ s in 𝓝 data.2,
      leftEdge (s, biasAt laps delta s) =
        datum (Branch.mirror fast) eps (height - route.eta) route.cut (laps (delta, s)).first ∧
      beforeCost2D (s, biasAt laps delta s) = (laps (delta, s)).beforeCost slow (fun _ => 1) := by
    filter_upwards [hψ_s_tends.eventually hrunM, hseq_near, hruns_near] with s hrun1 hse hrun2
    have hinit_s : initFn (s, biasAt laps delta s) = -route.incoming delta (laps (delta, s)) := by
      unfold initFn Route.incoming
      change -(fold + delta * shot fast slow fold delta (route.eta / delta ^ 2) (s, biasAt laps delta s)
        (-(route.eta / delta ^ 2))) = -(fold + delta * (laps (delta, s)).foldPath (-(route.eta / delta ^ 2)))
      rw [hse]
    have hleg := hrun2.circuit.legs.first
    have hleg' : route.sections.middlePart.Run eps (-biasAt laps delta s) (height - route.eta)
        (initFn (s, biasAt laps delta s)) (laps (delta, s)).before (laps (delta, s)).first := by
      rw [hinit_s]; exact hleg
    have huniq := hrun1.unique hleg' route.sections.middlePart.box
      route.sections.middlePart.window.long heps (by rw [abs_neg]; exact hrun2.tiny.le.trans hbm)
    refine ⟨?_, ?_⟩
    · simp only [leftEdge, huniq.1]
    · simp only [beforeCost2D, Lap.beforeCost, Branch.integral_time _ _ _ _ _ heps, huniq.1]
      unfold Branch.integral
      exact intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (route.sections.middlePart.window.long.le.trans hleg.inside.1.le)] at ht
        simp only [Branch.integrand, Branch.mirror, one_div]
        congr 2
        exact congrArg (reverseSpeed slow) (huniq.2 ⟨ht.1, ht.2.trans hleg.inside.2.le⟩)
  have hinit_gen (us : List Plane) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) :
      |dirDeriv us initFn p| ≤ C_cr * (1 / delta) ^ N_cr * prodNorm us := by
    have hne : us ≠ [] := by intro h; simp [h] at hu1
    have hrew : initFn = fun q => (-fold) + (-delta) * shot fast slow fold delta cap q (-cap) := by
      funext q; simp only [initFn]; ring
    rw [hrew, dirDeriv_add (SmoothAt.const (-fold) p) ((SmoothAt.const (-delta) p).mul hcr.1),
      dirDeriv_const (-fold) p hne, zero_add, dirDeriv_const_mul (-delta) hcr.1,
      abs_mul, abs_neg, abs_of_pos hdelta]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans (hcr.2.2.2.2.2.1 us hu1 hu2).1
  have hinit_damp (k l : ℕ) (hk : 1 ≤ k) (hkl : k + l ≤ 3) :
      |partialXY k l initFn p| ≤ C_cr * Real.exp (-(c_cr / eps)) := by
    have hne : partialList k l ≠ [] := by intro h; have := partialList_length k l; simp [h] at this; omega
    have hrew : initFn = fun q => (-fold) + (-delta) * shot fast slow fold delta cap q (-cap) := by
      funext q; simp only [initFn]; ring
    rw [partialXY, hrew, dirDeriv_add (SmoothAt.const (-fold) p) ((SmoothAt.const (-delta) p).mul hcr.1),
      dirDeriv_const (-fold) p hne, zero_add, dirDeriv_const_mul (-delta) hcr.1,
      abs_mul, abs_neg, abs_of_pos hdelta]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans (hcr.2.2.2.2.2.2.1 k l hk hkl)
  have hwrap (G : Plane → ℝ) (hG : SmoothAt G p_M)
      (hGb : ∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j G p_M| ≤ C_M / eps ^ N_M) :
      SmoothAt (fun q => G (initFn q, -q.2)) p ∧
      (∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j (fun q => G (initFn q, -q.2)) p| ≤ C_all / delta ^ N_all) ∧
      (∀ i j, 1 ≤ i → i + j ≤ 3 → |partialXY i j (fun q => G (initFn q, -q.2)) p| ≤ C_all * Real.exp (-(c_fin / eps))) := by
    let Gn : Plane → ℝ := fun q => G (q.1, -q.2)
    have hGn_sm : SmoothAt Gn (initFn p, p.2) :=
      hG.comp (f := fun q : Plane => (q.1, -q.2)) ((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.of_contDiff contDiff_snd.neg))
    have hGn_bd (k l : ℕ) (h1 : 1 ≤ k + l) (h2 : k + l ≤ 3) :
        |partialXY k l Gn (initFn p, p.2)| ≤ C_M / eps ^ N_M := by
      rw [partialXY_comp_neg_snd hG k l, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hGb k l h1 h2
    have hR1 : 1 ≤ (1 / delta : ℝ) ^ N_cr := one_le_pow₀ ((one_le_div hdelta).mpr hd1)
    have hpow_eps : 1 / eps ^ N_M = (1 / delta) ^ (3 * N_M) := by
      unfold eps; rw [← pow_mul, one_div_pow]
    refine ⟨hGn_sm.comp (f := fun q : Plane => (initFn q, q.2))
      (hinit_sm.prodMk (SmoothAt.of_contDiff contDiff_snd)), ?_, ?_⟩
    · intro i j h1 h2
      have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
      have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => Gn (qw.2, qw.1.2))
        (g := initFn) (p := p) (vs := partialList i j) (M := C_M / eps ^ N_M) (Y := C_cr * (1 / delta) ^ N_cr)
        (hGn_sm.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
          ((SmoothAt.of_contDiff contDiff_snd).prodMk
            ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))))
        hinit_sm hne (by positivity) (by positivity)
        (fun α β hα1 hα2 => evalPartial_fst_swap_bound hGn_sm α β (hGn_bd β α.length (by omega) (by rw [partialList_length] at hα2; omega)))
        (fun us hu1 hu2 => hinit_gen us hu1 (by rw [partialList_length] at hu2; omega))
      have hlc_le : (lowerCount (partialList i j).length : ℝ) ≤ (lowerCount 3 : ℝ) := by
        rw [partialList_length]; exact_mod_cast (show lowerCount (i + j) ≤ lowerCount 3 by
          match h : i + j with | 0 => simp [lowerCount] | 1 => simp [lowerCount] | 2 => simp [lowerCount] | 3 => simp [lowerCount] | n + 4 => omega)
      have h1Y : 1 + C_cr * (1 / delta) ^ N_cr ≤ (1 + C_cr) * (1 / delta) ^ N_cr := by nlinarith
      have hpow_y : (1 + C_cr * (1 / delta) ^ N_cr) ^ (partialList i j).length ≤
          (1 + C_cr) ^ 3 * (1 / delta) ^ (3 * N_cr) := by
        calc _ ≤ ((1 + C_cr) * (1 / delta) ^ N_cr) ^ (partialList i j).length := pow_le_pow_left₀ (by positivity) h1Y _
          _ ≤ ((1 + C_cr) * (1 / delta) ^ N_cr) ^ 3 := pow_le_pow_right₀ (by nlinarith) (by rw [partialList_length]; exact h2)
          _ = _ := by rw [mul_pow, ← pow_mul, mul_comm N_cr 3]
      rw [partialXY]; rw [prodNorm_partialList, mul_one] at hbd
      calc |dirDeriv (partialList i j) (fun q => Gn (initFn q, q.2)) p|
          ≤ (1 + (lowerCount 3 : ℝ)) * (C_M / eps ^ N_M) * ((1 + C_cr) ^ 3 * (1 / delta) ^ (3 * N_cr)) :=
            hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpow_y (by positivity) (by positivity))
        _ = C_g / delta ^ N_g := by
            unfold C_g N_g; rw [div_eq_mul_one_div C_M, hpow_eps, pow_add, one_div_pow]; ring
        _ ≤ C_all / delta ^ N_all :=
            div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (pow_pos hdelta _).le
    · intro i j hi hij
      have hbd := partialXY_fst_comp_damped_inner (f := Gn) (g := initFn) (p := p)
        (M := C_M / eps ^ N_M) (Y := C_cr * (1 / delta) ^ N_cr) (E := C_cr * Real.exp (-(c_cr / eps)))
        (by positivity) (by positivity) (by positivity) hGn_sm hinit_sm hGn_bd hinit_gen hinit_damp hi hij
      have h1Y : 1 + C_cr * (1 / delta) ^ N_cr ≤ (1 + C_cr) * (1 / delta) ^ N_cr := by nlinarith
      have hd32 : delta ^ 3 ≤ delta ^ 2 := by nlinarith [sq_nonneg delta]
      have hY2 : (1 / delta : ℝ) ^ (2 * N_cr) ≤ (1 / eps) ^ N_cr := by
        unfold eps; rw [one_div_pow, one_div_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (by omega))
      have hpow_y : (1 + C_cr * (1 / delta) ^ N_cr) ^ 2 ≤ (1 + C_cr) ^ 2 * (1 / eps) ^ N_cr := by
        calc _ ≤ ((1 + C_cr) * (1 / delta) ^ N_cr) ^ 2 := pow_le_pow_left₀ (by positivity) h1Y 2
          _ = (1 + C_cr) ^ 2 * (1 / delta) ^ (2 * N_cr) := by rw [mul_pow, ← pow_mul, mul_comm N_cr 2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hY2 (by positivity)
      have habs := eps_inv_pow_mul_exp_le N_d hc_cr heps
      refine hbd.trans ?_
      calc 4 * (1 + (lowerCount 2 : ℝ)) * (C_M / eps ^ N_M) * (1 + C_cr * (1 / delta) ^ N_cr) ^ 2 *
              (C_cr * Real.exp (-(c_cr / eps)))
          ≤ 4 * (1 + (lowerCount 2 : ℝ)) * (C_M / eps ^ N_M) * ((1 + C_cr) ^ 2 * (1 / eps) ^ N_cr) *
              (C_cr * Real.exp (-(c_cr / eps))) := by gcongr
        _ = 4 * (1 + (lowerCount 2 : ℝ)) * C_M * (1 + C_cr) ^ 2 * C_cr *
              ((1 / eps) ^ N_d * Real.exp (-(c_cr / eps))) := by
              unfold N_d; rw [pow_add, one_div_pow]; ring
        _ ≤ 4 * (1 + (lowerCount 2 : ℝ)) * C_M * (1 + C_cr) ^ 2 * C_cr *
              (((2 * (N_d + 1 : ℝ)) / c_cr) ^ N_d * Real.exp (-(c_fin / eps))) := by
              gcongr
        _ = C_d * Real.exp (-(c_fin / eps)) := by unfold C_d; ring
        _ ≤ C_all * Real.exp (-(c_fin / eps)) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le
  have hL := hwrap (fun q => datum (Branch.mirror fast) eps (height - route.eta) route.cut (stopsM q))
    hdatM_sm (fun i j h1 h2 => (hgenM i j h1 h2).2.1)
  have hB := hwrap (fun q => eps * Branch.time (Branch.reverseSpeed slow) eps q.2 (stopsM q) (pathsM q))
    hcostM_sm (fun i j h1 h2 => (hgenM i j h1 h2).2.2)
  exact ⟨leftEdge, beforeCost2D, hL.1, hB.1, hagree,
    fun i j h1 h2 => ⟨hL.2.1 i j h1 h2, hB.2.1 i j h1 h2⟩,
    fun i j hi hij => ⟨hL.2.2 i j hi hij, hB.2.2 i j hi hij⟩⟩

private theorem exit_right_piece_on_atlas {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ (_signal : ℝ → ExitBase) (_readout : ExitBase × Plane → Plane)
      (C_all : ℝ) (c_all : ℝ) (N_all : ℕ), 0 < C_all ∧ 0 < c_all ∧
      ∀ᶠ data in escaping,
        let delta := data.1
        let cap := route.eta / delta ^ 2
        let p : Plane := (data.2, biasAt laps delta data.2)
        let p_ex : Plane := ((laps data).foldPath 0, biasAt laps delta data.2)
        ∃ (exitTotalCost rightEdge : Plane → ℝ),
          SmoothAt exitTotalCost p_ex ∧
          SmoothAt rightEdge p ∧
          (∀ᶠ s in 𝓝 data.2,
            let z_s := exitDatum fast slow fold delta (biasAt laps delta s) cap s
            let lap := laps (delta, s)
            exitTotalCost (z_s, biasAt laps delta s) =
              cost slow (fun _ => 1) fold delta lap.bias lap.foldPath 0 lap.stop +
                route.jumpCost (fun _ => 1) delta lap + lap.afterCost slow (fun _ => 1) ∧
            rightEdge (s, biasAt laps delta s) =
              datum fast (delta ^ 3) (lap.jump route.port) route.cut lap.last) ∧
          (∀ i, 1 ≤ i → i ≤ 3 → |partialXY i 0 exitTotalCost p_ex| ≤ C_all * delta ^ 2) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j exitTotalCost p_ex| ≤ C_all / delta ^ N_all ∧
            |partialXY i j rightEdge p| ≤ C_all / delta ^ N_all) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j rightEdge p| ≤ C_all * Real.exp (-(c_all / delta ^ 3))) := by
  obtain ⟨signal, readout, C_ex, hCex, hex_ev⟩ := exit_chart_higher built shape control units
  obtain ⟨r_R, hrR, C_R, hCR, c_R, hcR, N_R, hR_ev⟩ :=
    right_with_jump_higher route.channel route.sections.rightPart shape control
      route.sections.beyond route.sections.positive route.positive.le
  obtain ⟨small_cr, _, C_cr, hC_cr, c_cr, hc_cr, N_cr, hcr_ev⟩ :=
    built.crossing_higher_on_atlas shape control units
  have hexit_lim : Tendsto (fun data : Plane => exitAt height data.1 (laps data).stop) escaping (𝓝 height) :=
    built.passage.exit_limit shape control units
  have hentry_in : ∀ᶠ data : Plane in escaping,
      exitAt height data.1 (laps data).stop ∈ Icc (height - r_R) (height + r_R) :=
    hexit_lim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hbias_in : ∀ᶠ data : Plane in escaping,
      biasAt laps data.1 data.2 ∈ Icc (-(route.scale * data.1 ^ 3)) (route.scale * data.1 ^ 3) :=
    built.runs.mono fun _ hrun => abs_le.mp hrun.tiny.le
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hbias_R : ∀ᶠ data : Plane in escaping, route.scale * data.1 ^ 3 ≤ route.sections.rightPart.small := by
    have ht : Tendsto (fun data : Plane => route.scale * data.1 ^ 3) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := route.scale)).mul
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3)
      simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using h
    exact ht.eventually (Iic_mem_nhds route.sections.rightPart.box.positive)
  let C_pure : ℝ := C_ex + 5 * C_R * C_ex
  let C_rz_gen : ℝ := (1 + (lowerCount 3 : ℝ)) * C_R * (1 + C_ex) ^ 3
  let C_tot_gen : ℝ := C_ex + C_rz_gen
  let N_tot_gen : ℕ := 3 * N_R
  let C_re_gen : ℝ := (1 + (lowerCount 3 : ℝ)) * C_rz_gen * (1 + C_cr) ^ 3
  let N_re_gen : ℕ := N_tot_gen + 3 * N_cr
  let C_rz_d : ℝ := 16 * (1 + (lowerCount 2 : ℝ)) * C_R
  let C_re_d : ℝ := 4 * (1 + (lowerCount 2 : ℝ)) * C_rz_d * (1 + C_cr) ^ 2 * C_cr *
    ((2 * (N_cr + 1 : ℝ)) / c_R) ^ N_cr
  let C_all : ℝ := max (max (max C_pure C_tot_gen) (max C_re_gen C_re_d)) 1
  let N_all : ℕ := N_re_gen
  let c_all : ℝ := c_R / 2
  have hC_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCex_d2_ev : ∀ᶠ data : Plane in escaping, C_ex * data.1 ^ 2 ≤ 1 := by
    have ht : Tendsto (fun data : Plane => C_ex * data.1 ^ 2) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C_ex)).mul
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2)
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨signal, readout, C_all, c_all, N_all, hC_pos, half_pos hcR, ?_⟩
  have hR_esc := built.scale.cube.eventually hR_ev
  filter_upwards [hex_ev, hR_esc, hcr_ev, hentry_in, hbias_in, built.datum_eq shape control,
    built.scale.positive, hd_le1, hbias_R, hCex_d2_ev, escape_near built.runs, escape_near (built.datum_eq shape control),
    built.projection shape control units]
    with data hex hR hcr hentry hbias hdeq hdelta hd1 hbr hCex_d2 hruns_near hdeq_near hproj
  let delta := data.1
  let eps := delta ^ 3
  let cap := route.eta / delta ^ 2
  let p : Plane := (data.2, biasAt laps delta data.2)
  let p_ex : Plane := ((laps data).foldPath 0, biasAt laps delta data.2)
  have heps : 0 < eps := pow_pos hdelta 3
  have he1 : eps ≤ 1 := pow_le_one₀ hdelta.le hd1
  let stopFn : Plane → ℝ := fun zb => (readout (signal delta, zb)).1
  let elapFn : Plane → ℝ := fun zb => (readout (signal delta, zb)).2
  let entryFn : Plane → ℝ := fun zb => height + delta ^ 2 * stopFn zb
  let exitDatumFn : Plane → ℝ := fun q => exitDatum fast slow fold delta q.2 cap q.1
  have hdeq' : exitDatumFn p = (laps data).foldPath 0 := hdeq
  have hread_p := hex.2.2.2.self_of_nhds
  rw [show exitDatum fast slow fold delta (biasAt laps delta data.2) cap data.2 = exitDatumFn p from rfl, hdeq'] at hread_p
  have hentry_p : entryFn p_ex = exitAt height delta (laps data).stop := by
    dsimp only [entryFn, stopFn, p_ex]
    rw [hread_p]; rfl
  obtain ⟨jumpVal, pathsR, finishesR, hrunR, hj1_sm, _, _, hdatR_sm, hcostR_sm, hpureR, hgenR, hdampR⟩ :=
    hR (entryFn p_ex) (by rwa [hentry_p]) p.2 hbias
  let p_R : Plane := (entryFn p_ex, p.2)
  let exitTotalCost : Plane → ℝ := fun zb =>
    delta ^ 2 * elapFn zb + ((jumpVal (entryFn zb, zb.2)).2 + eps * Branch.time slow eps zb.2 (finishesR (entryFn zb, zb.2)) (pathsR (entryFn zb, zb.2)))
  let rightEdgeZB : Plane → ℝ := fun zb =>
    datum fast eps (jumpVal (entryFn zb, zb.2)).1 route.cut (finishesR (entryFn zb, zb.2))
  let rightEdge : Plane → ℝ := fun q => rightEdgeZB (exitDatumFn q, q.2)
  have hentry_sm : SmoothAt entryFn p_ex :=
    (SmoothAt.const height p_ex).add ((SmoothAt.const (delta ^ 2) p_ex).mul hex.1)
  have hψ_sm : SmoothAt (fun zb : Plane => (entryFn zb, zb.2)) p_ex :=
    hentry_sm.prodMk (SmoothAt.of_contDiff contDiff_snd)
  have htot_sm : SmoothAt exitTotalCost p_ex :=
    ((SmoothAt.const (delta ^ 2) p_ex).mul hex.2.1).add (hcostR_sm.comp (f := fun zb => (entryFn zb, zb.2)) hψ_sm)
  have hrezb_sm : SmoothAt rightEdgeZB p_ex := hdatR_sm.comp (f := fun zb => (entryFn zb, zb.2)) hψ_sm
  have hre_sm : SmoothAt rightEdge p :=
    (show SmoothAt rightEdgeZB (exitDatumFn p, p.2) by rwa [hdeq']).comp
      (f := fun q => (exitDatumFn q, q.2)) (hcr.2.1.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hbias_cont : ContinuousAt (biasAt laps delta) data.2 :=
    (hproj.derivative.1.differentiableAt (by simp)).continuousAt
  have hzs_tends : Tendsto (fun s => (exitDatumFn (s, biasAt laps delta s), biasAt laps delta s))
      (𝓝 data.2) (𝓝 p_ex) := by
    have hsm_z : SmoothAt exitDatumFn p := hcr.2.1
    have hpair := hsm_z.self.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hbias_cont.tendsto)
    change Tendsto (fun s => (exitDatumFn (s, biasAt laps delta s), biasAt laps delta s)) (𝓝 data.2) (𝓝 ((laps data).foldPath 0, p.2))
    rw [← hdeq']
    exact hpair.prodMk_nhds hbias_cont.tendsto
  have hentry_s_tends : Tendsto (fun s => (entryFn (exitDatumFn (s, biasAt laps delta s), biasAt laps delta s),
      biasAt laps delta s)) (𝓝 data.2) (𝓝 p_R) :=
    (hψ_sm.self.continuousAt.tendsto.comp hzs_tends)
  have hagree : ∀ᶠ s in 𝓝 data.2,
      let z_s := exitDatum fast slow fold delta (biasAt laps delta s) cap s
      let lap := laps (delta, s)
      exitTotalCost (z_s, biasAt laps delta s) =
        cost slow (fun _ => 1) fold delta lap.bias lap.foldPath 0 lap.stop +
          route.jumpCost (fun _ => 1) delta lap + lap.afterCost slow (fun _ => 1) ∧
      rightEdge (s, biasAt laps delta s) =
        datum fast eps (lap.jump route.port) route.cut lap.last := by
    filter_upwards [hex.2.2.2, hentry_s_tends.eventually hrunR, hruns_near, hdeq_near] with s hread ⟨hseg, hleg1⟩ hrun hds
    have he_s : entryFn (exitDatumFn (s, biasAt laps delta s), biasAt laps delta s) =
        exitAt height delta (laps (delta, s)).stop := by
      dsimp only [entryFn, stopFn, exitDatumFn]
      rw [hread]; rfl
    have hel_s : elapFn (exitDatumFn (s, biasAt laps delta s), biasAt laps delta s) =
        elapsed slow fold delta (biasAt laps delta s) (laps (delta, s)).foldPath 0 (laps (delta, s)).stop := by
      dsimp only [elapFn, exitDatumFn]
      rw [hread]; rfl
    rw [he_s] at hseg hleg1
    have hj_eq := hseg.read shape hrun.jump
    have hport_eq : (jumpVal (exitAt height delta (laps (delta, s)).stop, biasAt laps delta s)).1 =
        (laps (delta, s)).jump route.port := congrArg Prod.fst hj_eq
    have hjcost_eq : (jumpVal (exitAt height delta (laps (delta, s)).stop, biasAt laps delta s)).2 =
        route.jumpCost (fun _ => 1) delta (laps (delta, s)) := by
      have h2 := congrArg Prod.snd hj_eq
      rw [h2, Route.jumpCost, Jump.integral_time]
    have hleg2 := hrun.circuit.legs.last
    change route.sections.rightPart.Run eps (laps (delta, s)).bias ((laps (delta, s)).jump route.port)
      route.port (laps (delta, s)).after (laps (delta, s)).last at hleg2
    rw [← hport_eq] at hleg2
    have huniq := hleg1.unique hleg2 route.sections.rightPart.box
      route.sections.rightPart.window.long heps (hrun.tiny.le.trans hbr)
    refine ⟨?_, ?_⟩
    · simp only [exitTotalCost, exitDatumFn, he_s, hel_s, hjcost_eq]
      have hc0 : delta ^ 2 * elapsed slow fold delta (biasAt laps delta s) (laps (delta, s)).foldPath 0 (laps (delta, s)).stop =
          cost slow (fun _ => 1) fold delta (laps (delta, s)).bias (laps (delta, s)).foldPath 0 (laps (delta, s)).stop := by
        dsimp only [biasAt, delta]
        rw [cost_time _ _ _ _ _ _ _ hdelta]
        have hdne : data.1 ≠ 0 := hdelta.ne'
        field_simp
      have ha_eq : eps * Branch.time slow eps (biasAt laps delta s)
          (finishesR (exitAt height delta (laps (delta, s)).stop, biasAt laps delta s))
          (pathsR (exitAt height delta (laps (delta, s)).stop, biasAt laps delta s)) =
          (laps (delta, s)).afterCost slow (fun _ => 1) := by
        rw [Lap.afterCost, Branch.integral_time _ _ _ _ _ heps, huniq.1]
        unfold Branch.integral
        exact intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (route.sections.rightPart.window.long.le.trans hleg2.inside.1.le)] at ht
          simp only [Branch.integrand, one_div]
          congr 2
          exact congrArg slow (huniq.2 ⟨ht.1, ht.2.trans hleg2.inside.2.le⟩)
      rw [hc0, ha_eq]; ring
    · simp only [rightEdge, rightEdgeZB, exitDatumFn, he_s, hport_eq, huniq.1]
  have hd2_le1 : delta ^ 2 ≤ 1 := by nlinarith
  have hentry_gen (us : List Plane) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) :
      |dirDeriv us entryFn p_ex| ≤ C_ex * delta ^ 2 * prodNorm us := by
    have hne : us ≠ [] := by intro h; simp [h] at hu1
    rw [show entryFn = fun zb => height + delta ^ 2 * stopFn zb from rfl,
      dirDeriv_add (SmoothAt.const height p_ex) ((SmoothAt.const (delta ^ 2) p_ex).mul hex.1),
      dirDeriv_const height p_ex hne, zero_add, dirDeriv_const_mul (delta ^ 2) hex.1,
      abs_mul, abs_of_pos (sq_pos_of_pos hdelta)]
    calc delta ^ 2 * |dirDeriv us stopFn p_ex|
        ≤ delta ^ 2 * (C_ex * prodNorm us) := mul_le_mul_of_nonneg_left (hex.2.2.1 us hu2).1 (sq_nonneg delta)
      _ = C_ex * delta ^ 2 * prodNorm us := by ring
  have hpure_tot (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
      |partialXY i 0 exitTotalCost p_ex| ≤ C_all * delta ^ 2 := by
    have h1 : |partialXY i 0 (fun zb => delta ^ 2 * elapFn zb) p_ex| ≤ C_ex * delta ^ 2 := by
      rw [partialXY, dirDeriv_const_mul (delta ^ 2) hex.2.1, abs_mul, abs_of_pos (sq_pos_of_pos hdelta)]
      have h := (hex.2.2.1 (partialList i 0) (by rw [partialList_length]; omega)).2
      rw [prodNorm_partialList, mul_one] at h; nlinarith [sq_nonneg delta]
    have h2 : |partialXY i 0 (fun zb => (jumpVal (entryFn zb, zb.2)).2 +
        eps * Branch.time slow eps zb.2 (finishesR (entryFn zb, zb.2)) (pathsR (entryFn zb, zb.2))) p_ex| ≤
        5 * C_R * C_ex * delta ^ 2 := by
      let costR : Plane → ℝ := fun q => (jumpVal q).2 + eps * Branch.time slow eps q.2 (finishesR q) (pathsR q)
      have hc_comp : SmoothAt (fun zb => costR (entryFn zb, zb.2)) p_ex :=
        (show SmoothAt costR (entryFn p_ex, p_ex.2) from hcostR_sm).comp (f := fun zb => (entryFn zb, zb.2)) hψ_sm
      have hslice_eq : partialXY i 0 (fun zb => costR (entryFn zb, zb.2)) p_ex =
          iteratedDeriv i (fun z => costR (entryFn (z, p_ex.2), p_ex.2)) p_ex.1 := by
        rw [partialXY, Branch.dirDeriv_fst_slice_eq hc_comp]
        have h := dirDeriv_real_eq (List.replicate i (1 : ℝ))
          (hc_comp.comp (f := fun z : ℝ => (z, p_ex.2))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p_ex.2 _)))
        simpa [List.prod_replicate, List.length_replicate] using h
      rw [hslice_eq]
      let f1d : ℝ → ℝ := fun e => costR (e, p_ex.2)
      let g1d : ℝ → ℝ := fun z => entryFn (z, p_ex.2)
      have hf1d_sm : SmoothAt f1d (g1d p_ex.1) :=
        (show SmoothAt costR (entryFn p_ex, p_ex.2) from hcostR_sm).comp
          (f := fun e : ℝ => (e, p_ex.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p_ex.2 _))
      have hg1d_sm : SmoothAt g1d p_ex.1 :=
        hentry_sm.comp (f := fun z : ℝ => (z, p_ex.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p_ex.2 _))
      have hbf1d (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : |iteratedDeriv k f1d (g1d p_ex.1)| ≤ C_R := by
        have h := dirDeriv_real_eq (List.replicate k (1 : ℝ)) hf1d_sm
        rw [show iteratedDeriv k f1d (g1d p_ex.1) = partialXY k 0 costR p_R by
          rw [partialXY, Branch.dirDeriv_fst_slice_eq hcostR_sm]
          simpa [List.prod_replicate, List.length_replicate] using h.symm]
        exact hpureR k hk1 hk3
      have hbg1d (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : |iteratedDeriv k g1d p_ex.1| ≤ C_ex * delta ^ 2 := by
        have h := dirDeriv_real_eq (List.replicate k (1 : ℝ)) hg1d_sm
        have heq_d : iteratedDeriv k g1d p_ex.1 = dirDeriv (partialList k 0) entryFn p_ex := by
          rw [Branch.dirDeriv_fst_slice_eq hentry_sm]
          simpa [List.prod_replicate, List.length_replicate] using h.symm
        rw [heq_d]
        have hb := hentry_gen (partialList k 0) (by rw [partialList_length]; omega) (by rw [partialList_length]; omega)
        rwa [prodNorm_partialList, mul_one] at hb
      have hbd1d := iteratedDeriv_comp_small_1d hf1d_sm hg1d_sm hCR.le (by positivity) hCex_d2 hbf1d hbg1d hi1 hi3
      linarith
    rw [partialXY, dirDeriv_add ((SmoothAt.const (delta ^ 2) p_ex).mul hex.2.1)
      ((show SmoothAt _ (entryFn p_ex, p_ex.2) from hcostR_sm).comp (f := fun zb => (entryFn zb, zb.2)) hψ_sm)]
    calc _ ≤ C_ex * delta ^ 2 + 5 * C_R * C_ex * delta ^ 2 := (abs_add_le ..).trans (add_le_add h1 h2)
      _ = C_pure * delta ^ 2 := by unfold C_pure; ring
      _ ≤ C_all * delta ^ 2 := mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (sq_nonneg delta)
  have hlc3 : ∀ {m : ℕ}, m ≤ 3 → (lowerCount m : ℝ) ≤ (lowerCount 3 : ℝ) := fun {m} hm => by
    exact_mod_cast (show lowerCount m ≤ lowerCount 3 by
      match m with | 0 => simp [lowerCount] | 1 => simp [lowerCount] | 2 => simp [lowerCount] | 3 => simp [lowerCount] | n + 4 => omega)
  have hcomp_ex (f : Plane → ℝ) (hf : SmoothAt f p_R)
      (hbf : ∀ k l, 1 ≤ k + l → k + l ≤ 3 → |partialXY k l f p_R| ≤ C_R / eps ^ N_R)
      {i j : ℕ} (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
      |partialXY i j (fun zb => f (entryFn zb, zb.2)) p_ex| ≤ C_rz_gen / delta ^ N_tot_gen := by
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => f (qw.2, qw.1.2))
      (g := entryFn) (p := p_ex) (vs := partialList i j) (M := C_R / eps ^ N_R) (Y := C_ex * delta ^ 2)
      (hf.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
        ((SmoothAt.of_contDiff contDiff_snd).prodMk
          ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))))
      hentry_sm hne (by positivity) (by positivity)
      (fun α β hα1 hα2 => evalPartial_fst_swap_bound (p := p_ex) hf α β (hbf β α.length (by omega) (by rw [partialList_length] at hα2; omega)))
      (fun us hu1 hu2 => hentry_gen us hu1 (by rw [partialList_length] at hu2; omega))
    rw [partialXY]; rw [partialList_length, prodNorm_partialList, mul_one] at hbd
    have hpow_y : (1 + C_ex * delta ^ 2) ^ (i + j) ≤ (1 + C_ex) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith) _).trans (pow_le_pow_right₀ (by linarith) h2)
    have hpow_eps : C_R / eps ^ N_R = C_R / delta ^ N_tot_gen := by
      unfold eps N_tot_gen; rw [← pow_mul]
    exact hbd.trans (by
      rw [hpow_eps]
      calc (1 + (lowerCount (i + j) : ℝ)) * (C_R / delta ^ N_tot_gen) * (1 + C_ex * delta ^ 2) ^ (i + j)
          ≤ (1 + (lowerCount 3 : ℝ)) * (C_R / delta ^ N_tot_gen) * (1 + C_ex) ^ 3 := by
            have := hlc3 h2; gcongr
        _ = C_rz_gen / delta ^ N_tot_gen := by unfold C_rz_gen; ring)
  have hgen_tot (i j : ℕ) (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
      |partialXY i j exitTotalCost p_ex| ≤ C_all / delta ^ N_all := by
    have h1' : |partialXY i j (fun zb => delta ^ 2 * elapFn zb) p_ex| ≤ C_ex / delta ^ N_tot_gen := by
      rw [partialXY, dirDeriv_const_mul (delta ^ 2) hex.2.1, abs_mul, abs_of_pos (sq_pos_of_pos hdelta)]
      have h := (hex.2.2.1 (partialList i j) (by rw [partialList_length]; omega)).2
      rw [prodNorm_partialList, mul_one] at h
      have hp1 : 1 ≤ 1 / delta ^ N_tot_gen := (one_le_div (pow_pos hdelta _)).mpr (pow_le_one₀ hdelta.le hd1)
      calc delta ^ 2 * |dirDeriv (partialList i j) elapFn p_ex|
          ≤ 1 * C_ex := mul_le_mul hd2_le1 h (abs_nonneg _) zero_le_one
        _ ≤ C_ex * (1 / delta ^ N_tot_gen) := by rw [one_mul]; exact le_mul_of_one_le_right hCex.le hp1
        _ = C_ex / delta ^ N_tot_gen := by ring
    have h2' := hcomp_ex (fun q => (jumpVal q).2 + eps * Branch.time slow eps q.2 (finishesR q) (pathsR q))
      hcostR_sm (fun k l hkl1 hkl2 => (hgenR k l hkl1 hkl2).2) h1 h2
    have hmono : 1 / delta ^ N_tot_gen ≤ 1 / delta ^ N_all :=
      one_div_le_one_div_of_le (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (Nat.le_add_right _ _))
    rw [partialXY, dirDeriv_add ((SmoothAt.const (delta ^ 2) p_ex).mul hex.2.1)
      ((show SmoothAt _ (entryFn p_ex, p_ex.2) from hcostR_sm).comp (f := fun zb => (entryFn zb, zb.2)) hψ_sm)]
    calc _ ≤ C_ex / delta ^ N_tot_gen + C_rz_gen / delta ^ N_tot_gen := (abs_add_le ..).trans (add_le_add h1' h2')
      _ = C_tot_gen * (1 / delta ^ N_tot_gen) := by unfold C_tot_gen; ring
      _ ≤ C_all * (1 / delta ^ N_all) :=
          mul_le_mul (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hmono (by positivity) hC_pos.le
      _ = C_all / delta ^ N_all := by ring
  have hgen_re (i j : ℕ) (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
      |partialXY i j rightEdge p| ≤ C_all / delta ^ N_all := by
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => rightEdgeZB (qw.2, qw.1.2))
      (g := exitDatumFn) (p := p) (vs := partialList i j)
      (M := C_rz_gen / delta ^ N_tot_gen) (Y := C_cr * (1 / delta) ^ N_cr)
      ((show SmoothAt rightEdgeZB (exitDatumFn p, p.2) by rwa [hdeq']).comp
        (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
        ((SmoothAt.of_contDiff contDiff_snd).prodMk
          ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))))
      hcr.2.1 hne (by positivity) (by positivity)
      (fun α β hα1 hα2 => evalPartial_fst_swap_bound (by rwa [hdeq']) α β (by
        rw [hdeq']
        exact hcomp_ex (fun q => datum fast eps (jumpVal q).1 route.cut (finishesR q))
          hdatR_sm (fun k l hkl1 hkl2 => (hgenR k l hkl1 hkl2).1) (by omega)
          (by rw [partialList_length] at hα2; omega)))
      (fun us hu1 hu2 => (hcr.2.2.2.2.2.1 us hu1 (by rw [partialList_length] at hu2; omega)).2.1)
    rw [partialXY]; rw [partialList_length, prodNorm_partialList, mul_one] at hbd
    have hR1 : 1 ≤ (1 / delta : ℝ) ^ N_cr := one_le_pow₀ ((one_le_div hdelta).mpr hd1)
    have h1Y : 1 + C_cr * (1 / delta) ^ N_cr ≤ (1 + C_cr) * (1 / delta) ^ N_cr := by nlinarith
    have hpow_y : (1 + C_cr * (1 / delta) ^ N_cr) ^ (i + j) ≤ (1 + C_cr) ^ 3 * (1 / delta) ^ (3 * N_cr) := by
      calc _ ≤ ((1 + C_cr) * (1 / delta) ^ N_cr) ^ (i + j) := pow_le_pow_left₀ (by positivity) h1Y _
        _ ≤ ((1 + C_cr) * (1 / delta) ^ N_cr) ^ 3 := pow_le_pow_right₀ (by nlinarith) h2
        _ = _ := by rw [mul_pow, ← pow_mul, mul_comm N_cr 3]
    refine hbd.trans ?_
    calc (1 + (lowerCount (i + j) : ℝ)) * (C_rz_gen / delta ^ N_tot_gen) * (1 + C_cr * (1 / delta) ^ N_cr) ^ (i + j)
        ≤ (1 + (lowerCount 3 : ℝ)) * (C_rz_gen / delta ^ N_tot_gen) * ((1 + C_cr) ^ 3 * (1 / delta) ^ (3 * N_cr)) := by
          have := hlc3 h2; gcongr
      _ = C_re_gen / delta ^ N_all := by
          unfold C_re_gen N_all N_re_gen; rw [pow_add, one_div_pow]; ring
      _ ≤ C_all / delta ^ N_all := div_le_div_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (pow_pos hdelta _).le
  have hdamp_re (i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ 3) :
      |partialXY i j rightEdge p| ≤ C_all * Real.exp (-(c_all / eps)) := by
    have hrz_damp (k l : ℕ) (hk : 1 ≤ k) (hkl : k + l ≤ 3) :
        |partialXY k l rightEdgeZB p_ex| ≤ C_rz_d * Real.exp (-(c_R / eps)) := by
      have hd := dirDeriv_fst_comp_bound_damped
        (f := fun q => datum fast eps (jumpVal q).1 route.cut (finishesR q)) (g := entryFn) (p := p_ex)
        (M := C_R * Real.exp (-(c_R / eps))) (Y := C_ex * delta ^ 2)
        (by positivity) (by positivity) hdatR_sm hentry_sm
        (fun a b ha hab => hdampR a b ha hab) hentry_gen hk hkl
      refine hd.trans ?_
      have h1 : (1 + C_ex * delta ^ 2) ^ 2 ≤ 4 := by nlinarith [show 0 ≤ C_ex * delta ^ 2 by positivity]
      have h2 : C_ex * delta ^ 2 ≤ 1 := hCex_d2
      calc (2 : ℝ) ^ 2 * (1 + (lowerCount 2 : ℝ)) * (C_R * Real.exp (-(c_R / eps))) *
              (1 + C_ex * delta ^ 2) ^ 2 * (C_ex * delta ^ 2)
          ≤ 4 * (1 + (lowerCount 2 : ℝ)) * (C_R * Real.exp (-(c_R / eps))) * 4 * 1 := by
            have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
            rw [h4]; gcongr
        _ = C_rz_d * Real.exp (-(c_R / eps)) := by unfold C_rz_d; ring
    have hd := dirDeriv_fst_comp_bound_damped
      (f := rightEdgeZB) (g := exitDatumFn) (p := p)
      (M := C_rz_d * Real.exp (-(c_R / eps))) (Y := C_cr * (1 / delta) ^ N_cr)
      (by positivity) (by positivity) (by rwa [hdeq']) hcr.2.1
      (fun a b ha hab => by rw [hdeq']; exact hrz_damp a b ha hab)
      (fun us hu1 hu2 => (hcr.2.2.2.2.2.1 us hu1 hu2).2.1) hi hij
    have hR1 : 1 ≤ (1 / delta : ℝ) ^ N_cr := one_le_pow₀ ((one_le_div hdelta).mpr hd1)
    have h1Y : 1 + C_cr * (1 / delta) ^ N_cr ≤ (1 + C_cr) * (1 / delta) ^ N_cr := by nlinarith
    have habs := eps_inv_pow_mul_exp_le N_cr hcR heps
    refine hd.trans ?_
    calc (2 : ℝ) ^ 2 * (1 + (lowerCount 2 : ℝ)) * (C_rz_d * Real.exp (-(c_R / eps))) *
            (1 + C_cr * (1 / delta) ^ N_cr) ^ 2 * (C_cr * (1 / delta) ^ N_cr)
        ≤ 4 * (1 + (lowerCount 2 : ℝ)) * (C_rz_d * Real.exp (-(c_R / eps))) *
            ((1 + C_cr) * (1 / delta) ^ N_cr) ^ 2 * (C_cr * (1 / delta) ^ N_cr) := by
          have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
          rw [h4]; gcongr
      _ = 4 * (1 + (lowerCount 2 : ℝ)) * C_rz_d * (1 + C_cr) ^ 2 * C_cr *
            ((1 / eps) ^ N_cr * Real.exp (-(c_R / eps))) := by
          have hp : ((1 / delta : ℝ) ^ N_cr) ^ 2 * (1 / delta) ^ N_cr = (1 / eps) ^ N_cr := by
            unfold eps; rw [← pow_mul, ← pow_add, show N_cr * 2 + N_cr = 3 * N_cr by omega, pow_mul, one_div_pow]
          rw [mul_pow]
          calc 4 * (1 + (lowerCount 2 : ℝ)) * (C_rz_d * Real.exp (-(c_R / eps))) *
                ((1 + C_cr) ^ 2 * ((1 / delta) ^ N_cr) ^ 2) * (C_cr * (1 / delta) ^ N_cr)
              = 4 * (1 + (lowerCount 2 : ℝ)) * C_rz_d * (1 + C_cr) ^ 2 * C_cr *
                ((((1 / delta) ^ N_cr) ^ 2 * (1 / delta) ^ N_cr) * Real.exp (-(c_R / eps))) := by ring
            _ = _ := by rw [hp]
      _ ≤ 4 * (1 + (lowerCount 2 : ℝ)) * C_rz_d * (1 + C_cr) ^ 2 * C_cr *
            (((2 * (N_cr + 1 : ℝ)) / c_R) ^ N_cr * Real.exp (-(c_all / eps))) := by gcongr
      _ = C_re_d * Real.exp (-(c_all / eps)) := by unfold C_re_d; ring
      _ ≤ C_all * Real.exp (-(c_all / eps)) :=
          mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (Real.exp_pos _).le
  exact ⟨exitTotalCost, rightEdge, htot_sm, hre_sm, hagree, hpure_tot,
    fun i j h1 h2 => ⟨hgen_tot i j h1 h2, hgen_re i j h1 h2⟩, hdamp_re⟩

private theorem central_matching_on_atlas {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ (C_all c_all : ℝ) (N_all : ℕ), 0 < C_all ∧ 0 < c_all ∧
      ∀ᶠ data in escaping,
        let delta := data.1
        let eps := delta ^ 3
        let p : Plane := (data.2, biasAt laps delta data.2)
        ∃ (matchFn centralCost2D : Plane → ℝ),
          SmoothAt matchFn p ∧ SmoothAt centralCost2D p ∧
          (∀ᶠ s in 𝓝 data.2,
            matchFn (s, biasAt laps delta s) = 0 ∧
            centralCost2D (s, biasAt laps delta s) = Central.slowIntegral (fun _ => 1) route.cut (laps (delta, s)).center) ∧
          (Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) ≤
            |partialXY 0 1 matchFn p|) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j matchFn p| ≤ C_all / delta ^ N_all ∧
            |partialXY i j centralCost2D p| ≤ C_all / delta ^ N_all) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j matchFn p| ≤ C_all * Real.exp (-(c_all / eps)) ∧
            |partialXY i j centralCost2D p| ≤ C_all * Real.exp (-(c_all / eps))) := by
  obtain ⟨C_m, hCm, c_m, hc_m, N_m, hmid_ev⟩ := middle_piece_on_atlas built shape control units
  obtain ⟨_, _, C_r, c_r, N_r, hCr, hc_r, hright_ev⟩ := exit_right_piece_on_atlas built shape control units
  have hshort := route.sections.short shape
  obtain ⟨radL, hradL, C_cL, hCcL, c_cL, hc_cL, N_cL, hcL_ev⟩ :=
    Central.central_wing_higher route.corridor shape control hshort (by norm_num : |(-1 : ℝ)| = 1) route.positive.le
  obtain ⟨radR, hradR, C_cR, hCcR, c_cR, hc_cR, N_cR, hcR_ev⟩ :=
    Central.central_wing_higher route.corridor shape control hshort abs_one route.positive.le
  let C_e := 8 * max C_m C_r
  let c_e := min c_m c_r
  let N_e := max N_m N_r
  let C_c := max C_cL C_cR
  let N_c := max N_cL N_cR
  let N_g := 3 * N_c + 3 * N_e
  let N_d := N_c + N_e
  let C_g := 2 * (1 + (lowerCount 3 : ℝ)) * C_c * (1 + C_e) ^ 3
  let C_d := 2 * (4 * (1 + (lowerCount 2 : ℝ)) * C_c * (1 + C_e) ^ 2 * C_e *
    ((2 * (N_d + 1 : ℝ)) / c_e) ^ N_d)
  let C_all := max (max C_g C_d) 1
  let c_all := c_e / 2
  have hCe_nn : 0 ≤ C_e := by unfold C_e; positivity
  have hc_e : 0 < c_e := lt_min hc_m hc_r
  have hC_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Eventually `leftEdge p` and `rightEdge p` lie within `rad / 2` of `principal (±route.cut)`
  have hL_arr := built.scale.cube.eventually (route.sections.middlePart.box.arrival_estimate route.sections.middlePart.window.long)
  have hR_arr := built.scale.cube.eventually (route.sections.rightPart.box.arrival_estimate route.sections.rightPart.window.long)
  have hL_sm_ev : ∀ᶠ data : Plane in escaping,
      Branch.errorSize route.sections.middlePart.small route.sections.middlePart.large * data.1 ^ 3 +
        route.scale * data.1 ^ 3 / deriv (Branch.mirror fast) route.cut ≤ radL / 2 := by
    have h1 := ((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3
    have ht : Tendsto (fun data : Plane =>
        Branch.errorSize route.sections.middlePart.small route.sections.middlePart.large * data.1 ^ 3 +
          route.scale * data.1 ^ 3 / deriv (Branch.mirror fast) route.cut) escaping (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul h1).add ((tendsto_const_nhds.mul h1).div_const _))
    exact ht.eventually (Iic_mem_nhds (half_pos hradL))
  have hR_sm_ev : ∀ᶠ data : Plane in escaping,
      Branch.errorSize route.sections.rightPart.small route.sections.rightPart.large * data.1 ^ 3 +
        route.scale * data.1 ^ 3 / deriv fast route.cut ≤ radR / 2 := by
    have h1 := ((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3
    have ht : Tendsto (fun data : Plane =>
        Branch.errorSize route.sections.rightPart.small route.sections.rightPart.large * data.1 ^ 3 +
          route.scale * data.1 ^ 3 / deriv fast route.cut) escaping (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul h1).add ((tendsto_const_nhds.mul h1).div_const _))
    exact ht.eventually (Iic_mem_nhds (half_pos hradR))
  have hbias_L : ∀ᶠ data : Plane in escaping, route.scale * data.1 ^ 3 ≤ route.sections.middlePart.small := by
    have ht : Tendsto (fun data : Plane => route.scale * data.1 ^ 3) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := route.scale)).mul
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3)
      simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using h
    exact ht.eventually (Iic_mem_nhds route.sections.middlePart.box.positive)
  have hbias_R : ∀ᶠ data : Plane in escaping, route.scale * data.1 ^ 3 ≤ route.sections.rightPart.small := by
    have ht : Tendsto (fun data : Plane => route.scale * data.1 ^ 3) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := route.scale)).mul
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 3)
      simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero] using h
    exact ht.eventually (Iic_mem_nhds route.sections.rightPart.box.positive)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  -- Lower bound dominance: `2 * massFloor / (high * √eps) - C_c * exp(-c / eps) ≥ massFloor / (high * √eps)`
  have hfloor_dom : ∀ᶠ data : Plane in escaping,
      2 * C_c * C_e / data.1 ^ N_e * Real.exp (-(min c_cL c_cR / data.1 ^ 3)) ≤
        Central.massFloor route.cut route.low route.high route.scale / (route.high * √(data.1 ^ 3)) := by
    have hpos_h : 0 < route.high := route.corridor.toBand.positive.trans_le route.corridor.toBand.ordered
    have hmf_pos : 0 < Central.massFloor route.cut route.low route.high route.scale := Real.exp_pos _
    let K_f : ℝ := 2 * C_c * C_e * route.high / Central.massFloor route.cut route.low route.high route.scale
    have hmul0 : Tendsto (fun data : Plane => K_f *
        (Real.exp (-(min c_cL c_cR / data.1 ^ 3)) / (data.1 ^ 3) ^ N_e)) escaping (𝓝 0) := by
      have h := ((Central.exp_flat (lt_min hc_cL hc_cR) N_e).comp built.scale.cube).const_mul K_f
      rw [mul_zero] at h
      exact h
    filter_upwards [built.scale.positive, hd_le1, hmul0.eventually (Iic_mem_nhds zero_lt_one)] with data hdelta hd1 hle1
    have heps : 0 < data.1 ^ 3 := pow_pos hdelta 3
    have hsq_le : √(data.1 ^ 3) ≤ 1 := Real.sqrt_le_one.mpr (pow_le_one₀ hdelta.le hd1)
    have hpow_le : 1 / data.1 ^ N_e ≤ 1 / (data.1 ^ 3) ^ N_e := by
      rw [← pow_mul]
      exact one_div_le_one_div_of_le (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (by omega))
    have h1 : K_f * ((1 / data.1 ^ N_e) * Real.exp (-(min c_cL c_cR / data.1 ^ 3))) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
        (by positivity : 0 ≤ K_f)).trans ?_
      have heq_f : K_f * (1 / (data.1 ^ 3) ^ N_e * Real.exp (-(min c_cL c_cR / data.1 ^ 3))) =
          K_f * (Real.exp (-(min c_cL c_cR / data.1 ^ 3)) / (data.1 ^ 3) ^ N_e) := by ring
      rw [heq_f]; exact hle1
    rw [le_div_iff₀ (mul_pos hpos_h (Real.sqrt_pos_of_pos heps))]
    calc 2 * C_c * C_e / data.1 ^ N_e * Real.exp (-(min c_cL c_cR / data.1 ^ 3)) * (route.high * √(data.1 ^ 3))
        ≤ 2 * C_c * C_e * (1 / data.1 ^ N_e) * Real.exp (-(min c_cL c_cR / data.1 ^ 3)) * (route.high * 1) := by
          rw [div_eq_mul_one_div]; gcongr
      _ = Central.massFloor route.cut route.low route.high route.scale *
            (K_f * ((1 / data.1 ^ N_e) * Real.exp (-(min c_cL c_cR / data.1 ^ 3)))) := by
          unfold K_f; field_simp
      _ ≤ Central.massFloor route.cut route.low route.high route.scale * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨C_all, c_all, N_g, hC_pos, half_pos hc_e, ?_⟩
  filter_upwards [hmid_ev, hright_ev, built.scale.cube.eventually hcL_ev, built.scale.cube.eventually hcR_ev,
    hL_arr, hR_arr, hL_sm_ev, hR_sm_ev, hbias_L, hbias_R, hfloor_dom,
    built.scale.positive, hd_le1, built.scale.cube.eventually route.corridor.toBand.long,
    escape_near built.runs, built.projection shape control units]
    with data hmid hright hcL hcR hLa hRa hLsm hRsm hbL hbR hdom hdelta hd1 hlong hruns_near hproj
  obtain ⟨leftEdge, _, hL_sm, _, hL_ag, hL_gen, hL_damp⟩ := hmid
  obtain ⟨_, rightEdge, _, hR_sm, hR_ag, _, hR_gen, hR_damp⟩ := hright
  let delta := data.1
  let eps := delta ^ 3
  let p : Plane := (data.2, biasAt laps delta data.2)
  have heps : 0 < eps := pow_pos hdelta 3
  have he1 : eps ≤ 1 := pow_le_one₀ hdelta.le hd1
  have hrun := hruns_near.self_of_nhds
  have hbias_in : p.2 ∈ Icc (-(route.scale * eps)) (route.scale * eps) := abs_le.mp hrun.tiny.le
  have hLe_in : leftEdge p ∈ Icc (Central.principal fast slow (-1 * route.cut) - radL / 2)
      (Central.principal fast slow (-1 * route.cut) + radL / 2) := by
    have heq := hL_ag.self_of_nhds.1
    rw [heq, ← Branch.middle_principal shape control route.sections.positive (route.sections.short shape)]
    have h1 := hLa (-p.2) (by rw [abs_neg]; exact hrun.tiny.le.trans hbL) _ _ _ _ _ _ hrun.circuit.legs.first
    have h2 : |Branch.refSlope (Branch.mirror fast) (Branch.reverseSpeed slow) (-p.2) route.cut -
        Branch.refSlope (Branch.mirror fast) (Branch.reverseSpeed slow) 0 route.cut| ≤
        route.scale * eps / deriv (Branch.mirror fast) route.cut := by
      have hd_pos := route.sections.middlePart.box.rises _ (Ioo_subset_Icc_self route.sections.middlePart.window.inside)
      rw [Branch.refSlope, Branch.refSlope, ← sub_div, sub_zero, sub_right_comm, sub_self, zero_sub, abs_div, abs_neg, abs_of_pos hd_pos, abs_neg]
      exact div_le_div_of_nonneg_right hrun.tiny.le hd_pos.le
    have hab := (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans hLsm)
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  have hRe_in : rightEdge p ∈ Icc (Central.principal fast slow (1 * route.cut) - radR / 2)
      (Central.principal fast slow (1 * route.cut) + radR / 2) := by
    have heq := hR_ag.self_of_nhds.2
    rw [heq, ← Branch.right_principal shape control route.sections.positive]
    have h1 := hRa p.2 (hrun.tiny.le.trans hbR) _ _ _ _ _ _ hrun.circuit.legs.last
    have h2 : |Branch.refSlope fast slow p.2 route.cut - Branch.refSlope fast slow 0 route.cut| ≤
        route.scale * eps / deriv fast route.cut := by
      have hd_pos := route.sections.rightPart.box.rises _ (Ioo_subset_Icc_self route.sections.rightPart.window.inside)
      rw [Branch.refSlope, Branch.refSlope, ← sub_div, sub_zero, sub_right_comm, sub_self, zero_sub, abs_div, abs_neg, abs_of_pos hd_pos]
      exact div_le_div_of_nonneg_right hrun.tiny.le hd_pos.le
    have hab := (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans hRsm)
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  obtain ⟨uL, huL_g, _, huL0_sm, huLc_sm, huL_gen, huL_damp⟩ := hcL (leftEdge p) hLe_in p.2 hbias_in
  obtain ⟨uR, huR_g, _, huR0_sm, huRc_sm, huR_gen, huR_damp⟩ := hcR (rightEdge p) hRe_in p.2 hbias_in
  let matchFn : Plane → ℝ := fun q => uL ((leftEdge q, q.2), 0) - uR ((rightEdge q, q.2), 0)
  let cCostL : Plane → ℝ := fun q => ∫ t in (0 : ℝ)..route.cut, (uL ((leftEdge q, q.2), t))⁻¹
  let cCostR : Plane → ℝ := fun q => ∫ t in (0 : ℝ)..route.cut, (uR ((rightEdge q, q.2), t))⁻¹
  let centralCost2D : Plane → ℝ := fun q => cCostL q + cCostR q
  have hmatch_sm : SmoothAt matchFn p :=
    (huL0_sm.comp (f := fun q => (leftEdge q, q.2)) (hL_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))).sub
      (huR0_sm.comp (f := fun q => (rightEdge q, q.2)) (hR_sm.prodMk (SmoothAt.of_contDiff contDiff_snd)))
  have hcL_sm : SmoothAt cCostL p :=
    huLc_sm.comp (f := fun q => (leftEdge q, q.2)) (hL_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hcR_sm : SmoothAt cCostR p :=
    huRc_sm.comp (f := fun q => (rightEdge q, q.2)) (hR_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hcc_sm : SmoothAt centralCost2D p := hcL_sm.add hcR_sm
  have hbias_cont : ContinuousAt (biasAt laps delta) data.2 :=
    (hproj.derivative.1.differentiableAt (by simp)).continuousAt
  have hL_s_tends : Tendsto (fun s => (leftEdge (s, biasAt laps delta s), biasAt laps delta s))
      (𝓝 data.2) (𝓝 (leftEdge p, p.2)) :=
    (hL_sm.self.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hbias_cont.tendsto)).prodMk_nhds hbias_cont.tendsto
  have hR_s_tends : Tendsto (fun s => (rightEdge (s, biasAt laps delta s), biasAt laps delta s))
      (𝓝 data.2) (𝓝 (rightEdge p, p.2)) :=
    (hR_sm.self.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hbias_cont.tendsto)).prodMk_nhds hbias_cont.tendsto
  have hagree : ∀ᶠ s in 𝓝 data.2,
      matchFn (s, biasAt laps delta s) = 0 ∧
      centralCost2D (s, biasAt laps delta s) = Central.slowIntegral (fun _ => 1) route.cut (laps (delta, s)).center := by
    filter_upwards [hL_s_tends.eventually huL_g, hR_s_tends.eventually huR_g, hL_ag, hR_ag, hruns_near]
      with s ⟨hgL, heL⟩ ⟨hgR, heR⟩ ⟨hLe_s, _⟩ ⟨_, hRe_s⟩ hrun_s
    have hseg := hrun_s.circuit.closed.segment
    have hwgL := hseg.wing_graph (by norm_num : |(-1 : ℝ)| = 1)
    have hwgR := hseg.wing_graph abs_one
    have heqL := hgL.unique hwgL route.corridor.toBand (by norm_num) heps hrun_s.tiny.le
      (by rw [heL, hLe_s]; simp [Central.wing, hrun_s.circuit.closed.firstAt])
    have heqR := hgR.unique hwgR route.corridor.toBand abs_one heps hrun_s.tiny.le
      (by rw [heR, hRe_s]; simp [Central.wing, hrun_s.circuit.closed.lastAt])
    have hc_pos : 0 < route.cut := route.sections.positive
    refine ⟨?_, ?_⟩
    · simp only [matchFn, heqL (left_mem_Icc.mpr hc_pos.le), heqR (left_mem_Icc.mpr hc_pos.le), Central.wing]
      simp
    · simp only [centralCost2D, cCostL, cCostR, Central.slowIntegral]
      have hI1 : (∫ t in (0 : ℝ)..route.cut, (uL ((leftEdge (s, biasAt laps delta s), biasAt laps delta s), t))⁻¹) =
          ∫ x in (-route.cut)..0, 1 / (laps (delta, s)).center x := by
        have hs := intervalIntegral.integral_comp_neg (f := fun x => 1 / (laps (delta, s)).center x) (a := (0 : ℝ)) (b := route.cut)
        rw [neg_zero] at hs
        rw [← hs]
        exact intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hc_pos.le] at ht
          have := heqL ht; simp only [Central.wing, neg_one_mul] at this
          rw [this, one_div]
      have hI2 : (∫ t in (0 : ℝ)..route.cut, (uR ((rightEdge (s, biasAt laps delta s), biasAt laps delta s), t))⁻¹) =
          ∫ x in (0 : ℝ)..route.cut, 1 / (laps (delta, s)).center x :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hc_pos.le] at ht
          have := heqR ht; simp only [Central.wing, one_mul] at this
          rw [this, one_div]
      rw [hI1, hI2]
      have hcont_c : ContinuousOn (fun x => 1 / (laps (delta, s)).center x) (Icc (-route.cut) route.cut) :=
        continuousOn_const.div hseg.continuous (fun x hx => (route.corridor.toBand.positive.trans_le (hseg.bounded hx).1).ne')
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hcont_c.mono (by intro x hx; rw [uIcc_of_le (by linarith)] at hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable)
        ((hcont_c.mono (by intro x hx; rw [uIcc_of_le hc_pos.le] at hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable)
  -- Lower bound on `|partialXY 0 1 matchFn p|`
  have hlow_b : Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) ≤
      |partialXY 0 1 matchFn p| := by
    have hL_ev : ∀ᶠ b in 𝓝 p.2, Central.Graph fast slow eps b (-1) 0 route.cut route.low route.high (fun t => uL ((leftEdge p, b), t)) ∧
        uL ((leftEdge p, b), route.cut) = leftEdge p :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually huL_g
    have hR_ev : ∀ᶠ b in 𝓝 p.2, Central.Graph fast slow eps b 1 0 route.cut route.low route.high (fun t => uR ((rightEdge p, b), t)) ∧
        uR ((rightEdge p, b), route.cut) = rightEdge p :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually huR_g
    have hdl : DifferentiableAt ℝ (fun b => uL ((leftEdge p, b), 0)) p.2 :=
      (huL0_sm.comp (f := fun b : ℝ => (leftEdge p, b)) ((SmoothAt.const _ _).prodMk (SmoothAt.of_contDiff contDiff_id))).self.differentiableAt (by simp)
    have hdr : DifferentiableAt ℝ (fun b => uR ((rightEdge p, b), 0)) p.2 :=
      (huR0_sm.comp (f := fun b : ℝ => (rightEdge p, b)) ((SmoothAt.const _ _).prodMk (SmoothAt.of_contDiff contDiff_id))).self.differentiableAt (by simp)
    have hlb := Central.central_match_deriv_lower
      (left := fun q t => uL (q, t)) (right := fun q t => uR (q, t))
      route.corridor.toBand heps hL_ev hR_ev hrun.tiny hlong hdl hdr
    have hsplit : partialXY 0 1 matchFn p =
        deriv (fun b => uL ((leftEdge p, b), 0) - uR ((rightEdge p, b), 0)) p.2 +
        (partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2) * partialXY 0 1 leftEdge p -
         partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2) * partialXY 0 1 rightEdge p) := by
      have hd1 : HasFDerivAt (fun q : Plane => (leftEdge q, q.2)) _ p :=
        (hL_sm.self.differentiableAt (by simp)).hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hd2 : HasFDerivAt (fun q : Plane => (rightEdge q, q.2)) _ p :=
        (hR_sm.self.differentiableAt (by simp)).hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hf1 := ((huL0_sm.self.differentiableAt (by simp)).hasFDerivAt.comp p hd1).fderiv
      have hf2 := ((huR0_sm.self.differentiableAt (by simp)).hasFDerivAt.comp p hd2).fderiv
      have hsub := congrArg (fun L => L (0, 1))
        (((huL0_sm.self.differentiableAt (by simp)).hasFDerivAt.comp p hd1).sub
          ((huR0_sm.self.differentiableAt (by simp)).hasFDerivAt.comp p hd2)).fderiv
      have hpair_eq (f : Plane → ℝ) (g : Plane → ℝ) (hf : SmoothAt f (g p, p.2)) :
          fderiv ℝ f (g p, p.2) (fderiv ℝ g p (0, 1), (1 : ℝ)) =
          partialXY 1 0 f (g p, p.2) * partialXY 0 1 g p + deriv (fun b => f (g p, b)) p.2 := by
        have hsp : (fderiv ℝ g p (0, 1), (1 : ℝ)) = fderiv ℝ g p (0, 1) • (1, 0) + (0, 1) := by ext <;> simp
        rw [hsp, map_add, map_smul, smul_eq_mul, mul_comm]
        have hsnd : deriv (fun b => f (g p, b)) p.2 = fderiv ℝ f (g p, p.2) (0, 1) := deriv_snd_eq hf.self
        rw [hsnd]; rfl
      change fderiv ℝ (((fun q => uL (q, 0)) ∘ fun q => (leftEdge q, q.2)) -
        ((fun q => uR (q, 0)) ∘ fun q => (rightEdge q, q.2))) p (0, 1) = _
      rw [hsub, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
      rw [show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 from rfl,
        hpair_eq (fun q => uL (q, 0)) leftEdge huL0_sm, hpair_eq (fun q => uR (q, 0)) rightEdge huR0_sm]
      have hdsub : deriv (fun b => uL ((leftEdge p, b), 0) - uR ((rightEdge p, b), 0)) p.2 =
          deriv (fun b => uL ((leftEdge p, b), 0)) p.2 - deriv (fun b => uR ((rightEdge p, b), 0)) p.2 :=
        (hdl.hasDerivAt.sub hdr.hasDerivAt).deriv
      rw [hdsub]; ring
    have hrem : |partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2) * partialXY 0 1 leftEdge p -
        partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2) * partialXY 0 1 rightEdge p| ≤
        2 * C_c * C_e / delta ^ N_e * Real.exp (-(min c_cL c_cR / eps)) := by
      have h1_u : |partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2)| ≤ C_c * Real.exp (-(min c_cL c_cR / eps)) :=
        ((huL_damp 1 0 le_rfl (by omega)).trans (mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) heps.le)))
          (Real.exp_pos _).le (le_trans hCcL.le (le_max_left _ _))))
      have h2_u : |partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2)| ≤ C_c * Real.exp (-(min c_cL c_cR / eps)) :=
        ((huR_damp 1 0 le_rfl (by omega)).trans (mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) heps.le)))
          (Real.exp_pos _).le (le_trans hCcR.le (le_max_right _ _))))
      have h1_e : |partialXY 0 1 leftEdge p| ≤ C_e / delta ^ N_e :=
        (hL_gen 0 1 le_rfl (by omega)).1.trans (by
          calc C_m / delta ^ N_m ≤ C_e / delta ^ N_m :=
                div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_left C_m C_r]) (pow_pos hdelta _).le
            _ ≤ C_e / delta ^ N_e :=
                div_le_div_of_nonneg_left hCe_nn (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (le_max_left _ _)))
      have h2_e : |partialXY 0 1 rightEdge p| ≤ C_e / delta ^ N_e :=
        (hR_gen 0 1 le_rfl (by omega)).2.trans (by
          calc C_r / delta ^ N_r ≤ C_e / delta ^ N_r :=
                div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_right C_m C_r]) (pow_pos hdelta _).le
            _ ≤ C_e / delta ^ N_e :=
                div_le_div_of_nonneg_left hCe_nn (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (le_max_right _ _)))
      calc _ ≤ |partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2)| * |partialXY 0 1 leftEdge p| +
               |partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2)| * |partialXY 0 1 rightEdge p| := by
            have h := abs_sub (partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2) * partialXY 0 1 leftEdge p)
              (partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2) * partialXY 0 1 rightEdge p)
            rwa [abs_mul, abs_mul] at h
        _ ≤ (C_c * Real.exp (-(min c_cL c_cR / eps))) * (C_e / delta ^ N_e) +
            (C_c * Real.exp (-(min c_cL c_cR / eps))) * (C_e / delta ^ N_e) :=
            add_le_add (mul_le_mul h1_u h1_e (abs_nonneg _) (by positivity))
              (mul_le_mul h2_u h2_e (abs_nonneg _) (by positivity))
        _ = 2 * C_c * C_e / delta ^ N_e * Real.exp (-(min c_cL c_cR / eps)) := by ring
    rw [hsplit]
    have htri := abs_sub_abs_le_abs_sub (deriv (fun b => uL ((leftEdge p, b), 0) - uR ((rightEdge p, b), 0)) p.2)
      (-(partialXY 1 0 (fun q => uL (q, 0)) (leftEdge p, p.2) * partialXY 0 1 leftEdge p -
         partialXY 1 0 (fun q => uR (q, 0)) (rightEdge p, p.2) * partialXY 0 1 rightEdge p))
    rw [sub_neg_eq_add, abs_neg] at htri
    have hmf_pos : 0 < Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) :=
      div_pos (Real.exp_pos _) (mul_pos (route.corridor.toBand.positive.trans_le route.corridor.toBand.ordered) (Real.sqrt_pos_of_pos heps))
    have habs_lb : 2 * Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) ≤
        |deriv (fun b => uL ((leftEdge p, b), 0) - uR ((rightEdge p, b), 0)) p.2| :=
      (le_abs_self _).trans' hlb
    have hrew : 2 * Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) =
        2 * (Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps)) := by ring
    linarith [htri, hrem, hdom, habs_lb, hrew]
  -- General and `s`-damped bounds via `hwrap`
  have hwrap (f g : Plane → ℝ) (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p)
      (hfb : ∀ k l, 1 ≤ k + l → k + l ≤ 3 → |partialXY k l f (g p, p.2)| ≤ C_c / eps ^ N_c)
      (hgb : ∀ k l, 1 ≤ k + l → k + l ≤ 3 → |partialXY k l g p| ≤ (C_e / 8) / delta ^ N_e)
      (hgd : ∀ k l, 1 ≤ k → k + l ≤ 3 → |partialXY k l g p| ≤ C_e * Real.exp (-(c_e / eps))) :
      (∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j (fun q => f (g q, q.2)) p| ≤ (C_g / 2) / delta ^ N_g) ∧
      (∀ i j, 1 ≤ i → i + j ≤ 3 → |partialXY i j (fun q => f (g q, q.2)) p| ≤ C_d / 2 * Real.exp (-(c_all / eps))) := by
    have hbg_list (us : List Plane) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) :
        |dirDeriv us g p| ≤ C_e / delta ^ N_e * prodNorm us := by
      have h := dirDeriv_le_of_partialXY_pos hg (by positivity : 0 ≤ C_e / 8 / delta ^ N_e) hgb hu1 hu2
      have h2p : (2 : ℝ) ^ us.length ≤ 8 := (pow_le_pow_right₀ (by norm_num) hu2).trans_eq (by norm_num)
      have hpn := prodNorm_nonneg us
      calc |dirDeriv us g p|
          ≤ (2 : ℝ) ^ us.length * (C_e / 8 / delta ^ N_e) * prodNorm us := h
        _ ≤ 8 * (C_e / 8 / delta ^ N_e) * prodNorm us := by gcongr
        _ = C_e / delta ^ N_e * prodNorm us := by ring
    have h1 (i j : ℕ) (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
        |partialXY i j (fun q => f (g q, q.2)) p| ≤ (C_g / 2) / delta ^ N_g := by
      have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
      have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => f (qw.2, qw.1.2))
        (g := g) (p := p) (vs := partialList i j) (M := C_c / eps ^ N_c) (Y := C_e / delta ^ N_e)
        (hf.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
          ((SmoothAt.of_contDiff contDiff_snd).prodMk
            ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))))
        hg hne (by positivity) (by positivity)
        (fun α β hα1 hα2 => evalPartial_fst_swap_bound hf α β (hfb β α.length (by omega) (by rw [partialList_length] at hα2; omega)))
        (fun us hu1 hu2 => hbg_list us hu1 (by rw [partialList_length] at hu2; omega))
      rw [partialXY]; rw [partialList_length, prodNorm_partialList, mul_one] at hbd
      have hR1 : 1 ≤ 1 / delta ^ N_e := (one_le_div (pow_pos hdelta _)).mpr (pow_le_one₀ hdelta.le hd1)
      have h1Y : 1 + C_e / delta ^ N_e ≤ (1 + C_e) / delta ^ N_e := by rw [add_div]; linarith
      have hlc3 : (lowerCount (i + j) : ℝ) ≤ (lowerCount 3 : ℝ) := by
        exact_mod_cast (show lowerCount (i + j) ≤ lowerCount 3 by
          match h : i + j with | 0 => simp [lowerCount] | 1 => simp [lowerCount] | 2 => simp [lowerCount] | 3 => simp [lowerCount] | n + 4 => omega)
      have hpow_y : (1 + C_e / delta ^ N_e) ^ (i + j) ≤ (1 + C_e) ^ 3 / delta ^ (3 * N_e) := by
        calc _ ≤ ((1 + C_e) / delta ^ N_e) ^ (i + j) := pow_le_pow_left₀ (by positivity) h1Y _
          _ ≤ ((1 + C_e) / delta ^ N_e) ^ 3 := pow_le_pow_right₀ (by rw [le_div_iff₀ (pow_pos hdelta _)]; nlinarith [pow_le_one₀ hdelta.le hd1 (n := N_e), hCe_nn]) h2
          _ = _ := by rw [div_pow, ← pow_mul, mul_comm N_e 3]
      have hpe : C_c / eps ^ N_c = C_c / delta ^ (3 * N_c) := by unfold eps; rw [← pow_mul]
      refine hbd.trans ?_
      rw [hpe]
      calc (1 + (lowerCount (i + j) : ℝ)) * (C_c / delta ^ (3 * N_c)) * (1 + C_e / delta ^ N_e) ^ (i + j)
          ≤ (1 + (lowerCount 3 : ℝ)) * (C_c / delta ^ (3 * N_c)) * ((1 + C_e) ^ 3 / delta ^ (3 * N_e)) := by gcongr
        _ = (C_g / 2) / delta ^ N_g := by unfold C_g N_g; rw [pow_add]; ring
    have h2 (i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ 3) :
        |partialXY i j (fun q => f (g q, q.2)) p| ≤ C_d / 2 * Real.exp (-(c_all / eps)) := by
      have hbd := partialXY_fst_comp_damped_inner (f := f) (g := g) (p := p)
        (M := C_c / eps ^ N_c) (Y := C_e / delta ^ N_e) (E := C_e * Real.exp (-(c_e / eps)))
        (by positivity) (by positivity) (by positivity) hf hg hfb hbg_list hgd hi hij
      have hR1 : 1 ≤ 1 / delta ^ N_e := (one_le_div (pow_pos hdelta _)).mpr (pow_le_one₀ hdelta.le hd1)
      have h1Y : 1 + C_e / delta ^ N_e ≤ (1 + C_e) / delta ^ N_e := by rw [add_div]; linarith
      have hd32 : delta ^ 3 ≤ delta ^ 2 := by nlinarith [sq_nonneg delta]
      have hY2 : (1 / delta ^ N_e) ^ 2 ≤ (1 / eps) ^ N_e := by
        unfold eps; rw [div_pow, one_pow, one_div_pow, ← pow_mul, ← pow_mul]
        exact one_div_le_one_div_of_le (pow_pos hdelta _) (pow_le_pow_of_le_one hdelta.le hd1 (by omega))
      have habs := eps_inv_pow_mul_exp_le N_d hc_e heps
      refine hbd.trans ?_
      calc 4 * (1 + (lowerCount 2 : ℝ)) * (C_c / eps ^ N_c) * (1 + C_e / delta ^ N_e) ^ 2 * (C_e * Real.exp (-(c_e / eps)))
          ≤ 4 * (1 + (lowerCount 2 : ℝ)) * (C_c / eps ^ N_c) * ((1 + C_e) ^ 2 * (1 / eps) ^ N_e) * (C_e * Real.exp (-(c_e / eps))) := by
            have hp : (1 + C_e / delta ^ N_e) ^ 2 ≤ (1 + C_e) ^ 2 * (1 / eps) ^ N_e :=
              (pow_le_pow_left₀ (by positivity) h1Y 2).trans (by
                rw [div_eq_mul_one_div, mul_pow]
                exact mul_le_mul_of_nonneg_left hY2 (by positivity))
            gcongr
        _ = 4 * (1 + (lowerCount 2 : ℝ)) * C_c * (1 + C_e) ^ 2 * C_e * ((1 / eps) ^ N_d * Real.exp (-(c_e / eps))) := by
            unfold N_d; rw [pow_add, one_div_pow]; ring
        _ ≤ 4 * (1 + (lowerCount 2 : ℝ)) * C_c * (1 + C_e) ^ 2 * C_e * (((2 * (N_d + 1 : ℝ)) / c_e) ^ N_d * Real.exp (-(c_all / eps))) := by
            gcongr
        _ = C_d / 2 * Real.exp (-(c_all / eps)) := by unfold C_d; ring
    exact ⟨h1, h2⟩
  have h1L := hwrap (fun q => uL (q, 0)) leftEdge huL0_sm hL_sm
    (fun k l h1 h2 => (huL_gen k l h1 h2).1.trans (
      (div_le_div_of_nonneg_right (le_max_left C_cL C_cR) (pow_pos heps _).le).trans
        (div_le_div_of_nonneg_left (le_trans hCcL.le (le_max_left _ _)) (pow_pos heps N_c)
          (pow_le_pow_of_le_one heps.le he1 (le_max_left N_cL N_cR)))))
    (fun k l h1 h2 => (hL_gen k l h1 h2).1.trans (
      (div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_left C_m C_r]) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_e)
          (pow_le_pow_of_le_one hdelta.le hd1 (le_max_left N_m N_r)))))
    (fun k l hk hkl => (hL_damp k l hk hkl).1.trans
      (mul_le_mul (by unfold C_e; linarith [le_max_left C_m C_r])
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) heps.le)))
        (Real.exp_pos _).le hCe_nn))
  have h1R := hwrap (fun q => uR (q, 0)) rightEdge huR0_sm hR_sm
    (fun k l h1 h2 => (huR_gen k l h1 h2).1.trans (
      (div_le_div_of_nonneg_right (le_max_right C_cL C_cR) (pow_pos heps _).le).trans
        (div_le_div_of_nonneg_left (le_trans hCcR.le (le_max_right _ _)) (pow_pos heps N_c)
          (pow_le_pow_of_le_one heps.le he1 (le_max_right N_cL N_cR)))))
    (fun k l h1 h2 => (hR_gen k l h1 h2).2.trans (
      (div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_right C_m C_r]) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_e)
          (pow_le_pow_of_le_one hdelta.le hd1 (le_max_right N_m N_r)))))
    (fun k l hk hkl => (hR_damp k l hk hkl).trans
      (mul_le_mul (by unfold C_e; linarith [le_max_right C_m C_r])
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) heps.le)))
        (Real.exp_pos _).le hCe_nn))
  have h2L := hwrap (fun q => ∫ t in (0 : ℝ)..route.cut, (uL (q, t))⁻¹) leftEdge huLc_sm hL_sm
    (fun k l h1 h2 => (huL_gen k l h1 h2).2.trans (
      (div_le_div_of_nonneg_right (le_max_left C_cL C_cR) (pow_pos heps _).le).trans
        (div_le_div_of_nonneg_left (le_trans hCcL.le (le_max_left _ _)) (pow_pos heps N_c)
          (pow_le_pow_of_le_one heps.le he1 (le_max_left N_cL N_cR)))))
    (fun k l h1 h2 => (hL_gen k l h1 h2).1.trans (
      (div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_left C_m C_r]) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_e)
          (pow_le_pow_of_le_one hdelta.le hd1 (le_max_left N_m N_r)))))
    (fun k l hk hkl => (hL_damp k l hk hkl).1.trans
      (mul_le_mul (by unfold C_e; linarith [le_max_left C_m C_r])
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) heps.le)))
        (Real.exp_pos _).le hCe_nn))
  have h2R := hwrap (fun q => ∫ t in (0 : ℝ)..route.cut, (uR (q, t))⁻¹) rightEdge huRc_sm hR_sm
    (fun k l h1 h2 => (huR_gen k l h1 h2).2.trans (
      (div_le_div_of_nonneg_right (le_max_right C_cL C_cR) (pow_pos heps _).le).trans
        (div_le_div_of_nonneg_left (le_trans hCcR.le (le_max_right _ _)) (pow_pos heps N_c)
          (pow_le_pow_of_le_one heps.le he1 (le_max_right N_cL N_cR)))))
    (fun k l h1 h2 => (hR_gen k l h1 h2).2.trans (
      (div_le_div_of_nonneg_right (by unfold C_e; linarith [le_max_right C_m C_r]) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_e)
          (pow_le_pow_of_le_one hdelta.le hd1 (le_max_right N_m N_r)))))
    (fun k l hk hkl => (hR_damp k l hk hkl).trans
      (mul_le_mul (by unfold C_e; linarith [le_max_right C_m C_r])
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) heps.le)))
        (Real.exp_pos _).le hCe_nn))
  refine ⟨matchFn, centralCost2D, hmatch_sm, hcc_sm, hagree, hlow_b, ?_, ?_⟩
  · intro i j h1 h2
    have hCg_le : C_g ≤ C_all := (le_max_left _ _).trans (le_max_left _ _)
    have hsmL : SmoothAt (fun q => uL ((leftEdge q, q.2), 0)) p :=
      huL0_sm.comp (f := fun q => (leftEdge q, q.2)) (hL_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
    have hsmR : SmoothAt (fun q => uR ((rightEdge q, q.2), 0)) p :=
      huR0_sm.comp (f := fun q => (rightEdge q, q.2)) (hR_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
    constructor
    · rw [partialXY, dirDeriv_sub hsmL hsmR]
      calc _ ≤ (C_g / 2) / delta ^ N_g + (C_g / 2) / delta ^ N_g :=
            (abs_sub ..).trans (add_le_add (h1L.1 i j h1 h2) (h1R.1 i j h1 h2))
        _ = C_g / delta ^ N_g := by ring
        _ ≤ C_all / delta ^ N_g := div_le_div_of_nonneg_right hCg_le (pow_pos hdelta _).le
    · rw [partialXY, dirDeriv_add hcL_sm hcR_sm]
      calc _ ≤ (C_g / 2) / delta ^ N_g + (C_g / 2) / delta ^ N_g :=
            (abs_add_le ..).trans (add_le_add (h2L.1 i j h1 h2) (h2R.1 i j h1 h2))
        _ = C_g / delta ^ N_g := by ring
        _ ≤ C_all / delta ^ N_g := div_le_div_of_nonneg_right hCg_le (pow_pos hdelta _).le
  · intro i j hi hij
    have hCd_le : C_d ≤ C_all := (le_max_right _ _).trans (le_max_left _ _)
    have hsmL : SmoothAt (fun q => uL ((leftEdge q, q.2), 0)) p :=
      huL0_sm.comp (f := fun q => (leftEdge q, q.2)) (hL_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
    have hsmR : SmoothAt (fun q => uR ((rightEdge q, q.2), 0)) p :=
      huR0_sm.comp (f := fun q => (rightEdge q, q.2)) (hR_sm.prodMk (SmoothAt.of_contDiff contDiff_snd))
    constructor
    · rw [partialXY, dirDeriv_sub hsmL hsmR]
      calc _ ≤ C_d / 2 * Real.exp (-(c_all / eps)) + C_d / 2 * Real.exp (-(c_all / eps)) :=
            (abs_sub ..).trans (add_le_add (h1L.2 i j hi hij) (h1R.2 i j hi hij))
        _ = C_d * Real.exp (-(c_all / eps)) := by ring
        _ ≤ C_all * Real.exp (-(c_all / eps)) := mul_le_mul_of_nonneg_right hCd_le (Real.exp_pos _).le
    · rw [partialXY, dirDeriv_add hcL_sm hcR_sm]
      calc _ ≤ C_d / 2 * Real.exp (-(c_all / eps)) + C_d / 2 * Real.exp (-(c_all / eps)) :=
            (abs_add_le ..).trans (add_le_add (h2L.2 i j hi hij) (h2R.2 i j hi hij))
        _ = C_d * Real.exp (-(c_all / eps)) := by ring
        _ ≤ C_all * Real.exp (-(c_all / eps)) := mul_le_mul_of_nonneg_right hCd_le (Real.exp_pos _).le

/-! ### Section C: Canonical definitions and public Stage-36 closing theorems -/

section PublicDefs
variable {fast slow : ℝ → ℝ} {fold height : ℝ}

def Route.lowerPart (route : Route fast slow fold height) (laps : Plane → Lap) (delta s : ℝ) : ℝ :=
  Central.slowIntegral (fun _ => 1) route.cut (laps (delta, s)).center +
    (laps (delta, s)).beforeCost slow (fun _ => 1)

def Route.periodHalfSlope (route : Route fast slow fold height) (laps : Plane → Lap) (delta s : ℝ) : ℝ :=
  deriv (route.periodAt laps delta) s / (2 * √(2 * s))

def Route.rawGain (route : Route fast slow fold height) (laps : Plane → Lap) (delta s : ℝ) : ℝ :=
  deriv (route.remaining laps delta) s / (2 * delta ^ 3 * √(2 * s))

def Route.approachAvg (route : Route fast slow fold height) (laps : Plane → Lap) (delta s : ℝ) : ℝ :=
  -(deriv (onBranch laps route.eta (entranceCost fast slow fold) delta) s / (2 * delta ^ 3 * √(2 * s)))

def Route.frozenEntrance (route : Route fast slow fold height) (delta a s : ℝ) : ℝ :=
  entranceCost fast slow fold delta a (route.eta / delta ^ 2) s

def Route.frozenApproachAvg (route : Route fast slow fold height) (delta a s : ℝ) : ℝ :=
  -(deriv (route.frozenEntrance delta a) s / (2 * delta ^ 3 * √(2 * s)))

end PublicDefs

namespace Assembled
variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}
  (built : Atlas route laps) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include built shape control units

omit built units in
private theorem abs_partialXY_10_exitDatum {delta bias cap s : ℝ}
    (box : FoldBox fast slow fold delta bias cap) (hs : s ∈ Ioo 0 cap)
    (hsm : SmoothAt (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) (s, bias)) :
    partialXY 1 0 (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) (s, bias) =
      -transmitted fast slow fold delta bias cap s := by
  have h1 : partialXY 1 0 (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) (s, bias) =
      deriv (fun label => shot fast slow fold delta cap (label, bias) 0) s := by
    rw [partialXY, partialList, List.replicate_one, List.replicate_zero, List.append_nil]
    change fderiv ℝ (fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1) (s, bias) (1, 0) = _
    have hfd := (fderiv_fst_eq (v := (1 : ℝ)) hsm.self).symm
    exact hfd.trans fderiv_apply_one_eq_deriv
  rw [h1]
  have hd := (shot_spec shape control box (Ioo_subset_Icc_self hs)).shot_diff box shape control hs
    (left_mem_Icc.mpr box.nonneg)
  rw [neg_zero] at hd
  rw [hd.deriv]
  unfold transmitted sensitivity
  rw [hd.deriv, neg_neg]

omit built shape control units in
private theorem delta_inv_pow_mul_exp_le (N : ℕ) {c delta : ℝ} (hc : 0 < c) (hd : 0 < delta) (hd1 : delta ≤ 1) :
    (1 / delta) ^ N * Real.exp (-(c / delta ^ 3)) ≤
      ((2 * (N + 1 : ℝ)) / c) ^ N * Real.exp (-(c / 2 / delta ^ 3)) := by
  have heps : 0 < delta ^ 3 := pow_pos hd 3
  have h1 : (1 / delta) ^ N ≤ (1 / delta ^ 3) ^ N := by
    rw [one_div_pow, one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (eps_inv_pow_mul_exp_le N hc heps)

omit shape control units in
private theorem exp_flat_inv_mul_exp (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun data : Plane => (1 / data.1) ^ N * Real.exp (-(c / data.1 ^ 3))) escaping (𝓝 0) := by
  have h := (Central.exp_flat hc N).comp built.scale.cube
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [built.scale.positive] with data hd; positivity
  · filter_upwards [built.scale.positive, (tendsto_comap.mono_left inf_le_left :
        Tendsto Prod.fst escaping (𝓝[>] 0)).eventually (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))]
      with data hd hd1
    have h1 : (1 / data.1) ^ N ≤ (1 / data.1 ^ 3) ^ N := by
      rw [one_div_pow, one_div_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
    calc (1 / data.1) ^ N * Real.exp (-(c / data.1 ^ 3))
        ≤ (1 / data.1 ^ 3) ^ N * Real.exp (-(c / data.1 ^ 3)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(c / data.1 ^ 3)) / (data.1 ^ 3) ^ N := by rw [one_div_pow]; ring

theorem flat_bias_higher :
    ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
      SmoothAt (biasAt laps data.1) data.2 ∧
      ∀ k, 1 ≤ k → k ≤ 3 →
        |iteratedDeriv k (biasAt laps data.1) data.2| ≤ C * Real.exp (-(c / data.1 ^ 3)) := by
  obtain ⟨C_c, c_c, N_c, hCc, hcc, hcm_ev⟩ := central_matching_on_atlas built shape control units
  let μ : ℝ := Central.massFloor route.cut route.low route.high route.scale / route.high
  have hpos_h : 0 < route.high := route.corridor.toBand.positive.trans_le route.corridor.toBand.ordered
  have hμ : 0 < μ := div_pos (Real.exp_pos _) hpos_h
  let Y_0 : ℝ := implicitConst μ C_c 2
  let N_0 : ℕ := max N_c (N_c * impPow 2)
  let N_t : ℕ := N_0 * impDampPow 3
  let C_pre : ℝ := implicitDampedConst μ C_c Y_0 3 * C_c
  let C_fin : ℝ := max (C_pre * ((2 * (N_t + 1 : ℝ)) / c_c) ^ N_t) 1
  let c_fin : ℝ := c_c / 2
  have hC_fin : 0 < C_fin := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  refine ⟨C_fin, hC_fin, c_fin, half_pos hcc, ?_⟩
  filter_upwards [hcm_ev, built.scale.positive, hd_le1, escape_near (built.projection shape control units)]
    with data hcm hdelta hd1 hproj_near
  obtain ⟨matchFn, _, hm_sm, _, hmag, hlow, hm_gen, hm_damp⟩ := hcm
  let delta := data.1
  let eps := delta ^ 3
  let s₀ := data.2
  let a : ℝ → ℝ := biasAt laps delta
  let R : ℝ := 1 / delta
  have heps : 0 < eps := pow_pos hdelta 3
  have hR1 : 1 ≤ R := (one_le_div hdelta).mpr hd1
  have ha_sm : SmoothAt a s₀ := hproj_near.mono fun _ h => h.derivative.1
  have hzero : ∀ᶠ s in 𝓝 s₀, matchFn (s, a s) = 0 := hmag.mono fun _ h => h.1
  have hFy : μ ≤ |evalPartial matchFn [] 1 s₀ (a s₀)| := by
    rw [evalPartial_real_eq_partialXY hm_sm [] 1, prodNorm_nil, mul_one]
    have hsq : √eps ≤ 1 := Real.sqrt_le_one.mpr (pow_le_one₀ hdelta.le hd1)
    have h1 : μ ≤ μ / √eps := (le_div_iff₀ (Real.sqrt_pos_of_pos heps)).mpr (by nlinarith [hμ])
    have h2 : μ / √eps = Central.massFloor route.cut route.low route.high route.scale / (route.high * √eps) := by
      unfold μ; rw [div_div]
    exact (h1.trans_eq h2).trans hlow
  have hgen_ev (α : List ℝ) (β : ℕ) (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial matchFn α β s₀ (a s₀)| ≤ (C_c * R ^ N_c) * prodNorm α := by
    rw [evalPartial_real_eq_partialXY hm_sm α β]
    refine mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg α)
    have h := (hm_gen α.length β h1 h2).1
    have hrew : C_c / delta ^ N_c = C_c * R ^ N_c := by unfold R; rw [one_div_pow, div_eq_mul_one_div]
    rwa [hrew] at h
  have hdamp_ev (α : List ℝ) (β : ℕ) (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3)
      (hda : hasDamped (fun _ => True) α) :
      |evalPartial matchFn α β s₀ (a s₀)| ≤ (C_c * Real.exp (-(c_c / eps))) * prodNorm α := by
    obtain ⟨_, hv, _⟩ := hda
    have hα1 : 1 ≤ α.length := List.length_pos_of_mem hv
    rw [evalPartial_real_eq_partialXY hm_sm α β]
    exact mul_le_mul_of_nonneg_right (hm_damp α.length β hα1 h2).1 (prodNorm_nonneg α)
  have hb_gen := implicit_general_bound_of_evalPartial_explicit (K := 2)
    hm_sm ha_sm hzero hμ (by positivity) hFy (fun α β h1 h2 => hgen_ev α β h1 (by omega))
  have hR_N0 : 1 ≤ R ^ N_0 := one_le_pow₀ hR1
  have hM_le : C_c * R ^ N_c ≤ C_c * R ^ N_0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (le_max_left _ _)) hCc.le
  have hR_Nc : 1 ≤ R ^ N_c := one_le_pow₀ hR1
  have hY_le : implicitConst μ (C_c * R ^ N_c) 2 ≤ Y_0 * R ^ N_0 := by
    have h1 := implicitConst_scale_le hμ hCc.le hR_Nc 2
    rw [← pow_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (le_max_right _ _)) (implicitConst_nonneg 2))
  have hbg (us : List ℝ) (hu1 : 1 ≤ us.length) (hu2 : us.length < 3) :
      |dirDeriv us a s₀| ≤ (Y_0 * R ^ N_0) * prodNorm us :=
    (hb_gen us hu1 (by omega)).trans (mul_le_mul_of_nonneg_right hY_le (prodNorm_nonneg us))
  have hb_damp := implicit_damped_bound_of_evalPartial_explicit (damped := fun _ => True) (K := 3)
    hm_sm ha_sm hzero hμ (by positivity) (mul_nonneg (implicitConst_nonneg 2) (by positivity))
    (by positivity) hFy hgen_ev hdamp_ev hbg
  refine ⟨ha_sm, fun k hk1 hk3 => ?_⟩
  have hmem : hasDamped (fun _ => True) (List.replicate k (1 : ℝ)) :=
    ⟨1, List.mem_replicate.mpr ⟨by omega, rfl⟩, trivial⟩
  have hrep := hb_damp (List.replicate k (1 : ℝ)) (by simp [hk1]) (by simp [hk3]) hmem
  rw [dirDeriv_real_eq (List.replicate k (1 : ℝ)) ha_sm] at hrep
  have hprod : (List.replicate k (1 : ℝ)).prod = 1 := by simp
  have hpnorm : prodNorm (List.replicate k (1 : ℝ)) = 1 := by
    rw [← abs_list_prod_eq_prodNorm, hprod, abs_one]
  rw [hprod, one_mul, List.length_replicate, hpnorm, mul_one] at hrep
  have hscale : implicitDampedConst μ (C_c * R ^ N_c) (Y_0 * R ^ N_0) 3 ≤
      implicitDampedConst μ C_c Y_0 3 * R ^ N_t := by
    have hm1 : implicitDampedConst μ (C_c * R ^ N_c) (Y_0 * R ^ N_0) 3 ≤
        implicitDampedConst μ (C_c * R ^ N_0) (Y_0 * R ^ N_0) 3 := by
      have hmono : ∀ (m : ℕ) (M1 M2 Y : ℝ), 0 ≤ M1 → M1 ≤ M2 → 0 ≤ Y →
          implicitDampedConst μ M1 Y m ≤ implicitDampedConst μ M2 Y m := by
        intro m; induction m with
        | zero => intros; simp [implicitDampedConst]
        | succ m ihm =>
          intro M1 M2 Y hM1 h12 hY
          change max (implicitDampedConst μ M1 Y m) _ ≤ max (implicitDampedConst μ M2 Y m) _
          have hprev := ihm M1 M2 Y hM1 h12 hY
          apply max_le (hprev.trans (le_max_left ..))
          refine le_trans ?_ (le_max_right ..)
          have hnn := implicitDampedConst_nonneg (μ := μ) (M := M1) (Y := Y) m
          have hM2 : 0 ≤ M2 := hM1.trans h12
          have h1 : 1 + M1 * implicitDampedConst μ M1 Y m ≤ 1 + M2 * implicitDampedConst μ M2 Y m :=
            add_le_add_right (mul_le_mul h12 hprev hnn hM2) 1
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hμ.le
      exact hmono 3 _ _ _ (by positivity) hM_le (mul_nonneg (implicitConst_nonneg 2) (by positivity))
    refine hm1.trans ?_
    have hsc := implicitDampedConst_scale_le (μ := μ) (A := C_c) (Y := Y_0) hμ hCc.le
      (implicitConst_nonneg 2) hR_N0 3
    exact hsc.trans_eq (by unfold N_t; rw [← pow_mul])
  have habs := delta_inv_pow_mul_exp_le N_t hcc hdelta hd1
  calc |iteratedDeriv k a s₀|
      ≤ implicitDampedConst μ (C_c * R ^ N_c) (Y_0 * R ^ N_0) 3 * (C_c * Real.exp (-(c_c / eps))) := hrep
    _ ≤ (implicitDampedConst μ C_c Y_0 3 * R ^ N_t) * (C_c * Real.exp (-(c_c / eps))) := by gcongr
    _ = C_pre * (R ^ N_t * Real.exp (-(c_c / eps))) := by unfold C_pre; ring
    _ ≤ C_pre * (((2 * (N_t + 1 : ℝ)) / c_c) ^ N_t * Real.exp (-(c_fin / eps))) :=
        mul_le_mul_of_nonneg_left habs (mul_nonneg (implicitDampedConst_nonneg 3) hCc.le)
    _ = (C_pre * ((2 * (N_t + 1 : ℝ)) / c_c) ^ N_t) * Real.exp (-(c_fin / eps)) := by ring
    _ ≤ C_fin * Real.exp (-(c_fin / eps)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem flat_lower_higher :
    ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
      SmoothAt (route.lowerPart laps data.1) data.2 ∧
      ∀ k, 1 ≤ k → k ≤ 3 →
        |iteratedDeriv k (route.lowerPart laps data.1) data.2| ≤ C * Real.exp (-(c / data.1 ^ 3)) := by
  obtain ⟨C_m, hCm, c_m, hc_m, N_m, hmid_ev⟩ := middle_piece_on_atlas built shape control units
  obtain ⟨C_c, c_c, N_c, hCc, hc_c, hcm_ev⟩ := central_matching_on_atlas built shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  let C_0 : ℝ := max C_m C_c
  let c_0 : ℝ := min (min c_m c_c) c_a
  let N_0 : ℕ := max N_m N_c
  let C_t : ℝ := 2 * (C_0 + 129 * C_0 * C_a * ((2 * (N_0 + 1 : ℝ)) / c_0) ^ N_0)
  let C_fin : ℝ := max C_t 1
  let c_fin : ℝ := c_0 / 2
  have hc_0 : 0 < c_0 := lt_min (lt_min hc_m hc_c) hc_a
  have hC_fin : 0 < C_fin := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have ht : Tendsto (fun data : Plane => C_a * Real.exp (-(c_a / data.1 ^ 3))) escaping (𝓝 0) := by
      have h := (built.exp_flat_inv_mul_exp 0 hc_a).const_mul C_a
      simpa only [pow_zero, one_mul, mul_zero] using h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨C_fin, hC_fin, c_fin, half_pos hc_0, ?_⟩
  filter_upwards [hmid_ev, hcm_ev, ha_ev, built.scale.positive, hd_le1, hCa_exp]
    with data hmid hcm ha hdelta hd1 hEa1
  obtain ⟨_, before2D, _, hB_sm, hB_ag, hB_gen, hB_damp⟩ := hmid
  obtain ⟨_, central2D, _, hC_sm, hC_ag, _, hC_gen, hC_damp⟩ := hcm
  let delta := data.1
  let eps := delta ^ 3
  let s₀ := data.2
  let a : ℝ → ℝ := biasAt laps delta
  have heps : 0 < eps := pow_pos hdelta 3
  have hcomp_bd (F : Plane → ℝ) (hF : SmoothAt F (s₀, a s₀))
      (hFg : ∀ i j, 1 ≤ i + j → i + j ≤ 3 → |partialXY i j F (s₀, a s₀)| ≤ C_0 / delta ^ N_0)
      (hFd : ∀ i, 1 ≤ i → i ≤ 3 → |partialXY i 0 F (s₀, a s₀)| ≤ C_0 * Real.exp (-(c_0 / eps)))
      {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      |iteratedDeriv k (fun s => F (s, a s)) s₀| ≤ (C_fin / 2) * Real.exp (-(c_fin / eps)) := by
    have hbd := iteratedDeriv_comp_flat_1d hF ha.1 rfl
      (by positivity : 0 ≤ C_0 / delta ^ N_0) (by positivity : 0 ≤ C_0 * Real.exp (-(c_0 / eps)))
      (by positivity : 0 ≤ C_a * Real.exp (-(c_a / eps))) hEa1 hFg hFd ha.2 hk1 hk3
    have h1 : C_0 * Real.exp (-(c_0 / eps)) ≤ C_0 * Real.exp (-(c_fin / eps)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
        (show c_fin ≤ c_0 by unfold c_fin; linarith) heps.le))) (le_trans hCm.le (le_max_left _ _))
    have h2 : 129 * (C_0 / delta ^ N_0) * (C_a * Real.exp (-(c_a / eps))) ≤
        129 * C_0 * C_a * (((2 * (N_0 + 1 : ℝ)) / c_0) ^ N_0 * Real.exp (-(c_fin / eps))) := by
      have hexp : Real.exp (-(c_a / eps)) ≤ Real.exp (-(c_0 / eps)) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) heps.le))
      have habs := delta_inv_pow_mul_exp_le N_0 hc_0 hdelta hd1
      calc 129 * (C_0 / delta ^ N_0) * (C_a * Real.exp (-(c_a / eps)))
          ≤ 129 * C_0 * C_a * ((1 / delta) ^ N_0 * Real.exp (-(c_0 / eps))) := by
            rw [one_div_pow, div_eq_mul_one_div C_0]
            have : 0 ≤ 129 * C_0 * C_a * (1 / delta ^ N_0) := by positivity
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left habs (by positivity)
    have hC_t_bd : C_0 * Real.exp (-(c_fin / eps)) +
        129 * C_0 * C_a * (((2 * (N_0 + 1 : ℝ)) / c_0) ^ N_0 * Real.exp (-(c_fin / eps))) ≤
        (C_fin / 2) * Real.exp (-(c_fin / eps)) := by
      have hle : C_t ≤ C_fin := le_max_left _ _
      calc C_0 * Real.exp (-(c_fin / eps)) +
              129 * C_0 * C_a * (((2 * (N_0 + 1 : ℝ)) / c_0) ^ N_0 * Real.exp (-(c_fin / eps)))
          = (C_t / 2) * Real.exp (-(c_fin / eps)) := by unfold C_t; ring
        _ ≤ (C_fin / 2) * Real.exp (-(c_fin / eps)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact hbd.trans ((add_le_add h1 h2).trans hC_t_bd)
  have heq : route.lowerPart laps delta =ᶠ[𝓝 s₀] fun s => central2D (s, a s) + before2D (s, a s) := by
    filter_upwards [hC_ag, hB_ag] with s hcs hbs
    rw [Route.lowerPart, hcs.2, hbs.2]
  have hsm_C1 : SmoothAt (fun s => central2D (s, a s)) s₀ :=
    SmoothAt.comp (g := central2D) (f := fun s => (s, a s)) hC_sm ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hsm_B1 : SmoothAt (fun s => before2D (s, a s)) s₀ :=
    SmoothAt.comp (g := before2D) (f := fun s => (s, a s)) hB_sm ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  refine ⟨(hsm_C1.add hsm_B1).congr heq.symm, fun k hk1 hk3 => ?_⟩
  rw [heq.iteratedDeriv_eq k,
    show (fun s => central2D (s, a s) + before2D (s, a s)) =
      (fun s => central2D (s, a s)) + (fun s => before2D (s, a s)) from rfl,
    iteratedDeriv_add (hsm_C1.self.of_le (by simp)) (hsm_B1.self.of_le (by simp))]
  have hb1 := hcomp_bd central2D hC_sm
    (fun i j h1 h2 => (hC_gen i j h1 h2).2.trans (
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_0) (pow_le_pow_of_le_one hdelta.le hd1 (le_max_right _ _)))))
    (fun i hi1 hi3 => (hC_damp i 0 hi1 (by omega)).2.trans (mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ((min_le_right _ _).trans' (min_le_left _ _)) heps.le)))
      (Real.exp_pos _).le (le_trans hCm.le (le_max_left _ _)))) hk1 hk3
  have hb2 := hcomp_bd before2D hB_sm
    (fun i j h1 h2 => (hB_gen i j h1 h2).2.trans (
      (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos hdelta _).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hdelta N_0) (pow_le_pow_of_le_one hdelta.le hd1 (le_max_left _ _)))))
    (fun i hi1 hi3 => (hB_damp i 0 hi1 (by omega)).2.trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ((min_le_left _ _).trans' (min_le_left _ _)) heps.le)))
      (Real.exp_pos _).le (le_trans hCm.le (le_max_left _ _)))) hk1 hk3
  exact (abs_add_le ..).trans (by linarith)

theorem flat_entrance_freeze :
    ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
      let delta := data.1
      let s₀ := data.2
      let a₀ := biasAt laps delta s₀
      SmoothAt (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ ∧
      SmoothAt (route.frozenEntrance delta a₀) s₀ ∧
      SmoothAt (route.approachAvg laps delta) s₀ ∧
      SmoothAt (route.frozenApproachAvg delta a₀) s₀ ∧
      (∀ k, 1 ≤ k → k ≤ 3 →
        |iteratedDeriv k (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ -
         iteratedDeriv k (route.frozenEntrance delta a₀) s₀| ≤ C * Real.exp (-(c / delta ^ 3))) ∧
      (∀ k ≤ 2,
        |logOp^[k] (route.approachAvg laps delta) s₀ -
         logOp^[k] (route.frozenApproachAvg delta a₀) s₀| ≤ C * Real.exp (-(c / delta ^ 3))) := by
  obtain ⟨_, _, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  let N_tot : ℕ := N_cr + 7
  let K_ent : ℝ := 129 * (8 * C_cr) * C_a
  let K_avg : ℝ := 8 * (route.eta / 4) ^ 2 * K_ent
  let C_fin : ℝ := max (max K_ent K_avg * ((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot) 1
  let c_fin : ℝ := c_a / 2
  have hC_fin : 0 < C_fin := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hs_ge1 : ∀ᶠ data : Plane in escaping, 1 ≤ data.2 :=
    built.scale.recedes.eventually_ge_atTop 1
  have hs_lt : ∀ᶠ data : Plane in escaping, data.2 < route.eta / (4 * data.1 ^ 2) := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < route.eta / 4)))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (by positivity : 0 < 4 * data.1 ^ 2)]; linarith
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have ht : Tendsto (fun data : Plane => C_a * Real.exp (-(c_a / data.1 ^ 3))) escaping (𝓝 0) := by
      have h := (built.exp_flat_inv_mul_exp 0 hc_a).const_mul C_a
      simpa only [pow_zero, one_mul, mul_zero] using h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨C_fin, hC_fin, c_fin, half_pos hc_a, ?_⟩
  filter_upwards [hcr_ev, ha_ev, built.scale.positive, hd_le1, hs_ge1, hs_lt, hCa_exp]
    with data hcr ha hdelta hd1 hs1 hslt hEa1
  let delta := data.1
  let eps := delta ^ 3
  let s₀ := data.2
  let a : ℝ → ℝ := biasAt laps delta
  let a₀ : ℝ := a s₀
  let cap : ℝ := route.eta / delta ^ 2
  let F : Plane → ℝ := fun q => entranceCost fast slow fold delta q.2 cap q.1
  have hF_sm : SmoothAt F (s₀, a₀) := hcr.2.2.2.2.1
  have hsm_br : SmoothAt (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ :=
    SmoothAt.comp (g := F) (f := fun s => (s, a s)) hF_sm ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hsm_fr : SmoothAt (route.frozenEntrance delta a₀) s₀ :=
    SmoothAt.comp (g := F) (f := fun s => (s, a₀)) hF_sm ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))
  have ⟨hsm_inv, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  have hsm_avg : SmoothAt (route.approachAvg laps delta) s₀ := by
    have heq : route.approachAvg laps delta = fun s =>
        -((delta ^ 3)⁻¹ * (deriv (onBranch laps route.eta (entranceCost fast slow fold) delta) s * (2 * √(2 * s))⁻¹)) := by
      funext s; unfold Route.approachAvg; ring
    rw [heq]
    exact ((SmoothAt.const (delta ^ 3)⁻¹ s₀).mul (hsm_br.deriv.mul hsm_inv)).neg
  have hsm_favg : SmoothAt (route.frozenApproachAvg delta a₀) s₀ := by
    have heq : route.frozenApproachAvg delta a₀ = fun s =>
        -((delta ^ 3)⁻¹ * (deriv (route.frozenEntrance delta a₀) s * (2 * √(2 * s))⁻¹)) := by
      funext s; unfold Route.frozenApproachAvg; ring
    rw [heq]
    exact ((SmoothAt.const (delta ^ 3)⁻¹ s₀).mul (hsm_fr.deriv.mul hsm_inv)).neg
  have hF_bd (i j : ℕ) (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
      |partialXY i j F (s₀, a₀)| ≤ 8 * C_cr * (1 / delta) ^ N_cr := by
    have hb := (hcr.2.2.2.2.2.1 (partialList i j) (by rw [partialList_length]; omega)
      (by rw [partialList_length]; omega)).2.2.2
    rw [prodNorm_partialList, mul_one] at hb
    exact hb.trans (by nlinarith [show 0 ≤ C_cr * (1 / delta) ^ N_cr by positivity])
  have hent_diff (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      |iteratedDeriv k (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ -
       iteratedDeriv k (route.frozenEntrance delta a₀) s₀| ≤
       K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps))) := by
    have hfr := iteratedDeriv_freeze_bias hF_sm ha.1 rfl
      (by positivity : 0 ≤ 8 * C_cr * (1 / delta) ^ N_cr)
      (by positivity : 0 ≤ C_a * Real.exp (-(c_a / eps))) hEa1 hF_bd ha.2 hk3
    have hdiff_eq : (fun s => F (s, a s) - F (s, a₀)) =
        onBranch laps route.eta (entranceCost fast slow fold) delta - route.frozenEntrance delta a₀ := rfl
    rw [hdiff_eq, iteratedDeriv_sub (hsm_br.self.of_le (by simp)) (hsm_fr.self.of_le (by simp))] at hfr
    exact hfr.trans_eq (by unfold K_ent; ring)
  have h1 : ∀ k, 1 ≤ k → k ≤ 3 →
      |iteratedDeriv k (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ -
       iteratedDeriv k (route.frozenEntrance delta a₀) s₀| ≤ C_fin * Real.exp (-(c_fin / eps)) := by
    intro k hk1 hk3
    have hle_pow : (1 / delta) ^ N_cr ≤ (1 / delta) ^ N_tot :=
      pow_le_pow_right₀ ((one_le_div hdelta).mpr hd1) (Nat.le_add_right _ _)
    have habs := delta_inv_pow_mul_exp_le N_tot hc_a hdelta hd1
    calc _ ≤ K_ent * ((1 / delta) ^ N_tot * Real.exp (-(c_a / eps))) :=
            (hent_diff k hk1 hk3).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle_pow (Real.exp_pos _).le) (by positivity))
      _ ≤ K_ent * (((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot * Real.exp (-(c_fin / eps))) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ (max K_ent K_avg * ((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot) * Real.exp (-(c_fin / eps)) := by
            have hle : K_ent ≤ max K_ent K_avg := le_max_left _ _
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le
      _ ≤ C_fin * Real.exp (-(c_fin / eps)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h2 : ∀ k ≤ 2,
      |logOp^[k] (route.approachAvg laps delta) s₀ -
       logOp^[k] (route.frozenApproachAvg delta a₀) s₀| ≤ C_fin * Real.exp (-(c_fin / eps)) := by
    intro k hk
    rw [← logOp_iter_sub hsm_avg hsm_favg hk]
    let dFn : ℝ → ℝ := fun s =>
      deriv (onBranch laps route.eta (entranceCost fast slow fold) delta) s -
        deriv (route.frozenEntrance delta a₀) s
    have hdFn_sm : SmoothAt dFn s₀ := hsm_br.deriv.sub hsm_fr.deriv
    have hdiff_rew : (fun s => route.approachAvg laps delta s - route.frozenApproachAvg delta a₀ s) =
        fun s => -((delta ^ 3)⁻¹ * (dFn s * (2 * √(2 * s))⁻¹)) := by
      funext s; unfold Route.approachAvg Route.frozenApproachAvg dFn; ring
    have hdFn_bd (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j dFn s₀| ≤ K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps))) := by
      have heq : iteratedDeriv j dFn s₀ =
          iteratedDeriv (j + 1) (onBranch laps route.eta (entranceCost fast slow fold) delta) s₀ -
          iteratedDeriv (j + 1) (route.frozenEntrance delta a₀) s₀ := by
        change iteratedDeriv j (deriv (onBranch laps route.eta (entranceCost fast slow fold) delta) -
          deriv (route.frozenEntrance delta a₀)) s₀ = _
        rw [iteratedDeriv_sub (hsm_br.deriv.self.of_le (by simp)) (hsm_fr.deriv.self.of_le (by simp)),
          ← iteratedDeriv_succ', ← iteratedDeriv_succ']
      rw [heq]; exact hent_diff (j + 1) (by omega) (by omega)
    have hmul_bd (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => dFn s * (2 * √(2 * s))⁻¹) s₀| ≤
          4 * (K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps)))) := by
      simpa only [mul_one] using iteratedDeriv_mul_le2 hdFn_sm hsm_inv (by positivity) zero_le_one hdFn_bd hinv_bd hj
    have hneg_bd (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => route.approachAvg laps delta s - route.frozenApproachAvg delta a₀ s) s₀| ≤
          (delta ^ 3)⁻¹ * (4 * (K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps))))) := by
      have hrew' : (fun s => route.approachAvg laps delta s - route.frozenApproachAvg delta a₀ s) =
          -(fun s => (delta ^ 3)⁻¹ * (dFn s * (2 * √(2 * s))⁻¹)) := hdiff_rew
      rw [hrew', iteratedDeriv_neg, abs_neg, iteratedDeriv_const_mul_field, abs_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hdelta 3))]
      exact mul_le_mul_of_nonneg_left (hmul_bd j hj) (by positivity)
    have hlog := logOp_bound_of_iteratedDeriv (hsm_avg.sub hsm_favg) hs1 hneg_bd hk
    have hs2_le : s₀ ^ 2 ≤ (route.eta / 4) ^ 2 * (1 / delta) ^ 4 := by
      have hsq : s₀ ≤ (route.eta / 4) * (1 / delta) ^ 2 := by
        calc s₀ ≤ route.eta / (4 * delta ^ 2) := hslt.le
          _ = (route.eta / 4) * (1 / delta) ^ 2 := by have := hdelta.ne'; field_simp
      calc s₀ ^ 2 ≤ ((route.eta / 4) * (1 / delta) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hsq 2
        _ = (route.eta / 4) ^ 2 * (1 / delta) ^ 4 := by rw [mul_pow, ← pow_mul]
    have hpow_comb : (1 / delta) ^ 4 * (delta ^ 3)⁻¹ * (1 / delta) ^ N_cr = (1 / delta) ^ N_tot := by
      unfold N_tot; rw [show (delta ^ 3)⁻¹ = (1 / delta) ^ 3 by rw [one_div_pow, one_div]]
      rw [← pow_add, ← pow_add]; congr 1; omega
    have habs := delta_inv_pow_mul_exp_le N_tot hc_a hdelta hd1
    calc |logOp^[k] (fun s => route.approachAvg laps delta s - route.frozenApproachAvg delta a₀ s) s₀|
        ≤ 2 * s₀ ^ 2 * ((delta ^ 3)⁻¹ * (4 * (K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps)))))) := hlog
      _ ≤ 2 * ((route.eta / 4) ^ 2 * (1 / delta) ^ 4) *
            ((delta ^ 3)⁻¹ * (4 * (K_ent * ((1 / delta) ^ N_cr * Real.exp (-(c_a / eps)))))) := by gcongr
      _ = K_avg * (((1 / delta) ^ 4 * (delta ^ 3)⁻¹ * (1 / delta) ^ N_cr) * Real.exp (-(c_a / eps))) := by
            unfold K_avg; ring
      _ = K_avg * ((1 / delta) ^ N_tot * Real.exp (-(c_a / eps))) := by rw [hpow_comb]
      _ ≤ K_avg * (((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot * Real.exp (-(c_fin / eps))) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ (max K_ent K_avg * ((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot) * Real.exp (-(c_fin / eps)) := by
            have hle : K_avg ≤ max K_ent K_avg := le_max_right _ _
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le
      _ ≤ C_fin * Real.exp (-(c_fin / eps)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨hsm_br, hsm_fr, hsm_avg, hsm_favg, h1, h2⟩

omit units in
theorem rawGain_eq_bare_mul_returnSlope :
    ∀ᶠ data in escaping,
      route.rawGain laps data.1 data.2 = route.bare laps data * route.returnSlope laps data := by
  filter_upwards [built.scale.positive, built.scale.recedes.eventually_gt_atTop 0,
    built.outScale_pos shape control] with data hd hs hout
  have hsq : 0 < √(2 * data.2) := Real.sqrt_pos_of_pos (by linarith)
  have hident : route.outScale laps data =
      data.1 ^ 3 * (2 * √(2 * data.2)) * route.bare laps data := by
    simp only [Route.outScale, physicalScale, Route.transmission, Route.bare, onBranch, bareFactor]
    field_simp
  unfold Route.rawGain Route.returnSlope
  rw [hident]
  have hbne : route.bare laps data ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hident; exact hout.ne' hident
  field_simp

theorem rawGain_pos : ∀ᶠ data in escaping, 0 < route.rawGain laps data.1 data.2 := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have hret := (built.remaining_limit shape control units basis).eventually_const_lt
    (returnGain_pos shape control units basis)
  filter_upwards [built.rawGain_eq_bare_mul_returnSlope shape control,
    built.factor_pos shape control, hret] with data heq hbare hslope
  rw [heq]; exact mul_pos hbare hslope

theorem rawGain_smooth :
    ∀ᶠ data in escaping,
      SmoothAt (route.remaining laps data.1) data.2 ∧
      SmoothAt (route.rawGain laps data.1) data.2 ∧
      SmoothAt (route.periodHalfSlope laps data.1) data.2 := by
  obtain ⟨_, _, _, _, _, _, _, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨_, _, _, _, ha_ev⟩ := built.flat_bias_higher shape control units
  filter_upwards [escape_near (built.period_split shape control),
    escape_near (built.projection shape control units), hcr_ev, ha_ev,
    built.scale.recedes.eventually_gt_atTop 0] with data hsplit hproj hcr ha hs
  have hper_sm : SmoothAt (route.periodAt laps data.1) data.2 := hproj.mono fun _ h => h.derivative.2.2
  have hent_sm : SmoothAt (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2 :=
    SmoothAt.comp (g := fun q : Plane => entranceCost fast slow fold data.1 q.2 (route.eta / data.1 ^ 2) q.1)
      (f := fun s => (s, biasAt laps data.1 s)) hcr.2.2.2.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hrem_eq : route.remaining laps data.1 =ᶠ[𝓝 data.2]
      fun s => data.1 ^ 3 * route.periodAt laps data.1 s -
        onBranch laps route.eta (entranceCost fast slow fold) data.1 s :=
    hsplit.mono fun s hs' => by rw [Route.scaledPeriod] at hs'; linarith
  have hrem_sm : SmoothAt (route.remaining laps data.1) data.2 :=
    (((SmoothAt.const (data.1 ^ 3) data.2).mul hper_sm).sub hent_sm).congr hrem_eq.symm
  have hinv_sm : SmoothAt (fun s => (2 * √(2 * s))⁻¹) data.2 := by
    have hrew : (fun s => (2 * √(2 * s))⁻¹) =ᶠ[𝓝 data.2] fun s => (2 * √2)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with s hs'
      have hp : 0 < s := hs'
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hp.le, ← mul_assoc, mul_inv,
        Real.sqrt_eq_rpow s]
    exact ((SmoothAt.const _ data.2).mul (SmoothAt.of_contDiffOn isOpen_Ioi
      (fun x hx => (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt) hs)).congr hrew.symm
  have hgain_sm : SmoothAt (route.rawGain laps data.1) data.2 := by
    have heq : route.rawGain laps data.1 = fun s =>
        (data.1 ^ 3)⁻¹ * (deriv (route.remaining laps data.1) s * (2 * √(2 * s))⁻¹) := by
      funext s; unfold Route.rawGain; ring
    rw [heq]
    exact (SmoothAt.const _ data.2).mul (hrem_sm.deriv.mul hinv_sm)
  have hhalf_sm : SmoothAt (route.periodHalfSlope laps data.1) data.2 := by
    have heq : route.periodHalfSlope laps data.1 = fun s =>
        deriv (route.periodAt laps data.1) s * (2 * √(2 * s))⁻¹ := by
      funext s; unfold Route.periodHalfSlope; ring
    rw [heq]
    exact hper_sm.deriv.mul hinv_sm
  exact ⟨hrem_sm, hgain_sm, hhalf_sm⟩

theorem exit_gain_decomp :
    ∃ C_d > 0, ∃ C_f > 0, ∃ c_f > 0, ∃ N_d : ℕ,
      ∀ᶠ data in escaping,
        let delta := data.1
        let s₀ := data.2
        let a₀ := biasAt laps delta s₀
        let cap := route.eta / delta ^ 2
        let p_ex : Plane := (exitDatum fast slow fold delta a₀ cap s₀, a₀)
        ∃ (D_exit : Plane → ℝ) (flatRem : ℝ → ℝ),
          SmoothAt D_exit p_ex ∧ SmoothAt flatRem s₀ ∧
          (∀ᶠ s in 𝓝 s₀,
            route.rawGain laps delta s =
              bareFactor fast slow fold delta (biasAt laps delta s) cap s *
                D_exit (exitDatum fast slow fold delta (biasAt laps delta s) cap s, biasAt laps delta s) +
              flatRem s) ∧
          (∀ k ≤ 2, |partialXY k 0 D_exit p_ex| ≤ C_d) ∧
          (∀ i j, i + j ≤ 2 → |partialXY i j D_exit p_ex| ≤ C_d / delta ^ N_d) ∧
          (∀ k ≤ 2, |iteratedDeriv k flatRem s₀| ≤ C_f * Real.exp (-(c_f / delta ^ 3))) := by
  obtain ⟨_, _, C_er, c_er, N_er, hCer, _, her_ev⟩ := exit_right_piece_on_atlas built shape control units
  obtain ⟨_, _, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  obtain ⟨C_l, hCl, c_l, hc_l, hl_ev⟩ := built.flat_lower_higher shape control units
  let N_d : ℕ := N_er + 2
  let C_d : ℝ := C_er
  let N_f : ℕ := N_er + 3 * N_cr + 3
  let c_0 : ℝ := min c_a c_l
  have hc_0 : 0 < c_0 := lt_min hc_a hc_l
  let c_f : ℝ := c_0 / 2
  let C_z : ℝ := 1 + 10 * C_cr
  let K_0 : ℝ := 400 * C_d * C_cr * C_z ^ 2 + 10 * C_d * C_z ^ 2
  let C_f_pre : ℝ := 4 * (4 * K_0 * C_a + C_l)
  let C_f : ℝ := max (C_f_pre * ((2 * (N_f + 1 : ℝ)) / c_0) ^ N_f) 1
  have hC_f : 0 < C_f := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have ht : Tendsto (fun data : Plane => C_a * Real.exp (-(c_a / data.1 ^ 3))) escaping (𝓝 0) := by
      have h := (built.exp_flat_inv_mul_exp 0 hc_a).const_mul C_a
      simpa only [pow_zero, one_mul, mul_zero] using h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨C_d, hCer, C_f, hC_f, c_f, half_pos hc_0, N_d, ?_⟩
  filter_upwards [her_ev, hcr_ev, ha_ev, hl_ev, built.datum_eq shape control,
    escape_near (built.near_strips shape control units),
    escape_near built.passage.entrance.escape.interior,
    built.scale.positive, hd_le1, built.scale.recedes.eventually_ge_atTop 1, hCa_exp]
    with data her hcr ha hl hdeq hstrips_n hint_n hdelta hd1 hs1 hEa1
  obtain ⟨exitTot, _, htot_sm, _, htot_ag, htot_pure, htot_gen, _⟩ := her
  let delta := data.1
  let eps := delta ^ 3
  let s₀ := data.2
  let a : ℝ → ℝ := biasAt laps delta
  let a₀ : ℝ := a s₀
  let cap : ℝ := route.eta / delta ^ 2
  let exitDatumFn : Plane → ℝ := fun q => exitDatum fast slow fold delta q.2 cap q.1
  let z : ℝ → ℝ := fun s => exitDatumFn (s, a s)
  have hdeq' : z s₀ = (laps data).foldPath 0 := hdeq
  have htot_sm' : SmoothAt exitTot (z s₀, a₀) := by rwa [hdeq']
  let D_exit : Plane → ℝ := fun zb => -(1 / delta ^ 2) * partialXY 1 0 exitTot zb
  let flatRem : ℝ → ℝ := fun s =>
    (2 * √(2 * s))⁻¹ * ((delta ^ 3)⁻¹ *
      ((partialXY 1 0 exitTot (z s, a s) * partialXY 0 1 exitDatumFn (s, a s) +
        partialXY 0 1 exitTot (z s, a s)) * deriv a s + deriv (route.lowerPart laps delta) s))
  have hD_sm : SmoothAt D_exit (z s₀, a₀) := (SmoothAt.const _ _).mul (dirDeriv_smooth htot_sm')
  have hz_sm : SmoothAt z s₀ :=
    SmoothAt.comp (g := exitDatumFn) (f := fun s => (s, a s)) hcr.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hE1_sm : SmoothAt (fun s => partialXY 1 0 exitTot (z s, a s)) s₀ :=
    SmoothAt.comp (g := partialXY 1 0 exitTot) (f := fun s => (z s, a s)) (dirDeriv_smooth htot_sm') (hz_sm.prodMk ha.1)
  have hE2_sm : SmoothAt (fun s => partialXY 0 1 exitTot (z s, a s)) s₀ :=
    SmoothAt.comp (g := partialXY 0 1 exitTot) (f := fun s => (z s, a s)) (dirDeriv_smooth htot_sm') (hz_sm.prodMk ha.1)
  have hz2_sm : SmoothAt (fun s => partialXY 0 1 exitDatumFn (s, a s)) s₀ :=
    SmoothAt.comp (g := partialXY 0 1 exitDatumFn) (f := fun s => (s, a s))
      (dirDeriv_smooth hcr.2.1) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  have hda_sm : SmoothAt (deriv a) s₀ := ha.1.deriv
  have hdl_sm : SmoothAt (deriv (route.lowerPart laps delta)) s₀ := hl.1.deriv
  have hflat_sm : SmoothAt flatRem s₀ :=
    hinv_sm.mul ((SmoothAt.const _ s₀).mul ((((hE1_sm.mul hz2_sm).add hE2_sm).mul hda_sm).add hdl_sm))
  have hrep : ∀ᶠ s in 𝓝 s₀,
      route.rawGain laps delta s =
        bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s) + flatRem s := by
    have hrem_eq : route.remaining laps delta =ᶠ[𝓝 s₀]
        fun s => exitTot (z s, a s) + route.lowerPart laps delta s := by
      filter_upwards [htot_ag] with s hs_ag
      rw [Route.remaining, Route.returnCost, Route.lowerPart, hs_ag.1]; ring
    have hz_ev := hz_sm.eventually
    have ha_ev' := ha.1.eventually
    have hl_ev' := hl.1.eventually
    have htot_ev := (hz_sm.self.continuousAt.prodMk ha.1.self.continuousAt).tendsto.eventually htot_sm'.eventually
    have hzd_ev := (continuousAt_id.prodMk ha.1.self.continuousAt).tendsto.eventually hcr.2.1.eventually
    filter_upwards [hrem_eq.eventuallyEq_nhds, hz_ev, ha_ev', hl_ev', htot_ev, hzd_ev, hstrips_n, hint_n]
      with s hre hzs has hls hts hzds hst hin
    have hbox := hst.self_of_nhds.box
    have hd_rem : deriv (route.remaining laps delta) s =
        deriv (fun t => exitTot (z t, a t)) s + deriv (route.lowerPart laps delta) s := by
      rw [hre.deriv_eq]
      have hd1 := ((hts.self.differentiableAt (by simp)).comp s
        ((hzs.self.differentiableAt (by simp)).prodMk (has.self.differentiableAt (by simp)))).hasDerivAt
      exact (hd1.add (hls.self.differentiableAt (by simp)).hasDerivAt).deriv
    have hd_et : deriv (fun t => exitTot (z t, a t)) s =
        partialXY 1 0 exitTot (z s, a s) * deriv z s + partialXY 0 1 exitTot (z s, a s) * deriv a s := by
      have hd := (hts.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hzs.self.differentiableAt (by simp)).hasDerivAt.prodMk (has.self.differentiableAt (by simp)).hasDerivAt)
      have hsp : ((deriv z s, deriv a s) : Plane) = deriv z s • (1, 0) + deriv a s • (0, 1) := by ext <;> simp
      rw [show (fun t => exitTot (z t, a t)) = exitTot ∘ (fun t => (z t, a t)) from rfl,
        hd.deriv, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (deriv z s), mul_comm (deriv a s)]
      rfl
    have hd_z : deriv z s =
        -transmitted fast slow fold delta (a s) cap s + partialXY 0 1 exitDatumFn (s, a s) * deriv a s := by
      have hd := (hzds.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (has.self.differentiableAt (by simp)).hasDerivAt)
      have hsp : ((1, deriv a s) : Plane) = (1, 0) + deriv a s • (0, 1) := by ext <;> simp
      have hdz_eq : deriv z s = fderiv ℝ exitDatumFn (s, a s) (1, deriv a s) := hd.deriv
      rw [hdz_eq, hsp, map_add, map_smul, smul_eq_mul, mul_comm (deriv a s)]
      have hp10 := abs_partialXY_10_exitDatum shape control hbox hin hzds
      change partialXY 1 0 exitDatumFn (s, a s) + partialXY 0 1 exitDatumFn (s, a s) * deriv a s = _
      rw [hp10]
    unfold Route.rawGain bareFactor D_exit flatRem
    rw [hd_rem, hd_et, hd_z]
    have hdne : delta ≠ 0 := hdelta.ne'
    field_simp
    ring
  have hD_pure (k : ℕ) (hk : k ≤ 2) : |partialXY k 0 D_exit (z s₀, a₀)| ≤ C_d := by
    dsimp only [D_exit]
    rw [partialXY, dirDeriv_const_mul (f := partialXY 1 0 exitTot) (-(1 / delta ^ 2)) (dirDeriv_smooth htot_sm'),
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / delta ^ 2)]
    have heq : dirDeriv (partialList k 0) (partialXY 1 0 exitTot) (z s₀, a₀) =
        partialXY (k + 1) 0 exitTot (z s₀, a₀) := by
      have h := partialXY_partialXY htot_sm' k 0 1 0
      rwa [add_zero] at h
    rw [heq, hdeq']
    have hb := htot_pure (k + 1) (by omega) (by omega)
    calc (1 / delta ^ 2) * |partialXY (k + 1) 0 exitTot ((laps data).foldPath 0, biasAt laps delta data.2)|
        ≤ (1 / delta ^ 2) * (C_er * delta ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C_d := by unfold C_d; have hdne : delta ≠ 0 := hdelta.ne'; field_simp
  have hD_gen (i j : ℕ) (hij : i + j ≤ 2) : |partialXY i j D_exit (z s₀, a₀)| ≤ C_d / delta ^ N_d := by
    dsimp only [D_exit]
    rw [partialXY, dirDeriv_const_mul (f := partialXY 1 0 exitTot) (-(1 / delta ^ 2)) (dirDeriv_smooth htot_sm'),
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / delta ^ 2)]
    have heq : dirDeriv (partialList i j) (partialXY 1 0 exitTot) (z s₀, a₀) =
        partialXY (i + 1) j exitTot (z s₀, a₀) := by
      have h := partialXY_partialXY htot_sm' i j 1 0
      rwa [add_zero] at h
    rw [heq, hdeq']
    have hb := (htot_gen (i + 1) j (by omega) (by omega)).1
    calc (1 / delta ^ 2) * |partialXY (i + 1) j exitTot ((laps data).foldPath 0, biasAt laps delta data.2)|
        ≤ (1 / delta ^ 2) * (C_er / delta ^ N_er) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C_d / delta ^ N_d := by unfold C_d N_d; rw [pow_add]; field_simp
  have hflat_bd (k : ℕ) (hk : k ≤ 2) : |iteratedDeriv k flatRem s₀| ≤ C_f * Real.exp (-(c_f / eps)) := by
    have heps_pos : 0 < eps := pow_pos hdelta 3
    let R := 1 / delta
    have hR1 : 1 ≤ R := (one_le_div hdelta).mpr hd1
    have hE_bd (i j : ℕ) (hij : 1 ≤ i + j) (hij3 : i + j ≤ 3) :
        |partialXY i j exitTot (z s₀, a₀)| ≤ C_d * R ^ N_er := by
      rw [hdeq']
      have h := (htot_gen i j hij hij3).1
      have hrew : C_er / delta ^ N_er = C_d * R ^ N_er := by unfold C_d R; rw [one_div_pow, div_eq_mul_one_div]
      rwa [hrew] at h
    have hZ_bd (i j : ℕ) (hij : 1 ≤ i + j) (hij3 : i + j ≤ 3) :
        |partialXY i j exitDatumFn (s₀, a₀)| ≤ C_cr * R ^ N_cr := by
      have h := (hcr.2.2.2.2.2.1 (partialList i j) (by rw [partialList_length]; omega)
        (by rw [partialList_length]; omega)).2.1
      rwa [prodNorm_partialList, mul_one] at h
    have hz_d (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) : |iteratedDeriv j z s₀| ≤ C_z * R ^ N_cr := by
      have h := iteratedDeriv_comp_pair_pos_le2 (f := fun s => s) (g := a) hcr.2.1
        (SmoothAt.of_contDiff contDiff_id) ha.1
        (by positivity : 0 ≤ C_cr * R ^ N_cr) (le_refl (1 : ℝ))
        (fun i l hil1 hil2 => hZ_bd i l hil1 (by omega))
        (fun r hr1 hr2 => ⟨by
          match r with
          | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
          | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]; norm_num,
          (ha.2 r hr1 (by omega)).trans hEa1⟩) hj1 hj2
      calc |iteratedDeriv j z s₀|
          ≤ 10 * (C_cr * R ^ N_cr) * 1 ^ 2 := h
        _ = 10 * C_cr * R ^ N_cr := by ring
        _ ≤ C_z * R ^ N_cr := by unfold C_z; nlinarith [pow_pos (show 0 < R by positivity) N_cr]
    have hY_ge1 : 1 ≤ C_z * R ^ N_cr := by
      have hR_N : 1 ≤ R ^ N_cr := one_le_pow₀ hR1
      unfold C_z; nlinarith
    have hE_p_bd (a1 b1 : ℕ) (hab : a1 + b1 = 1) (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => partialXY a1 b1 exitTot (z s, a s)) s₀| ≤
          10 * C_d * C_z ^ 2 * R ^ (N_er + 2 * N_cr) := by
      have hsm_p : SmoothAt (partialXY a1 b1 exitTot) (z s₀, a₀) := dirDeriv_smooth htot_sm'
      have hbd := iteratedDeriv_comp_pair_le2 (f := z) (g := a) hsm_p hz_sm ha.1
        (by positivity : 0 ≤ C_d * R ^ N_er) hY_ge1
        (fun i l hil => by
          rw [partialXY_partialXY htot_sm' i l a1 b1]
          exact hE_bd (i + a1) (l + b1) (by omega) (by omega))
        (fun r hr1 hr2 => ⟨hz_d r hr1 hr2, ((ha.2 r hr1 (by omega)).trans hEa1).trans hY_ge1⟩) hj
      calc _ ≤ 10 * (C_d * R ^ N_er) * (C_z * R ^ N_cr) ^ 2 := hbd
        _ = 10 * C_d * C_z ^ 2 * R ^ (N_er + 2 * N_cr) := by rw [mul_pow, ← pow_mul, pow_add, mul_comm N_cr 2]; ring
    have hz2_d (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => partialXY 0 1 exitDatumFn (s, a s)) s₀| ≤ 10 * C_cr * R ^ N_cr := by
      have hsm_p : SmoothAt (partialXY 0 1 exitDatumFn) (s₀, a₀) := dirDeriv_smooth hcr.2.1
      have hbd := iteratedDeriv_comp_pair_le2 (f := fun s => s) (g := a) hsm_p
        (SmoothAt.of_contDiff contDiff_id) ha.1
        (by positivity : 0 ≤ C_cr * R ^ N_cr) (le_refl (1 : ℝ))
        (fun i l hil => by
          rw [partialXY_partialXY hcr.2.1 i l 0 1]
          exact hZ_bd (i + 0) (l + 1) (by omega) (by omega))
        (fun r hr1 hr2 => ⟨by
          match r with
          | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
          | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]; norm_num,
          (ha.2 r hr1 (by omega)).trans hEa1⟩) hj
      calc _ ≤ 10 * (C_cr * R ^ N_cr) * 1 ^ 2 := hbd
        _ = 10 * C_cr * R ^ N_cr := by ring
    have hcoeff_bd (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => partialXY 1 0 exitTot (z s, a s) * partialXY 0 1 exitDatumFn (s, a s) +
          partialXY 0 1 exitTot (z s, a s)) s₀| ≤ K_0 * R ^ (N_er + 3 * N_cr) := by
      have hprod := iteratedDeriv_mul_le2 hE1_sm hz2_sm
        (by positivity) (by positivity) (hE_p_bd 1 0 rfl) hz2_d hj
      have h2 := hE_p_bd 0 1 rfl j hj
      have hsm_sum : iteratedDeriv j (fun s => partialXY 1 0 exitTot (z s, a s) *
          partialXY 0 1 exitDatumFn (s, a s) + partialXY 0 1 exitTot (z s, a s)) s₀ =
          iteratedDeriv j (fun s => partialXY 1 0 exitTot (z s, a s) *
            partialXY 0 1 exitDatumFn (s, a s)) s₀ +
          iteratedDeriv j (fun s => partialXY 0 1 exitTot (z s, a s)) s₀ :=
        iteratedDeriv_add ((hE1_sm.mul hz2_sm).self.of_le (by simp)) (hE2_sm.self.of_le (by simp))
      rw [hsm_sum]
      have hpow_le : R ^ (N_er + 2 * N_cr) ≤ R ^ (N_er + 3 * N_cr) :=
        pow_le_pow_right₀ hR1 (by omega)
      have hpow_mul : R ^ (N_er + 2 * N_cr) * R ^ N_cr = R ^ (N_er + 3 * N_cr) := by
        rw [← pow_add]; congr 1; omega
      refine (abs_add_le ..).trans ?_
      calc _ ≤ 4 * (10 * C_d * C_z ^ 2 * R ^ (N_er + 2 * N_cr)) * (10 * C_cr * R ^ N_cr) +
                10 * C_d * C_z ^ 2 * R ^ (N_er + 2 * N_cr) := add_le_add hprod h2
        _ = 400 * C_d * C_cr * C_z ^ 2 * (R ^ (N_er + 2 * N_cr) * R ^ N_cr) +
                10 * C_d * C_z ^ 2 * R ^ (N_er + 2 * N_cr) := by ring
        _ ≤ 400 * C_d * C_cr * C_z ^ 2 * R ^ (N_er + 3 * N_cr) +
                10 * C_d * C_z ^ 2 * R ^ (N_er + 3 * N_cr) := by rw [hpow_mul]; gcongr
        _ = K_0 * R ^ (N_er + 3 * N_cr) := by unfold K_0; ring
    have h_inner_bd (j : ℕ) (hj : j ≤ 2) :
        |iteratedDeriv j (fun s => (partialXY 1 0 exitTot (z s, a s) * partialXY 0 1 exitDatumFn (s, a s) +
          partialXY 0 1 exitTot (z s, a s)) * deriv a s + deriv (route.lowerPart laps delta) s) s₀| ≤
          (C_f / 4) * delta ^ 3 * Real.exp (-(c_f / eps)) := by
      have hda_bd (r : ℕ) (hr : r ≤ 2) : |iteratedDeriv r (deriv a) s₀| ≤ C_a * Real.exp (-(c_0 / eps)) := by
        rw [show iteratedDeriv r (deriv a) s₀ = iteratedDeriv (r + 1) a s₀ from
          (congrFun iteratedDeriv_succ' s₀).symm]
        exact (ha.2 (r + 1) (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
            (div_le_div_of_nonneg_right (min_le_left _ _) heps_pos.le))) hCa.le)
      have hdl_bd (r : ℕ) (hr : r ≤ 2) :
          |iteratedDeriv r (deriv (route.lowerPart laps delta)) s₀| ≤ C_l * Real.exp (-(c_0 / eps)) := by
        rw [show iteratedDeriv r (deriv (route.lowerPart laps delta)) s₀ =
          iteratedDeriv (r + 1) (route.lowerPart laps delta) s₀ from
          (congrFun iteratedDeriv_succ' s₀).symm]
        exact (hl.2 (r + 1) (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
            (div_le_div_of_nonneg_right (min_le_right _ _) heps_pos.le))) hCl.le)
      have hprod := iteratedDeriv_mul_le2 ((hE1_sm.mul hz2_sm).add hE2_sm) hda_sm
        (by positivity) (by positivity) hcoeff_bd hda_bd hj
      have hsum_eq : iteratedDeriv j (fun s => (partialXY 1 0 exitTot (z s, a s) *
          partialXY 0 1 exitDatumFn (s, a s) + partialXY 0 1 exitTot (z s, a s)) * deriv a s +
          deriv (route.lowerPart laps delta) s) s₀ =
          iteratedDeriv j (fun s => (partialXY 1 0 exitTot (z s, a s) *
            partialXY 0 1 exitDatumFn (s, a s) + partialXY 0 1 exitTot (z s, a s)) * deriv a s) s₀ +
          iteratedDeriv j (deriv (route.lowerPart laps delta)) s₀ :=
        iteratedDeriv_add ((((hE1_sm.mul hz2_sm).add hE2_sm).mul hda_sm).self.of_le (by simp))
          (hdl_sm.self.of_le (by simp))
      rw [hsum_eq]
      have hR_ge1 : 1 ≤ R ^ (N_er + 3 * N_cr) := one_le_pow₀ hR1
      have hR_f : (delta ^ 3)⁻¹ * R ^ (N_er + 3 * N_cr) = R ^ N_f := by
        unfold N_f; rw [show (delta ^ 3)⁻¹ = R ^ 3 by unfold R; rw [one_div_pow, one_div], ← pow_add]
        congr 1; omega
      have habs := delta_inv_pow_mul_exp_le N_f hc_0 hdelta hd1
      have hsc : (delta ^ 3)⁻¹ * (|iteratedDeriv j (fun s => (partialXY 1 0 exitTot (z s, a s) *
          partialXY 0 1 exitDatumFn (s, a s) + partialXY 0 1 exitTot (z s, a s)) * deriv a s) s₀| +
          |iteratedDeriv j (deriv (route.lowerPart laps delta)) s₀|) ≤
          (C_f / 4) * Real.exp (-(c_f / eps)) := by
        calc _ ≤ (delta ^ 3)⁻¹ * (4 * (K_0 * R ^ (N_er + 3 * N_cr)) * (C_a * Real.exp (-(c_0 / eps))) +
                  C_l * Real.exp (-(c_0 / eps))) :=
              mul_le_mul_of_nonneg_left (add_le_add hprod (hdl_bd j hj)) (by positivity)
          _ ≤ (delta ^ 3)⁻¹ * ((4 * K_0 * C_a + C_l) * R ^ (N_er + 3 * N_cr) * Real.exp (-(c_0 / eps))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcl : C_l * Real.exp (-(c_0 / eps)) ≤
                  C_l * R ^ (N_er + 3 * N_cr) * Real.exp (-(c_0 / eps)) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCl.le hR_ge1) (Real.exp_pos _).le
              linarith
          _ = (4 * K_0 * C_a + C_l) * (((delta ^ 3)⁻¹ * R ^ (N_er + 3 * N_cr)) * Real.exp (-(c_0 / eps))) := by ring
          _ = (C_f_pre / 4) * (R ^ N_f * Real.exp (-(c_0 / eps))) := by
              rw [hR_f]; unfold C_f_pre; ring
          _ ≤ (C_f_pre / 4) * (((2 * (N_f + 1 : ℝ)) / c_0) ^ N_f * Real.exp (-(c_f / eps))) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
          _ = (C_f_pre * ((2 * (N_f + 1 : ℝ)) / c_0) ^ N_f) / 4 * Real.exp (-(c_f / eps)) := by ring
          _ ≤ (C_f / 4) * Real.exp (-(c_f / eps)) :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_left (C_f_pre * ((2 * (N_f + 1 : ℝ)) / c_0) ^ N_f) 1])
                (Real.exp_pos _).le
      have hpos3 : 0 < delta ^ 3 := pow_pos hdelta 3
      calc _ ≤ _ := abs_add_le ..
        _ = delta ^ 3 * ((delta ^ 3)⁻¹ * _) := (mul_inv_cancel_left₀ hpos3.ne' _).symm
        _ ≤ delta ^ 3 * ((C_f / 4) * Real.exp (-(c_f / eps))) :=
            mul_le_mul_of_nonneg_left hsc hpos3.le
        _ = (C_f / 4) * delta ^ 3 * Real.exp (-(c_f / eps)) := by ring
    have hrew : flatRem = fun s => (2 * √(2 * s))⁻¹ * ((delta ^ 3)⁻¹ *
        ((partialXY 1 0 exitTot (z s, a s) * partialXY 0 1 exitDatumFn (s, a s) +
          partialXY 0 1 exitTot (z s, a s)) * deriv a s + deriv (route.lowerPart laps delta) s)) := rfl
    have hmul := iteratedDeriv_mul_le2 hinv_sm
      ((SmoothAt.const _ s₀).mul ((((hE1_sm.mul hz2_sm).add hE2_sm).mul hda_sm).add hdl_sm))
      zero_le_one (by positivity : 0 ≤ (C_f / 4) * Real.exp (-(c_f / eps))) hinv_bd
      (fun j hj => by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hdelta 3))]
        calc (delta ^ 3)⁻¹ * _ ≤ (delta ^ 3)⁻¹ * ((C_f / 4) * delta ^ 3 * Real.exp (-(c_f / eps))) :=
              mul_le_mul_of_nonneg_left (h_inner_bd j hj) (by positivity)
          _ = (C_f / 4) * Real.exp (-(c_f / eps)) := by have hdne : delta ≠ 0 := hdelta.ne'; field_simp) hk
    linarith [hmul]
  exact ⟨D_exit, flatRem, hD_sm, hflat_sm, hrep, hD_pure, hD_gen, hflat_bd⟩

theorem log_gain_limit :
    Tendsto (fun data : Plane => actionDeriv (Real.log ∘ route.rawGain laps data.1) data.2) escaping (𝓝 (-1)) ∧
    Tendsto (fun data : Plane => deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)) escaping (𝓝 (-1)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  obtain ⟨C_d, hCd, C_f, hCf, c_f, hcf, N_d, hdecomp_ev⟩ := built.exit_gain_decomp shape control units
  obtain ⟨_, _, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  have hret_lim := built.remaining_limit shape control units basis
  have hret_pos : 0 < returnGain fast slow fold height basis := returnGain_pos shape control units basis
  have hlog_bare : Tendsto (fun data : Plane =>
      deriv (Real.log ∘ route.bare laps ∘ fun s => (data.1, s)) data.2 / √(2 * data.2)) escaping (𝓝 (-1)) := by
    have hinv_0 : Tendsto (fun data : Plane => (2 * data.2 * √(2 * data.2))⁻¹) escaping (𝓝 0) := by
      have hg : Tendsto (fun data : Plane => 2 * data.2 * √(2 * data.2)) escaping atTop :=
        (built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
          (Real.tendsto_sqrt_atTop.comp (built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      exact tendsto_inv_atTop_zero.comp hg
    have hlim := (built.closed_log_limit shape control units).sub hinv_0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [escape_near (built.factor_log shape control),
      (built.log_derivative shape control units).moving,
      built.scale.recedes.eventually_gt_atTop 0] with data flog hreg hs
    have hlog_eq : (Real.log ∘ route.bare laps ∘ fun s => (data.1, s)) =ᶠ[𝓝 data.2]
        fun s => onBranch laps route.eta (logTransmission fast slow fold) data.1 s +
          Real.log data.1⁻¹ - Real.log (2 * √(2 * s)) := by
      filter_upwards [flog] with s hs'
      exact hs'
    have hdiff_s : HasDerivAt (fun s => Real.log (2 * √(2 * s))) (2 * data.2)⁻¹ data.2 := by
      have hsq : HasDerivAt (fun s : ℝ => √(2 * s)) (2 * 1 / (2 * √(2 * data.2))) data.2 :=
        ((hasDerivAt_id data.2).const_mul 2).sqrt (by change 2 * data.2 ≠ 0; linarith)
      have hmul : HasDerivAt (fun s : ℝ => 2 * √(2 * s)) (2 * (2 * 1 / (2 * √(2 * data.2)))) data.2 :=
        hsq.const_mul 2
      have hlog := hmul.log (by positivity)
      exact hlog.congr_deriv (by
        have hpos : 0 < 2 * data.2 := by linarith
        have hsq2 : √(2 * data.2) ^ 2 = 2 * data.2 := Real.sq_sqrt hpos.le
        have hsp := (Real.sqrt_pos_of_pos hpos).ne'
        have h2ne : 2 * data.2 ≠ 0 := hpos.ne'
        field_simp
        rw [hsq2])
    have hder : deriv (Real.log ∘ route.bare laps ∘ fun s => (data.1, s)) data.2 =
        deriv (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2 - (2 * data.2)⁻¹ := by
      rw [hlog_eq.deriv_eq]
      have hd1 : HasDerivAt (fun s => onBranch laps route.eta (logTransmission fast slow fold) data.1 s +
          Real.log data.1⁻¹ - Real.log (2 * √(2 * s)))
          (deriv (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2 - (2 * data.2)⁻¹) data.2 :=
        (hreg.hasDerivAt.add_const (Real.log data.1⁻¹)).sub hdiff_s
      exact hd1.deriv
    rw [hder, sub_div]
    congr 1; rw [div_eq_inv_mul, mul_comm, mul_inv]
  have hrel_flat0 : Tendsto (fun data : Plane =>
      C_f * Real.exp (-(c_f / data.1 ^ 3)) / onBranch laps route.eta (transmitted fast slow fold) data.1 data.2)
      escaping (𝓝 0) := by
    have hrf := built.relative_flat shape control (error := fun data => Real.exp (-(c_f / data.1 ^ 3)))
      ⟨c_f, hcf, .of_forall fun data => by rw [abs_of_pos (Real.exp_pos _)]⟩
    obtain ⟨r, hr, hbd⟩ := hrf
    have hz : Tendsto (fun data : Plane => Real.exp (-(r / data.1 ^ 3))) escaping (𝓝 0) :=
      ((Central.exp_flat hr 0).comp built.scale.cube).congr fun data => by simp only [Function.comp_apply, pow_zero, div_one]
    have h1 : Tendsto (fun data : Plane =>
        Real.exp (-(c_f / data.1 ^ 3)) / onBranch laps route.eta (transmitted fast slow fold) data.1 data.2)
        escaping (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [hbd] with data h
      rwa [Real.norm_eq_abs]
    have h2 := h1.const_mul C_f
    rw [mul_zero] at h2
    exact h2.congr fun data => (mul_div_assoc _ _ _).symm
  have hdD_zero : Tendsto (fun data : Plane =>
      C_d * onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 +
      (C_d * C_cr + C_d) * C_a * ((1 / data.1) ^ (max N_d N_cr) * Real.exp (-(c_a / data.1 ^ 3))))
      escaping (𝓝 0) := by
    have h1 := (built.transmission_small shape control units).const_mul C_d
    have h2 := (built.exp_flat_inv_mul_exp (max N_d N_cr) hc_a).const_mul ((C_d * C_cr + C_d) * C_a)
    simpa only [mul_zero, add_zero] using h1.add h2
  have hdepth_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
    (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < route.eta / 4)))
  have hcorr_zero : Tendsto (fun data : Plane =>
      (deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)) -
      (deriv (Real.log ∘ route.bare laps ∘ fun s => (data.1, s)) data.2 / √(2 * data.2)))
      escaping (𝓝 0) := by
    have hmaj : Tendsto (fun data : Plane =>
        (C_d * onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 +
          (C_d * C_cr + C_d) * C_a * ((1 / data.1) ^ (max N_d N_cr) * Real.exp (-(c_a / data.1 ^ 3))) +
          (2 * √(2 * route.eta)) * (C_f * Real.exp (-(c_f / data.1 ^ 3)) /
            onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) *
            (1 + |deriv (Real.log ∘ route.bare laps ∘ fun s => (data.1, s)) data.2 / √(2 * data.2)|)) /
        (route.returnSlope laps data * 1)) escaping (𝓝 0) := by
      have hnum := hdD_zero.add ((hrel_flat0.const_mul (2 * √(2 * route.eta))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_bare.abs))
      have hden := hret_lim.mul_const (1 : ℝ)
      have hq := hnum.div hden (by linarith)
      simp only [mul_zero, zero_mul, add_zero, zero_div] at hq
      exact hq.congr fun _ => rfl
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [hdecomp_ev, hcr_ev, ha_ev,
      built.rawGain_eq_bare_mul_returnSlope shape control,
      built.factor_pos shape control,
      built.transmitted_pos shape control,
      built.rawGain_pos shape control units,
      hret_lim.eventually_const_lt hret_pos,
      built.scale.positive,
      (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)),
      built.scale.recedes.eventually_ge_atTop 1,
      hdepth_lt,
      escape_near (built.near_strips shape control units),
      escape_near built.passage.entrance.escape.interior,
      (built.log_derivative shape control units).moving,
      escape_near (built.factor_log shape control)]
      with data hdec hcr ha hrg_eq hbare_pos htr_pos hrg_pos hslope_pos hdelta hd1 hs1 hd_lt hst_n hin_n _ flog
    obtain ⟨D_exit, flatRem, hD_sm, hflat_sm, hrep, hD_pure, hD_gen, hflat_bd⟩ := hdec
    let delta := data.1
    let s₀ := data.2
    let a : ℝ → ℝ := biasAt laps delta
    let a₀ : ℝ := a s₀
    let cap : ℝ := route.eta / delta ^ 2
    let exitDatumFn : Plane → ℝ := fun q => exitDatum fast slow fold delta q.2 cap q.1
    let z : ℝ → ℝ := fun s => exitDatumFn (s, a s)
    let bareFn : ℝ → ℝ := fun s => bareFactor fast slow fold delta (a s) cap s
    have hbare_sm : SmoothAt bareFn s₀ := by
      have heq : bareFn = fun s => (2 * delta)⁻¹ * (transmitted fast slow fold delta (a s) cap s * (√(2 * s))⁻¹) := by
        funext s; unfold bareFn bareFactor; ring
      rw [heq]
      have hsq_sm : SmoothAt (fun s => (√(2 * s))⁻¹) s₀ := by
        have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
        have hrew : (fun s => (√(2 * s))⁻¹) =ᶠ[𝓝 s₀] fun s => (√2)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs0] with s hs'
          have hp : 0 < s := hs'
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, Real.rpow_neg hp.le, Real.sqrt_eq_rpow s]
        exact ((SmoothAt.const _ s₀).mul (SmoothAt.of_contDiffOn isOpen_Ioi
          (fun x hx => (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt) hs0)).congr hrew.symm
      have htr_sm' : SmoothAt (fun s => transmitted fast slow fold delta (a s) cap s) s₀ :=
        SmoothAt.comp (g := fun q : Plane => transmitted fast slow fold delta q.2 cap q.1)
          (f := fun s => (s, a s)) hcr.2.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
      exact (SmoothAt.const _ s₀).mul (htr_sm'.mul hsq_sm)
    have hbare_ne : bareFn s₀ ≠ 0 := hbare_pos.ne'
    let hFn : ℝ → ℝ := fun s => D_exit (z s, a s) + flatRem s / bareFn s
    have hz_sm : SmoothAt z s₀ :=
      SmoothAt.comp (g := exitDatumFn) (f := fun s => (s, a s)) hcr.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
    have hh_eq : route.rawGain laps delta =ᶠ[𝓝 s₀] fun s => bareFn s * hFn s := by
      have hbne_ev : ∀ᶠ s in 𝓝 s₀, bareFn s ≠ 0 := hbare_sm.self.continuousAt.eventually_ne hbare_ne
      filter_upwards [hrep, hbne_ev] with s hsr hbn
      rw [hsr]; unfold hFn; rw [mul_add, mul_div_cancel₀ _ hbn]
    have hhh_sm : SmoothAt hFn s₀ :=
      (SmoothAt.comp (g := D_exit) (f := fun s => (z s, a s)) hD_sm (hz_sm.prodMk ha.1)).add
        (hflat_sm.mul (hbare_sm.inv hbare_ne))
    have hh_val : hFn s₀ = route.returnSlope laps data := by
      have h1 := hh_eq.self_of_nhds
      rw [hrg_eq] at h1
      exact mul_left_cancel₀ hbare_ne h1.symm
    have hlog_eq : (Real.log ∘ route.rawGain laps delta) =ᶠ[𝓝 s₀]
        fun s => Real.log (bareFn s) + Real.log (hFn s) := by
      have hbp : 0 < bareFn s₀ := hbare_pos
      have hbn : ∀ᶠ s in 𝓝 s₀, 0 < bareFn s :=
        hbare_sm.self.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hbp)
      have hhn : ∀ᶠ s in 𝓝 s₀, 0 < hFn s := by
        have hpos_h : 0 < hFn s₀ := by rw [hh_val]; exact hslope_pos
        exact hhh_sm.self.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos_h)
      filter_upwards [hh_eq, hbn, hhn] with s hsr hbs hhs
      change Real.log (route.rawGain laps delta s) = _
      rw [hsr, Real.log_mul hbs.ne' hhs.ne']
    have hder_log : deriv (Real.log ∘ route.rawGain laps delta) s₀ - deriv (Real.log ∘ bareFn) s₀ =
        deriv hFn s₀ / hFn s₀ := by
      rw [hlog_eq.deriv_eq]
      have hd1 := (hbare_sm.self.differentiableAt (by simp)).hasDerivAt.log hbare_ne
      have hd2 := (hhh_sm.self.differentiableAt (by simp)).hasDerivAt.log (by rw [hh_val]; exact hslope_pos.ne')
      have hsum : deriv (fun s => Real.log (bareFn s) + Real.log (hFn s)) s₀ =
          deriv bareFn s₀ / bareFn s₀ + deriv hFn s₀ / hFn s₀ := (hd1.add hd2).deriv
      have hdb : deriv (Real.log ∘ bareFn) s₀ = deriv bareFn s₀ / bareFn s₀ := hd1.deriv
      rw [hsum, hdb]; ring
    have hsq_pos : 0 < √(2 * s₀) := Real.sqrt_pos_of_pos (by linarith)
    have hsq_ge1 : 1 ≤ √(2 * s₀) := Real.one_le_sqrt.mpr (by linarith)
    have hfactor_le : 2 * delta * √(2 * s₀) ≤ 2 * √(2 * route.eta) := by
      have h1 : delta * √(2 * s₀) = √(2 * (delta ^ 2 * s₀)) := by
        calc delta * √(2 * s₀) = √(delta ^ 2) * √(2 * s₀) := by rw [Real.sqrt_sq hdelta.le]
          _ = √(delta ^ 2 * (2 * s₀)) := (Real.sqrt_mul (sq_nonneg delta) _).symm
          _ = √(2 * (delta ^ 2 * s₀)) := by congr 1; ring
      rw [mul_assoc, h1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    have hquot_bd (v : ℝ) (hv : |v| ≤ C_f * Real.exp (-(c_f / delta ^ 3))) :
        |v / bareFn s₀| ≤ 2 * √(2 * route.eta) *
          (C_f * Real.exp (-(c_f / delta ^ 3)) / onBranch laps route.eta (transmitted fast slow fold) delta s₀) := by
      have htr_p : 0 < transmitted fast slow fold delta (a s₀) cap s₀ := htr_pos
      have heq_b : |v / bareFn s₀| = (2 * delta * √(2 * s₀)) *
          (|v| / onBranch laps route.eta (transmitted fast slow fold) delta s₀) := by
        unfold bareFn bareFactor onBranch
        rw [abs_div, abs_div, abs_of_pos htr_p, abs_of_pos (by positivity : 0 < 2 * delta * √(2 * s₀))]
        dsimp only [delta, s₀, a, cap, biasAt]
        field_simp
      rw [heq_b]
      exact mul_le_mul hfactor_le (div_le_div_of_nonneg_right hv htr_pos.le) (by positivity) (by positivity)
    have hd_flat_div : |deriv (fun s => flatRem s / bareFn s) s₀| / √(2 * s₀) ≤
        2 * √(2 * route.eta) * (C_f * Real.exp (-(c_f / delta ^ 3)) /
          onBranch laps route.eta (transmitted fast slow fold) delta s₀) *
          (1 + |deriv (Real.log ∘ bareFn) s₀ / √(2 * s₀)|) := by
      have hdq := ((hflat_sm.self.differentiableAt (by simp)).hasDerivAt.div
        (hbare_sm.self.differentiableAt (by simp)).hasDerivAt hbare_ne).deriv
      have hdlog_b := ((hbare_sm.self.differentiableAt (by simp)).hasDerivAt.log hbare_ne).deriv
      have hrew_d : deriv (fun s => flatRem s / bareFn s) s₀ =
          deriv flatRem s₀ / bareFn s₀ - (flatRem s₀ / bareFn s₀) * deriv (Real.log ∘ bareFn) s₀ := by
        have h1 : deriv (fun s => flatRem s / bareFn s) s₀ =
            (deriv flatRem s₀ * bareFn s₀ - flatRem s₀ * deriv bareFn s₀) / bareFn s₀ ^ 2 := hdq
        have h2 : deriv (Real.log ∘ bareFn) s₀ = deriv bareFn s₀ / bareFn s₀ := hdlog_b
        rw [h1, h2]; field_simp
      rw [hrew_d]
      have hb0 := hquot_bd (flatRem s₀) (by simpa only [iteratedDeriv_zero] using hflat_bd 0 (by omega))
      have hb1 := hquot_bd (deriv flatRem s₀) (by simpa only [iteratedDeriv_one] using hflat_bd 1 (by omega))
      have htri : |deriv flatRem s₀ / bareFn s₀ - (flatRem s₀ / bareFn s₀) * deriv (Real.log ∘ bareFn) s₀| / √(2 * s₀) ≤
          |deriv flatRem s₀ / bareFn s₀| + |flatRem s₀ / bareFn s₀| * |deriv (Real.log ∘ bareFn) s₀ / √(2 * s₀)| := by
        have h1 : |deriv flatRem s₀ / bareFn s₀ - (flatRem s₀ / bareFn s₀) * deriv (Real.log ∘ bareFn) s₀| ≤
            |deriv flatRem s₀ / bareFn s₀| + |flatRem s₀ / bareFn s₀| * |deriv (Real.log ∘ bareFn) s₀| :=
          (abs_sub _ _).trans (add_le_add le_rfl (le_of_eq (abs_mul _ _)))
        have h2 := div_le_div_of_nonneg_right h1 hsq_pos.le
        rw [add_div, mul_div_assoc] at h2
        have h3 : |deriv flatRem s₀ / bareFn s₀| / √(2 * s₀) ≤ |deriv flatRem s₀ / bareFn s₀| :=
          div_le_self (abs_nonneg _) hsq_ge1
        have h4 : |deriv (Real.log ∘ bareFn) s₀| / √(2 * s₀) = |deriv (Real.log ∘ bareFn) s₀ / √(2 * s₀)| := by
          rw [abs_div, abs_of_pos hsq_pos]
        rw [h4] at h2; linarith
      calc _ ≤ _ := htri
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hb0 (abs_nonneg (deriv (Real.log ∘ bareFn) s₀ / √(2 * s₀)))
            linarith
    have hd_D_bd : |deriv (fun s => D_exit (z s, a s)) s₀| / √(2 * s₀) ≤
        C_d * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
        (C_d * C_cr + C_d) * C_a * ((1 / delta) ^ (max N_d N_cr) * Real.exp (-(c_a / delta ^ 3))) := by
      have hd_D : deriv (fun s => D_exit (z s, a s)) s₀ =
          partialXY 1 0 D_exit (z s₀, a₀) * (-transmitted fast slow fold delta a₀ cap s₀ +
            partialXY 0 1 exitDatumFn (s₀, a₀) * deriv a s₀) +
          partialXY 0 1 D_exit (z s₀, a₀) * deriv a s₀ := by
        have hd := (hD_sm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
          ((hz_sm.self.differentiableAt (by simp)).hasDerivAt.prodMk (ha.1.self.differentiableAt (by simp)).hasDerivAt)
        have hsp : ((deriv z s₀, deriv a s₀) : Plane) = deriv z s₀ • (1, 0) + deriv a s₀ • (0, 1) := by
          ext <;> simp
        have hdz := (hcr.2.1.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
          ((hasDerivAt_id s₀).prodMk (ha.1.self.differentiableAt (by simp)).hasDerivAt)
        have hspz : ((1, deriv a s₀) : Plane) = (1, 0) + deriv a s₀ • (0, 1) := by ext <;> simp
        have hdz_eq : deriv z s₀ = -transmitted fast slow fold delta a₀ cap s₀ +
            partialXY 0 1 exitDatumFn (s₀, a₀) * deriv a s₀ := by
          have hdze : deriv z s₀ = fderiv ℝ exitDatumFn (s₀, a₀) (1, deriv a s₀) := hdz.deriv
          rw [hdze, hspz, map_add, map_smul, smul_eq_mul, mul_comm (deriv a s₀)]
          change partialXY 1 0 exitDatumFn (s₀, a₀) + partialXY 0 1 exitDatumFn (s₀, a₀) * deriv a s₀ = _
          rw [abs_partialXY_10_exitDatum shape control hst_n.self_of_nhds.self_of_nhds.box hin_n.self_of_nhds hcr.2.1]
        have hdDe : deriv (fun s => D_exit (z s, a s)) s₀ = fderiv ℝ D_exit (z s₀, a₀) (deriv z s₀, deriv a s₀) := hd.deriv
        rw [hdDe, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          mul_comm (deriv z s₀), mul_comm (deriv a s₀), hdz_eq]
        rfl
      have hD10 : |partialXY 1 0 D_exit (z s₀, a₀)| ≤ C_d := hD_pure 1 (by omega)
      have hD01 : |partialXY 0 1 D_exit (z s₀, a₀)| ≤ C_d * (1 / delta) ^ (max N_d N_cr) := by
        have h := hD_gen 0 1 (by omega)
        refine h.trans ?_
        rw [div_eq_mul_one_div, ← one_div_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div hdelta).mpr hd1) (le_max_left _ _)) hCd.le
      have hz01 : |partialXY 0 1 exitDatumFn (s₀, a₀)| ≤ C_cr * (1 / delta) ^ (max N_d N_cr) := by
        have h := (hcr.2.2.2.2.2.1 (partialList 0 1) (by rw [partialList_length])
          (by rw [partialList_length]; omega)).2.1
        rw [prodNorm_partialList, mul_one] at h
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div hdelta).mpr hd1) (le_max_right _ _)) hC_cr)
      have hda1 : |deriv a s₀| ≤ C_a * Real.exp (-(c_a / delta ^ 3)) := by
        rw [← iteratedDeriv_one]; exact ha.2 1 le_rfl (by omega)
      have h1 : |deriv (fun s => D_exit (z s, a s)) s₀| ≤
          C_d * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
          (C_d * C_cr + C_d) * C_a * ((1 / delta) ^ (max N_d N_cr) * Real.exp (-(c_a / delta ^ 3))) := by
        rw [hd_D]
        have htr_abs : |-transmitted fast slow fold delta a₀ cap s₀| =
            onBranch laps route.eta (transmitted fast slow fold) delta s₀ := by
          rw [abs_neg]; exact abs_of_pos htr_pos
        have htri : |partialXY 1 0 D_exit (z s₀, a₀) * (-transmitted fast slow fold delta a₀ cap s₀ +
            partialXY 0 1 exitDatumFn (s₀, a₀) * deriv a s₀) +
            partialXY 0 1 D_exit (z s₀, a₀) * deriv a s₀| ≤
            |partialXY 1 0 D_exit (z s₀, a₀)| * (|-transmitted fast slow fold delta a₀ cap s₀| +
              |partialXY 0 1 exitDatumFn (s₀, a₀)| * |deriv a s₀|) +
            |partialXY 0 1 D_exit (z s₀, a₀)| * |deriv a s₀| := by
          refine (abs_add_le ..).trans (add_le_add ?_ (le_of_eq (abs_mul _ _)))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_add_le ..).trans (add_le_add le_rfl (le_of_eq (abs_mul _ _)))) (abs_nonneg _)
        calc _ ≤ _ := htri
          _ ≤ C_d * (onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
                (C_cr * (1 / delta) ^ (max N_d N_cr)) * (C_a * Real.exp (-(c_a / delta ^ 3)))) +
              (C_d * (1 / delta) ^ (max N_d N_cr)) * (C_a * Real.exp (-(c_a / delta ^ 3))) := by
              rw [htr_abs]; gcongr
          _ = _ := by ring
      exact (div_le_self (abs_nonneg _) hsq_ge1).trans h1
    have hdh : deriv hFn s₀ = deriv (fun s => D_exit (z s, a s)) s₀ + deriv (fun s => flatRem s / bareFn s) s₀ :=
      ((SmoothAt.comp (g := D_exit) (f := fun s => (z s, a s)) hD_sm (hz_sm.prodMk ha.1)).self.differentiableAt (by simp)
        |>.hasDerivAt.add ((hflat_sm.mul (hbare_sm.inv hbare_ne)).self.differentiableAt (by simp)).hasDerivAt).deriv
    have hslope_p : 0 < route.returnSlope laps data := hslope_pos
    rw [Real.norm_eq_abs, ← sub_div]
    change |(deriv (Real.log ∘ route.rawGain laps delta) s₀ - deriv (Real.log ∘ bareFn) s₀) / √(2 * s₀)| ≤ _
    rw [hder_log, div_div, mul_comm (hFn s₀), ← div_div,
      hh_val, mul_one, abs_div, abs_of_pos hslope_p]
    refine div_le_div_of_nonneg_right ?_ hslope_pos.le
    rw [hdh, add_div]
    refine (abs_add_le ..).trans ?_
    have h2 : |deriv (fun s => flatRem s / bareFn s) s₀ / √(2 * s₀)| =
        |deriv (fun s => flatRem s / bareFn s) s₀| / √(2 * s₀) := by rw [abs_div, abs_of_pos hsq_pos]
    have h1 : |deriv (fun s => D_exit (z s, a s)) s₀ / √(2 * s₀)| =
        |deriv (fun s => D_exit (z s, a s)) s₀| / √(2 * s₀) := by rw [abs_div, abs_of_pos hsq_pos]
    rw [h1, h2]
    exact add_le_add hd_D_bd hd_flat_div
  have hslope_lim : Tendsto (fun data : Plane =>
      deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)) escaping (𝓝 (-1)) := by
    have h := hcorr_zero.add hlog_bare
    rw [zero_add] at h
    exact h.congr fun data => sub_add_cancel _ _
  refine ⟨hslope_lim.congr' ?_, hslope_lim⟩
  filter_upwards [built.rawGain_smooth shape control units, built.rawGain_pos shape control units,
    built.scale.recedes.eventually_gt_atTop 0] with data hsm hpos hs
  exact (actionDeriv_eq hs ((Real.differentiableAt_log hpos.ne').comp data.2
    (hsm.2.1.self.differentiableAt (by simp)))).symm

theorem gain_higher :
    ∃ small > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ,
      ∀ᶠ data in escaping, ∀ k ≤ 2,
        |logOp^[k] (route.rawGain laps data.1) data.2| ≤
          C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) +
          C * Real.exp (-(c / data.1 ^ 3)) := by
  obtain ⟨small, hsmall, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_d, hCd, C_f, hCf, c_f, hcf, N_d, hdecomp_ev⟩ := built.exit_gain_decomp shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  let C_z : ℝ := 1 + 10 * C_cr
  let N_t : ℕ := N_d + 3 * N_cr + 5
  let N_f : ℕ := 4
  let C_tr : ℝ := 400 * C_cr * C_d * C_z ^ 2
  let C_fin : ℝ := max (max (8 * (route.eta / 4) ^ 2 * C_tr) (2 * (route.eta / 4) ^ 2 * C_f)) 1
  have hC_fin : 0 < C_fin := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hs_ge1 : ∀ᶠ data : Plane in escaping, 1 ≤ data.2 :=
    built.scale.recedes.eventually_ge_atTop 1
  have hs_lt : ∀ᶠ data : Plane in escaping, data.2 < route.eta / (4 * data.1 ^ 2) := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < route.eta / 4)))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (by positivity : 0 < 4 * data.1 ^ 2)]; linarith
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have ht : Tendsto (fun data : Plane => C_a * Real.exp (-(c_a / data.1 ^ 3))) escaping (𝓝 0) := by
      have h := (built.exp_flat_inv_mul_exp 0 hc_a).const_mul C_a
      simpa only [pow_zero, one_mul, mul_zero] using h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  have hC_f_abs : ∀ᶠ data : Plane in escaping, (1 / data.1) ^ N_f * Real.exp (-(c_f / data.1 ^ 3)) ≤
      Real.exp (-(c_f / 2 / data.1 ^ 3)) := by
    have h := (built.exp_flat_inv_mul_exp N_f (half_pos hcf)).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [built.scale.positive, h] with data hd hle
    have heq : Real.exp (-(c_f / data.1 ^ 3)) =
        Real.exp (-(c_f / 2 / data.1 ^ 3)) * Real.exp (-(c_f / 2 / data.1 ^ 3)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    calc (1 / data.1) ^ N_f * (Real.exp (-(c_f / 2 / data.1 ^ 3)) * Real.exp (-(c_f / 2 / data.1 ^ 3)))
        = ((1 / data.1) ^ N_f * Real.exp (-(c_f / 2 / data.1 ^ 3))) * Real.exp (-(c_f / 2 / data.1 ^ 3)) := by ring
      _ ≤ 1 * Real.exp (-(c_f / 2 / data.1 ^ 3)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = _ := one_mul _
  refine ⟨small, hsmall, C_fin, hC_fin, c_f / 2, half_pos hcf, N_t, ?_⟩
  filter_upwards [hcr_ev, hdecomp_ev, ha_ev, built.scale.positive, hd_le1, hs_ge1, hs_lt, hCa_exp, hC_f_abs]
    with data hcr hdec ha hdelta hd1 hs1 hslt hEa1 hFabs
  obtain ⟨D_exit, flatRem, hD_sm, hflat_sm, hrep, _, hD_gen, hflat_bd⟩ := hdec
  let delta := data.1
  let s₀ := data.2
  let a : ℝ → ℝ := biasAt laps delta
  let a₀ : ℝ := a s₀
  let cap : ℝ := route.eta / delta ^ 2
  let R : ℝ := 1 / delta
  have hR1 : 1 ≤ R := (one_le_div hdelta).mpr hd1
  let z : ℝ → ℝ := fun s => exitDatum fast slow fold delta (a s) cap s
  have hz_sm : SmoothAt z s₀ :=
    SmoothAt.comp (g := fun q : Plane => exitDatum fast slow fold delta q.2 cap q.1)
      (f := fun s => (s, a s)) hcr.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have htr_sm : SmoothAt (fun s => transmitted fast slow fold delta (a s) cap s) s₀ :=
    SmoothAt.comp (g := fun q : Plane => transmitted fast slow fold delta q.2 cap q.1)
      (f := fun s => (s, a s)) hcr.2.2.1 ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hD_comp_sm : SmoothAt (fun s => D_exit (z s, a s)) s₀ :=
    SmoothAt.comp (g := D_exit) (f := fun s => (z s, a s)) hD_sm (hz_sm.prodMk ha.1)
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  have hz_d (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) : |iteratedDeriv j z s₀| ≤ C_z * R ^ N_cr := by
    have h := iteratedDeriv_comp_pair_pos_le2 (f := fun s => s) (g := a) hcr.2.1
      (SmoothAt.of_contDiff contDiff_id) ha.1
      (by positivity : 0 ≤ C_cr * R ^ N_cr) (le_refl (1 : ℝ))
      (fun i l hil1 hil2 => by
        have hb := (hcr.2.2.2.2.2.1 (partialList i l) (by rw [partialList_length]; omega)
          (by rw [partialList_length]; omega)).2.1
        rwa [prodNorm_partialList, mul_one] at hb)
      (fun r hr1 hr2 => ⟨by
        match r with
        | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
        | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]; norm_num,
        (ha.2 r hr1 (by omega)).trans hEa1⟩) hj1 hj2
    calc _ ≤ 10 * (C_cr * R ^ N_cr) * 1 ^ 2 := h
      _ ≤ C_z * R ^ N_cr := by unfold C_z; nlinarith [pow_pos (show 0 < R by positivity) N_cr]
  have hY_ge1 : 1 ≤ C_z * R ^ N_cr := by unfold C_z; nlinarith [one_le_pow₀ hR1 (n := N_cr)]
  have htr_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s => transmitted fast slow fold delta (a s) cap s) s₀| ≤
        10 * C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀)) := by
    have h := iteratedDeriv_comp_pair_le2 (f := fun s => s) (g := a) hcr.2.2.1
      (SmoothAt.of_contDiff contDiff_id) ha.1
      (by positivity : 0 ≤ C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀))) (le_refl (1 : ℝ))
      (fun i l hil => by
        have hb := hcr.2.2.2.2.2.2.2.1 (partialList i l) (by rw [partialList_length]; omega)
        rwa [prodNorm_partialList, mul_one] at hb)
      (fun r hr1 hr2 => ⟨by
        match r with
        | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
        | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]; norm_num,
        (ha.2 r hr1 (by omega)).trans hEa1⟩) hj
    calc _ ≤ 10 * (C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀))) * 1 ^ 2 := h
      _ = 10 * C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀)) := by ring
  have hD_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s => D_exit (z s, a s)) s₀| ≤ 10 * C_d * C_z ^ 2 * R ^ (N_d + 2 * N_cr) := by
    have h := iteratedDeriv_comp_pair_le2 (f := z) (g := a) hD_sm hz_sm ha.1
      (by positivity : 0 ≤ C_d * R ^ N_d) hY_ge1
      (fun i l hil => by
        have hb := hD_gen i l hil
        have hrew : C_d / delta ^ N_d = C_d * R ^ N_d := by unfold R; rw [one_div_pow, div_eq_mul_one_div]
        rwa [hrew] at hb)
      (fun r hr1 hr2 => ⟨hz_d r hr1 hr2, ((ha.2 r hr1 (by omega)).trans hEa1).trans hY_ge1⟩) hj
    calc _ ≤ 10 * (C_d * R ^ N_d) * (C_z * R ^ N_cr) ^ 2 := h
      _ = 10 * C_d * C_z ^ 2 * R ^ (N_d + 2 * N_cr) := by rw [mul_pow, ← pow_mul, pow_add, mul_comm N_cr 2]; ring
  have hbare_D_sm : SmoothAt (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) s₀ := by
    have heq : (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) =
        fun s => delta⁻¹ * ((2 * √(2 * s))⁻¹ * (transmitted fast slow fold delta (a s) cap s * D_exit (z s, a s))) := by
      funext s; unfold bareFactor; ring
    rw [heq]
    exact (SmoothAt.const _ s₀).mul (hinv_sm.mul (htr_sm.mul hD_comp_sm))
  have hbare_D_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) s₀| ≤
        4 * C_tr * R ^ (N_d + 3 * N_cr + 1) * Real.exp (-(small / 2 * depthPower s₀)) := by
    have heq : (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) =
        fun s => delta⁻¹ * ((2 * √(2 * s))⁻¹ * (transmitted fast slow fold delta (a s) cap s * D_exit (z s, a s))) := by
      funext s; unfold bareFactor; ring
    have hm1 (r : ℕ) (hr : r ≤ 2) :
        |iteratedDeriv r (fun s => transmitted fast slow fold delta (a s) cap s * D_exit (z s, a s)) s₀| ≤
          4 * (10 * C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀))) *
            (10 * C_d * C_z ^ 2 * R ^ (N_d + 2 * N_cr)) :=
      iteratedDeriv_mul_le2 htr_sm hD_comp_sm (by positivity) (by positivity) htr_bd hD_bd hr
    have hm2 := iteratedDeriv_mul_le2 hinv_sm (htr_sm.mul hD_comp_sm) zero_le_one (by positivity) hinv_bd hm1 hj
    rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hdelta)]
    have hpow : delta⁻¹ * R ^ N_cr * R ^ (N_d + 2 * N_cr) = R ^ (N_d + 3 * N_cr + 1) := by
      have hd_inv : delta⁻¹ = R := by unfold R; rw [one_div]
      rw [hd_inv, ← pow_succ', ← pow_add]; congr 1; omega
    calc delta⁻¹ * |iteratedDeriv j (fun s => (2 * √(2 * s))⁻¹ *
            (transmitted fast slow fold delta (a s) cap s * D_exit (z s, a s))) s₀|
        ≤ delta⁻¹ * (4 * 1 * (4 * (10 * C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀))) *
            (10 * C_d * C_z ^ 2 * R ^ (N_d + 2 * N_cr)))) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = 1600 * C_cr * C_d * C_z ^ 2 * (delta⁻¹ * R ^ N_cr * R ^ (N_d + 2 * N_cr)) *
            Real.exp (-(small / 2 * depthPower s₀)) := by ring
      _ = 1600 * C_cr * C_d * C_z ^ 2 * R ^ (N_d + 3 * N_cr + 1) *
            Real.exp (-(small / 2 * depthPower s₀)) := by rw [hpow]
      _ ≤ 4 * C_tr * R ^ (N_d + 3 * N_cr + 1) * Real.exp (-(small / 2 * depthPower s₀)) := by
            -- Note: 1600 = 20 * 80, tighten C_tr below if needed
            unfold C_tr; linarith
  have hs2_le : s₀ ^ 2 ≤ (route.eta / 4) ^ 2 * R ^ 4 := by
    have hsq : s₀ ≤ (route.eta / 4) * R ^ 2 := by
      calc s₀ ≤ route.eta / (4 * delta ^ 2) := hslt.le
        _ = (route.eta / 4) * R ^ 2 := by unfold R; have := hdelta.ne'; field_simp
    calc s₀ ^ 2 ≤ ((route.eta / 4) * R ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hsq 2
      _ = (route.eta / 4) ^ 2 * R ^ 4 := by rw [mul_pow, ← pow_mul]
  intro k hk
  rw [(logOp_iter_congr hrep k).eq_of_nhds]
  have hsum_log : logOp^[k] (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s) + flatRem s) s₀ =
      logOp^[k] (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) s₀ +
      logOp^[k] flatRem s₀ := by
    have hadd_f : ∀ (f g : ℝ → ℝ) (t : ℝ), SmoothAt f t → SmoothAt g t →
        logOp (fun s => f s + g s) t = logOp f t + logOp g t := fun _ _ _ hf hg => logOp_add hf hg
    match k with
    | 0 => rfl
    | 1 => exact hadd_f _ _ _ hbare_D_sm hflat_sm
    | 2 =>
      have heq : logOp (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s) + flatRem s) =ᶠ[𝓝 s₀]
          fun s => logOp (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) s + logOp flatRem s :=
        (hbare_D_sm.eventually.and hflat_sm.eventually).mono fun _ ⟨h1, h2⟩ => hadd_f _ _ _ h1 h2
      change logOp (logOp _) s₀ = logOp (logOp _) s₀ + logOp (logOp _) s₀
      rw [(logOp_congr heq).eq_of_nhds]
      exact logOp_add hbare_D_sm.logOp hflat_sm.logOp
    | _ + 3 => omega
  rw [hsum_log]
  have hb1 := logOp_bound_of_iteratedDeriv hbare_D_sm hs1 hbare_D_bd hk
  have hb2 := logOp_bound_of_iteratedDeriv hflat_sm hs1 hflat_bd hk
  have h1 : |logOp^[k] (fun s => bareFactor fast slow fold delta (a s) cap s * D_exit (z s, a s)) s₀| ≤
      C_fin * R ^ N_t * Real.exp (-(small / 2 * depthPower s₀)) := by
    have hpow : R ^ 4 * R ^ (N_d + 3 * N_cr + 1) = R ^ N_t := by
      unfold N_t; rw [← pow_add]; congr 1; omega
    calc _ ≤ 2 * ((route.eta / 4) ^ 2 * R ^ 4) *
              (4 * C_tr * R ^ (N_d + 3 * N_cr + 1) * Real.exp (-(small / 2 * depthPower s₀))) :=
            hb1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_le (by norm_num)) (by positivity))
      _ = (8 * (route.eta / 4) ^ 2 * C_tr) * R ^ N_t * Real.exp (-(small / 2 * depthPower s₀)) := by
            rw [← hpow]; ring
      _ ≤ C_fin * R ^ N_t * Real.exp (-(small / 2 * depthPower s₀)) := by
            have hle : 8 * (route.eta / 4) ^ 2 * C_tr ≤ C_fin :=
              (le_max_left _ _).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le
  have h2 : |logOp^[k] flatRem s₀| ≤ C_fin * Real.exp (-(c_f / 2 / delta ^ 3)) := by
    calc _ ≤ 2 * ((route.eta / 4) ^ 2 * R ^ 4) * (C_f * Real.exp (-(c_f / delta ^ 3))) :=
            hb2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_le (by norm_num)) (by positivity))
      _ = (2 * (route.eta / 4) ^ 2 * C_f) * (R ^ N_f * Real.exp (-(c_f / delta ^ 3))) := by unfold N_f; ring
      _ ≤ (2 * (route.eta / 4) ^ 2 * C_f) * Real.exp (-(c_f / 2 / delta ^ 3)) :=
            mul_le_mul_of_nonneg_left hFabs (by positivity)
      _ ≤ C_fin * Real.exp (-(c_f / 2 / delta ^ 3)) := by
            have hle : 2 * (route.eta / 4) ^ 2 * C_f ≤ C_fin :=
              (le_max_right _ _).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  exact (abs_add_le ..).trans (add_le_add h1 h2)

theorem gain_superpoly (M : ℕ) :
    ∃ L > 0, ∀ᶠ data in escaping,
      L * Real.log (1 / data.1) ≤ depthPower data.2 →
      ∀ k ≤ 2, |logOp^[k] (route.rawGain laps data.1) data.2| ≤ data.1 ^ M := by
  obtain ⟨small, hsmall, C, hC, c, hc, N, hgain⟩ := built.gain_higher shape control units
  let L : ℝ := 2 * (N + M + 1 : ℝ) / small
  have hL : 0 < L := by unfold L; positivity
  have hsmall_d : ∀ᶠ data : Plane in escaping, 2 * C * data.1 ≤ 1 := by
    have ht : Tendsto (fun data : Plane => 2 * C * data.1) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := 2 * C)).mul built.scale.small
      rwa [mul_zero] at h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  have hexp_d : ∀ᶠ data : Plane in escaping,
      Real.exp (-(c / data.1 ^ 3)) ≤ data.1 ^ (M + 1) := by
    have h := (Central.exp_flat hc (M + 1)).comp built.scale.cube
    filter_upwards [h.eventually (Iic_mem_nhds zero_lt_one), built.scale.positive,
      (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))] with data hle hd hd1
    have hp : data.1 ^ (3 * (M + 1)) ≤ data.1 ^ (M + 1) :=
      pow_le_pow_of_le_one hd.le hd1 (by omega)
    have h1 : Real.exp (-(c / data.1 ^ 3)) ≤ (data.1 ^ 3) ^ (M + 1) := by
      exact (div_le_one (pow_pos (pow_pos hd 3) _)).mp hle
    exact h1.trans (by rwa [← pow_mul])
  refine ⟨L, hL, ?_⟩
  filter_upwards [hgain, built.scale.positive, hsmall_d, hexp_d] with data hg hd hcd hxd hdp k hk
  have h1 : Real.exp (-(small / 2 * depthPower data.2)) ≤ data.1 ^ (N + M + 1) := by
    have harg : -(small / 2 * depthPower data.2) ≤ ((N + M + 1 : ℕ) : ℝ) * Real.log data.1 := by
      have hmul : (N + M + 1 : ℝ) * Real.log (1 / data.1) ≤ small / 2 * depthPower data.2 := by
        have := mul_le_mul_of_nonneg_left hdp (half_pos hsmall).le
        have heq : small / 2 * L = (N + M + 1 : ℝ) := by unfold L; field_simp
        rwa [← mul_assoc, heq] at this
      rw [one_div, Real.log_inv] at hmul
      push_cast; linarith
    calc Real.exp (-(small / 2 * depthPower data.2))
        ≤ Real.exp (((N + M + 1 : ℕ) : ℝ) * Real.log data.1) := Real.exp_le_exp.mpr harg
      _ = data.1 ^ (N + M + 1) := by rw [Real.exp_nat_mul, Real.exp_log hd]
  have hterm1 : C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) ≤ C * data.1 ^ (M + 1) := by
    calc _ ≤ C * (1 / data.1) ^ N * data.1 ^ (N + M + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * data.1 ^ (M + 1) := by
        rw [one_div_pow, show N + M + 1 = N + (M + 1) by omega, pow_add]; field_simp
  have hterm2 : C * Real.exp (-(c / data.1 ^ 3)) ≤ C * data.1 ^ (M + 1) :=
    mul_le_mul_of_nonneg_left hxd hC.le
  calc |logOp^[k] (route.rawGain laps data.1) data.2|
      ≤ C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) + C * Real.exp (-(c / data.1 ^ 3)) :=
        hg k hk
    _ ≤ C * data.1 ^ (M + 1) + C * data.1 ^ (M + 1) := add_le_add hterm1 hterm2
    _ = (2 * C * data.1) * data.1 ^ M := by rw [pow_succ]; ring
    _ ≤ 1 * data.1 ^ M := mul_le_mul_of_nonneg_right hcd (pow_pos hd M).le
    _ = data.1 ^ M := one_mul _

theorem slope_decomp_higher :
    ∀ᶠ data in escaping,
      (∀ᶠ s in 𝓝 data.2,
        route.periodHalfSlope laps data.1 s =
          route.rawGain laps data.1 s - route.approachAvg laps data.1 s) ∧
      (∀ k ≤ 2,
        logOp^[k] (route.periodHalfSlope laps data.1) data.2 =
          logOp^[k] (route.rawGain laps data.1) data.2 -
          logOp^[k] (route.approachAvg laps data.1) data.2) := by
  obtain ⟨_, _, _, _, hfr_ev⟩ := built.flat_entrance_freeze shape control units
  filter_upwards [escape_near (built.period_split shape control),
    built.rawGain_smooth shape control units, hfr_ev,
    escape_near (built.projection shape control units),
    built.scale.positive, built.scale.recedes.eventually_gt_atTop 0]
    with data hsplit hsm hfr hproj hd hs
  have heq : route.periodHalfSlope laps data.1 =ᶠ[𝓝 data.2]
      fun s => route.rawGain laps data.1 s - route.approachAvg laps data.1 s := by
    have hp_ev := hproj.mono fun _ h => h.derivative.2.2
    have hsp_ev : ∀ᶠ s in 𝓝 data.2, (fun t => data.1 ^ 3 * route.periodAt laps data.1 t) =ᶠ[𝓝 s]
        fun t => onBranch laps route.eta (entranceCost fast slow fold) data.1 t +
          route.remaining laps data.1 t := hsplit.eventually_nhds
    filter_upwards [hsp_ev, hsm.1.eventually, hfr.1.eventually, hp_ev,
      isOpen_Ioi.mem_nhds hs] with s hsp' hrem_s hent_s hper_s hs_pos
    have hd_eq : data.1 ^ 3 * deriv (route.periodAt laps data.1) s =
        deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) s +
        deriv (route.remaining laps data.1) s := by
      have h1 := ((hper_s.differentiableAt (by simp)).hasDerivAt.const_mul (data.1 ^ 3)).deriv
      rw [← h1, hsp'.deriv_eq]
      exact ((hent_s.self.differentiableAt (by simp)).hasDerivAt.add
        (hrem_s.self.differentiableAt (by simp)).hasDerivAt).deriv
    unfold Route.periodHalfSlope Route.rawGain Route.approachAvg
    have hdne : data.1 ≠ 0 := hd.ne'
    have hs_pos' : 0 < s := hs_pos
    have hsq : √(2 * s) ≠ 0 := (Real.sqrt_pos_of_pos (by linarith)).ne'
    have : deriv (route.periodAt laps data.1) s =
        (deriv (route.remaining laps data.1) s +
          deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) s) / data.1 ^ 3 := by
      field_simp; linarith
    rw [this]; field_simp; ring
  refine ⟨heq, fun k hk => ?_⟩
  rw [(logOp_iter_congr heq k).eq_of_nhds]
  exact logOp_iter_sub hsm.2.1 hfr.2.2.1 hk

end Assembled
end LongestPeriod.Passage

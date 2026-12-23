module

public import Canard.EvenLift
public import Canard.ClosingHigher
public import Canard.Marker
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

/-! ### Part 1: Finite-order Taylor division, `logOp` rules, and compact `C^2` bounds -/

namespace LongestPeriod.Higher

theorem contDiff_div_pow_nat {f : ℝ → ℝ} {n m : ℕ}
    (hf : ContDiff ℝ ((n + m : ℕ) : WithTop ℕ∞) f)
    (hzero : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (n : WithTop ℕ∞) g ∧ (∀ x, f x = x ^ m * g x) ∧
      g 0 = iteratedDeriv m f 0 / (m.factorial : ℝ) := by
  obtain ⟨g, hg, hfac, hg0⟩ := contDiff_dslope_iter_zero (K := n + m) (Nat.le_add_left m n) hf hzero
  refine ⟨g, ?_, hfac, hg0⟩
  rwa [Nat.add_sub_cancel] at hg

theorem contDiffAt_deriv_nat {f : ℝ → ℝ} {s : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f s) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) s := by
  have hf' : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f s := by rwa [← Nat.cast_succ]
  exact hf'.derivWithin (by simp)

theorem contDiffAt_logOp_nat {f : ℝ → ℝ} {s : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f s) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (logOp f) s :=
  contDiffAt_id.mul (contDiffAt_deriv_nat hf)

theorem logOp_add_cd {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 1 f s) (hg : ContDiffAt ℝ 1 g s) :
    logOp (fun t => f t + g t) s = logOp f s + logOp g s := by
  unfold logOp
  have h := ((hf.differentiableAt one_ne_zero).hasDerivAt.add
    (hg.differentiableAt one_ne_zero).hasDerivAt).deriv
  change s * deriv (f + g) s = _; rw [h]; ring

theorem logOp_sub_cd {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 1 f s) (hg : ContDiffAt ℝ 1 g s) :
    logOp (fun t => f t - g t) s = logOp f s - logOp g s := by
  unfold logOp
  have h := ((hf.differentiableAt one_ne_zero).hasDerivAt.sub
    (hg.differentiableAt one_ne_zero).hasDerivAt).deriv
  change s * deriv (f - g) s = _; rw [h]; ring

theorem logOp_const_mul_cd (c : ℝ) {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 1 f s) :
    logOp (fun t => c * f t) s = c * logOp f s := by
  unfold logOp
  have h := ((hf.differentiableAt one_ne_zero).hasDerivAt.const_mul c).deriv
  rw [h]; ring

theorem logOp_mul_cd {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 1 f s) (hg : ContDiffAt ℝ 1 g s) :
    logOp (fun t => f t * g t) s = logOp f s * g s + f s * logOp g s := by
  unfold logOp
  have h := ((hf.differentiableAt one_ne_zero).hasDerivAt.mul
    (hg.differentiableAt one_ne_zero).hasDerivAt).deriv
  change s * deriv (f * g) s = _; rw [h]; ring

theorem logOp_iter_add_cd {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) {k : ℕ} (hk : k ≤ 2) :
    logOp^[k] (fun t => f t + g t) s = logOp^[k] f s + logOp^[k] g s := by
  match k with
  | 0 => rfl
  | 1 => exact logOp_add_cd (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  | 2 =>
    have hf1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 f t :=
      (hf.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have hg1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 g t :=
      (hg.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have heq : logOp (fun t => f t + g t) =ᶠ[𝓝 s] fun t => logOp f t + logOp g t :=
      (hf1.and hg1).mono fun _ ⟨h1, h2⟩ => logOp_add_cd h1 h2
    change logOp (logOp (fun t => f t + g t)) s = logOp (logOp f) s + logOp (logOp g) s
    rw [(logOp_congr heq).eq_of_nhds]
    exact logOp_add_cd (contDiffAt_logOp_nat (n := 1) hf) (contDiffAt_logOp_nat (n := 1) hg)
  | _ + 3 => omega

theorem logOp_iter_sub_cd {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) {k : ℕ} (hk : k ≤ 2) :
    logOp^[k] (fun t => f t - g t) s = logOp^[k] f s - logOp^[k] g s := by
  match k with
  | 0 => rfl
  | 1 => exact logOp_sub_cd (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  | 2 =>
    have hf1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 f t :=
      (hf.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have hg1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 g t :=
      (hg.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have heq : logOp (fun t => f t - g t) =ᶠ[𝓝 s] fun t => logOp f t - logOp g t :=
      (hf1.and hg1).mono fun _ ⟨h1, h2⟩ => logOp_sub_cd h1 h2
    change logOp (logOp (fun t => f t - g t)) s = logOp (logOp f) s - logOp (logOp g) s
    rw [(logOp_congr heq).eq_of_nhds]
    exact logOp_sub_cd (contDiffAt_logOp_nat (n := 1) hf) (contDiffAt_logOp_nat (n := 1) hg)
  | _ + 3 => omega

theorem logOp_iter_const_mul_cd (c : ℝ) {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) {k : ℕ} (hk : k ≤ 2) :
    logOp^[k] (fun t => c * f t) s = c * logOp^[k] f s := by
  match k with
  | 0 => rfl
  | 1 => exact logOp_const_mul_cd c (hf.of_le (by norm_num))
  | 2 =>
    have hf1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 f t :=
      (hf.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have heq : logOp (fun t => c * f t) =ᶠ[𝓝 s] fun t => c * logOp f t :=
      hf1.mono fun _ h => logOp_const_mul_cd c h
    change logOp (logOp (fun t => c * f t)) s = c * logOp (logOp f) s
    rw [(logOp_congr heq).eq_of_nhds]
    exact logOp_const_mul_cd c (contDiffAt_logOp_nat (n := 1) hf)
  | _ + 3 => omega

theorem logOp_iter_mul_le2_cd {f g : ℝ → ℝ} {s A B : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_bd : ∀ j ≤ 2, |logOp^[j] f s| ≤ A)
    (hg_bd : ∀ j ≤ 2, |logOp^[j] g s| ≤ B)
    {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun t => f t * g t) s| ≤ 4 * A * B := by
  match k with
  | 0 =>
    change |f s * g s| ≤ _
    rw [abs_mul]
    have h0 := mul_le_mul (hf_bd 0 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA
    simp only [logOp_zero] at h0
    linarith [mul_nonneg hA hB]
  | 1 =>
    rw [logOp_one]
    change |logOp (fun t => f t * g t) s| ≤ _
    rw [logOp_mul_cd (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
    have h1 := mul_le_mul (hf_bd 1 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA
    have h2 := mul_le_mul (hf_bd 0 (by omega)) (hg_bd 1 (by omega)) (abs_nonneg _) hA
    simp only [logOp_zero, logOp_one] at h1 h2
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    have h1' : |logOp f s| * |g s| ≤ A * B := by simpa only [logOp, abs_mul] using h1
    have h2' : |f s| * |logOp g s| ≤ A * B := by simpa only [logOp, abs_mul] using h2
    linarith [mul_nonneg hA hB]
  | 2 =>
    have hf1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 f t :=
      (hf.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have hg1 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 g t :=
      (hg.eventually (by norm_num)).mono fun _ h => h.of_le (by norm_num)
    have heq : logOp (fun t => f t * g t) =ᶠ[𝓝 s]
        fun t => logOp f t * g t + f t * logOp g t :=
      (hf1.and hg1).mono fun _ ⟨h1, h2⟩ => logOp_mul_cd h1 h2
    have hlf1 : ContDiffAt ℝ 1 (logOp f) s := contDiffAt_logOp_nat (n := 1) hf
    have hlg1 : ContDiffAt ℝ 1 (logOp g) s := contDiffAt_logOp_nat (n := 1) hg
    have hf1' : ContDiffAt ℝ 1 f s := hf.of_le (by norm_num)
    have hg1' : ContDiffAt ℝ 1 g s := hg.of_le (by norm_num)
    change |logOp (logOp (fun t => f t * g t)) s| ≤ _
    rw [(logOp_congr heq).eq_of_nhds, logOp_add_cd (hlf1.mul hg1') (hf1'.mul hlg1),
      logOp_mul_cd hlf1 hg1', logOp_mul_cd hf1' hlg1]
    have h0 := mul_le_mul (hf_bd 2 (by omega)) (hg_bd 0 (by omega)) (abs_nonneg _) hA
    have h1 := mul_le_mul (hf_bd 1 (by omega)) (hg_bd 1 (by omega)) (abs_nonneg _) hA
    have h2 := mul_le_mul (hf_bd 0 (by omega)) (hg_bd 2 (by omega)) (abs_nonneg _) hA
    simp only [logOp_zero, logOp_one] at h0 h1 h2
    have h1' : |logOp f s| * |logOp g s| ≤ A * B := by simpa only [logOp, abs_mul] using h1
    change |logOp^[2] f s * g s + logOp f s * logOp g s +
      (logOp f s * logOp g s + f s * logOp^[2] g s)| ≤ _
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (abs_add_le ..) (abs_add_le ..)).trans ?_
    simp only [abs_mul]
    linarith

theorem logOp_iter_pow (c : ℝ) (m k : ℕ) (s : ℝ) :
    logOp^[k] (fun t => c * t ^ m) s = (m : ℝ) ^ k * (c * s ^ m) := by
  induction k generalizing c s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have heq : logOp (fun t => c * t ^ m) = fun t => ((m : ℝ) * c) * t ^ m := by
      funext t
      unfold logOp
      have hd : HasDerivAt (fun x : ℝ => c * x ^ m) (c * ((m : ℝ) * t ^ (m - 1))) t :=
        (hasDerivAt_pow m t).const_mul c
      rw [hd.deriv]
      cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [heq, ih]; ring

theorem logOp_comp_mul_const (c : ℝ) {f : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (c * s)) :
    logOp (fun t => f (c * t)) s = logOp f (c * s) := by
  unfold logOp
  have hd : HasDerivAt (fun t => f (c * t)) (deriv f (c * s) * c) s :=
    (hf.hasDerivAt.comp s ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)
  rw [hd.deriv]; ring

theorem logOp_iter_comp_mul_const (c : ℝ) {f : ℝ → ℝ} {s : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k : WithTop ℕ∞) f (c * s)) :
    logOp^[k] (fun t => f (c * t)) s = logOp^[k] f (c * s) := by
  induction k generalizing f s with
  | zero => rfl
  | succ k ih =>
    have hf_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f (c * t) :=
      ((continuousAt_const.mul continuousAt_id).tendsto.eventually
        (hf.eventually (by simp))).mono fun t ht =>
        (ht.of_le (Nat.cast_le.mpr (by omega : 1 ≤ k + 1))).differentiableAt one_ne_zero
    have heq : logOp (fun t => f (c * t)) =ᶠ[𝓝 s] fun t => logOp f (c * t) :=
      hf_ev.mono fun t ht => logOp_comp_mul_const c ht
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      (logOp_iter_congr heq k).eq_of_nhds]
    exact ih (contDiffAt_logOp_nat hf)

theorem logOp_two_cd {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    logOp^[2] f s = s * deriv f s + s ^ 2 * iteratedDeriv 2 f s := by
  change s * deriv (fun t => t * deriv f t) s = _
  have hd2 : DifferentiableAt ℝ (deriv f) s :=
    (contDiffAt_deriv_nat (n := 1) hf).differentiableAt one_ne_zero
  have h := ((hasDerivAt_id' s).fun_mul hd2.hasDerivAt).deriv
  rw [h, iteratedDeriv_succ, iteratedDeriv_one]
  ring

theorem logOp_bound_of_iteratedDeriv_cd {f : ℝ → ℝ} {s M : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hs0 : 0 ≤ s)
    (hM : ∀ j ≤ 2, |iteratedDeriv j f s| ≤ M) {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] f s| ≤ (1 + s) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  match k with
  | 0 =>
    rw [logOp_zero]
    have h0 := hM 0 (by omega); simp only [iteratedDeriv_zero] at h0
    have h1 : 1 ≤ (1 + s) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr h1)]
  | 1 =>
    rw [logOp_one, abs_mul, abs_of_nonneg hs0]
    have h1 := hM 1 (by omega); rw [iteratedDeriv_one] at h1
    have hs_le : s ≤ (1 + s) ^ 2 := by nlinarith
    calc s * |deriv f s| ≤ s * M := mul_le_mul_of_nonneg_left h1 hs0
      _ ≤ (1 + s) ^ 2 * M := mul_le_mul_of_nonneg_right hs_le hM0
  | 2 =>
    rw [logOp_two_cd hf]
    have h1 := hM 1 (by omega); rw [iteratedDeriv_one] at h1
    have h2 := hM 2 (by omega)
    calc |s * deriv f s + s ^ 2 * iteratedDeriv 2 f s|
        ≤ |s * deriv f s| + |s ^ 2 * iteratedDeriv 2 f s| := abs_add_le ..
      _ = s * |deriv f s| + s ^ 2 * |iteratedDeriv 2 f s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg s)]
      _ ≤ s * M + s ^ 2 * M := add_le_add
          (mul_le_mul_of_nonneg_left h1 hs0) (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))
      _ ≤ (1 + s) ^ 2 * M := by nlinarith [hM0, hs0]

theorem logOp_iter_pow_abs_le {c : ℝ} {m k : ℕ} {d : ℝ} (hd : 0 ≤ d) (hk : k ≤ 2) :
    |logOp^[k] (fun t => c * t ^ m) d| ≤ ((m : ℝ) ^ 2 + 1) * (|c| * d ^ m) := by
  rw [logOp_iter_pow, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ k),
    abs_of_nonneg (pow_nonneg hd m)]
  have hmk : (m : ℝ) ^ k ≤ (m : ℝ) ^ 2 + 1 := by
    match k with
    | 0 => simp
    | 1 => simp; nlinarith [sq_nonneg ((m : ℝ) - 1)]
    | 2 => linarith
  exact mul_le_mul_of_nonneg_right hmk (mul_nonneg (abs_nonneg c) (pow_nonneg hd m))

theorem logOp_iter_bound_of_pow_mul_cd {c : ℝ} {m : ℕ} {g : ℝ → ℝ} {d M : ℝ}
    (hd : 0 ≤ d) (hg : ContDiffAt ℝ 2 g d) (hM : 0 ≤ M)
    (hgb : ∀ j ≤ 2, |logOp^[j] g d| ≤ M) {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun t => (c * t ^ m) * g t) d| ≤
      4 * (((m : ℝ) ^ 2 + 1) * (|c| * d ^ m)) * M :=
  logOp_iter_mul_le2_cd
    (contDiffAt_const.mul (contDiffAt_id.pow m)) hg
    (by positivity) hM (fun _ hj => logOp_iter_pow_abs_le hd hj) hgb hk

theorem logOp_iter_flat_mul_cd {c : ℝ} {m : ℕ} {f g : ℝ → ℝ} {d A B : ℝ}
    (hd : 0 ≤ d) (hf : ContDiffAt ℝ 2 f d) (hg : ContDiffAt ℝ 2 g d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfb : ∀ j ≤ 2, |logOp^[j] f d| ≤ A) (hgb : ∀ j ≤ 2, |logOp^[j] g d| ≤ B)
    {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun t => c * t ^ m * (f t * g t)) d| ≤
      4 * |c| * d ^ m * ((m : ℝ) ^ 2 + 1) * (4 * A * B) := by
  have hfg : ∀ j ≤ 2, |logOp^[j] (fun t => f t * g t) d| ≤ 4 * A * B :=
    fun j hj => logOp_iter_mul_le2_cd (k := j) hf hg hA hB hfb hgb hj
  have h := logOp_iter_bound_of_pow_mul_cd (c := c) (m := m) hd (hf.mul hg)
    (by positivity) hfg hk
  exact h.trans_eq (by ring)

theorem contDiffAt_fst_deriv_plane {f : Plane → ℝ} {p : Plane} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : Plane => deriv (fun t => f (t, q.2)) q.1) p := by
  have hf' : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p := by rwa [← Nat.cast_succ]
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ f) p := hf'.fderiv_right le_rfl
  have hne : ((n : WithTop ℕ∞) + 1) ≠ 0 := by simp
  have heq : (fun q : Plane => deriv (fun t => f (t, q.2)) q.1) =ᶠ[𝓝 p]
      fun q : Plane => fderiv ℝ f q (1, 0) :=
    (hf'.eventually (by simp)).mono fun q hq => by
      have hd := (hq.differentiableAt hne).hasFDerivAt
      exact (hd.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  exact (hfd.clm_apply contDiffAt_const).congr_of_eventuallyEq heq

theorem contDiff_fst_deriv_plane {f : Plane → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun q : Plane => deriv (fun t => f (t, q.2)) q.1) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_fst_deriv_plane hf.contDiffAt

theorem contDiff_fst_deriv2_plane {f : Plane → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun q : Plane => deriv (deriv (fun t => f (t, q.2))) q.1) :=
  contDiff_fst_deriv_plane (contDiff_fst_deriv_plane hf)

/-- Lipschitz bound on `d ↦ f (d, a) - f (0, 0)` on a convex rectangle `|d| ≤ dB, |a| ≤ aB`. -/
theorem plane_diff_bound_zero {f : Plane → ℝ} {dB aB : ℝ}
    (hdB : 0 ≤ dB) (haB : 0 ≤ aB) (hf : ContDiff ℝ 1 f) :
    ∃ M ≥ 0, ∀ d a, |d| ≤ dB → |a| ≤ aB → |f (d, a) - f (0, 0)| ≤ M * (|d| + |a|) := by
  let K : Set Plane := Icc (-dB) dB ×ˢ Icc (-aB) aB
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfx : ContDiff ℝ 0 (fun q : Plane => deriv (fun t => f (t, q.2)) q.1) :=
    contDiff_fst_deriv_plane (n := 0) hf
  have hfy : ContDiff ℝ 0 (fun q : Plane => deriv (fun t => f (q.1, t)) q.2) := by
    have hswap : ContDiff ℝ 1 (fun q : Plane => f (q.2, q.1)) := hf.comp (contDiff_snd.prodMk contDiff_fst)
    exact (contDiff_fst_deriv_plane (n := 0) hswap).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hfx.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hfy.continuous.continuousOn
  let M := max 0 (max M1 M2)
  refine ⟨M, le_max_left _ _, fun d a hd ha => ?_⟩
  have hstep1 : |f (d, a) - f (0, a)| ≤ M * |d| := by
    have hcont : Continuous (fun t : ℝ => deriv (fun s => f (s, a)) t) :=
      hfx.continuous.comp (continuous_id.prodMk continuous_const)
    have hdiff : ∀ t ∈ uIcc (0 : ℝ) d, HasDerivAt (fun s => f (s, a)) (deriv (fun s => f (s, a)) t) t :=
      fun t _ => ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont.intervalIntegrable 0 d)
    rw [← heq]
    have hbd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) d) : |deriv (fun s => f (s, a)) t| ≤ M := by
      have ht' : |t| ≤ dB := by
        rcases le_or_gt 0 d with hd0 | hd0
        · rw [uIcc_of_le hd0] at ht; exact abs_le.mpr ⟨by linarith [ht.1, hdB], ht.2.trans (abs_le.mp hd).2⟩
        · rw [uIcc_of_ge hd0.le] at ht; exact abs_le.mpr ⟨(abs_le.mp hd).1.trans ht.1, by linarith [ht.2, hdB]⟩
      have hm : (t, a) ∈ K := ⟨abs_le.mp ht', abs_le.mp ha⟩
      exact (by simpa [Real.norm_eq_abs] using hM1 (t, a) hm : |deriv (fun s => f (s, a)) t| ≤ M1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc |∫ t in (0 : ℝ)..d, deriv (fun s => f (s, a)) t|
        ≤ M * |d - 0| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := d)
            (f := fun t => deriv (fun s => f (s, a)) t) (C := M)
            (fun t ht => by simpa [Real.norm_eq_abs] using hbd t (uIoc_subset_uIcc ht))
      _ = M * |d| := by rw [sub_zero]
  have hstep2 : |f (0, a) - f (0, 0)| ≤ M * |a| := by
    have hcont : Continuous (fun t : ℝ => deriv (fun s => f (0, s)) t) :=
      hfy.continuous.comp (continuous_const.prodMk continuous_id)
    have hdiff : ∀ t ∈ uIcc (0 : ℝ) a, HasDerivAt (fun s => f (0, s)) (deriv (fun s => f (0, s)) t) t :=
      fun t _ => ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t).hasDerivAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont.intervalIntegrable 0 a)
    rw [← heq]
    have hbd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) a) : |deriv (fun s => f (0, s)) t| ≤ M := by
      have ht' : |t| ≤ aB := by
        rcases le_or_gt 0 a with ha0 | ha0
        · rw [uIcc_of_le ha0] at ht; exact abs_le.mpr ⟨by linarith [ht.1, haB], ht.2.trans (abs_le.mp ha).2⟩
        · rw [uIcc_of_ge ha0.le] at ht; exact abs_le.mpr ⟨(abs_le.mp ha).1.trans ht.1, by linarith [ht.2, haB]⟩
      have hm : (0, t) ∈ K := ⟨⟨by linarith, hdB⟩, abs_le.mp ht'⟩
      exact (by simpa [Real.norm_eq_abs] using hM2 (0, t) hm : |deriv (fun s => f (0, s)) t| ≤ M2).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    calc |∫ t in (0 : ℝ)..a, deriv (fun s => f (0, s)) t|
        ≤ M * |a - 0| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
            (f := fun t => deriv (fun s => f (0, s)) t) (C := M)
            (fun t ht => by simpa [Real.norm_eq_abs] using hbd t (uIoc_subset_uIcc ht))
      _ = M * |a| := by rw [sub_zero]
  have htri : |f (d, a) - f (0, 0)| ≤ |f (d, a) - f (0, a)| + |f (0, a) - f (0, 0)| := by
    have := abs_add_le (f (d, a) - f (0, a)) (f (0, a) - f (0, 0))
    simpa only [sub_add_sub_cancel] using this
  linarith

/-- Uniform `logOp^[k]` (`k ≤ 2`) bound on `d ↦ f (d, a)` for `|d| ≤ dB, |a| ≤ aB`. -/
theorem plane_logOp_bound {f : Plane → ℝ} {dB aB : ℝ}
    (hdB : 0 ≤ dB) (haB : 0 ≤ aB) (hf : ContDiff ℝ 2 f) :
    ∃ M ≥ 0, ∀ d a, 0 ≤ d → d ≤ dB → |a| ≤ aB →
      (∀ k ≤ 2, |logOp^[k] (fun t => f (t, a)) d| ≤ M) ∧
      (∀ k ≤ 2, |logOp^[k] (fun t => f (t, a) - f (0, 0)) d| ≤ M * (d + |a|)) := by
  let K : Set Plane := Icc (-dB) dB ×ˢ Icc (-aB) aB
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfx : ContDiff ℝ 1 (fun q : Plane => deriv (fun t => f (t, q.2)) q.1) :=
    contDiff_fst_deriv_plane (n := 1) hf
  have hfxx : ContDiff ℝ 0 (fun q : Plane => deriv (deriv (fun t => f (t, q.2))) q.1) :=
    contDiff_fst_deriv2_plane (n := 0) hf
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hfx.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hfxx.continuous.continuousOn
  obtain ⟨ML, hML, hlip⟩ := plane_diff_bound_zero hdB haB (hf.of_le (by norm_num))
  let B := max 0 (max M0 (max M1 M2))
  let M := max ((1 + dB) ^ 2 * B) ML
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨M, le_trans (by positivity) (le_max_left _ _), fun d a hd0 hdd ha => ?_⟩
  have hm : (d, a) ∈ K := ⟨⟨by linarith, hdd⟩, abs_le.mp ha⟩
  have hcd_d : ContDiffAt ℝ 2 (fun t => f (t, a)) d :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hd_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j (fun t => f (t, a)) d| ≤ B := by
    match j with
    | 0 =>
      rw [iteratedDeriv_zero]
      exact (by simpa [Real.norm_eq_abs] using hM0 (d, a) hm : |f (d, a)| ≤ M0).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    | 1 =>
      rw [iteratedDeriv_one]
      exact (by simpa [Real.norm_eq_abs] using hM1 (d, a) hm : |deriv (fun t => f (t, a)) d| ≤ M1).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    | 2 =>
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa [Real.norm_eq_abs] using hM2 (d, a) hm : |deriv (deriv (fun t => f (t, a))) d| ≤ M2).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h := logOp_bound_of_iteratedDeriv_cd hcd_d hd0 hd_bd hk
    have h1 : (1 + d) ^ 2 * B ≤ (1 + dB) ^ 2 * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hB
    exact (h.trans h1).trans (le_max_left _ _)
  · match k with
    | 0 =>
      change |f (d, a) - f (0, 0)| ≤ _
      have h := hlip d a (abs_le.mpr ⟨by linarith, hdd⟩) ha
      rw [abs_of_nonneg hd0] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [abs_nonneg a]))
    | 1 =>
      rw [logOp_one]
      have h1 : deriv (fun t => f (t, a) - f (0, 0)) d = deriv (fun t => f (t, a)) d :=
        deriv_sub_const _
      rw [h1, abs_mul, abs_of_nonneg hd0]
      have hb := hd_bd 1 (by omega); rw [iteratedDeriv_one] at hb
      have hBM : B ≤ M := by
        refine le_trans ?_ (le_max_left _ _)
        nlinarith [sq_nonneg dB, hdB, hB]
      calc d * |deriv (fun t => f (t, a)) d| ≤ d * B := mul_le_mul_of_nonneg_left hb hd0
        _ ≤ d * M := mul_le_mul_of_nonneg_left hBM hd0
        _ ≤ M * (d + |a|) := by nlinarith [abs_nonneg a, le_trans hB hBM]
    | 2 =>
      have h2B : (1 + dB) * B ≤ M := by
        refine le_trans ?_ (le_max_left _ _)
        have : 1 + dB ≤ (1 + dB) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this hB
      have hsub := logOp_iter_sub_cd hcd_d (contDiffAt_const (c := f (0, 0))) (k := 2) le_rfl
      rw [hsub]
      have hconst0 : logOp^[2] (fun _ : ℝ => f (0, 0)) d = 0 := by
        change d * deriv (fun x : ℝ => x * deriv (fun _ : ℝ => f (0, 0)) x) d = 0
        simp [deriv_const]
      rw [hconst0, sub_zero, logOp_two_cd hcd_d]
      have hb1 := hd_bd 1 (by omega); rw [iteratedDeriv_one] at hb1
      have hb2 := hd_bd 2 (by omega)
      calc |d * deriv (fun t => f (t, a)) d + d ^ 2 * iteratedDeriv 2 (fun t => f (t, a)) d|
          ≤ d * |deriv (fun t => f (t, a)) d| + d ^ 2 * |iteratedDeriv 2 (fun t => f (t, a)) d| := by
            refine (abs_add_le ..).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg (sq_nonneg d)]
        _ ≤ d * B + d ^ 2 * B := add_le_add
            (mul_le_mul_of_nonneg_left hb1 hd0) (mul_le_mul_of_nonneg_left hb2 (sq_nonneg d))
        _ = (1 + d) * B * d := by ring
        _ ≤ (1 + dB) * B * d := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hB) hd0
        _ ≤ M * d := mul_le_mul_of_nonneg_right h2B hd0
        _ ≤ M * (d + |a|) := by nlinarith [abs_nonneg a, show 0 ≤ M from le_trans (by positivity) (le_max_left _ _)]

/-- Uniform `C^2` bound for mixed partials `i + j ≤ 2` on a compact rectangle `[-dB, dB] × [-aB, aB]`. -/
theorem plane_compact_C2_bound {F : Plane → ℝ} {dB aB : ℝ} (hF_cd : ContDiff ℝ 8 F) :
    ∃ M ≥ 0, ∀ q : Plane, q.1 ∈ Icc (-dB) dB → q.2 ∈ Icc (-aB) aB →
      ∀ i j, i + j ≤ 2 →
        |iteratedDeriv j (fun y => iteratedDeriv i (fun x => F (x, y)) q.1) q.2| ≤ M := by
  let K := Icc (-dB) dB ×ˢ Icc (-aB) aB
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF2 : ContDiff ℝ 2 F := hF_cd.of_le (by norm_num)
  have hFx : ContDiff ℝ 1 (fun q : Plane => deriv (fun x => F (x, q.2)) q.1) :=
    contDiff_fst_deriv_plane (n := 1) hF2
  have hFy : ContDiff ℝ 1 (fun q : Plane => deriv (fun y => F (q.1, y)) q.2) := by
    have hs : ContDiff ℝ 2 (fun q : Plane => F (q.2, q.1)) := hF2.comp (contDiff_snd.prodMk contDiff_fst)
    exact (contDiff_fst_deriv_plane (n := 1) hs).comp (contDiff_snd.prodMk contDiff_fst)
  have hFxx : ContDiff ℝ 0 (fun q : Plane => deriv (deriv (fun x => F (x, q.2))) q.1) :=
    contDiff_fst_deriv2_plane (n := 0) hF2
  have hFxy : ContDiff ℝ 0 (fun q : Plane => deriv (fun y => deriv (fun x => F (x, y)) q.1) q.2) := by
    have hs : ContDiff ℝ 1 (fun q : Plane => deriv (fun x => F (x, q.1)) q.2) :=
      hFx.comp (contDiff_snd.prodMk contDiff_fst)
    exact (contDiff_fst_deriv_plane (n := 0) hs).comp (contDiff_snd.prodMk contDiff_fst)
  have hFyy : ContDiff ℝ 0 (fun q : Plane => deriv (deriv (fun y => F (q.1, y))) q.2) := by
    have hs : ContDiff ℝ 2 (fun q : Plane => F (q.2, q.1)) := hF2.comp (contDiff_snd.prodMk contDiff_fst)
    exact (contDiff_fst_deriv2_plane (n := 0) hs).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨b0, hb0⟩ := hK.exists_bound_of_continuousOn hF2.continuous.continuousOn
  obtain ⟨b1, hb1⟩ := hK.exists_bound_of_continuousOn hFx.continuous.continuousOn
  obtain ⟨b2, hb2⟩ := hK.exists_bound_of_continuousOn hFy.continuous.continuousOn
  obtain ⟨b3, hb3⟩ := hK.exists_bound_of_continuousOn hFxx.continuous.continuousOn
  obtain ⟨b4, hb4⟩ := hK.exists_bound_of_continuousOn hFxy.continuous.continuousOn
  obtain ⟨b5, hb5⟩ := hK.exists_bound_of_continuousOn hFyy.continuous.continuousOn
  refine ⟨max 0 (max (max b0 b1) (max (max b2 b3) (max b4 b5))), le_max_left _ _, fun q hq1 hq2 i j hij => ?_⟩
  have hm : q ∈ K := ⟨hq1, hq2⟩
  match i, j with
  | 0, 0 =>
    simp only [iteratedDeriv_zero]
    exact (by simpa [Real.norm_eq_abs] using hb0 q hm : |F q| ≤ b0).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  | 1, 0 =>
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    exact (by simpa [Real.norm_eq_abs] using hb1 q hm : |deriv (fun x => F (x, q.2)) q.1| ≤ b1).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  | 0, 1 =>
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
    exact (by simpa [Real.norm_eq_abs] using hb2 q hm : |deriv (fun y => F (q.1, y)) q.2| ≤ b2).trans
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  | 2, 0 =>
    simp only [iteratedDeriv_zero, iteratedDeriv_succ]
    exact (by simpa [Real.norm_eq_abs] using hb3 q hm : |deriv (deriv (fun x => F (x, q.2))) q.1| ≤ b3).trans
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  | 1, 1 =>
    simp only [iteratedDeriv_one]
    exact (by simpa [Real.norm_eq_abs] using hb4 q hm : |deriv (fun y => deriv (fun x => F (x, y)) q.1) q.2| ≤ b4).trans
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  | 0, 2 =>
    simp only [iteratedDeriv_zero, iteratedDeriv_succ]
    exact (by simpa [Real.norm_eq_abs] using hb5 q hm : |deriv (deriv (fun y => F (q.1, y))) q.2| ≤ b5).trans
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  | _ + 3, _ | 2, _ + 1 | 1, _ + 2 | 0, _ + 3 => omega

/-- Symmetry of mixed second partial derivatives on `Plane` for `ContDiff ℝ 2 F`. -/
private theorem plane_mixed_partial_symm {F : Plane → ℝ} (hF2 : ContDiff ℝ 2 F) (d a₀ : ℝ) :
    deriv (fun x => deriv (fun y => F (x, y)) a₀) d =
      deriv (fun y => deriv (fun x => F (x, y)) d) a₀ := by
  have hsym : fderiv ℝ (fderiv ℝ F) (d, a₀) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (d, a₀) (0, 1) (1, 0) :=
    hF2.contDiffAt.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  have hff : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (d, a₀)) (d, a₀) :=
    ((hF2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (d, a₀)).hasFDerivAt
  have h1 : deriv (fun x => deriv (fun y => F (x, y)) a₀) d =
      fderiv ℝ (fderiv ℝ F) (d, a₀) (1, 0) (0, 1) := by
    have heq : (fun x => deriv (fun y => F (x, y)) a₀) = fun x => fderiv ℝ F (x, a₀) (0, 1) :=
      funext fun x => (((hF2.differentiable two_ne_zero (x, a₀)).hasFDerivAt.comp_hasDerivAt a₀
        ((hasDerivAt_const a₀ x).prodMk (hasDerivAt_id' a₀))).deriv)
    rw [heq]
    have hcomp : HasFDerivAt (fun x : ℝ => fderiv ℝ F (x, a₀) (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).comp
          ((fderiv ℝ (fderiv ℝ F) (d, a₀)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) d :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).hasFDerivAt.comp d
        (hff.comp d ((hasFDerivAt_id d).prodMk (hasFDerivAt_const a₀ d)))
    simpa using hcomp.hasDerivAt.deriv
  have h2 : deriv (fun y => deriv (fun x => F (x, y)) d) a₀ =
      fderiv ℝ (fderiv ℝ F) (d, a₀) (0, 1) (1, 0) := by
    have heq : (fun y => deriv (fun x => F (x, y)) d) = fun y => fderiv ℝ F (d, y) (1, 0) :=
      funext fun y => (((hF2.differentiable two_ne_zero (d, y)).hasFDerivAt.comp_hasDerivAt d
        ((hasDerivAt_id' d).prodMk (hasDerivAt_const d y))).deriv)
    rw [heq]
    have hcomp : HasFDerivAt (fun y : ℝ => fderiv ℝ F (d, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).comp
          ((fderiv ℝ (fderiv ℝ F) (d, a₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) a₀ :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).hasFDerivAt.comp a₀
        (hff.comp a₀ ((hasFDerivAt_const d a₀).prodMk (hasFDerivAt_id a₀)))
    simpa using hcomp.hasDerivAt.deriv
  rw [h1, h2, hsym]

/-- Freezing bound for `s' ↦ F (delta^2 * s', aFn s') - F (delta^2 * s', aFn s₀)` up to order 2. -/
theorem plane_freeze_bound {F : Plane → ℝ} {aFn : ℝ → ℝ} {delta s₀ M_F E : ℝ}
    (hF_cd : ContDiff ℝ 8 F) (ha_sm : SmoothAt aFn s₀)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hMF : 0 ≤ M_F) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (ha1_bd : |deriv aFn s₀| ≤ E) (ha2_bd : |iteratedDeriv 2 aFn s₀| ≤ E)
    (hF_b : ∀ i j, i + j ≤ 2 →
      |iteratedDeriv j (fun y => iteratedDeriv i (fun x => F (x, y)) (delta ^ 2 * s₀)) (aFn s₀)| ≤ M_F) :
    ∀ j ≤ 2, |iteratedDeriv j (fun s' => F (delta ^ 2 * s', aFn s') - F (delta ^ 2 * s', aFn s₀)) s₀| ≤
      16 * M_F * E := by
  set d := delta ^ 2 * s₀
  set a₀ := aFn s₀
  have hfa : |iteratedDeriv 1 (fun y => F (d, y)) a₀| ≤ M_F := by simpa using hF_b 0 1 (by omega)
  have hfda : |iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀| ≤ M_F := by
    simpa only [iteratedDeriv_one] using hF_b 1 1 (by omega)
  have hfaa : |iteratedDeriv 2 (fun y => F (d, y)) a₀| ≤ M_F := by simpa using hF_b 0 2 (by omega)
  let G1 : Plane → ℝ := fun q => deriv (fun x => F (x, q.2)) q.1
  let G2 : Plane → ℝ := fun q => deriv (fun y => F (q.1, y)) q.2
  have hG1_cd : ContDiff ℝ 7 G1 := contDiff_fst_deriv_plane (n := 7) hF_cd
  have hG2_cd : ContDiff ℝ 7 G2 := by
    have hs : ContDiff ℝ 8 (fun q : Plane => F (q.2, q.1)) := hF_cd.comp (contDiff_snd.prodMk contDiff_fst)
    exact (contDiff_fst_deriv_plane (n := 7) hs).comp (contDiff_snd.prodMk contDiff_fst)
  have hchain_d1 (s' : ℝ) (hsa : DifferentiableAt ℝ aFn s') :
      deriv (fun t => F (delta ^ 2 * t, aFn t)) s' =
        delta ^ 2 * G1 (delta ^ 2 * s', aFn s') + deriv aFn s' * G2 (delta ^ 2 * s', aFn s') := by
    have hfd := ((hF_cd.of_le (by norm_num)).differentiable one_ne_zero (delta ^ 2 * s', aFn s')).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt s' (((hasDerivAt_id' s').const_mul (delta ^ 2)).prodMk hsa.hasDerivAt)
    change deriv (F ∘ fun x => (delta ^ 2 * x, aFn x)) s' = _
    rw [hcomp.deriv,
      show (delta ^ 2 * 1, deriv aFn s') = delta ^ 2 • ((1, 0) : Plane) + deriv aFn s' • ((0, 1) : Plane) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hgx : fderiv ℝ F (delta ^ 2 * s', aFn s') (1, 0) = G1 (delta ^ 2 * s', aFn s') :=
      ((hfd.comp_hasDerivAt (delta ^ 2 * s') ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv).symm
    have hgy : fderiv ℝ F (delta ^ 2 * s', aFn s') (0, 1) = G2 (delta ^ 2 * s', aFn s') :=
      ((hfd.comp_hasDerivAt (aFn s') ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv).symm
    rw [hgx, hgy]
  have hchain_d2 (s' : ℝ) :
      deriv (fun t => F (delta ^ 2 * t, a₀)) s' = delta ^ 2 * G1 (delta ^ 2 * s', a₀) := by
    have hfd := ((hF_cd.of_le (by norm_num)).differentiable one_ne_zero (delta ^ 2 * s', a₀)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt s' (((hasDerivAt_id' s').const_mul (delta ^ 2)).prodMk (hasDerivAt_const s' a₀))
    change deriv (F ∘ fun x => (delta ^ 2 * x, a₀)) s' = _
    rw [hcomp.deriv,
      show (delta ^ 2 * 1, (0 : ℝ)) = delta ^ 2 • ((1, 0) : Plane) by ext <;> simp,
      map_smul, smul_eq_mul]
    congr 1
    exact ((hfd.comp_hasDerivAt (delta ^ 2 * s') ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv).symm
  have hdiff_ev : deriv (fun s' => F (delta ^ 2 * s', aFn s') - F (delta ^ 2 * s', a₀)) =ᶠ[𝓝 s₀]
      fun s' => delta ^ 2 * (G1 (delta ^ 2 * s', aFn s') - G1 (delta ^ 2 * s', a₀)) +
        deriv aFn s' * G2 (delta ^ 2 * s', aFn s') := by
    filter_upwards [ha_sm.eventually] with s' hs'
    have hsa := hs'.self.differentiableAt (by simp)
    have h1 := ((hF_cd.of_le (by norm_num)).differentiable one_ne_zero (delta ^ 2 * s', aFn s')).hasFDerivAt.comp_hasDerivAt s'
      (((hasDerivAt_id' s').const_mul (delta ^ 2)).prodMk hsa.hasDerivAt)
    have h2 := ((hF_cd.of_le (by norm_num)).differentiable one_ne_zero (delta ^ 2 * s', a₀)).hasFDerivAt.comp_hasDerivAt s'
      (((hasDerivAt_id' s').const_mul (delta ^ 2)).prodMk (hasDerivAt_const s' a₀))
    have hsub : HasDerivAt (fun t => F (delta ^ 2 * t, aFn t) - F (delta ^ 2 * t, a₀))
        (deriv (fun t => F (delta ^ 2 * t, aFn t)) s' - deriv (fun t => F (delta ^ 2 * t, a₀)) s') s' := by
      have hh := h1.sub h2
      rw [← h1.deriv, ← h2.deriv] at hh
      exact hh
    rw [hsub.deriv, hchain_d1 s' hsa, hchain_d2 s']; ring
  intro j hj
  match j with
  | 0 => simp only [iteratedDeriv_zero, a₀, sub_self, abs_zero]; positivity
  | 1 =>
    rw [iteratedDeriv_one, hdiff_ev.eq_of_nhds, show aFn s₀ = a₀ from rfl, sub_self, mul_zero, zero_add, abs_mul]
    have hG2_eq : G2 (d, a₀) = iteratedDeriv 1 (fun y => F (d, y)) a₀ := by simp [G2, iteratedDeriv_one]
    rw [hG2_eq]
    calc |deriv aFn s₀| * |iteratedDeriv 1 (fun y => F (d, y)) a₀|
        ≤ E * M_F := mul_le_mul ha1_bd hfa (abs_nonneg _) hE
      _ ≤ 16 * M_F * E := by nlinarith
  | 2 =>
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdiff_ev.deriv_eq]
    have hG1_d : HasDerivAt (fun s' => G1 (delta ^ 2 * s', aFn s') - G1 (delta ^ 2 * s', a₀))
        (deriv aFn s₀ * deriv (fun y => G1 (d, y)) a₀) s₀ := by
      have hfd := ((hG1_cd.of_le (by norm_num)).differentiable one_ne_zero (d, a₀)).hasFDerivAt
      have hc1 := hfd.comp_hasDerivAt s₀ (((hasDerivAt_id' s₀).const_mul (delta ^ 2)).prodMk
        (ha_sm.self.differentiableAt (by simp)).hasDerivAt)
      have hc2 := hfd.comp_hasDerivAt s₀ (((hasDerivAt_id' s₀).const_mul (delta ^ 2)).prodMk
        (hasDerivAt_const s₀ a₀))
      refine (hc1.sub hc2).congr_deriv ?_
      rw [← map_sub, show (delta ^ 2 * 1, deriv aFn s₀) - (delta ^ 2 * 1, (0 : ℝ)) =
        deriv aFn s₀ • ((0, 1) : Plane) by ext <;> simp, map_smul, smul_eq_mul]
      congr 1
      exact ((hfd.comp_hasDerivAt a₀ ((hasDerivAt_const a₀ d).prodMk (hasDerivAt_id' a₀))).deriv).symm
    have hG2_d : HasDerivAt (fun s' => G2 (delta ^ 2 * s', aFn s'))
        (delta ^ 2 * deriv (fun x => G2 (x, a₀)) d + deriv aFn s₀ * deriv (fun y => G2 (d, y)) a₀) s₀ := by
      have hfd := ((hG2_cd.of_le (by norm_num)).differentiable one_ne_zero (d, a₀)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt s₀ (((hasDerivAt_id' s₀).const_mul (delta ^ 2)).prodMk
        (ha_sm.self.differentiableAt (by simp)).hasDerivAt)
      refine hc.congr_deriv ?_
      rw [show (delta ^ 2 * 1, deriv aFn s₀) = delta ^ 2 • ((1, 0) : Plane) + deriv aFn s₀ • ((0, 1) : Plane) by ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hx := ((hfd.comp_hasDerivAt d ((hasDerivAt_id' d).prodMk (hasDerivAt_const d a₀))).deriv).symm
      have hy := ((hfd.comp_hasDerivAt a₀ ((hasDerivAt_const a₀ d).prodMk (hasDerivAt_id' a₀))).deriv).symm
      rw [hx, hy]; rfl
    have hda_d : HasDerivAt (deriv aFn) (iteratedDeriv 2 aFn s₀) s₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (ha_sm.deriv.self.differentiableAt (by simp)).hasDerivAt
    have htot : HasDerivAt
        (fun s' : ℝ => delta ^ 2 * (G1 (delta ^ 2 * s', aFn s') - G1 (delta ^ 2 * s', a₀)) +
          deriv aFn s' * G2 (delta ^ 2 * s', aFn s'))
        (delta ^ 2 * (deriv aFn s₀ * deriv (fun y => G1 (d, y)) a₀) +
          (iteratedDeriv 2 aFn s₀ * G2 (delta ^ 2 * s₀, aFn s₀) +
            deriv aFn s₀ * (delta ^ 2 * deriv (fun x => G2 (x, a₀)) d +
              deriv aFn s₀ * deriv (fun y => G2 (d, y)) a₀))) s₀ :=
      (hG1_d.const_mul (delta ^ 2)).add (hda_d.mul hG2_d)
    rw [htot.deriv, show aFn s₀ = a₀ from rfl]
    have hxy_sym : deriv (fun x => G2 (x, a₀)) d = deriv (fun y => G1 (d, y)) a₀ :=
      plane_mixed_partial_symm (hF_cd.of_le (by norm_num)) d a₀
    rw [hxy_sym]
    have hd2_le1 : delta ^ 2 ≤ 1 := by nlinarith
    have hG1_eq : deriv (fun y => G1 (d, y)) a₀ = iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀ := by
      simp [G1, iteratedDeriv_one]
    have hG2_eq : G2 (d, a₀) = iteratedDeriv 1 (fun y => F (d, y)) a₀ := by simp [G2, iteratedDeriv_one]
    have hG2y_eq : deriv (fun y => G2 (d, y)) a₀ = iteratedDeriv 2 (fun y => F (d, y)) a₀ := by
      simp [G2, iteratedDeriv_succ]
    rw [hG1_eq, hG2_eq, hG2y_eq]
    have htri : |delta ^ 2 * (deriv aFn s₀ * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀) +
        (iteratedDeriv 2 aFn s₀ * iteratedDeriv 1 (fun y => F (d, y)) a₀ +
          deriv aFn s₀ * (delta ^ 2 * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀ +
            deriv aFn s₀ * iteratedDeriv 2 (fun y => F (d, y)) a₀))| ≤
        2 * delta ^ 2 * |deriv aFn s₀| * |iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀| +
        |iteratedDeriv 2 aFn s₀| * |iteratedDeriv 1 (fun y => F (d, y)) a₀| +
        |deriv aFn s₀| ^ 2 * |iteratedDeriv 2 (fun y => F (d, y)) a₀| := by
      have h1 : |delta ^ 2 * (deriv aFn s₀ * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀) +
          (iteratedDeriv 2 aFn s₀ * iteratedDeriv 1 (fun y => F (d, y)) a₀ +
            deriv aFn s₀ * (delta ^ 2 * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀ +
              deriv aFn s₀ * iteratedDeriv 2 (fun y => F (d, y)) a₀))| ≤
          |delta ^ 2 * (deriv aFn s₀ * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀)| +
          |iteratedDeriv 2 aFn s₀ * iteratedDeriv 1 (fun y => F (d, y)) a₀ +
            deriv aFn s₀ * (delta ^ 2 * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀ +
              deriv aFn s₀ * iteratedDeriv 2 (fun y => F (d, y)) a₀)| := abs_add_le _ _
      have h2 := abs_add_le (iteratedDeriv 2 aFn s₀ * iteratedDeriv 1 (fun y => F (d, y)) a₀)
        (deriv aFn s₀ * (delta ^ 2 * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀ +
          deriv aFn s₀ * iteratedDeriv 2 (fun y => F (d, y)) a₀))
      have h3 := abs_add_le (delta ^ 2 * iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀)
        (deriv aFn s₀ * iteratedDeriv 2 (fun y => F (d, y)) a₀)
      simp only [abs_mul, abs_of_pos (sq_pos_of_pos hd)] at h1 h2 h3
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (deriv aFn s₀))
      linarith [sq (|deriv aFn s₀|)]
    refine htri.trans ?_
    have hb1 : 2 * delta ^ 2 * |deriv aFn s₀| * |iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀| ≤ 2 * E * M_F := by
      have hm := mul_le_mul ha1_bd hfda (abs_nonneg _) hE
      calc 2 * delta ^ 2 * |deriv aFn s₀| * |iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀|
          = (2 * delta ^ 2) * (|deriv aFn s₀| * |iteratedDeriv 1 (fun y => deriv (fun x => F (x, y)) d) a₀|) := by ring
        _ ≤ 2 * (E * M_F) := mul_le_mul (by linarith only [hd2_le1]) hm
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        _ = 2 * E * M_F := by ring
    have hb2 : |iteratedDeriv 2 aFn s₀| * |iteratedDeriv 1 (fun y => F (d, y)) a₀| ≤ E * M_F :=
      mul_le_mul ha2_bd hfa (abs_nonneg _) hE
    have hb3 : |deriv aFn s₀| ^ 2 * |iteratedDeriv 2 (fun y => F (d, y)) a₀| ≤ E * M_F := by
      have hsq : |deriv aFn s₀| ^ 2 ≤ E * E := by rw [sq]; exact mul_le_mul ha1_bd ha1_bd (abs_nonneg _) hE
      calc _ ≤ (E * E) * M_F := mul_le_mul hsq hfaa (abs_nonneg _) (by positivity)
        _ ≤ (1 * E) * M_F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE1 hE) hMF
        _ = E * M_F := by ring
    have hEM : 0 ≤ E * M_F := mul_nonneg hE hMF
    linarith only [hb1, hb2, hb3, hEM]

/-- Globally `C^2` functions whose value and first two Fréchet derivatives grow polynomially. -/
def PolyC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C ≥ 0, ∃ M : ℕ, ∀ x : E,
    |f x| ≤ C * (1 + ‖x‖) ^ M ∧
    ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ M ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * (1 + ‖x‖) ^ M

theorem PolyC2.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    PolyC2 (fun _ : E => c) := by
  refine ⟨contDiff_const, |c|, abs_nonneg c, 0, fun x => ?_⟩
  have h1 : fderiv ℝ (fun _ : E => c) = fun _ => (0 : E →L[ℝ] ℝ) := funext fun y => fderiv_const_apply c
  refine ⟨by simp, by rw [h1]; simp, ?_⟩
  rw [h1, fderiv_const_apply]
  exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (by simp)

theorem PolyC2.of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    PolyC2 (fun x => L x) := by
  refine ⟨L.contDiff, ‖L‖, norm_nonneg L, 1, fun x => ?_⟩
  have h1 : fderiv ℝ (fun y => L y) = fun _ => L := funext fun y => L.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y => L y)) x = 0 := by rw [h1]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [pow_one, ← Real.norm_eq_abs]
    exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
  · rw [h1]; simp only [pow_one]; nlinarith [norm_nonneg L, norm_nonneg x]
  · rw [h2]; exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (by positivity)

theorem PolyC2.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : PolyC2 f) (hg : PolyC2 g) : PolyC2 (fun x => f x + g x) := by
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  refine ⟨hcf.add hcg, Cf + Cg, add_nonneg hCf hCg, max Mf Mg, fun x => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpf : (1 + ‖x‖) ^ Mf ≤ (1 + ‖x‖) ^ max Mf Mg := pow_le_pow_right₀ h1 (le_max_left _ _)
  have hpg : (1 + ‖x‖) ^ Mg ≤ (1 + ‖x‖) ^ max Mf Mg := pow_le_pow_right₀ h1 (le_max_right _ _)
  have hd_f : ∀ y, fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fun y =>
    fderiv_add (hcf.differentiable (by norm_num) y) (hcg.differentiable (by norm_num) y)
  have hdd_f : fderiv ℝ (fderiv ℝ (fun z => f z + g z)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [funext hd_f]
    exact fderiv_add ((hcf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)
      ((hcg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)
  refine ⟨?_, ?_, ?_⟩
  · have := (abs_add_le (f x) (g x)).trans (add_le_add (hbf x).1 (hbg x).1)
    nlinarith
  · rw [hd_f x]
    have := (norm_add_le _ _).trans (add_le_add (hbf x).2.1 (hbg x).2.1)
    nlinarith
  · rw [hdd_f]
    have h1' : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Cf * (1 + ‖x‖) ^ Mf := (hbf x).2.2
    have h2' : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Cg * (1 + ‖x‖) ^ Mg := (hbg x).2.2
    have := (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add h1' h2')
    nlinarith

theorem PolyC2.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : PolyC2 f) : PolyC2 (fun x => -f x) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  refine ⟨hcf.neg, C, hC, M, fun x => ?_⟩
  have h1 : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := funext fun y => fderiv_neg
  refine ⟨by simpa [abs_neg] using (hb x).1, by rw [h1, norm_neg]; exact (hb x).2.1, ?_⟩
  rw [h1]
  change ‖fderiv ℝ (-fderiv ℝ f) x‖ ≤ _
  rw [fderiv_neg]
  exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    change ‖-(fderiv ℝ (fderiv ℝ f) x v)‖ ≤ _
    rw [norm_neg]
    exact ((fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x).2.2 (norm_nonneg v)))

theorem PolyC2.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : PolyC2 f) (hg : PolyC2 g) : PolyC2 (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem PolyC2.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : PolyC2 f) (hg : PolyC2 g) : PolyC2 (fun x => f x * g x) := by
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  refine ⟨hcf.mul hcg, 4 * Cf * Cg, by positivity, Mf + Mg, fun x => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpw : (1 + ‖x‖) ^ Mf * (1 + ‖x‖) ^ Mg = (1 + ‖x‖) ^ (Mf + Mg) := (pow_add _ _ _).symm
  have hd_eq : fderiv ℝ (fun y => f y * g y) =
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_mul (hcf.differentiable (by norm_num) y) (hcg.differentiable (by norm_num) y)
  have hf1 : DifferentiableAt ℝ f x := hcf.differentiable (by norm_num) x
  have hg1 : DifferentiableAt ℝ g x := hcg.differentiable (by norm_num) x
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ f) x := (hcf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hdg1 : DifferentiableAt ℝ (fderiv ℝ g) x := (hcg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    have hm := mul_le_mul (hbf x).1 (hbg x).1 (abs_nonneg _) (by positivity)
    calc |f x| * |g x| ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := hm.trans_eq (by rw [← hpw]; ring)
      _ ≤ 4 * Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := by nlinarith [pow_pos (show 0 < 1 + ‖x‖ by linarith) (Mf + Mg), mul_nonneg hCf hCg]
  · rw [hd_eq]
    have ht1 : ‖f x • fderiv ℝ g x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hbf x).1 (hbg x).2.1 (norm_nonneg _) (by positivity)).trans_eq (by rw [← hpw]; ring)
    have ht2 : ‖g x • fderiv ℝ f x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hbg x).1 (hbf x).2.1 (norm_nonneg _) (by positivity)).trans_eq (by rw [← hpw]; ring)
    have := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    nlinarith [pow_pos (show 0 < 1 + ‖x‖ by linarith) (Mf + Mg), mul_nonneg hCf hCg]
  · rw [hd_eq]
    have hsm1 := (hf1.hasFDerivAt.smul hdg1.hasFDerivAt).fderiv
    have hsm2 := (hg1.hasFDerivAt.smul hdf1.hasFDerivAt).fderiv
    have hadd := fderiv_add (hf1.smul hdg1) (hg1.smul hdf1)
    change ‖fderiv ℝ ((f • fderiv ℝ g) + (g • fderiv ℝ f)) x‖ ≤ _
    rw [hadd, hsm1, hsm2]
    have b1 : ‖f x • fderiv ℝ (fderiv ℝ g) x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        change ‖f x • (fderiv ℝ (fderiv ℝ g) x v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul (hbf x).1 (((fderiv ℝ (fderiv ℝ g) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hbg x).2.2 (norm_nonneg v))) (norm_nonneg _) (by positivity)
        calc |f x| * ‖fderiv ℝ (fderiv ℝ g) x v‖
            ≤ Cf * (1 + ‖x‖) ^ Mf * (Cg * (1 + ‖x‖) ^ Mg * ‖v‖) := this
          _ = Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) * ‖v‖ := by rw [← hpw]; ring
    have b2 : ‖(fderiv ℝ f x).smulRight (fderiv ℝ g x)‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := by
      calc ‖(fderiv ℝ f x).smulRight (fderiv ℝ g x)‖
          ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
            simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
            exact (mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm v) (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) :=
            (mul_le_mul (hbf x).2.1 (hbg x).2.1 (norm_nonneg _) (by positivity)).trans_eq (by rw [← hpw]; ring)
    have b3 : ‖g x • fderiv ℝ (fderiv ℝ f) x‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        change ‖g x • (fderiv ℝ (fderiv ℝ f) x v)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul (hbg x).1 (((fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hbf x).2.2 (norm_nonneg v))) (norm_nonneg _) (by positivity)
        calc |g x| * ‖fderiv ℝ (fderiv ℝ f) x v‖
            ≤ Cg * (1 + ‖x‖) ^ Mg * (Cf * (1 + ‖x‖) ^ Mf * ‖v‖) := this
          _ = Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) * ‖v‖ := by rw [← hpw]; ring
    have b4 : ‖(fderiv ℝ g x).smulRight (fderiv ℝ f x)‖ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) := by
      calc ‖(fderiv ℝ g x).smulRight (fderiv ℝ f x)‖
          ≤ ‖fderiv ℝ g x‖ * ‖fderiv ℝ f x‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
            simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
            exact (mul_le_mul_of_nonneg_right ((fderiv ℝ g x).le_opNorm v) (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg) :=
            (mul_le_mul (hbg x).2.1 (hbf x).2.1 (norm_nonneg _) (by positivity)).trans_eq (by rw [← hpw]; ring)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖((f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
      (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) v‖ ≤ _
    simp only [add_apply]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    have c1 := ((f x • fderiv ℝ (fderiv ℝ g) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg v))
    have c2 := (((fderiv ℝ f x).smulRight (fderiv ℝ g x)).le_opNorm v).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg v))
    have c3 := ((g x • fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right b3 (norm_nonneg v))
    have c4 := (((fderiv ℝ g x).smulRight (fderiv ℝ f x)).le_opNorm v).trans (mul_le_mul_of_nonneg_right b4 (norm_nonneg v))
    linarith

theorem PolyC2.pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : PolyC2 f) (n : ℕ) : PolyC2 (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using PolyC2.const (E := E) 1
  | succ n ih => simpa only [pow_succ'] using hf.mul ih

theorem PolyC2.const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : E → ℝ}
    (hf : PolyC2 f) : PolyC2 (fun x => c * f x) :=
  (PolyC2.const c).mul hf

theorem PolyC2.of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x : E, |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    PolyC2 f :=
  ⟨hf, C, hC, 0, fun x => by simpa only [pow_zero, mul_one] using hb x⟩

theorem PolyC2.of_const_outside_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) {R c : ℝ} (hR : 0 < R)
    (hout : ∀ x : E, R < ‖x‖ → f x = c) : PolyC2 f := by
  let K : Set E := closedBall 0 (2 * R)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * R)
  obtain ⟨b0, hb0⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨b1, hb1⟩ := hK.exists_bound_of_continuousOn (hf.fderiv_right (m := 1) le_rfl).continuous.continuousOn
  obtain ⟨b2, hb2⟩ := hK.exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.continuousOn
  let C : ℝ := max (max 0 |c|) (max b0 (max b1 b2))
  refine PolyC2.of_bounded hf (C := C) (le_trans (le_max_left _ _) (le_max_left _ _)) fun x => ?_
  by_cases hm : ‖x‖ ≤ 2 * R
  · have hx : x ∈ K := by simpa [K, mem_closedBall, dist_zero_right] using hm
    refine ⟨?_, ?_, ?_⟩
    · exact (by simpa [Real.norm_eq_abs] using hb0 x hx : |f x| ≤ b0).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hb1 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hb2 x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · have hlt : R < ‖x‖ := by linarith
    have heq : f =ᶠ[𝓝 x] fun _ => c :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt) fun y hy => hout y hy
    have hfd_ev : fderiv ℝ f =ᶠ[𝓝 x] fun _ => (0 : E →L[ℝ] ℝ) :=
      heq.eventuallyEq_nhds.mono fun y hy => by rw [hy.fderiv_eq, fderiv_const_apply]
    refine ⟨by rw [hout x hlt]; exact (le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩
    · rw [hfd_ev.eq_of_nhds, norm_zero]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · rw [hfd_ev.fderiv_eq, fderiv_const_apply]
      exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (le_trans (le_max_left _ _) (le_max_left _ _))

theorem PolyC2.of_comp_bounded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {g : F → ℝ} {φ : E → F} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ)
    {R Cφ : ℝ} (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ x : E, ‖φ x‖ ≤ R ∧ ‖fderiv ℝ φ x‖ ≤ Cφ ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ Cφ) :
    PolyC2 (fun x => g (φ x)) := by
  let K : Set F := closedBall 0 (max R 0)
  have hK : IsCompact K := isCompact_closedBall 0 (max R 0)
  obtain ⟨b0, hb0⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨b1, hb1⟩ := hK.exists_bound_of_continuousOn (hg.fderiv_right (m := 1) le_rfl).continuous.continuousOn
  obtain ⟨b2, hb2⟩ := hK.exists_bound_of_continuousOn
    ((hg.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.continuousOn
  let B := max 0 (max b0 (max b1 b2))
  have hB : 0 ≤ B := le_max_left _ _
  let C : ℝ := max B (max (B * Cφ) (B * Cφ ^ 2 + B * Cφ))
  refine PolyC2.of_bounded (hg.comp hφ) (C := C) (le_trans hB (le_max_left _ _)) fun x => ?_
  have hxK : φ x ∈ K := by
    simp only [K, mem_closedBall, dist_zero_right]
    exact (hφ_bd x).1.trans (le_max_left R 0)
  have hg0 : |g (φ x)| ≤ B := (by simpa [Real.norm_eq_abs] using hb0 (φ x) hxK : |g (φ x)| ≤ b0).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hg1 : ‖fderiv ℝ g (φ x)‖ ≤ B := (hb1 (φ x) hxK).trans
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hg2 : ‖fderiv ℝ (fderiv ℝ g) (φ x)‖ ≤ B := (hb2 (φ x) hxK).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hfd_eq : ∀ y, fderiv ℝ (fun z => g (φ z)) y = (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y) :=
    fun y => fderiv_comp y (hg.differentiable (by norm_num) (φ y)) (hφ.differentiable (by norm_num) y)
  refine ⟨hg0.trans (le_max_left _ _), ?_, ?_⟩
  · rw [hfd_eq x]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hg1 (hφ_bd x).2.1 (norm_nonneg _) hB)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [funext hfd_eq]
    have hd1 : HasFDerivAt (fun y => fderiv ℝ g (φ y)) ((fderiv ℝ (fderiv ℝ g) (φ x)).comp (fderiv ℝ φ x)) x :=
      ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (φ x)).hasFDerivAt.comp x
        (hφ.differentiable (by norm_num) x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => fderiv ℝ φ y) (fderiv ℝ (fderiv ℝ φ) x) x :=
      ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    refine (ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _))) fun v => ?_)
    have hv := (hd1.clm_comp hd2).fderiv
    change ‖fderiv ℝ (fun y => (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y)) x v‖ ≤ _
    rw [hv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(fderiv ℝ (fderiv ℝ g) (φ x) (fderiv ℝ φ x v)).comp (fderiv ℝ φ x)‖ ≤
        B * Cφ ^ 2 * ‖v‖ := by
      have hφ1 := (hφ_bd x).2.1
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ g) (φ x) (fderiv ℝ φ x v)‖ * ‖fderiv ℝ φ x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) (φ x)‖ * (‖fderiv ℝ φ x‖ * ‖v‖)) * ‖fderiv ℝ φ x‖ := by
              gcongr
              exact ((fderiv ℝ (fderiv ℝ g) (φ x)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm v) (norm_nonneg _))
        _ ≤ (B * (Cφ * ‖v‖)) * Cφ := by gcongr
        _ = B * Cφ ^ 2 * ‖v‖ := by ring
    have t2 : ‖(fderiv ℝ g (φ x)).comp (fderiv ℝ (fderiv ℝ φ) x v)‖ ≤ B * Cφ * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ g (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) x v‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * (Cφ * ‖v‖) := mul_le_mul hg1
            (((fderiv ℝ (fderiv ℝ φ) x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hφ_bd x).2.2 (norm_nonneg v)))
            (norm_nonneg _) hB
        _ = B * Cφ * ‖v‖ := by ring
    have hleC : B * Cφ ^ 2 + B * Cφ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ B * Cφ ^ 2 * ‖v‖ + B * Cφ * ‖v‖ := by linarith
      _ = (B * Cφ ^ 2 + B * Cφ) * ‖v‖ := by ring
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hleC (norm_nonneg v)

theorem PolyC2.of_comp_poly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {φ : E → F}
    (hg : PolyC2 g) (hφ : ContDiff ℝ 2 φ)
    {Cφ : ℝ} {Mφ : ℕ} (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ x : E, ‖φ x‖ ≤ Cφ * (1 + ‖x‖) ^ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Cφ * (1 + ‖x‖) ^ Mφ ∧
      ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ Cφ * (1 + ‖x‖) ^ Mφ) :
    PolyC2 (fun x => g (φ x)) := by
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  let K := Cg * (1 + Cφ) ^ Mg
  have hK : 0 ≤ K := by positivity
  let C := max K (max (K * Cφ) (K * Cφ ^ 2 + K * Cφ))
  refine ⟨hcg.comp hφ, C, le_trans hK (le_max_left _ _), Mg * Mφ + 2 * Mφ, fun x => ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h1x_pos : 0 < 1 + ‖x‖ := by linarith
  have hnorm_phi : (1 + ‖φ x‖) ^ Mg ≤ (1 + Cφ) ^ Mg * (1 + ‖x‖) ^ (Mg * Mφ) := by
    have h1 : 1 + ‖φ x‖ ≤ (1 + Cφ) * (1 + ‖x‖) ^ Mφ := by
      have hp1 : 1 ≤ (1 + ‖x‖) ^ Mφ := one_le_pow₀ h1x
      linarith [(hφ_bd x).1]
    calc (1 + ‖φ x‖) ^ Mg ≤ ((1 + Cφ) * (1 + ‖x‖) ^ Mφ) ^ Mg := pow_le_pow_left₀ (by positivity) h1 Mg
      _ = (1 + Cφ) ^ Mg * (1 + ‖x‖) ^ (Mg * Mφ) := by rw [mul_pow, ← pow_mul, mul_comm Mφ Mg]
  have hg_at (q : ℝ) (hq : q ≤ Cg * (1 + ‖φ x‖) ^ Mg) : q ≤ K * (1 + ‖x‖) ^ (Mg * Mφ) :=
    hq.trans ((mul_le_mul_of_nonneg_left hnorm_phi hCg).trans_eq (by unfold K; ring))
  have hg0 := hg_at _ (hbg (φ x)).1
  have hg1 := hg_at _ (hbg (φ x)).2.1
  have hg2 := hg_at _ (hbg (φ x)).2.2
  have hfd_eq : ∀ y, fderiv ℝ (fun z => g (φ z)) y = (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y) :=
    fun y => fderiv_comp y (hcg.differentiable (by norm_num) (φ y)) (hφ.differentiable (by norm_num) y)
  have hpow_le1 : (1 + ‖x‖) ^ (Mg * Mφ) ≤ (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) :=
    pow_le_pow_right₀ h1x (by omega)
  have hpow_le2 : (1 + ‖x‖) ^ (Mg * Mφ + Mφ) ≤ (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) :=
    pow_le_pow_right₀ h1x (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact hg0.trans (mul_le_mul (le_max_left _ _) hpow_le1 (by positivity) (le_trans hK (le_max_left _ _)))
  · rw [hfd_eq x]
    have hb : ‖(fderiv ℝ g (φ x)).comp (fderiv ℝ φ x)‖ ≤ K * Cφ * (1 + ‖x‖) ^ (Mg * Mφ + Mφ) :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hg1 (hφ_bd x).2.1 (norm_nonneg _) (by positivity))).trans_eq
        (by rw [pow_add]; ring)
    exact hb.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpow_le2 (by positivity)
      (le_trans hK (le_max_left _ _)))
  · rw [funext hfd_eq]
    have hd1 : HasFDerivAt (fun y => fderiv ℝ g (φ y)) ((fderiv ℝ (fderiv ℝ g) (φ x)).comp (fderiv ℝ φ x)) x :=
      ((hcg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (φ x)).hasFDerivAt.comp x
        (hφ.differentiable (by norm_num) x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => fderiv ℝ φ y) (fderiv ℝ (fderiv ℝ φ) x) x :=
      ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [(hd1.clm_comp hd2).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(fderiv ℝ (fderiv ℝ g) (φ x) (fderiv ℝ φ x v)).comp (fderiv ℝ φ x)‖ ≤
        K * Cφ ^ 2 * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ g) (φ x) (fderiv ℝ φ x v)‖ * ‖fderiv ℝ φ x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) (φ x)‖ * (‖fderiv ℝ φ x‖ * ‖v‖)) * ‖fderiv ℝ φ x‖ := by
              gcongr
              exact ((fderiv ℝ (fderiv ℝ g) (φ x)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm v) (norm_nonneg _))
        _ ≤ (K * (1 + ‖x‖) ^ (Mg * Mφ) * (Cφ * (1 + ‖x‖) ^ Mφ * ‖v‖)) * (Cφ * (1 + ‖x‖) ^ Mφ) := by
              have hφ1 := (hφ_bd x).2.1
              gcongr
        _ = K * Cφ ^ 2 * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by
              rw [show Mg * Mφ + 2 * Mφ = Mg * Mφ + Mφ + Mφ by omega, pow_add, pow_add]; ring
    have t2 : ‖(fderiv ℝ g (φ x)).comp (fderiv ℝ (fderiv ℝ φ) x v)‖ ≤
        K * Cφ * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ g (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) x v‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K * (1 + ‖x‖) ^ (Mg * Mφ)) * (Cφ * (1 + ‖x‖) ^ Mφ * ‖v‖) :=
            mul_le_mul hg1 (((fderiv ℝ (fderiv ℝ φ) x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hφ_bd x).2.2 (norm_nonneg v)))
              (norm_nonneg _) (by positivity)
        _ = K * Cφ * (1 + ‖x‖) ^ (Mg * Mφ + Mφ) * ‖v‖ := by rw [pow_add]; ring
        _ ≤ K * Cφ * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by gcongr
    have hleC : K * Cφ ^ 2 + K * Cφ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ (K * Cφ ^ 2 + K * Cφ) * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by linarith
      _ ≤ C * (1 + ‖x‖) ^ (Mg * Mφ + 2 * Mφ) * ‖v‖ := by gcongr

theorem PolyC2.inv_of_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : PolyC2 f) {ε : ℝ} (hε : 0 < ε) (hlb : ∀ x : E, ε ≤ f x) :
    PolyC2 (fun x => (f x)⁻¹) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  have hne (x : E) : f x ≠ 0 := (lt_of_lt_of_le hε (hlb x)).ne'
  let K := max (ε⁻¹) (max (ε⁻¹ ^ 2 * C) (2 * ε⁻¹ ^ 3 * C ^ 2 + ε⁻¹ ^ 2 * C))
  refine ⟨hcf.inv hne, K, le_trans (inv_nonneg.mpr hε.le) (le_max_left _ _), 2 * M, fun x => ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hinv_le : (f x)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hlb x)
  have hinv_pos : 0 < (f x)⁻¹ := inv_pos.mpr (lt_of_lt_of_le hε (hlb x))
  have hpw : (1 + ‖x‖) ^ M ≤ (1 + ‖x‖) ^ (2 * M) := pow_le_pow_right₀ h1x (by omega)
  have hfd_eq : ∀ y, fderiv ℝ (fun z => (f z)⁻¹) y = -((f y)⁻¹ ^ 2) • fderiv ℝ f y := fun y => by
    have hh := ((hasDerivAt_inv (hne y)).comp_hasFDerivAt y (hcf.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ f) y = _
    rw [hh]; ext v; simp [sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hinv_pos]
    calc (f x)⁻¹ ≤ ε⁻¹ * 1 := by linarith
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) := mul_le_mul (le_max_left _ _) (one_le_pow₀ h1x) zero_le_one
          (le_trans (inv_nonneg.mpr hε.le) (le_max_left _ _))
  · rw [hfd_eq x, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (pow_pos hinv_pos 2)]
    calc (f x)⁻¹ ^ 2 * ‖fderiv ℝ f x‖
        ≤ ε⁻¹ ^ 2 * (C * (1 + ‖x‖) ^ M) := mul_le_mul (pow_le_pow_left₀ hinv_pos.le hinv_le 2) (hb x).2.1 (norm_nonneg _) (by positivity)
      _ = (ε⁻¹ ^ 2 * C) * (1 + ‖x‖) ^ M := by ring
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpw (by positivity)
          (le_trans (inv_nonneg.mpr hε.le) (le_max_left _ _))
  · rw [funext hfd_eq]
    have hsc_d : HasFDerivAt (fun y => -((f y)⁻¹ ^ 2))
        ((2 * (f x)⁻¹ ^ 3) • fderiv ℝ f x) x := by
      have h1 := ((hasDerivAt_inv (hne x)).comp_hasFDerivAt x (hcf.differentiable (by norm_num) x).hasFDerivAt)
      have h2 := (h1.pow 2).neg
      refine h2.congr_fderiv ?_
      ext v; simp
      field_simp [hne x]
    have hdf_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hcf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    have htot := (hsc_d.smul hdf_d).fderiv
    change ‖fderiv ℝ ((fun y => -((f y)⁻¹ ^ 2)) • fderiv ℝ f) x‖ ≤ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [htot]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(-((f x)⁻¹ ^ 2)) • (fderiv ℝ (fderiv ℝ f) x v)‖ ≤
        (ε⁻¹ ^ 2 * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (pow_pos hinv_pos 2)]
      calc (f x)⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x v‖
          ≤ ε⁻¹ ^ 2 * (C * (1 + ‖x‖) ^ M * ‖v‖) := mul_le_mul
              (pow_le_pow_left₀ hinv_pos.le hinv_le 2)
              (((fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x).2.2 (norm_nonneg v)))
              (norm_nonneg _) (by positivity)
        _ = (ε⁻¹ ^ 2 * C) * (1 + ‖x‖) ^ M * ‖v‖ := by ring
        _ ≤ (ε⁻¹ ^ 2 * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by gcongr
    have t2 : ‖((2 * (f x)⁻¹ ^ 3) • (fderiv ℝ f x v)) • fderiv ℝ f x‖ ≤
        (2 * ε⁻¹ ^ 3 * C ^ 2) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
      rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * (f x)⁻¹ ^ 3)]
      have hf1 : |fderiv ℝ f x v| ≤ C * (1 + ‖x‖) ^ M * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x).2.1 (norm_nonneg v))
      have hf1n : ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ M := (hb x).2.1
      calc _ ≤ (2 * ε⁻¹ ^ 3) * (C * (1 + ‖x‖) ^ M * ‖v‖) * (C * (1 + ‖x‖) ^ M) := by gcongr
        _ = (2 * ε⁻¹ ^ 3 * C ^ 2) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
              rw [show 2 * M = M + M by omega, pow_add]; ring
    have hK_ge : 2 * ε⁻¹ ^ 3 * C ^ 2 + ε⁻¹ ^ 2 * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ (2 * ε⁻¹ ^ 3 * C ^ 2 + ε⁻¹ ^ 2 * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
            have := add_le_add t1 t2; linarith
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by gcongr

theorem PolyC2.div_of_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : PolyC2 f) (hg : PolyC2 g) {ε : ℝ} (hε : 0 < ε) (hlb : ∀ x : E, ε ≤ g x) :
    PolyC2 (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv_of_lower hε hlb)

theorem PolyC2.sqrt_of_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : PolyC2 f) {ε : ℝ} (hε : 0 < ε) (hlb : ∀ x : E, ε ≤ f x) :
    PolyC2 (fun x => √(f x)) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  have hpos (x : E) : 0 < f x := lt_of_lt_of_le hε (hlb x)
  have hsq_pos : 0 < √ε := Real.sqrt_pos_of_pos hε
  let g_rec := fun x => (√(f x))⁻¹
  -- Use `of_comp_poly` on `s ↦ √s`? Even simpler: `f` has `PolyC2`, write `fderiv` directly.
  have hfd_eq : ∀ y, fderiv ℝ (fun z => √(f z)) y = ((2 * √(f y))⁻¹) • fderiv ℝ f y := fun y => by
    have hh := ((Real.hasDerivAt_sqrt (hpos y).ne').comp_hasFDerivAt y (hcf.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ (Real.sqrt ∘ f) y = _
    rw [hh]; ext v; simp [div_eq_mul_inv, mul_comm]
  have hsq_inv (x : E) : (2 * √(f x))⁻¹ ≤ (2 * √ε)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlb x)) (by norm_num))
  let K := max (1 + C) (max ((2 * √ε)⁻¹ * C) ((4 * √ε * ε)⁻¹ * C ^ 2 + (2 * √ε)⁻¹ * C))
  refine ⟨hcf.sqrt (fun x => (hpos x).ne'), K, le_trans (by linarith) (le_max_left _ _), 2 * M, fun x => ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpw : (1 + ‖x‖) ^ M ≤ (1 + ‖x‖) ^ (2 * M) := pow_le_pow_right₀ h1x (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq_le : √(f x) ≤ 1 + f x := by nlinarith [Real.sq_sqrt (hpos x).le, Real.sqrt_nonneg (f x)]
    calc √(f x) ≤ 1 + |f x| := hsq_le.trans (by linarith [le_abs_self (f x)])
      _ ≤ (1 + C) * (1 + ‖x‖) ^ M := by have := one_le_pow₀ h1x (n := M); linarith [(hb x).1]
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) := mul_le_mul (le_max_left _ _) hpw (by positivity) (le_trans (by linarith) (le_max_left _ _))
  · rw [hfd_eq x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (hpos x))))]
    calc (2 * √(f x))⁻¹ * ‖fderiv ℝ f x‖
        ≤ (2 * √ε)⁻¹ * (C * (1 + ‖x‖) ^ M) := mul_le_mul (hsq_inv x) (hb x).2.1 (norm_nonneg _) (by positivity)
      _ = ((2 * √ε)⁻¹ * C) * (1 + ‖x‖) ^ M := by ring
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpw (by positivity)
          (le_trans (by linarith) (le_max_left _ _))
  · rw [funext hfd_eq]
    have hsc_d : HasFDerivAt (fun y => (2 * √(f y))⁻¹)
        ((-(4 * √(f x) * f x)⁻¹) • fderiv ℝ f x) x := by
      have h1 := ((Real.hasDerivAt_sqrt (hpos x).ne').comp_hasFDerivAt x (hcf.differentiable (by norm_num) x).hasFDerivAt)
      have h2 := (hasDerivAt_inv (mul_ne_zero two_ne_zero (Real.sqrt_pos_of_pos (hpos x)).ne')).comp_hasFDerivAt x (h1.const_mul 2)
      refine h2.congr_fderiv ?_
      ext v; simp
      have hsq2 : √(f x) ^ 2 = f x := Real.sq_sqrt (hpos x).le
      field_simp [(Real.sqrt_pos_of_pos (hpos x)).ne', (hpos x).ne']
      rw [hsq2]; ring
    have hdf_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hcf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
    have htot := (hsc_d.smul hdf_d).fderiv
    change ‖fderiv ℝ ((fun y => (2 * √(f y))⁻¹) • fderiv ℝ f) x‖ ≤ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [htot]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(2 * √(f x))⁻¹ • (fderiv ℝ (fderiv ℝ f) x v)‖ ≤
        ((2 * √ε)⁻¹ * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (hpos x))))]
      calc (2 * √(f x))⁻¹ * ‖fderiv ℝ (fderiv ℝ f) x v‖
          ≤ (2 * √ε)⁻¹ * (C * (1 + ‖x‖) ^ M * ‖v‖) := mul_le_mul (hsq_inv x)
              (((fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x).2.2 (norm_nonneg v)))
              (norm_nonneg _) (by positivity)
        _ ≤ ((2 * √ε)⁻¹ * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
              rw [show (2 * √ε)⁻¹ * (C * (1 + ‖x‖) ^ M * ‖v‖) = ((2 * √ε)⁻¹ * C) * (1 + ‖x‖) ^ M * ‖v‖ by ring]; gcongr
    have hinv3 : (4 * √(f x) * f x)⁻¹ ≤ (4 * √ε * ε)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlb x)) (by norm_num))
        (hlb x) hε.le (by positivity))
    have t2 : ‖(-(4 * √(f x) * f x)⁻¹ • (fderiv ℝ f x v)) • fderiv ℝ f x‖ ≤
        ((4 * √ε * ε)⁻¹ * C ^ 2) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
      rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (hpos x))) (hpos x)))]
      have hf1 : |fderiv ℝ f x v| ≤ C * (1 + ‖x‖) ^ M * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb x).2.1 (norm_nonneg v))
      have hf1n : ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ M := (hb x).2.1
      calc _ ≤ (4 * √ε * ε)⁻¹ * (C * (1 + ‖x‖) ^ M * ‖v‖) * (C * (1 + ‖x‖) ^ M) := by gcongr
        _ = ((4 * √ε * ε)⁻¹ * C ^ 2) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
              rw [show 2 * M = M + M by omega, pow_add]; ring
    have hK_ge : (4 * √ε * ε)⁻¹ * C ^ 2 + (2 * √ε)⁻¹ * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ ((4 * √ε * ε)⁻¹ * C ^ 2 + (2 * √ε)⁻¹ * C) * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by
            have := add_le_add t1 t2; linarith
      _ ≤ K * (1 + ‖x‖) ^ (2 * M) * ‖v‖ := by gcongr

theorem PolyC2.parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hb : ∀ x : E, ∀ u ∈ Icc (0 : ℝ) 1,
      |G (x, u)| ≤ C * (1 + ‖x‖) ^ M ∧
      ‖fderiv ℝ G (x, u)‖ ≤ C * (1 + ‖x‖) ^ M ∧
      ‖fderiv ℝ (fderiv ℝ G) (x, u)‖ ≤ C * (1 + ‖x‖) ^ M) :
    PolyC2 (fun x : E => ∫ u in (0 : ℝ)..1, G (x, u)) := by
  let I : E → ℝ := fun x => ∫ u in (0 : ℝ)..1, G (x, u)
  let fx : E × ℝ → (E →L[ℝ] ℝ) := fun xu => (fderiv ℝ G xu).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let fxx : E × ℝ → (E →L[ℝ] E →L[ℝ] ℝ) := fun xu =>
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)) ∘L
      ((fderiv ℝ (fderiv ℝ G) xu).comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hinl_norm : ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hfx_norm (x : E) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖fx (x, u)‖ ≤ C * (1 + ‖x‖) ^ M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hinl_norm (norm_nonneg _)).trans (by simpa using (hb x u hu).2.1))
  have hfxx_norm (x : E) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖fxx (x, u)‖ ≤ C * (1 + ‖x‖) ^ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hv : ‖(v, (0 : ℝ))‖ = ‖v‖ := by simp
    have hw : ‖(w, (0 : ℝ))‖ = ‖w‖ := by simp
    calc ‖fxx (x, u) v w‖ = ‖fderiv ℝ (fderiv ℝ G) (x, u) (v, 0) (w, 0)‖ := rfl
      _ ≤ ‖fderiv ℝ (fderiv ℝ G) (x, u) (v, 0)‖ * ‖(w, (0 : ℝ))‖ := (fderiv ℝ (fderiv ℝ G) (x, u) (v, 0)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ G) (x, u)‖ * ‖(v, (0 : ℝ))‖) * ‖(w, (0 : ℝ))‖ := by gcongr; exact (fderiv ℝ (fderiv ℝ G) (x, u)).le_opNorm _
      _ ≤ C * (1 + ‖x‖) ^ M * ‖v‖ * ‖w‖ := by rw [hv, hw]; gcongr; exact (hb x u hu).2.2
  have hfx_fd (x : E) : HasFDerivAt I (∫ u in (0 : ℝ)..1, fx (x, u)) x := by
    have h1 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1) (f := fun y u => G (y, u)) (ball_mem_nhds x zero_lt_one)
      (hG.of_le (by norm_num)).contDiffOn
    have heq : (∫ u in (0 : ℝ)..1, fderiv ℝ (fun y => G (y, u)) x) = ∫ u in (0 : ℝ)..1, fx (x, u) :=
      intervalIntegral.integral_congr fun u _ => by
        have hinl : HasFDerivAt (fun y : E => (y, u)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
        exact ((hG.differentiable (by norm_num) (x, u)).hasFDerivAt.comp x hinl).fderiv
    rwa [heq] at h1
  have hfxx_fd (x : E) : HasFDerivAt (fderiv ℝ I) (∫ u in (0 : ℝ)..1, fxx (x, u)) x := by
    have hfx_eq : fderiv ℝ I = fun y => ∫ u in (0 : ℝ)..1, fx (y, u) := funext fun y => (hfx_fd y).fderiv
    rw [hfx_eq]
    have hfx_cd : ContDiff ℝ 1 fx :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp
        (hG.fderiv_right (m := 1) le_rfl)
    have h1 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1) (f := fun y u => fx (y, u)) (ball_mem_nhds x zero_lt_one) hfx_cd.contDiffOn
    have heq : (∫ u in (0 : ℝ)..1, fderiv ℝ (fun y => fx (y, u)) x) = ∫ u in (0 : ℝ)..1, fxx (x, u) :=
      intervalIntegral.integral_congr fun u _ =>
        (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).hasFDerivAt.comp x
          (((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, u)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)))).fderiv
    rwa [heq] at h1
  refine ⟨hG.parametric_intervalIntegral, C, hC, M, fun x => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => G (x, u)) (C := C * (1 + ‖x‖) ^ M) fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        simpa [Real.norm_eq_abs] using (hb x u ⟨hu.1.le, hu.2⟩).1
    simpa [I, Real.norm_eq_abs] using h
  · rw [(hfx_fd x).fderiv]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => fx (x, u)) (C := C * (1 + ‖x‖) ^ M) fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        exact hfx_norm x u ⟨hu.1.le, hu.2⟩
    simpa using h
  · rw [(hfxx_fd x).fderiv]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => fxx (x, u)) (C := C * (1 + ‖x‖) ^ M) fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        exact hfxx_norm x u ⟨hu.1.le, hu.2⟩
    simpa using h

/-- `PolyC2` for a `ContDiff ℝ 2` function composed with a pair of smooth compactly-supported clamps. -/
theorem PolyC2.of_clamped_plane {g : Plane → ℝ} {cl1 cl2 : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg : ContDiff ℝ 2 g) (h1 : ContDiff ℝ 2 cl1) (h2 : ContDiff ℝ 2 cl2)
    (hc1 : ∀ x, R < |x| → cl1 x = 0) (hc2 : ∀ y, R < |y| → cl2 y = 0) :
    PolyC2 (fun p : Plane => g (cl1 p.1, cl2 p.2)) := by
  have hcl_bd (cl : ℝ → ℝ) (hcl : ContDiff ℝ 2 cl) (hc : ∀ x, R < |x| → cl x = 0) :
      ∃ B ≥ 0, ∀ x : ℝ, |cl x| ≤ B ∧ ‖fderiv ℝ cl x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ cl) x‖ ≤ B := by
    let K := closedBall (0 : ℝ) (2 * R)
    obtain ⟨a0, ha0⟩ := (isCompact_closedBall (0 : ℝ) (2 * R)).exists_bound_of_continuousOn hcl.continuous.continuousOn
    obtain ⟨a1, ha1⟩ := (isCompact_closedBall (0 : ℝ) (2 * R)).exists_bound_of_continuousOn (hcl.fderiv_right (m := 1) le_rfl).continuous.continuousOn
    obtain ⟨a2, ha2⟩ := (isCompact_closedBall (0 : ℝ) (2 * R)).exists_bound_of_continuousOn
      ((hcl.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.continuousOn
    refine ⟨max 0 (max a0 (max a1 a2)), le_max_left _ _, fun x => ?_⟩
    by_cases hm : |x| ≤ 2 * R
    · have hx : x ∈ K := by simpa [K, mem_closedBall, Real.dist_eq] using hm
      exact ⟨(by simpa [Real.norm_eq_abs] using ha0 x hx : |cl x| ≤ a0).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (ha1 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
        (ha2 x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
    · have hlt : R < |x| := by linarith
      have heq : cl =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hlt) hc
      have hfd : fderiv ℝ cl =ᶠ[𝓝 x] fun _ => (0 : ℝ →L[ℝ] ℝ) := heq.eventuallyEq_nhds.mono fun y hy => by
        rw [hy.fderiv_eq]; simp
      refine ⟨by rw [hc x hlt, abs_zero]; exact le_max_left _ _, ?_, ?_⟩
      · rw [hfd.eq_of_nhds, norm_zero]; exact le_max_left _ _
      · rw [hfd.fderiv_eq, fderiv_const_apply]
        exact (norm_zero (E := ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).le.trans (le_max_left _ _)
  obtain ⟨B1, hB1, hB1_bd⟩ := hcl_bd cl1 h1 hc1
  obtain ⟨B2, hB2, hB2_bd⟩ := hcl_bd cl2 h2 hc2
  let φ : Plane → Plane := fun p => (cl1 p.1, cl2 p.2)
  have hφ : ContDiff ℝ 2 φ := (h1.comp contDiff_fst).prodMk (h2.comp contDiff_snd)
  refine PolyC2.of_comp_bounded (R := max B1 B2) (Cφ := B1 + B2) hg hφ (by positivity) fun p => ?_
  have hd_eq : ∀ q : Plane, fderiv ℝ φ q =
      (ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((fderiv ℝ cl1 q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((fderiv ℝ cl2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun q => by
    have hq := (((h1.differentiable (by norm_num) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
      ((h2.differentiable (by norm_num) q.2).hasFDerivAt.comp q hasFDerivAt_snd)).fderiv
    change fderiv ℝ (fun x : Plane => ((cl1 ∘ Prod.fst) x, (cl2 ∘ Prod.snd) x)) q = _
    rw [hq]; ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · change max ‖cl1 p.1‖ ‖cl2 p.2‖ ≤ max B1 B2
    have h1n : ‖cl1 p.1‖ ≤ B1 := by simpa [Real.norm_eq_abs] using (hB1_bd p.1).1
    have h2n : ‖cl2 p.2‖ ≤ B2 := by simpa [Real.norm_eq_abs] using (hB2_bd p.2).1
    exact max_le (h1n.trans (le_max_left _ _)) (h2n.trans (le_max_right _ _))
  · rw [hd_eq p]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_eq : ‖v‖ = max ‖v.1‖ ‖v.2‖ := rfl
    rw [hv_eq]
    have happ : ‖((ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((fderiv ℝ cl1 p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((fderiv ℝ cl2 p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) v‖ =
        max ‖fderiv ℝ cl1 p.1 v.1‖ ‖fderiv ℝ cl2 p.2 v.2‖ := by
      simp [Prod.norm_def]
    rw [happ]
    exact max_le
      (((fderiv ℝ cl1 p.1).le_opNorm v.1).trans (by nlinarith [(hB1_bd p.1).2.1, le_max_left ‖v.1‖ ‖v.2‖, norm_nonneg v.1]))
      (((fderiv ℝ cl2 p.2).le_opNorm v.2).trans (by nlinarith [(hB2_bd p.2).2.1, le_max_right ‖v.1‖ ‖v.2‖, norm_nonneg v.2]))
  · rw [funext hd_eq]
    have hd1 : HasFDerivAt (fun q : Plane => (fderiv ℝ cl1 q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)) ∘L
          ((fderiv ℝ (fderiv ℝ cl1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
      ((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.comp p
        (((h1.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst)
    have hd2 : HasFDerivAt (fun q : Plane => (fderiv ℝ cl2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)) ∘L
          ((fderiv ℝ (fderiv ℝ cl2) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      ((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp p
        (((h2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have hsum_fd := (((ContinuousLinearMap.compL ℝ Plane ℝ Plane) (ContinuousLinearMap.inl ℝ ℝ ℝ)).hasFDerivAt.comp p hd1).add
      (((ContinuousLinearMap.compL ℝ Plane ℝ Plane) (ContinuousLinearMap.inr ℝ ℝ ℝ)).hasFDerivAt.comp p hd2)
    have hfd_p : fderiv ℝ (fun q : Plane =>
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((fderiv ℝ cl1 q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((fderiv ℝ cl2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p = _ :=
      hsum_fd.fderiv
    rw [hfd_p]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hev : ((((ContinuousLinearMap.compL ℝ Plane ℝ Plane) (ContinuousLinearMap.inl ℝ ℝ ℝ)).comp
          (((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
            ((fderiv ℝ (fderiv ℝ cl1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        ((ContinuousLinearMap.compL ℝ Plane ℝ Plane) (ContinuousLinearMap.inr ℝ ℝ ℝ)).comp
          (((ContinuousLinearMap.compL ℝ Plane ℝ ℝ).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            ((fderiv ℝ (fderiv ℝ cl2) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) v) w =
        (fderiv ℝ (fderiv ℝ cl1) p.1 v.1 w.1, fderiv ℝ (fderiv ℝ cl2) p.2 v.2 w.2) := by
      ext <;> simp
    change ‖(_ : Plane)‖ ≤ _
    rw [hev]
    have hb_coord1 : ‖fderiv ℝ (fderiv ℝ cl1) p.1 v.1 w.1‖ ≤
        (B1 + B2) * max ‖v.1‖ ‖v.2‖ * max ‖w.1‖ ‖w.2‖ := by
      have h1 := ((fderiv ℝ (fderiv ℝ cl1) p.1 v.1).le_opNorm w.1).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ cl1) p.1).le_opNorm v.1) (norm_nonneg w.1))
      have hle1 : ‖fderiv ℝ (fderiv ℝ cl1) p.1‖ ≤ B1 + B2 := by linarith [(hB1_bd p.1).2.2, hB2]
      exact h1.trans (mul_le_mul (mul_le_mul hle1 (le_max_left _ _) (norm_nonneg _) (by positivity))
        (le_max_left _ _) (norm_nonneg _) (by positivity))
    have hb_coord2 : ‖fderiv ℝ (fderiv ℝ cl2) p.2 v.2 w.2‖ ≤
        (B1 + B2) * max ‖v.1‖ ‖v.2‖ * max ‖w.1‖ ‖w.2‖ := by
      have h2 := ((fderiv ℝ (fderiv ℝ cl2) p.2 v.2).le_opNorm w.2).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ cl2) p.2).le_opNorm v.2) (norm_nonneg w.2))
      have hle2 : ‖fderiv ℝ (fderiv ℝ cl2) p.2‖ ≤ B1 + B2 := by linarith [(hB2_bd p.2).2.2, hB1]
      exact h2.trans (mul_le_mul (mul_le_mul hle2 (le_max_right _ _) (norm_nonneg _) (by positivity))
        (le_max_right _ _) (norm_nonneg _) (by positivity))
    exact max_le hb_coord1 hb_coord2

theorem PolyC2.of_clamped_plane_fst {g : Plane → ℝ} {cl1 cl2 : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg : ContDiff ℝ 2 g) (h1 : ContDiff ℝ 2 cl1) (h2 : ContDiff ℝ 2 cl2)
    (hc1 : ∀ x, R < |x| → cl1 x = 0) (hc2 : ∀ y, R < |y| → cl2 y = 0) :
    PolyC2 (fun p : Plane => g (cl1 p.1, cl2 p.2)) :=
  PolyC2.of_clamped_plane hR hg h1 h2 hc1 hc2

/-! #### General-order polynomial-growth `C^K` functions (`PolyC`) -/

/-- Globally `C^K` maps whose iterated Fréchet derivatives up to order `K` grow polynomially. -/
def PolyC {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ (K : WithTop ℕ∞) f ∧
  ∃ C ≥ 0, ∃ M : ℕ, ∀ x : E, ∀ n ≤ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ M

section PolyCCombinators

private lemma norm_iteratedFDeriv_add_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K n : ℕ} {f g : E → F}
    (hf : ContDiff ℝ (K : WithTop ℕ∞) f) (hg : ContDiff ℝ (K : WithTop ℕ∞) g)
    (hn : n ≤ K) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  have heq : iteratedFDeriv ℝ n (fun y => f y + g y) x =
      iteratedFDeriv ℝ n f x + iteratedFDeriv ℝ n g x :=
    iteratedFDeriv_add_apply (hf.contDiffAt.of_le (Nat.cast_le.mpr hn))
      (hg.contDiffAt.of_le (Nat.cast_le.mpr hn))
  rw [heq]; exact norm_add_le _ _

private lemma norm_iteratedFDeriv_neg_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F} (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => -f y) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  change ‖iteratedFDeriv ℝ n (-f) x‖ = _
  rw [iteratedFDeriv_neg_apply, norm_neg]

private lemma contDiff_iteratedFDeriv_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    ∀ n m : ℕ, ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) f →
      ContDiff ℝ (m : WithTop ℕ∞) (iteratedFDeriv ℝ n f)
  | 0, m, hf => by
    have heq : iteratedFDeriv ℝ 0 f =
        (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap ∘ f :=
      funext fun x => ContinuousMultilinearMap.ext fun _ => rfl
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
      (hf.of_le (Nat.cast_le.mpr (by omega)))
  | n + 1, m, hf => by
    have hprev : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ n f) :=
      contDiff_iteratedFDeriv_nat n (m + 1) (by
        convert hf using 2; omega)
    have hfd : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ (iteratedFDeriv ℝ n f)) :=
      hprev.fderiv_right (m := (m : WithTop ℕ∞)) (by rw [← Nat.cast_succ])
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hfd

private lemma norm_iteratedFDeriv_clm_comp_right_le {G E F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K n : ℕ} (L : G →L[ℝ] E) {f : E → F}
    (hf : ContDiff ℝ (K : WithTop ℕ∞) f) (hn : n ≤ K) (x : G) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf x (Nat.cast_le.mpr hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_fin, le_refl]

theorem PolyC.of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K K' : ℕ} {f : E → F}
    (hf : PolyC K f) (hle : K' ≤ K) : PolyC K' f := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  exact ⟨hcf.of_le (Nat.cast_le.mpr hle), C, hC, M, fun x n hn => hb x n (hn.trans hle)⟩

theorem PolyC.const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : ℕ) (c : F) :
    PolyC K (fun _ : E => c) := by
  refine ⟨contDiff_const, ‖c‖, norm_nonneg c, 0, fun x n _ => ?_⟩
  simp only [pow_zero, mul_one]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) c]; simp

theorem PolyC.of_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : ℕ) (L : E →L[ℝ] F) :
    PolyC K (fun x => L x) := by
  refine ⟨L.contDiff, ‖L‖, norm_nonneg L, 1, fun x n _ => ?_⟩
  simp only [pow_one]
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv]
    nlinarith [norm_nonneg L, norm_nonneg x]
  | n + 2 =>
    have h0 : iteratedFDeriv ℝ (n + 2) (fun y => L y) x = 0 := by
      have hf1 : fderiv ℝ (fun y => L y) = fun _ => L := funext fun y => L.fderiv
      have hnorm : ‖iteratedFDeriv ℝ (n + 2) (fun y => L y) x‖ = 0 := by
        rw [← norm_iteratedFDeriv_fderiv (n := n + 1), hf1,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) L]; simp
      exact norm_eq_zero.mp hnorm
    rw [h0, norm_zero]; positivity

theorem PolyC.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f g : E → F}
    (hf : PolyC K f) (hg : PolyC K g) : PolyC K (fun x => f x + g x) := by
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  refine ⟨hcf.add hcg, Cf + Cg, add_nonneg hCf hCg, max Mf Mg, fun x n hn => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpf : (1 + ‖x‖) ^ Mf ≤ (1 + ‖x‖) ^ max Mf Mg := pow_le_pow_right₀ h1 (le_max_left _ _)
  have hpg : (1 + ‖x‖) ^ Mg ≤ (1 + ‖x‖) ^ max Mf Mg := pow_le_pow_right₀ h1 (le_max_right _ _)
  refine (norm_iteratedFDeriv_add_le hcf hcg hn x).trans ?_
  calc ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖
      ≤ Cf * (1 + ‖x‖) ^ Mf + Cg * (1 + ‖x‖) ^ Mg := add_le_add (hbf x n hn) (hbg x n hn)
    _ ≤ Cf * (1 + ‖x‖) ^ max Mf Mg + Cg * (1 + ‖x‖) ^ max Mf Mg :=
        add_le_add (mul_le_mul_of_nonneg_left hpf hCf) (mul_le_mul_of_nonneg_left hpg hCg)
    _ = (Cf + Cg) * (1 + ‖x‖) ^ max Mf Mg := by ring

theorem PolyC.neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f : E → F}
    (hf : PolyC K f) : PolyC K (fun x => -f x) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  exact ⟨hcf.neg, C, hC, M, fun x n hn => by rw [norm_iteratedFDeriv_neg_eq]; exact hb x n hn⟩

theorem PolyC.sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f g : E → F}
    (hf : PolyC K f) (hg : PolyC K g) : PolyC K (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem PolyC.clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} (L : F →L[ℝ] G) {f : E → F} (hf : PolyC K f) :
    PolyC K (fun x => L (f x)) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  refine ⟨L.contDiff.comp hcf, ‖L‖ * C, by positivity, M, fun x n hn => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (f := f) (x := x) (n := n) hcf.contDiffAt (Nat.cast_le.mpr hn)
  exact h.trans ((mul_le_mul_of_nonneg_left (hb x n hn) (norm_nonneg L)).trans_eq (by ring))

theorem PolyC.prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {f : E → F} {g : E → G} (hf : PolyC K f) (hg : PolyC K g) :
    PolyC K (fun x => (f x, g x)) := by
  have h1 := hf.clm_comp (ContinuousLinearMap.inl ℝ F G)
  have h2 := hg.clm_comp (ContinuousLinearMap.inr ℝ F G)
  have heq : (fun x => (f x, g x)) =
      fun x => ContinuousLinearMap.inl ℝ F G (f x) + ContinuousLinearMap.inr ℝ F G (g x) := by
    funext x; ext <;> simp
  rw [heq]; exact h1.add h2

theorem PolyC.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {f g : E → ℝ} (hf : PolyC K f) (hg : PolyC K g) :
    PolyC K (fun x => f x * g x) := by
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  refine ⟨hcf.mul hcg, (2 : ℝ) ^ K * Cf * Cg, by positivity, Mf + Mg, fun x n hn => ?_⟩
  have hle := norm_iteratedFDeriv_mul_le hcf hcg x (Nat.cast_le.mpr hn)
  have hpw : (1 + ‖x‖) ^ Mf * (1 + ‖x‖) ^ Mg = (1 + ‖x‖) ^ (Mf + Mg) := (pow_add _ _ _).symm
  have hterm : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hbf x i (hi_le.trans hn)
    have h2 := hbg x (n - i) ((Nat.sub_le n i).trans hn)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
        = (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖) := by ring
      _ ≤ (n.choose i : ℝ) * (Cf * (1 + ‖x‖) ^ Mf * (Cg * (1 + ‖x‖) ^ Mg)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ = (n.choose i : ℝ) * (Cf * Cg * (1 + ‖x‖) ^ (Mf + Mg)) := by rw [← hpw]; ring
  have hsum_ch : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hn
  refine hle.trans (hterm.trans ?_)
  rw [hsum_ch]
  exact (mul_le_mul_of_nonneg_right h2le (by positivity)).trans_eq (by ring)

theorem PolyC.pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {f : E → ℝ} (hf : PolyC K f) : ∀ m : ℕ, PolyC K (fun x => f x ^ m)
  | 0 => by simpa only [pow_zero] using PolyC.const K (1 : ℝ)
  | m + 1 => by simpa only [pow_succ] using (hf.pow m).mul hf

theorem PolyC.const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (c : ℝ) {f : E → ℝ} (hf : PolyC K f) : PolyC K (fun x => c * f x) :=
  (PolyC.const K c).mul hf

theorem PolyC.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {g : F → G} {f : E → F} (hg : PolyC K g) (hf : PolyC K f) :
    PolyC K (fun x => g (f x)) := by
  obtain ⟨hcg, Cg, hCg, Mg, hbg⟩ := hg
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  let D_base := max Cf 1
  have hDb_pos : 1 ≤ D_base := le_max_right _ _
  let C_g' := Cg * (1 + Cf) ^ Mg
  refine ⟨hcg.comp hcf, (K.factorial : ℝ) * C_g' * D_base ^ K, by positivity, Mg * Mf + K * Mf, fun x n hn => ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hfx_le : 1 + ‖f x‖ ≤ (1 + Cf) * (1 + ‖x‖) ^ Mf := by
    have h0 : ‖f x‖ ≤ Cf * (1 + ‖x‖) ^ Mf := by
      simpa only [norm_iteratedFDeriv_zero] using hbf x 0 (Nat.zero_le K)
    have h1p : 1 ≤ (1 + ‖x‖) ^ Mf := one_le_pow₀ h1x
    linarith [h0, h1p]
  have hC_bd (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C_g' * (1 + ‖x‖) ^ (Mg * Mf) := by
    calc ‖iteratedFDeriv ℝ i g (f x)‖
        ≤ Cg * (1 + ‖f x‖) ^ Mg := hbg (f x) i (hi.trans hn)
      _ ≤ Cg * ((1 + Cf) * (1 + ‖x‖) ^ Mf) ^ Mg :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfx_le Mg) hCg
      _ = C_g' * (1 + ‖x‖) ^ (Mg * Mf) := by
          unfold C_g'; rw [mul_pow, ← pow_mul, mul_comm Mf Mg]; ring
  let D_x := D_base * (1 + ‖x‖) ^ Mf
  have hDx1 : 1 ≤ D_x := one_le_mul_of_one_le_of_one_le hDb_pos (one_le_pow₀ h1x)
  have hD_bd (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i f x‖ ≤ D_x ^ i := by
    have h1 := hbf x i (hin.trans hn)
    have h2 : Cf * (1 + ‖x‖) ^ Mf ≤ D_x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact h1.trans (h2.trans (le_self_pow₀ hDx1 (by omega)))
  have hcomp := norm_iteratedFDeriv_comp_le hcg hcf (Nat.cast_le.mpr hn) x hC_bd hD_bd
  have hfac : (n.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hn
  have hDx_n : D_x ^ n ≤ D_base ^ K * (1 + ‖x‖) ^ (K * Mf) := by
    calc D_x ^ n ≤ D_x ^ K := pow_le_pow_right₀ hDx1 hn
      _ = D_base ^ K * (1 + ‖x‖) ^ (K * Mf) := by unfold D_x; rw [mul_pow, ← pow_mul, mul_comm Mf K]
  calc ‖iteratedFDeriv ℝ n (g ∘ f) x‖
      ≤ (n.factorial : ℝ) * (C_g' * (1 + ‖x‖) ^ (Mg * Mf)) * D_x ^ n := hcomp
    _ ≤ (K.factorial : ℝ) * (C_g' * (1 + ‖x‖) ^ (Mg * Mf)) * (D_base ^ K * (1 + ‖x‖) ^ (K * Mf)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hDx_n (by positivity) (by positivity)
    _ = (K.factorial : ℝ) * C_g' * D_base ^ K * (1 + ‖x‖) ^ (Mg * Mf + K * Mf) := by
        rw [pow_add]; ring

theorem PolyC.of_bounded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f : E → F}
    (hcf : ContDiff ℝ (K : WithTop ℕ∞) f)
    (hb : ∃ B ≥ 0, ∀ x : E, ∀ n ≤ K, ‖iteratedFDeriv ℝ n f x‖ ≤ B) : PolyC K f := by
  obtain ⟨B, hB, hbd⟩ := hb
  exact ⟨hcf, B, hB, 0, fun x n hn => by simpa only [pow_zero, mul_one] using hbd x n hn⟩

private lemma compact_iteratedFDeriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f : E → F} {s : Set E}
    (hcf : ContDiff ℝ (K : WithTop ℕ∞) f) (hs : IsCompact s) :
    ∃ B ≥ 0, ∀ x ∈ s, ∀ n ≤ K, ‖iteratedFDeriv ℝ n f x‖ ≤ B := by
  have hsingle (n : ℕ) (hn : n ≤ K) : ∃ B ≥ 0, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ B := by
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ n f x‖) :=
      (hcf.continuous_iteratedFDeriv (Nat.cast_le.mpr hn)).norm
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have := hB x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  choose Bf hBf_nn hBf using fun n : Fin (K + 1) => hsingle n.val (Nat.lt_succ_iff.mp n.isLt)
  refine ⟨∑ n : Fin (K + 1), Bf n, Finset.sum_nonneg fun n _ => hBf_nn n, fun x hx n hn => ?_⟩
  let fn : Fin (K + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  exact (hBf fn x hx).trans (Finset.single_le_sum (fun m _ => hBf_nn m) (Finset.mem_univ fn))

theorem PolyC.of_const_outside_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ} {f : E → F} {c : F} {R : ℝ}
    (hcf : ContDiff ℝ (K : WithTop ℕ∞) f) (hout : ∀ x : E, R ≤ ‖x‖ → f x = c) : PolyC K f := by
  let R' := max R 0 + 1
  obtain ⟨B, hB, hbd⟩ := compact_iteratedFDeriv_bound hcf (isCompact_closedBall (0 : E) R')
  refine PolyC.of_bounded hcf ⟨max B ‖c‖, le_max_of_le_left hB, fun x n hn => ?_⟩
  by_cases hx : ‖x‖ ≤ R'
  · have hm : x ∈ closedBall (0 : E) R' := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (hbd x hm n hn).trans (le_max_left _ _)
  · have hlt : R < ‖x‖ := by
      have : max R 0 ≤ R' := by unfold R'; linarith
      linarith [le_max_left R 0]
    have heq : f =ᶠ[𝓝 x] fun _ => c :=
      (continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds hlt)).mono fun y hy => hout y hy.le
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]; exact le_max_right _ _
    | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) c]; simp

theorem PolyC.of_comp_compact {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : ℕ} {g : F → G} {f : E → F} {R : ℝ}
    (hcg : ContDiff ℝ (K : WithTop ℕ∞) g) (hf : PolyC K f) (hbd : ∀ x : E, ‖f x‖ ≤ R) :
    PolyC K (fun x => g (f x)) := by
  obtain ⟨B, hB, hBg⟩ := compact_iteratedFDeriv_bound hcg (isCompact_closedBall (0 : F) R)
  obtain ⟨hcf, Cf, hCf, Mf, hbf⟩ := hf
  let D_base := max Cf 1
  have hDb_pos : 1 ≤ D_base := le_max_right _ _
  refine ⟨hcg.comp hcf, (K.factorial : ℝ) * B * D_base ^ K, by positivity, K * Mf, fun x n hn => ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hC_bd (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B :=
    hBg (f x) (by simpa [mem_closedBall, dist_zero_right] using hbd x) i (hi.trans hn)
  let D_x := D_base * (1 + ‖x‖) ^ Mf
  have hDx1 : 1 ≤ D_x := one_le_mul_of_one_le_of_one_le hDb_pos (one_le_pow₀ h1x)
  have hD_bd (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i f x‖ ≤ D_x ^ i := by
    have h1 := hbf x i (hin.trans hn)
    have h2 : Cf * (1 + ‖x‖) ^ Mf ≤ D_x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact h1.trans (h2.trans (le_self_pow₀ hDx1 (by omega)))
  have hcomp := norm_iteratedFDeriv_comp_le hcg hcf (Nat.cast_le.mpr hn) x hC_bd hD_bd
  have hfac : (n.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hn
  have hDx_n : D_x ^ n ≤ D_base ^ K * (1 + ‖x‖) ^ (K * Mf) := by
    calc D_x ^ n ≤ D_x ^ K := pow_le_pow_right₀ hDx1 hn
      _ = D_base ^ K * (1 + ‖x‖) ^ (K * Mf) := by unfold D_x; rw [mul_pow, ← pow_mul, mul_comm Mf K]
  calc ‖iteratedFDeriv ℝ n (g ∘ f) x‖
      ≤ (n.factorial : ℝ) * B * D_x ^ n := hcomp
    _ ≤ (K.factorial : ℝ) * B * (D_base ^ K * (1 + ‖x‖) ^ (K * Mf)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hB) hDx_n (by positivity) (by positivity)
    _ = (K.factorial : ℝ) * B * D_base ^ K * (1 + ‖x‖) ^ (K * Mf) := by ring

theorem PolyC.of_plane_clamped {K : ℕ} {f : Plane → ℝ} {Rx Ry : ℝ}
    (hcf : ContDiff ℝ (K : WithTop ℕ∞) f) (hRx : 0 < Rx) (hRy : 0 < Ry)
    (hx_cl : ∀ x y : ℝ, Rx ≤ |x| → f (x, y) = f (Rx + 1, y))
    (hy_cl : ∀ x y : ℝ, Ry ≤ |y| → f (x, y) = f (x, Ry + 1)) : PolyC K f := by
  let S : Set Plane := Icc (-(Rx + 1)) (Rx + 1) ×ˢ Icc (-(Ry + 1)) (Ry + 1)
  obtain ⟨B, hB, hbd⟩ := compact_iteratedFDeriv_bound hcf (isCompact_Icc.prod isCompact_Icc)
  have hslice_x (y : ℝ) (n : ℕ) (hn : n ≤ K) (x : ℝ) :
      ‖iteratedFDeriv ℝ n (fun t : ℝ => f (t, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ := by
    let inl : ℝ →L[ℝ] Plane := ContinuousLinearMap.inl ℝ ℝ ℝ
    have heq : (fun t : ℝ => f (t, y)) = (fun z : Plane => f (z + (0, y))) ∘ inl := by
      funext t; change f (t, y) = f ((t, 0) + (0, y)); congr 1; ext <;> simp
    rw [heq]
    have htr : iteratedFDeriv ℝ n ((fun z : Plane => f (z + (0, y))) ∘ inl) x =
        (iteratedFDeriv ℝ n (fun z : Plane => f (z + (0, y))) (inl x)).compContinuousLinearMap fun _ => inl :=
      inl.iteratedFDeriv_comp_right (hcf.comp (contDiff_id.add contDiff_const)) x (Nat.cast_le.mpr hn)
    rw [htr]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDeriv_comp_add_right]
    have hpt : inl x + (0, y) = (x, y) := by ext <;> simp [inl]
    rw [hpt]
    have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
      change max ‖t‖ ‖(0 : ℝ)‖ ≤ 1 * ‖t‖; simp
    calc ‖iteratedFDeriv ℝ n f (x, y)‖ * ∏ _i : Fin n, ‖inl‖
        ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ * 1 := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hinl) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ n f (x, y)‖ := mul_one _
  have hslice_y (x : ℝ) (n : ℕ) (hn : n ≤ K) (y : ℝ) :
      ‖iteratedFDeriv ℝ n (fun t : ℝ => f (x, t)) y‖ ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ := by
    let inr : ℝ →L[ℝ] Plane := ContinuousLinearMap.inr ℝ ℝ ℝ
    have heq : (fun t : ℝ => f (x, t)) = (fun z : Plane => f (z + (x, 0))) ∘ inr := by
      funext t; change f (x, t) = f ((0, t) + (x, 0)); congr 1; ext <;> simp
    rw [heq]
    have htr : iteratedFDeriv ℝ n ((fun z : Plane => f (z + (x, 0))) ∘ inr) y =
        (iteratedFDeriv ℝ n (fun z : Plane => f (z + (x, 0))) (inr y)).compContinuousLinearMap fun _ => inr :=
      inr.iteratedFDeriv_comp_right (hcf.comp (contDiff_id.add contDiff_const)) y (Nat.cast_le.mpr hn)
    rw [htr]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDeriv_comp_add_right]
    have hpt : inr y + (x, 0) = (x, y) := by ext <;> simp [inr]
    rw [hpt]
    have hinr : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
      change max ‖(0 : ℝ)‖ ‖t‖ ≤ 1 * ‖t‖; simp
    calc ‖iteratedFDeriv ℝ n f (x, y)‖ * ∏ _i : Fin n, ‖inr‖
        ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ * 1 := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hinr) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ n f (x, y)‖ := mul_one _
  refine PolyC.of_bounded hcf ⟨B, hB, fun ⟨x, y⟩ n hn => ?_⟩
  by_cases hx : |x| ≤ Rx + 1
  · by_cases hy : |y| ≤ Ry + 1
    · exact hbd (x, y) ⟨abs_le.mp hx, abs_le.mp hy⟩ n hn
    · have hy_gt : Ry < |y| := by linarith
      have heq : f =ᶠ[𝓝 (x, y)] (fun t : ℝ => f (t, Ry + 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ :=
        (continuous_snd.continuousAt.abs.tendsto.eventually (Ioi_mem_nhds hy_gt)).mono fun p hp => hy_cl p.1 p.2 hp.le
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
      have hfst_n : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
          rw [one_mul]; exact le_max_left ‖p.1‖ ‖p.2‖
      have h1 := norm_iteratedFDeriv_clm_comp_right_le (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (f := fun t : ℝ => f (t, Ry + 1))
        (hcf.comp (contDiff_id.prodMk (contDiff_const (c := Ry + 1)))) hn (x, y)
      refine h1.trans ?_
      have hpow : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hfst_n
      calc ‖iteratedFDeriv ℝ n (fun t : ℝ => f (t, Ry + 1)) x‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ n
          ≤ ‖iteratedFDeriv ℝ n (fun t : ℝ => f (t, Ry + 1)) x‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n (fun t : ℝ => f (t, Ry + 1)) x‖ := mul_one _
        _ ≤ ‖iteratedFDeriv ℝ n f (x, Ry + 1)‖ := hslice_x (Ry + 1) n hn x
        _ ≤ B := hbd (x, Ry + 1) ⟨abs_le.mp hx, ⟨by linarith, le_rfl⟩⟩ n hn
  · have hx_gt : Rx < |x| := by linarith
    by_cases hy : |y| ≤ Ry + 1
    · have heq : f =ᶠ[𝓝 (x, y)] (fun t : ℝ => f (Rx + 1, t)) ∘ ContinuousLinearMap.snd ℝ ℝ ℝ :=
        (continuous_fst.continuousAt.abs.tendsto.eventually (Ioi_mem_nhds hx_gt)).mono fun p hp => hx_cl p.1 p.2 hp.le
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
      have hsnd_n : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
          rw [one_mul]; exact le_max_right ‖p.1‖ ‖p.2‖
      have h1 := norm_iteratedFDeriv_clm_comp_right_le (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (f := fun t : ℝ => f (Rx + 1, t))
        (hcf.comp ((contDiff_const (c := Rx + 1)).prodMk contDiff_id)) hn (x, y)
      refine h1.trans ?_
      have hpow : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hsnd_n
      calc ‖iteratedFDeriv ℝ n (fun t : ℝ => f (Rx + 1, t)) y‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ^ n
          ≤ ‖iteratedFDeriv ℝ n (fun t : ℝ => f (Rx + 1, t)) y‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n (fun t : ℝ => f (Rx + 1, t)) y‖ := mul_one _
        _ ≤ ‖iteratedFDeriv ℝ n f (Rx + 1, y)‖ := hslice_y (Rx + 1) n hn y
        _ ≤ B := hbd (Rx + 1, y) ⟨⟨by linarith, le_rfl⟩, abs_le.mp hy⟩ n hn
    · have hy_gt : Ry < |y| := by linarith
      have heq : f =ᶠ[𝓝 (x, y)] fun _ => f (Rx + 1, Ry + 1) :=
        ((continuous_fst.continuousAt.abs.tendsto.eventually (Ioi_mem_nhds hx_gt)).and
         (continuous_snd.continuousAt.abs.tendsto.eventually (Ioi_mem_nhds hy_gt))).mono
          fun p ⟨h1, h2⟩ => (hx_cl p.1 p.2 h1.le).trans (hy_cl (Rx + 1) p.2 h2.le)
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have := hbd (Rx + 1, Ry + 1) ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩ 0 (Nat.zero_le K)
        rwa [norm_iteratedFDeriv_zero] at this
      | succ n =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp [hB]

theorem PolyC.fst_deriv_plane {K : ℕ} {f : Plane → ℝ} (hf : PolyC (K + 1) f) :
    PolyC K (fun p : Plane => deriv (fun t => f (t, p.2)) p.1) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  let ev : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)
  have heq : (fun p : Plane => deriv (fun t => f (t, p.2)) p.1) = fun p : Plane => ev (fderiv ℝ f p) := by
    funext ⟨x, y⟩
    have hd := (hcf.differentiable (by simp) (x, y)).hasFDerivAt
    exact (hd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).deriv
  rw [heq]
  have hfd_cd : ContDiff ℝ (K : WithTop ℕ∞) (fderiv ℝ f) :=
    hcf.fderiv_right (m := (K : WithTop ℕ∞)) (by rw [← Nat.cast_succ])
  refine ⟨ev.contDiff.comp hfd_cd, ‖ev‖ * C, by positivity, M, fun p n hn => ?_⟩
  have h1 := ev.norm_iteratedFDeriv_comp_left (x := p) hfd_cd.contDiffAt (Nat.cast_le.mpr hn)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (hb p (n + 1) (Nat.succ_le_succ hn)) (norm_nonneg ev)).trans_eq (by ring))

private lemma iteratedFDeriv_parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : ℕ} {f : E × ℝ → ℝ} {a b : ℝ} (hcf : ContDiff ℝ (K : WithTop ℕ∞) f) :
    ∀ n ≤ K, ∀ x : E,
      iteratedFDeriv ℝ n (fun y => ∫ t in a..b, f (y, t)) x =
        ∫ t in a..b, iteratedFDeriv ℝ n (fun y => f (y, t)) x := by
  intro n
  induction n with
  | zero =>
    intro _ x
    let iso := (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry
    have hcomm := iso.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (f := fun t : ℝ => f (x, t)) (a := a) (b := b)
    have hlhs : iteratedFDeriv ℝ 0 (fun y => ∫ t in a..b, f (y, t)) x = iso (∫ t in a..b, f (x, t)) :=
      ContinuousMultilinearMap.ext fun _ => rfl
    rw [hlhs, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ => ContinuousMultilinearMap.ext fun _ => rfl
  | succ n ih =>
    intro hn x
    have ih_eq : iteratedFDeriv ℝ n (fun y => ∫ t in a..b, f (y, t)) =
        fun y => ∫ t in a..b, iteratedFDeriv ℝ n (fun z => f (z, t)) y :=
      funext fun y => ih (Nat.le_of_succ_le hn) y
    let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    have hslice_eq (y : E) (t : ℝ) :
        iteratedFDeriv ℝ n (fun z => f (z, t)) y =
          (iteratedFDeriv ℝ n f (y, t)).compContinuousLinearMap fun _ => inl := by
      have heq : (fun z : E => f (z, t)) = (fun w : E × ℝ => f (w + (0, t))) ∘ inl := by
        funext z; change f (z, t) = f ((z, 0) + (0, t)); congr 1; ext <;> simp
      have hg_cd : ContDiff ℝ (K : WithTop ℕ∞) (fun w : E × ℝ => f (w + (0, t))) :=
        hcf.comp (contDiff_id.add (contDiff_const (c := ((0 : E), t))))
      rw [heq, inl.iteratedFDeriv_comp_right hg_cd y (Nat.cast_le.mpr (Nat.le_of_succ_le hn))]
      have hsh : iteratedFDeriv ℝ n (fun w : E × ℝ => f (w + (0, t))) (inl y) =
          iteratedFDeriv ℝ n f (inl y + (0, t)) := iteratedFDeriv_comp_add_right n (0, t) (inl y)
      rw [hsh]
      have hpt : inl y + (0, t) = (y, t) := by ext <;> simp [inl]
      rw [hpt]
    have hnorm_inl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      change max ‖y‖ ‖(0 : ℝ)‖ ≤ 1 * ‖y‖; simp
    let compL : (E × ℝ [×n]→L[ℝ] ℝ) →L[ℝ] (E [×n]→L[ℝ] ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun g => g.compContinuousLinearMap (fun _ => inl)
          map_add' := fun g1 g2 => ContinuousMultilinearMap.ext fun _ => rfl
          map_smul' := fun c g => ContinuousMultilinearMap.ext fun _ => rfl }
        1
        (fun g => by
          change ‖g.compContinuousLinearMap (fun _ => inl)‖ ≤ 1 * ‖g‖
          rw [one_mul]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le g _).trans ?_
          rw [Finset.prod_const, Finset.card_fin]
          calc ‖g‖ * ‖inl‖ ^ n ≤ ‖g‖ * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hnorm_inl) (norm_nonneg g)
            _ = ‖g‖ := mul_one _)
    have hfam_cd : ContDiff ℝ 1 (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) := by
      have heq : (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) =
          fun p : E × ℝ => compL (iteratedFDeriv ℝ n f p) :=
        funext fun ⟨y, t⟩ => hslice_eq y t
      rw [heq]
      exact compL.contDiff.comp (contDiff_iteratedFDeriv_nat n 1
        (hcf.of_le (Nat.cast_le.mpr (by omega : 1 + n ≤ K))))
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := fun y t => iteratedFDeriv ℝ n (fun z => f (z, t)) y)
      (ball_mem_nhds x zero_lt_one) (a := a) (b := b) hfam_cd.contDiffOn
    have hfd_eq (t : ℝ) :
        fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x =
          (fderiv ℝ (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (x, t)).comp inl := by
      have hd : HasFDerivAt (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1)
          (fderiv ℝ (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (x, t)) (x, t) :=
        (hfam_cd.differentiable one_ne_zero (x, t)).hasFDerivAt
      have harg : HasFDerivAt (fun y : E => (y, t)) inl x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      exact (hd.comp x harg).fderiv
    have hcont_fd : Continuous (fun t : ℝ => fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x) := by
      have heq : (fun t : ℝ => fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x) =
          fun t : ℝ => (fderiv ℝ (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (x, t)).comp inl :=
        funext hfd_eq
      rw [heq]
      have hcd_f : Continuous (fun t : ℝ =>
          fderiv ℝ (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (x, t)) :=
        ((hfam_cd.fderiv_right (m := 0) le_rfl).continuous).comp (continuous_const.prodMk continuous_id)
      exact continuous_clm_apply.mpr fun v => by
        change Continuous fun t : ℝ =>
          fderiv ℝ (fun p : E × ℝ => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (x, t) (inl v)
        exact continuous_clm_apply.mp hcd_f (inl v)
    have hcont_rhs : Continuous (fun t : ℝ => iteratedFDeriv ℝ (n + 1) (fun y => f (y, t)) x) := by
      have heq : (fun t : ℝ => iteratedFDeriv ℝ (n + 1) (fun y => f (y, t)) x) =
          fun t : ℝ => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
            (fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x) :=
        funext fun t => by rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      rw [heq]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm.continuous.comp hcont_fd
    rw [iteratedFDeriv_succ_eq_comp_left, ih_eq]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
        (fderiv ℝ (fun y => ∫ t in a..b, iteratedFDeriv ℝ n (fun z => f (z, t)) y) x) = _
    rw [hfd.fderiv]
    refine ContinuousMultilinearMap.ext fun m => ?_
    change (∫ t in a..b, fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x) (m 0) (Fin.tail m) =
      (∫ t in a..b, iteratedFDeriv ℝ (n + 1) (fun y => f (y, t)) x) m
    let evN : (E [×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun g => g (Fin.tail m)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ i : Fin n, ‖Fin.tail m i‖)
        (fun g => g.le_opNorm (Fin.tail m) |>.trans_eq (by ring))
    let evN1 : (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun g => g m
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ i : Fin (n + 1), ‖m i‖)
        (fun g => g.le_opNorm m |>.trans_eq (by ring))
    rw [ContinuousLinearMap.intervalIntegral_apply (hcont_fd.intervalIntegrable a b) (m 0)]
    have hcont_m : Continuous (fun t : ℝ => fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x (m 0)) :=
      continuous_clm_apply.mp hcont_fd (m 0)
    change evN (∫ t in a..b, fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x (m 0)) =
      evN1 (∫ t in a..b, iteratedFDeriv ℝ (n + 1) (fun y => f (y, t)) x)
    rw [← evN.intervalIntegral_comp_comm (hcont_m.intervalIntegrable a b),
      ← evN1.intervalIntegral_comp_comm (hcont_rhs.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n (fun z => f (z, t)) y) x (m 0) (Fin.tail m) =
      iteratedFDeriv ℝ (n + 1) (fun y => f (y, t)) x m
    rw [iteratedFDeriv_succ_eq_comp_left]; rfl

theorem PolyC.parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {K : ℕ} {f : E × ℝ → ℝ} {a b : ℝ} (hf : PolyC K f) :
    PolyC K (fun x => ∫ t in a..b, f (x, t)) := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  have hcd : ContDiff ℝ (K : WithTop ℕ∞) (fun x => ∫ t in a..b, f (x, t)) :=
    ContDiff.parametric_intervalIntegral hcf
  let R := max |a| |b|
  refine ⟨hcd, |b - a| * C * (1 + R) ^ M, by positivity, M, fun x n hn => ?_⟩
  rw [iteratedFDeriv_parametric_intervalIntegral hcf n hn x]
  have hpt (t : ℝ) (ht : t ∈ uIoc a b) :
      ‖iteratedFDeriv ℝ n (fun y => f (y, t)) x‖ ≤ C * (1 + R) ^ M * (1 + ‖x‖) ^ M := by
    let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    have heq : (fun y : E => f (y, t)) = (fun w : E × ℝ => f (w + (0, t))) ∘ inl := by
      funext y; change f (y, t) = f ((y, 0) + (0, t)); congr 1; ext <;> simp
    have hg_cd : ContDiff ℝ (K : WithTop ℕ∞) (fun w : E × ℝ => f (w + (0, t))) :=
      hcf.comp (contDiff_id.add (contDiff_const (c := ((0 : E), t))))
    rw [heq, inl.iteratedFDeriv_comp_right hg_cd x (Nat.cast_le.mpr hn)]
    have hnorm_inl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      change max ‖y‖ ‖(0 : ℝ)‖ ≤ 1 * ‖y‖; simp
    have hsh : iteratedFDeriv ℝ n (fun w : E × ℝ => f (w + (0, t))) (inl x) =
        iteratedFDeriv ℝ n f (inl x + (0, t)) := iteratedFDeriv_comp_add_right n (0, t) (inl x)
    have hpt_eq : inl x + (0, t) = (x, t) := by ext <;> simp [inl]
    have h1 : ‖(iteratedFDeriv ℝ n (fun w : E × ℝ => f (w + (0, t))) (inl x)).compContinuousLinearMap
        (fun _ : Fin n => inl)‖ ≤ ‖iteratedFDeriv ℝ n f (x, t)‖ :=
      calc ‖(iteratedFDeriv ℝ n (fun w : E × ℝ => f (w + (0, t))) (inl x)).compContinuousLinearMap
              (fun _ : Fin n => inl)‖
          ≤ ‖iteratedFDeriv ℝ n (fun w : E × ℝ => f (w + (0, t))) (inl x)‖ * ∏ _i : Fin n, ‖inl‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ n f (x, t)‖ * ‖inl‖ ^ n := by
            rw [hsh, hpt_eq, Finset.prod_const, Finset.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ n f (x, t)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hnorm_inl) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n f (x, t)‖ := mul_one _
    have ht_bd : ‖t‖ ≤ R := by
      have hm := uIoc_subset_uIcc ht
      rw [Real.norm_eq_abs]
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at hm
        exact (abs_le.mpr ⟨by linarith [hm.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hm.2, le_abs_self b, le_max_right |a| |b|]⟩)
      · rw [uIcc_of_ge hba] at hm
        exact (abs_le.mpr ⟨by linarith [hm.1, neg_abs_le b, le_max_right |a| |b|],
          by linarith [hm.2, le_abs_self a, le_max_left |a| |b|]⟩)
    have hnorm_xt : 1 + ‖(x, t)‖ ≤ (1 + R) * (1 + ‖x‖) := by
      change 1 + max ‖x‖ ‖t‖ ≤ (1 + R) * (1 + ‖x‖)
      have hR_nn : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
      have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
      have hm : max ‖x‖ ‖t‖ ≤ ‖x‖ + R := max_le (by linarith) (by linarith)
      nlinarith
    exact h1.trans ((hb (x, t) n hn).trans (by
      calc C * (1 + ‖(x, t)‖) ^ M
          ≤ C * ((1 + R) * (1 + ‖x‖)) ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_xt M) hC
        _ = C * (1 + R) ^ M * (1 + ‖x‖) ^ M := by rw [mul_pow]; ring))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by ring)

theorem PolyC.to_polyC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {f : E → ℝ} (hK : 2 ≤ K) (hf : PolyC K f) : PolyC2 f := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  refine ⟨hcf.of_le (Nat.cast_le.mpr hK), C, hC, M, fun x => ⟨?_, ?_, ?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb x 0 (Nat.zero_le K)
  · simpa only [norm_iteratedFDeriv_one] using hb x 1 (by omega)
  · have h := hb x 2 hK
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h

end PolyCCombinators

end LongestPeriod.Higher

/-! ### Part 2: Period polynomial `(5.9)–(5.10)` -/

namespace LongestPeriod.Passage
open LongestPeriod.Higher

theorem smooth_clamp0 {r : ℝ} (hr : 0 < r) :
    ∃ cl : ℝ → ℝ, ContDiff ℝ ∞ cl ∧ (∀ x, |x| ≤ r → cl x = x) ∧
      (∀ x, |cl x| ≤ 2 * r) ∧ (∀ x, 2 * r ≤ |x| → cl x = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  have hsm : ContDiff ℝ ∞ b := b.contDiff
  refine ⟨fun x => b x * x, hsm.mul contDiff_id, ?_, ?_, ?_⟩
  · intro x hx
    have hm : x ∈ closedBall (0 : ℝ) b.rIn := by simpa [b, Real.dist_eq] using hx
    simp [b.one_of_mem_closedBall hm]
  · intro x
    dsimp only
    by_cases ho : b.rOut ≤ dist x 0
    · rw [b.zero_of_le_dist ho, zero_mul, abs_zero]; linarith
    · have hlt : |x| < 2 * r := by simpa [b, Real.dist_eq] using lt_of_not_ge ho
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg x) b.le_one).trans hlt.le
  · intro x hx
    have ho : b.rOut ≤ dist x 0 := by simpa [b, Real.dist_eq] using hx
    simp [b.zero_of_le_dist ho]

theorem evenHarmonic_pos {j : ℕ} (hj : 2 ≤ j) : 0 < evenHarmonic j := by
  unfold evenHarmonic
  apply Finset.sum_pos
  · intro i hi
    have hlt : i < j - 1 := Finset.mem_range.mp hi
    exact div_pos (by exact_mod_cast (by omega : 0 < j - 1 - i))
      (by exact_mod_cast (by omega : 0 < 2 * i + 1))
  · exact Finset.nonempty_range_iff.mpr (by omega)

/-- Period polynomial data `(5.9)–(5.10)` determined by a `FoldSplit` and formal bias series `terms`. -/
structure PeriodPolyData (order : ℕ) (coeff : ℝ) where
  hasBeta : Prop
  jBeta : ℕ
  mBeta : ℕ
  betaCoeff : ℝ
  hasGamma : Prop
  pGamma : ℕ
  gammaCoeff : ℝ
  A1 : ℝ
  jBeta_spec : hasBeta → 2 ≤ jBeta ∧ jBeta ≤ order
  mBeta_eq : mBeta = if hasBeta then jBeta - 2 else order - 1
  mBeta_le : 2 ≤ order → mBeta + 2 ≤ order + 1
  pGamma_spec : hasGamma → 1 ≤ pGamma ∧ pGamma ≤ order - 1
  pGamma_of_not : ¬ hasGamma → pGamma = order
  beta_ne_of_has : hasBeta → betaCoeff ≠ 0
  beta_zero_of_not : ¬ hasBeta → betaCoeff = 0
  not_hasGamma_of_A1_zero : A1 = 0 → ¬ hasGamma
  gamma_ne_of_has : hasGamma → gammaCoeff ≠ 0
  gamma_zero_of_not : ¬ hasGamma → gammaCoeff = 0

namespace PeriodPolyData

def polyPi {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff) (d eps : ℝ) : ℝ :=
  coeff * d ^ order + P.betaCoeff * eps * d ^ P.mBeta + P.gammaCoeff * eps ^ (P.pGamma + 1)

def scaleV {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff) (d eps : ℝ) : ℝ :=
  |coeff| * d ^ order + |P.betaCoeff| * eps * d ^ P.mBeta + |P.gammaCoeff| * eps ^ (P.pGamma + 1)

theorem scaleV_nonneg {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    {d eps : ℝ} (hd : 0 ≤ d) (heps : 0 ≤ eps) : 0 ≤ P.scaleV d eps := by
  unfold scaleV; positivity

theorem scaleV_pos {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (hc : coeff ≠ 0) {d eps : ℝ} (hd : 0 < d) (heps : 0 ≤ eps) : 0 < P.scaleV d eps := by
  unfold scaleV
  have h1 : 0 < |coeff| * d ^ order := mul_pos (abs_pos.mpr hc) (pow_pos hd order)
  have h2 : 0 ≤ |P.betaCoeff| * eps * d ^ P.mBeta := by positivity
  have h3 : 0 ≤ |P.gammaCoeff| * eps ^ (P.pGamma + 1) := by positivity
  linarith

theorem d_pow_le_scaleV {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (hc : coeff ≠ 0) {d eps : ℝ} (hd : 0 ≤ d) (heps : 0 ≤ eps) :
    d ^ order ≤ |coeff|⁻¹ * P.scaleV d eps := by
  have hca : 0 < |coeff| := abs_pos.mpr hc
  rw [le_inv_mul_iff₀ hca]
  unfold scaleV
  have h2 : 0 ≤ |P.betaCoeff| * eps * d ^ P.mBeta := by positivity
  have h3 : 0 ≤ |P.gammaCoeff| * eps ^ (P.pGamma + 1) := by positivity
  linarith

theorem beta_term_le_scaleV {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (hc : coeff ≠ 0) {d eps : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (heps : 0 ≤ eps) (heps_le : eps ≤ d) :
    eps * d ^ P.mBeta ≤ max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * P.scaleV d eps := by
  by_cases hB : P.hasBeta
  · have hba : 0 < |P.betaCoeff| := abs_pos.mpr (P.beta_ne_of_has hB)
    have hle : eps * d ^ P.mBeta ≤ |P.betaCoeff|⁻¹ * P.scaleV d eps := by
      rw [le_inv_mul_iff₀ hba]; unfold scaleV
      have h1 : 0 ≤ |coeff| * d ^ order := by positivity
      have h3 : 0 ≤ |P.gammaCoeff| * eps ^ (P.pGamma + 1) := by positivity
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (P.scaleV_nonneg hd heps))
  · rw [P.mBeta_eq, ite_eq_right hB]
    have h1 : eps * d ^ (order - 1) ≤ d ^ order := by
      cases order with
      | zero => simp; linarith
      | succ n => rw [Nat.add_sub_cancel, pow_succ']; exact mul_le_mul_of_nonneg_right heps_le (pow_nonneg hd n)
    calc eps * d ^ (order - 1) ≤ d ^ order := h1
      _ ≤ |coeff|⁻¹ * P.scaleV d eps := P.d_pow_le_scaleV hc hd heps
      _ ≤ max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * P.scaleV d eps :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (P.scaleV_nonneg hd heps)

theorem gamma_term_le_scaleV {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (hc : coeff ≠ 0) {d eps : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (heps : 0 ≤ eps) (heps_le : eps ≤ d) :
    eps ^ (P.pGamma + 1) ≤ max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * P.scaleV d eps := by
  by_cases hG : P.hasGamma
  · have hga : 0 < |P.gammaCoeff| := abs_pos.mpr (P.gamma_ne_of_has hG)
    have hle : eps ^ (P.pGamma + 1) ≤ |P.gammaCoeff|⁻¹ * P.scaleV d eps := by
      rw [le_inv_mul_iff₀ hga]; unfold scaleV
      have h1 : 0 ≤ |coeff| * d ^ order := by positivity
      have h2 : 0 ≤ |P.betaCoeff| * eps * d ^ P.mBeta := by positivity
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (P.scaleV_nonneg hd heps))
  · rw [P.pGamma_of_not hG]
    have h1 : eps ^ (order + 1) ≤ d ^ order :=
      calc eps ^ (order + 1) ≤ d ^ (order + 1) := pow_le_pow_left₀ heps heps_le (order + 1)
        _ = d ^ order * d := pow_succ d order
        _ ≤ d ^ order * 1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd order)
        _ = d ^ order := mul_one _
    exact (h1.trans (P.d_pow_le_scaleV hc hd heps)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.scaleV_nonneg hd heps))

theorem eps_le_scaleV_of_le_one {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (hc : coeff ≠ 0) (hord : order ≤ 1) {d eps : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (heps : 0 ≤ eps) (heps_le : eps ≤ d) :
    eps ≤ |coeff|⁻¹ * P.scaleV d eps := by
  have h1 : eps ≤ d ^ order := by
    cases order with
    | zero => rw [pow_zero]; exact heps_le.trans hd1
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; rwa [pow_one]
  exact h1.trans (P.d_pow_le_scaleV hc hd heps)

theorem logOp_polyPi {order : ℕ} {coeff : ℝ} (P : PeriodPolyData order coeff)
    (d eps : ℝ) {k : ℕ} (hk : k ≤ 2) :
    logOp^[k] (fun t => P.polyPi t eps) d =
      (order : ℝ) ^ k * (coeff * d ^ order) +
      (P.mBeta : ℝ) ^ k * (P.betaCoeff * eps * d ^ P.mBeta) +
      (0 : ℝ) ^ k * (P.gammaCoeff * eps ^ (P.pGamma + 1)) := by
  have h1 : ContDiffAt ℝ 2 (fun t => coeff * t ^ order) d := contDiffAt_const.mul (contDiffAt_id.pow order)
  have h2 : ContDiffAt ℝ 2 (fun t => (P.betaCoeff * eps) * t ^ P.mBeta) d :=
    contDiffAt_const.mul (contDiffAt_id.pow P.mBeta)
  have h3 : ContDiffAt ℝ 2 (fun t => (P.gammaCoeff * eps ^ (P.pGamma + 1)) * t ^ 0) d := by
    simp only [pow_zero, mul_one]; exact contDiffAt_const
  have heq : (fun t => P.polyPi t eps) =
      fun t => (coeff * t ^ order + (P.betaCoeff * eps) * t ^ P.mBeta) +
        (P.gammaCoeff * eps ^ (P.pGamma + 1)) * t ^ 0 := by
    funext t; unfold polyPi; simp
  rw [heq, logOp_iter_add_cd (h1.add h2) h3 hk, logOp_iter_add_cd h1 h2 hk,
    logOp_iter_pow, logOp_iter_pow, logOp_iter_pow]
  simp only [pow_zero, mul_one]; ring

end PeriodPolyData

/-- Construct `PeriodPolyData` from a `FoldSplit` and formal bias series `terms`. -/
def FoldSplit.periodPoly {fast slow : ℝ → ℝ} {fold height : ℝ} {order : ℕ} {coeff : ℝ}
    (s : FoldSplit fast slow fold height order coeff) (terms : ℕ → ℝ → ℝ) :
    PeriodPolyData order coeff :=
  let hasBeta : Prop := ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0
  let jBeta : ℕ := if h : hasBeta then Nat.find h else order + 1
  let mBeta : ℕ := if hasBeta then jBeta - 2 else order - 1
  let betaCoeff : ℝ := if hasBeta then s.A_coeff jBeta * evenHarmonic jBeta else 0
  let hasGamma : Prop := s.A_coeff 1 ≠ 0 ∧ ∃ p, 1 ≤ p ∧ p ≤ order - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0
  let pGamma : ℕ := if h : hasGamma then Nat.find h.2 else order
  let gammaCoeff : ℝ := if h : hasGamma then -(s.A_coeff 1) ^ 2 * Central.convolution terms (pGamma - 1) 0 else 0
  { hasBeta := hasBeta
    jBeta := jBeta
    mBeta := mBeta
    betaCoeff := betaCoeff
    hasGamma := hasGamma
    pGamma := pGamma
    gammaCoeff := gammaCoeff
    A1 := s.A_coeff 1
    jBeta_spec := fun h => by
      dsimp only [jBeta]; rw [dite_eq_left h]
      exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1⟩
    mBeta_eq := rfl
    mBeta_le := fun hord => by
      dsimp only [mBeta, jBeta]
      by_cases hb : hasBeta
      · rw [ite_eq_left hb, dite_eq_left hb]
        have := Nat.find_spec hb; omega
      · rw [ite_eq_right hb]; omega
    pGamma_spec := fun h => by
      dsimp only [pGamma]; rw [dite_eq_left h]
      exact ⟨(Nat.find_spec h.2).1, (Nat.find_spec h.2).2.1⟩
    pGamma_of_not := fun hg => by dsimp only [pGamma]; rw [dite_eq_right hg]
    beta_ne_of_has := fun h => by
      dsimp only [betaCoeff, jBeta]; rw [ite_eq_left h, dite_eq_left h]
      have hs := Nat.find_spec h
      exact mul_ne_zero hs.2.2 (evenHarmonic_pos hs.1).ne'
    beta_zero_of_not := fun hb => by dsimp only [betaCoeff]; rw [ite_eq_right hb]
    not_hasGamma_of_A1_zero := fun h1 hg => hg.1 h1
    gamma_ne_of_has := fun h => by
      dsimp only [gammaCoeff, pGamma]; rw [dite_eq_left h, dite_eq_left h]
      have hs := Nat.find_spec h.2
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.1)) hs.2.2
    gamma_zero_of_not := fun hg => by dsimp only [gammaCoeff]; rw [dite_eq_right hg] }

theorem FoldSplit.periodPoly_pGamma_eq {fast slow : ℝ → ℝ} {fold height : ℝ} {order : ℕ} {coeff : ℝ}
    (s : FoldSplit fast slow fold height order coeff) (terms : ℕ → ℝ → ℝ)
    (hG : (s.periodPoly terms).hasGamma) :
    (s.periodPoly terms).pGamma = Nat.find hG.2 := by
  have hG' : s.A_coeff 1 ≠ 0 ∧ ∃ p, 1 ≤ p ∧ p ≤ order - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0 := hG
  have heq : (s.periodPoly terms).pGamma =
      if h : s.A_coeff 1 ≠ 0 ∧ ∃ p, 1 ≤ p ∧ p ≤ order - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0
      then Nat.find h.2 else order := rfl
  rw [heq, dite_eq_left hG']

theorem FoldSplit.periodPoly_gammaCoeff_eq {fast slow : ℝ → ℝ} {fold height : ℝ} {order : ℕ} {coeff : ℝ}
    (s : FoldSplit fast slow fold height order coeff) (terms : ℕ → ℝ → ℝ)
    (hG : (s.periodPoly terms).hasGamma) :
    (s.periodPoly terms).gammaCoeff =
      -(s.periodPoly terms).A1 ^ 2 * Central.convolution terms ((s.periodPoly terms).pGamma - 1) 0 := by
  have hG' : s.A_coeff 1 ≠ 0 ∧ ∃ p, 1 ≤ p ∧ p ≤ order - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0 := hG
  have hp := s.periodPoly_pGamma_eq terms hG
  have heq : (s.periodPoly terms).gammaCoeff =
      if h : s.A_coeff 1 ≠ 0 ∧ ∃ p, 1 ≤ p ∧ p ≤ order - 1 ∧ Central.convolution terms (p - 1) 0 ≠ 0
      then -(s.A_coeff 1) ^ 2 * Central.convolution terms ((s.periodPoly terms).pGamma - 1) 0
      else 0 := rfl
  rw [heq, dite_eq_left hG']
  rfl

/-! ### Part 3: Smooth `(5.14)` factorization of `J` and `(5.15)` representation of `J_0` -/

namespace FoldSplit

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

/-- Smooth decomposition of `s.J_fn` in scaled variables `(r_d, Y, w, a)` for `(5.14)` and `(5.15)`. -/
structure FactorData (s : FoldSplit fast slow fold height order coeff) (terms : ℕ → ℝ → ℝ) where
  rxB : ℝ
  dB : ℝ
  aB : ℝ
  rxB_pos : 0 < rxB
  dB_pos : 0 < dB
  aB_pos : 0 < aB
  rxB_le : rxB ≤ s.rx / 2
  dB_le : dB ≤ s.dMax / 2
  aB_le : aB ≤ s.aMax / 2
  drop_small : ∀ z, |z| ≤ rxB → |height - fast (fold + z)| ≤ dB
  F_odd : ℝ → ℝ → ℝ → ℝ
  F_odd_cd : ContDiff ℝ 8 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2)
  F_odd_poly : PolyC 6 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2)
  F_odd_even : ∀ Y a, F_odd 0 (-Y) a = F_odd 0 Y a
  F_odd_eq : ∀ r_d Y a, |r_d * Y| ≤ rxB → |a| ≤ aB →
    s.J_odd (fold + r_d * Y) a = (r_d ^ 2) ^ order * F_odd r_d Y a
  F_beta : ℝ → ℝ → ℝ → ℝ → ℝ
  F_gamma : ℝ → ℝ → ℝ → ℝ → ℝ
  F_beta_cd : ContDiff ℝ 8 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2)
  F_gamma_cd : ContDiff ℝ 8 (fun p : Plane × Plane => F_gamma p.1.1 p.1.2 p.2.1 p.2.2)
  F_beta_poly : PolyC 6 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2)
  F_gamma_poly : PolyC 6 (fun p : Plane × Plane => F_gamma p.1.1 p.1.2 p.2.1 p.2.2)
  F_beta_even : ∀ Y w a, F_beta 0 (-Y) w a = F_beta 0 Y w a
  F_gamma_even : ∀ Y w a, F_gamma 0 (-Y) w a = F_gamma 0 Y w a
  F_gamma_zero_of_A1 : s.A_coeff 1 = 0 → ∀ r_d Y w a, F_gamma r_d Y w a = 0
  F_even_eq_ge2 : 2 ≤ order → ∀ r_d Y w a, |r_d * Y| ≤ rxB → |r_d ^ 2 * (1 - w)| ≤ dB → |a| ≤ aB →
    s.J_even (fold + r_d * Y) (r_d ^ 2 * (1 - w)) a =
      (r_d ^ 2) ^ (s.periodPoly terms).mBeta * F_beta r_d Y w a + a * F_gamma r_d Y w a
  F_even_eq_le1 : order ≤ 1 → ∀ r_d Y w a, |r_d * Y| ≤ rxB → |r_d ^ 2 * (1 - w)| ≤ dB → |a| ≤ aB →
    s.J_even (fold + r_d * Y) (r_d ^ 2 * (1 - w)) a = F_beta r_d Y w a
  J1 : ℝ → ℝ → ℝ
  J2 : ℝ → ℝ → ℝ
  J3 : ℝ → ℝ → ℝ
  J1_cd : ContDiff ℝ 8 (fun p : Plane => J1 p.1 p.2)
  J2_cd : ContDiff ℝ 8 (fun p : Plane => J2 p.1 p.2)
  J3_cd : ContDiff ℝ 8 (fun p : Plane => J3 p.1 p.2)
  J1_zero : J1 0 0 = coeff
  J2_zero_of_hasBeta : (s.periodPoly terms).hasBeta → J2 0 0 = (s.periodPoly terms).betaCoeff
  J3_zero : 2 ≤ order → J3 0 0 = -(s.A_coeff 1) ^ 2
  J3_zero_of_A1 : s.A_coeff 1 = 0 → ∀ d a, J3 d a = 0
  J0_eq_ge2 : 2 ≤ order → ∀ d a eps, 0 ≤ d → d ≤ dB → |a| ≤ aB →
    s.J0_fn d a eps = d ^ order * J1 d a + eps * d ^ (s.periodPoly terms).mBeta * J2 d a + eps * a * J3 d a
  J0_eq_le1 : order ≤ 1 → ∀ d a eps, 0 ≤ d → d ≤ dB → |a| ≤ aB →
    s.J0_fn d a eps = d ^ order * J1 d a + eps * J2 d a

/-- Shared radii, clamps (`smooth_clamp0`), and smooth building blocks for `exists_factorData`. -/
private structure FactorBox (s : FoldSplit fast slow fold height order coeff) where
  rxB : ℝ
  dCap : ℝ
  dB : ℝ
  aB : ℝ
  rxB_pos : 0 < rxB
  dCap_pos : 0 < dCap
  dB_pos : 0 < dB
  aB_pos : 0 < aB
  dB_eq : dB = dCap / 2
  rxB_le : rxB ≤ s.rx / 2
  dCap_drop : 2 * dCap ≤ s.dDrop
  dB_le_max : dB ≤ s.dMax / 2
  aB_le : aB ≤ s.aMax / 2
  drop_small : ∀ z, |z| ≤ rxB → |height - fast (fold + z)| ≤ dB
  lin_box : ∀ U a, |U| ≤ 2 * dCap → |a| ≤ 2 * aB → 1 / 2 < 1 + a * (1 + s.A_coeff 1 * U)
  clX : ℝ → ℝ
  clD : ℝ → ℝ
  clA : ℝ → ℝ
  clX_sm : ContDiff ℝ ∞ clX
  clD_sm : ContDiff ℝ ∞ clD
  clA_sm : ContDiff ℝ ∞ clA
  clX_eq : ∀ z, |z| ≤ rxB → clX z = z
  clD_eq : ∀ D, |D| ≤ dCap → clD D = D
  clA_eq : ∀ a, |a| ≤ aB → clA a = a
  clX_bd : ∀ z, |clX z| ≤ 2 * rxB
  clD_bd : ∀ D, |clD D| ≤ 2 * dCap
  clA_bd : ∀ a, |clA a| ≤ 2 * aB
  clX_zero : ∀ z, 2 * rxB ≤ |z| → clX z = 0
  clD_zero : ∀ D, 2 * dCap ≤ |D| → clD D = 0
  clA_zero : ∀ a, 2 * aB ≤ |a| → clA a = 0
  clX_rx : ∀ z, |clX z| ≤ s.rx
  clD_drop : ∀ D, |clD D| ≤ s.dDrop
  clA_max : ∀ a, |clA a| ≤ s.aMax
  phiCl : ℝ → ℝ
  phiCl_def : ∀ z, phiCl z = phi fast fold (clX z)
  phiCl_sm : ContDiff ℝ ∞ phiCl
  phiCl_pos : ∀ z, 0 < phiCl z
  D1_cl : Plane → ℝ
  D1_cl_def : ∀ p, D1_cl p = 1 + clA p.2 * s.A0 (clD p.1)
  D1_cl_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) D1_cl
  D1_cl_pos : ∀ p, 1 / 2 ≤ D1_cl p
  J0_cl : Plane → ℝ
  J0_cl_def : ∀ p, J0_cl p = D1_cl p ^ 2 - 2 * clA p.2 ^ 2 * clD p.1 * s.C0 (clD p.1) ^ 2
  J0_cl_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) J0_cl
  J0_cl_pos : ∀ p, 1 / 4 ≤ J0_cl p
  DL_cl : Plane → ℝ
  DL_cl_def : ∀ p, DL_cl p = 1 + clA p.2 * (1 + s.A_coeff 1 * clD p.1)
  DL_cl_cd : ContDiff ℝ ∞ DL_cl
  DL_cl_pos : ∀ p, 1 / 2 < DL_cl p
  C_aRed : Plane → ℝ
  C_aRed_def : ∀ p, C_aRed p = s.C0Red (clD p.1) / J0_cl p
  C_aRed_cd : ContDiff ℝ ((order + 12 : ℕ) : WithTop ℕ∞) C_aRed
  C_aRed_poly : PolyC 8 C_aRed
  Ca_red_eq : ∀ D a, |D| ≤ dCap → |a| ≤ aB → s.C_a D a = D ^ order * C_aRed (D, a)
  H_sc : ℝ → ℝ → ℝ
  H_sc_def : ∀ r_d Y, H_sc r_d Y = Y ^ 2 * phiCl (r_d * Y)
  H_sc4_cd : ContDiff ℝ 8 (fun p : Plane × Plane => H_sc p.1.1 p.1.2)
  H_sc4_poly : PolyC 6 (fun p : Plane × Plane => H_sc p.1.1 p.1.2)
  dS_sc : ℝ → ℝ → ℝ
  dS_sc_def : ∀ r_d Y, dS_sc r_d Y =
    √(2 * phiCl (r_d * Y)) + (r_d * Y) * (deriv (phi fast fold) (clX (r_d * Y)) / √(2 * phiCl (r_d * Y)))
  dS_sc_cd : ContDiff ℝ ∞ (fun p : ℝ × Plane => dS_sc p.1 p.2.1)
  F_odd : ℝ → ℝ → ℝ → ℝ
  F_odd_def : ∀ r_d Y a, F_odd r_d Y a =
    let D := r_d ^ 2 * H_sc r_d Y
    dS_sc r_d Y * H_sc r_d Y ^ order *
      (((2 * order + 1 : ℕ) : ℝ) * C_aRed (D, a) + 2 * D * deriv (fun t => C_aRed (t, a)) D)
  F_odd_cd : ContDiff ℝ 8 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2)
  F_odd_poly : PolyC 6 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2)
  F_odd_even : ∀ Y a, F_odd 0 (-Y) a = F_odd 0 Y a
  F_odd_eq : ∀ r_d Y a, |r_d * Y| ≤ rxB → |a| ≤ aB →
    s.J_odd (fold + r_d * Y) a = (r_d ^ 2) ^ order * F_odd r_d Y a
  J1 : ℝ → ℝ → ℝ
  J1_def : ∀ d a, J1 d a = C_aRed (d, a)
  J1_cd : ContDiff ℝ 8 (fun p : Plane => J1 p.1 p.2)
  J1_zero : J1 0 0 = coeff
  slowCl : ℝ → ℝ
  slowCl_def : ∀ z, slowCl z = slow (fold + clX z)
  slowCl_sm : ContDiff ℝ ∞ slowCl
  slow4_cd : ContDiff ℝ 8 (fun p : Plane × Plane => p.2.2 - slowCl (p.1.1 * p.1.2))
  slow4_poly : PolyC 6 (fun p : Plane × Plane => p.2.2 - slowCl (p.1.1 * p.1.2))
  clD_poly : PolyC 6 clD
  clA_poly : PolyC 6 clA
  Usc : Plane × Plane → ℝ → ℝ
  Usc_def : ∀ p u, Usc p u = p.1.1 ^ 2 * ((1 - p.2.1) + u * (H_sc p.1.1 p.1.2 - (1 - p.2.1)))
  Usc_cd : ContDiff ℝ 8 (fun q : (Plane × Plane) × ℝ => Usc q.1 q.2)
  Usc_poly : PolyC 6 (fun q : (Plane × Plane) × ℝ => Usc q.1 q.2)

private theorem exists_factorBox (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Nonempty (FactorBox s) := by
  let A1 := s.A_coeff 1
  -- Choose `dCap, aB` so `1 + a * (1 + A1 * U) > 1/2` on `|U| ≤ 2 * dCap, |a| ≤ 2 * aB`, then set `dB = dCap / 2`.
  have hlin_ev : ∀ᶠ pa : Plane in 𝓝 (0, 0), 1 / 2 < 1 + pa.2 * (1 + A1 * pa.1) := by
    have hc : Continuous (fun pa : Plane => 1 + pa.2 * (1 + A1 * pa.1)) := by fun_prop
    have ht := hc.tendsto (0, 0)
    simp only [zero_mul, add_zero, mul_zero] at ht
    exact ht.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨rLin, hrLin, hlin_ball⟩ := Metric.eventually_nhds_iff.mp hlin_ev
  let dCap := min (s.dMax / 2) (rLin / 4)
  let dB := dCap / 2
  let aB := min (s.aMax / 2) (rLin / 4)
  have hdCap_pos : 0 < dCap := lt_min (half_pos s.dMax_pos) (by linarith)
  have hdB_pos : 0 < dB := half_pos hdCap_pos
  have haB_pos : 0 < aB := lt_min (half_pos s.aMax_pos) (by linarith)
  have hdCap_drop : 2 * dCap ≤ s.dDrop := by
    have h1 : dCap ≤ s.dMax / 2 := min_le_left (s.dMax / 2) (rLin / 4)
    have h2 : s.dMax ≤ s.dDrop := s.dMax_le_dDrop
    linarith
  have hdB_le_max : dB ≤ s.dMax / 2 := by
    have h1 : dCap ≤ s.dMax / 2 := min_le_left (s.dMax / 2) (rLin / 4)
    have h2 : 0 < s.dMax := s.dMax_pos
    change dCap / 2 ≤ s.dMax / 2
    linarith
  have hlin_box (U a : ℝ) (hU : |U| ≤ 2 * dCap) (ha : |a| ≤ 2 * aB) : 1 / 2 < 1 + a * (1 + A1 * U) :=
    hlin_ball (y := (U, a)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have h1 : dCap ≤ rLin / 4 := min_le_right (s.dMax / 2) (rLin / 4)
      have h2 : aB ≤ rLin / 4 := min_le_right (s.aMax / 2) (rLin / 4)
      exact max_lt (by linarith [hrLin]) (by linarith [hrLin]))
  -- Choose `rxB ≤ s.rx / 2` so `|z| ≤ rxB → |height - fast (fold + z)| ≤ dB`.
  have hd_ev : ∀ᶠ z in 𝓝 (0 : ℝ), |height - fast (fold + z)| < dB := by
    have ht : Tendsto (fun z : ℝ => |height - fast (fold + z)|) (𝓝 0) (𝓝 |height - fast (fold + 0)|) :=
      ((continuous_const.sub (shape.smooth.continuous.comp (continuous_const.add continuous_id))).abs).tendsto 0
    rw [add_zero, shape.top, sub_self, abs_zero] at ht
    exact ht.eventually (Iio_mem_nhds hdB_pos)
  obtain ⟨rx0, hrx0, hrx0_sub⟩ := Metric.eventually_nhds_iff.mp hd_ev
  let rxB := min (s.rx / 2) (rx0 / 2)
  have hrxB_pos : 0 < rxB := lt_min (half_pos s.rx_pos) (half_pos hrx0)
  have hdrop_sm (z : ℝ) (hz : |z| ≤ rxB) : |height - fast (fold + z)| ≤ dB :=
    (hrx0_sub (by rw [Real.dist_eq, sub_zero]; have := min_le_right (s.rx / 2) (rx0 / 2); linarith)).le
  -- Clamps (using `smooth_clamp0` so clamps vanish outside `2 * r`)
  obtain ⟨clX, hclX_sm, hclX_eq, hclX_bd, hclX_zero⟩ := smooth_clamp0 hrxB_pos
  obtain ⟨clD, hclD_sm, hclD_eq, hclD_bd, hclD_zero⟩ := smooth_clamp0 hdCap_pos
  obtain ⟨clA, hclA_sm, hclA_eq, hclA_bd, hclA_zero⟩ := smooth_clamp0 haB_pos
  have hclX_rx (z : ℝ) : |clX z| ≤ s.rx := by
    have := hclX_bd z; linarith [min_le_left (s.rx / 2) (rx0 / 2)]
  have hclD_drop (D : ℝ) : |clD D| ≤ s.dDrop := (hclD_bd D).trans hdCap_drop
  have hclA_max (a : ℝ) : |clA a| ≤ s.aMax := by
    have := hclA_bd a; linarith [min_le_left (s.aMax / 2) (rLin / 4)]
  -- Global smooth building blocks
  let phiCl : ℝ → ℝ := fun z => phi fast fold (clX z)
  have hphiCl_sm : ContDiff ℝ ∞ phiCl := shape.phi_smooth.comp hclX_sm
  have hphiCl_pos (z : ℝ) : 0 < phiCl z :=
    foldBand_pos (by simpa only [add_sub_cancel_left] using s.phi_in_band (fold + clX z) (by simpa using hclX_rx z))
  let D1_cl : Plane → ℝ := fun p => 1 + clA p.2 * s.A0 (clD p.1)
  let J0_cl : Plane → ℝ := fun p => D1_cl p ^ 2 - 2 * clA p.2 ^ 2 * clD p.1 * s.C0 (clD p.1) ^ 2
  let L_lin : ℝ → ℝ := fun U => 1 + A1 * clD U
  let DL_cl : Plane → ℝ := fun p => 1 + clA p.2 * L_lin p.1
  have hD1_pos (p : Plane) : 1 / 2 ≤ D1_cl p :=
    (s.denom_pos (clD p.1) (clA p.2) (hclD_drop p.1) (hclA_max p.2)).1
  have hJ0_pos (p : Plane) : 1 / 4 ≤ J0_cl p :=
    (s.denom_pos (clD p.1) (clA p.2) (hclD_drop p.1) (hclA_max p.2)).2
  have hDL_pos (p : Plane) : 1 / 2 < DL_cl p := hlin_box (clD p.1) (clA p.2) (hclD_bd p.1) (hclA_bd p.2)
  have hD1_ne (p : Plane) : D1_cl p ≠ 0 := by linarith [hD1_pos p]
  have hJ0_ne (p : Plane) : J0_cl p ≠ 0 := by linarith [hJ0_pos p]
  have hDL_ne (p : Plane) : DL_cl p ≠ 0 := by linarith [hDL_pos p]
  have hD1_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) D1_cl :=
    contDiff_const.add (((hclA_sm.of_le (nat_le_withTop_infty _)).comp contDiff_snd).mul
      (s.A0_cd.comp ((hclD_sm.of_le (nat_le_withTop_infty _)).comp contDiff_fst)))
  have hJ0_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) J0_cl :=
    (hD1_cd.pow 2).sub
      ((((contDiff_const.mul (((hclA_sm.of_le (nat_le_withTop_infty _)).comp contDiff_snd).pow 2)).mul
        ((hclD_sm.of_le (nat_le_withTop_infty _)).comp contDiff_fst))).mul
        ((s.C0_cd.comp ((hclD_sm.of_le (nat_le_withTop_infty _)).comp contDiff_fst)).pow 2))
  have hDL_cd : ContDiff ℝ ∞ DL_cl :=
    contDiff_const.add ((hclA_sm.comp contDiff_snd).mul
      (contDiff_const.add (contDiff_const.mul (hclD_sm.comp contDiff_fst))))
  -- `C_aRed` and `F_odd`
  let C_aRed : Plane → ℝ := fun p => s.C0Red (clD p.1) / J0_cl p
  have hCaRed_cd : ContDiff ℝ ((order + 12 : ℕ) : WithTop ℕ∞) C_aRed :=
    (s.C0Red_cd.comp ((hclD_sm.of_le (nat_le_withTop_infty _)).comp contDiff_fst)).div
      (hJ0_cd.of_le (Nat.cast_le.mpr (by omega))) hJ0_ne
  have hCaRed_d1_cd : ContDiff ℝ ((order + 11 : ℕ) : WithTop ℕ∞)
      (fun p : Plane => deriv (fun t => C_aRed (t, p.2)) p.1) :=
    contDiff_fst_deriv_plane (n := order + 11)
      (hCaRed_cd.of_le (show ((order + 11 + 1 : ℕ) : WithTop ℕ∞) ≤ ((order + 12 : ℕ) : WithTop ℕ∞) from
        Nat.cast_le.mpr (by omega)))
  have hCa_red_eq (D a : ℝ) (hD : |D| ≤ dCap) (ha : |a| ≤ aB) :
      s.C_a D a = D ^ order * C_aRed (D, a) := by
    have ha_m : |a| ≤ s.aMax := ha.trans ((min_le_left _ _).trans (by linarith [s.aMax_pos]))
    rw [s.C_a_formula D a (by linarith [hdCap_drop]) ha_m]
    simp only [C_aRed, J0_cl, D1_cl, hclD_eq D hD, hclA_eq a ha, s.C0_eq D]; ring
  have hCa_d_eq (D a : ℝ) (hD : |D| < dCap) (ha : |a| ≤ aB) :
      s.C_a D a + 2 * D * deriv (fun t => s.C_a t a) D =
        D ^ order * (((2 * order + 1 : ℕ) : ℝ) * C_aRed (D, a) +
          2 * D * deriv (fun t => C_aRed (t, a)) D) := by
    have heq : (fun t => s.C_a t a) =ᶠ[𝓝 D] fun t => t ^ order * C_aRed (t, a) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (abs_lt.mp hD)) fun t ht =>
        hCa_red_eq t a (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) ha
    have hdiff_r : DifferentiableAt ℝ (fun t => C_aRed (t, a)) D :=
      (hCaRed_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) D
    have hprod := (hasDerivAt_pow order D).fun_mul hdiff_r.hasDerivAt
    rw [hCa_red_eq D a hD.le ha, heq.deriv_eq, hprod.deriv]
    cases order with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  let H_sc : ℝ → ℝ → ℝ := fun r_d Y => Y ^ 2 * phiCl (r_d * Y)
  let dS_sc : ℝ → ℝ → ℝ := fun r_d Y =>
    √(2 * phiCl (r_d * Y)) + (r_d * Y) * (deriv (phi fast fold) (clX (r_d * Y)) / √(2 * phiCl (r_d * Y)))
  let F_odd : ℝ → ℝ → ℝ → ℝ := fun r_d Y a =>
    let D := r_d ^ 2 * H_sc r_d Y
    dS_sc r_d Y * H_sc r_d Y ^ order *
      (((2 * order + 1 : ℕ) : ℝ) * C_aRed (D, a) + 2 * D * deriv (fun t => C_aRed (t, a)) D)
  have hHsc_cd : ContDiff ℝ ∞ (fun p : ℝ × Plane => H_sc p.1 p.2.1) :=
    (contDiff_snd.fst.pow 2).mul (hphiCl_sm.comp (contDiff_fst.mul contDiff_snd.fst))
  have hdSsc_cd : ContDiff ℝ ∞ (fun p : ℝ × Plane => dS_sc p.1 p.2.1) := by
    have hz : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.1 * p.2.1) := contDiff_fst.mul contDiff_snd.fst
    have hsq : ContDiff ℝ ∞ (fun p : ℝ × Plane => √(2 * phiCl (p.1 * p.2.1))) :=
      (contDiff_const.mul (hphiCl_sm.comp hz)).sqrt fun p => (mul_pos two_pos (hphiCl_pos (p.1 * p.2.1))).ne'
    have hdp : ContDiff ℝ ∞ (fun p : ℝ × Plane => deriv (phi fast fold) (clX (p.1 * p.2.1))) :=
      (contDiff_infty_iff_deriv.mp shape.phi_smooth).2.comp (hclX_sm.comp hz)
    exact hsq.add (hz.mul (hdp.div hsq fun p => (Real.sqrt_pos_of_pos (by linarith [hphiCl_pos (p.1 * p.2.1)])).ne'))
  have hFodd_cd : ContDiff ℝ 8 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2) := by
    have hD : ContDiff ℝ 8 (fun p : ℝ × Plane => p.1 ^ 2 * H_sc p.1 p.2.1) :=
      ((contDiff_fst.pow 2).mul hHsc_cd).of_le (nat_le_withTop_infty 8)
    have hpair : ContDiff ℝ 8 (fun p : ℝ × Plane => (p.1 ^ 2 * H_sc p.1 p.2.1, p.2.2)) :=
      hD.prodMk contDiff_snd.snd
    have hc1 := (hCaRed_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ order + 12))).comp hpair
    have hc2 := (hCaRed_d1_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ order + 11))).comp hpair
    exact ((hdSsc_cd.of_le (nat_le_withTop_infty 8)).mul
      ((hHsc_cd.of_le (nat_le_withTop_infty 8)).pow order)).mul
      ((contDiff_const.mul hc1).add ((contDiff_const.mul hD).mul hc2))
  have hFodd_even (Y a : ℝ) : F_odd 0 (-Y) a = F_odd 0 Y a := by
    simp only [F_odd, H_sc, dS_sc, zero_mul, zero_pow (by decide : 2 ≠ 0), neg_sq]
  have hFodd_eq (r_d Y a : ℝ) (hz : |r_d * Y| ≤ rxB) (ha : |a| ≤ aB) :
      s.J_odd (fold + r_d * Y) a = (r_d ^ 2) ^ order * F_odd r_d Y a := by
    have hrx : |fold + r_d * Y - fold| ≤ s.rx := by
      rw [add_sub_cancel_left]; exact hz.trans ((min_le_left _ _).trans (by linarith [s.rx_pos]))
    have hD_eq : height - fast (fold + r_d * Y) = r_d ^ 2 * H_sc r_d Y := by
      rw [shape.fold_expand]; simp only [H_sc, phiCl, hclX_eq _ hz]; ring
    have hD_lt : |height - fast (fold + r_d * Y)| < dCap :=
      (hdrop_sm _ hz).trans_lt (half_lt_self hdCap_pos)
    have hdz_eq : deriv (signedCoord fast fold) (fold + r_d * Y) = dS_sc r_d Y := by
      have hp : 0 < phi fast fold (r_d * Y) :=
        foldBand_pos (by simpa only [add_sub_cancel_left] using s.phi_in_band (fold + r_d * Y) hrx)
      have harg : HasDerivAt (fun x : ℝ => 2 * phi fast fold (x - fold))
          (2 * deriv (phi fast fold) (r_d * Y)) (fold + r_d * Y) := by
        have h1 := ((shape.phi_smooth.differentiable (by simp) _).hasDerivAt.comp (fold + r_d * Y)
          ((hasDerivAt_id' _).sub_const fold)).const_mul 2
        simpa [add_sub_cancel_left] using h1
      have hsq : HasDerivAt (fun x : ℝ => √(2 * phi fast fold (x - fold)))
          (2 * deriv (phi fast fold) (r_d * Y) / (2 * √(2 * phi fast fold (r_d * Y)))) (fold + r_d * Y) := by
        simpa [add_sub_cancel_left] using harg.sqrt (by rw [add_sub_cancel_left]; linarith)
      have htot := ((hasDerivAt_id' (fold + r_d * Y)).sub_const fold).mul hsq
      rw [show signedCoord fast fold = (fun x : ℝ => x - fold) * (fun x : ℝ => √(2 * phi fast fold (x - fold))) from rfl,
        htot.deriv]
      simp only [add_sub_cancel_left, one_mul, dS_sc, phiCl, hclX_eq _ hz]; field_simp
    rw [s.J_odd_eq shape _ a hrx, hdz_eq, hCa_d_eq _ a hD_lt ha, hD_eq, mul_pow]
    simp only [F_odd]; ring
  -- `J1`: exact odd part of `J_0` (`C_aRed (d, a)`), with `J1 0 0 = coeff`.
  let J1 : ℝ → ℝ → ℝ := fun d a => C_aRed (d, a)
  have hJ1_cd : ContDiff ℝ 8 (fun p : Plane => J1 p.1 p.2) :=
    hCaRed_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ order + 12))
  have hJ1_zero : J1 0 0 = coeff := by
    simp only [J1, C_aRed, J0_cl, D1_cl, hclD_eq 0 (by simpa using hdCap_pos.le),
      hclA_eq 0 (by simpa using haB_pos.le), s.C0Red_zero]
    norm_num
  -- Common `H_sc` on `Plane × Plane` and `slow` clamped
  let slowCl : ℝ → ℝ := fun z => slow (fold + clX z)
  have hslowCl_sm : ContDiff ℝ ∞ slowCl :=
    control.smooth.comp (contDiff_const.add hclX_sm)
  have hHsc4_cd : ContDiff ℝ 8 (fun p : Plane × Plane => H_sc p.1.1 p.1.2) :=
    ((contDiff_fst.snd.pow 2).mul (hphiCl_sm.comp (contDiff_fst.fst.mul contDiff_fst.snd))).of_le
      (nat_le_withTop_infty 8)
  have hslow4_cd : ContDiff ℝ 8 (fun p : Plane × Plane => p.2.2 - slowCl (p.1.1 * p.1.2)) :=
    (contDiff_snd.snd.sub (hslowCl_sm.comp (contDiff_fst.fst.mul contDiff_fst.snd))).of_le
      (nat_le_withTop_infty 8)
  -- Helper for `U_u` convex combination in scaled variables `(r_d, Y, w, a), u`
  let Usc : Plane × Plane → ℝ → ℝ := fun p u =>
    p.1.1 ^ 2 * ((1 - p.2.1) + u * (H_sc p.1.1 p.1.2 - (1 - p.2.1)))
  have hUsc_cd : ContDiff ℝ 8 (fun q : (Plane × Plane) × ℝ => Usc q.1 q.2) :=
    ((contDiff_fst.fst.fst.pow 2).mul
      ((contDiff_const.sub contDiff_fst.snd.fst).add
        (contDiff_snd.mul ((hHsc4_cd.comp contDiff_fst).sub (contDiff_const.sub contDiff_fst.snd.fst)))))
  -- `PolyC` facts for `FactorBox`
  have hclD_poly : PolyC 6 clD :=
    PolyC.of_const_outside_ball (hclD_sm.of_le (nat_le_withTop_infty 6)) (c := 0) (R := 2 * dCap)
      fun x hx => hclD_zero x (by rwa [Real.norm_eq_abs] at hx)
  have hclA_poly : PolyC 6 clA :=
    PolyC.of_const_outside_ball (hclA_sm.of_le (nat_le_withTop_infty 6)) (c := 0) (R := 2 * aB)
      fun x hx => hclA_zero x (by rwa [Real.norm_eq_abs] at hx)
  have hphiCl_poly : PolyC 6 phiCl :=
    PolyC.of_const_outside_ball (hphiCl_sm.of_le (nat_le_withTop_infty 6)) (c := phi fast fold 0) (R := 2 * rxB)
      fun x hx => by simp only [phiCl, hclX_zero x (by rwa [Real.norm_eq_abs] at hx)]
  have hslowCl_poly : PolyC 6 slowCl :=
    PolyC.of_const_outside_ball (hslowCl_sm.of_le (nat_le_withTop_infty 6)) (c := slow fold) (R := 2 * rxB)
      fun x hx => by simp only [slowCl, hclX_zero x (by rwa [Real.norm_eq_abs] at hx), add_zero]
  have hsqPhi_poly : PolyC 6 (fun z : ℝ => √(2 * phiCl z)) :=
    PolyC.of_const_outside_ball
      (((contDiff_const.mul hphiCl_sm).sqrt fun z => (mul_pos two_pos (hphiCl_pos z)).ne').of_le (nat_le_withTop_infty 6))
      (c := √(2 * phi fast fold 0)) (R := 2 * rxB)
      fun z hz => by simp only [phiCl, hclX_zero z (by rwa [Real.norm_eq_abs] at hz)]
  have hdpPhi_poly : PolyC 6 (fun z : ℝ => deriv (phi fast fold) (clX z) / √(2 * phiCl z)) :=
    PolyC.of_const_outside_ball
      ((((contDiff_infty_iff_deriv.mp shape.phi_smooth).2.comp hclX_sm).div
        ((contDiff_const.mul hphiCl_sm).sqrt fun z => (mul_pos two_pos (hphiCl_pos z)).ne')
        fun z => (Real.sqrt_pos_of_pos (mul_pos two_pos (hphiCl_pos z))).ne').of_le (nat_le_withTop_infty 6))
      (c := deriv (phi fast fold) 0 / √(2 * phi fast fold 0)) (R := 2 * rxB)
      fun z hz => by simp only [phiCl, hclX_zero z (by rwa [Real.norm_eq_abs] at hz)]
  have hCaRed_poly : PolyC 8 C_aRed :=
    PolyC.of_plane_clamped (Rx := 2 * dCap) (Ry := 2 * aB)
      (hCaRed_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ order + 12)))
      (by linarith) (by linarith)
      (fun x y hx => by
        simp only [C_aRed, J0_cl, D1_cl, hclD_zero x hx,
          hclD_zero (2 * dCap + 1) (by rw [abs_of_pos (by linarith)]; linarith)])
      (fun x y hy => by
        simp only [C_aRed, J0_cl, D1_cl, hclA_zero y hy,
          hclA_zero (2 * aB + 1) (by rw [abs_of_pos (by linarith)]; linarith)])
  have hpr1_3 : PolyC 6 (fun p : ℝ × Plane => p.1) := PolyC.of_clm 6 (ContinuousLinearMap.fst ℝ ℝ Plane)
  have hpr2_3 : PolyC 6 (fun p : ℝ × Plane => p.2.1) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hpr3_3 : PolyC 6 (fun p : ℝ × Plane => p.2.2) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hHsc3_poly : PolyC 6 (fun p : ℝ × Plane => H_sc p.1 p.2.1) :=
    (hpr2_3.pow 2).mul (hphiCl_poly.comp (hpr1_3.mul hpr2_3))
  have hdSsc3_poly : PolyC 6 (fun p : ℝ × Plane => dS_sc p.1 p.2.1) :=
    (hsqPhi_poly.comp (hpr1_3.mul hpr2_3)).add
      ((hpr1_3.mul hpr2_3).mul (hdpPhi_poly.comp (hpr1_3.mul hpr2_3)))
  have hFodd_poly : PolyC 6 (fun p : ℝ × Plane => F_odd p.1 p.2.1 p.2.2) := by
    have hD : PolyC 6 (fun p : ℝ × Plane => p.1 ^ 2 * H_sc p.1 p.2.1) := (hpr1_3.pow 2).mul hHsc3_poly
    have hpair : PolyC 6 (fun p : ℝ × Plane => (p.1 ^ 2 * H_sc p.1 p.2.1, p.2.2)) := hD.prodMk hpr3_3
    have hc1 := (hCaRed_poly.of_le (by omega : 6 ≤ 8)).comp hpair
    have hc2 := ((hCaRed_poly.fst_deriv_plane).of_le (by omega : 6 ≤ 7)).comp hpair
    exact (hdSsc3_poly.mul (hHsc3_poly.pow order)).mul
      ((hc1.const_mul ((2 * order + 1 : ℕ) : ℝ)).add ((hD.const_mul 2).mul hc2))
  have hpr1_4 : PolyC 6 (fun p : Plane × Plane => p.1.1) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane))
  have hpr2_4 : PolyC 6 (fun p : Plane × Plane => p.1.2) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane))
  have hpr3_4 : PolyC 6 (fun p : Plane × Plane => p.2.1) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane))
  have hpr4_4 : PolyC 6 (fun p : Plane × Plane => p.2.2) :=
    PolyC.of_clm 6 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane))
  have hHsc4_poly : PolyC 6 (fun p : Plane × Plane => H_sc p.1.1 p.1.2) :=
    (hpr2_4.pow 2).mul (hphiCl_poly.comp (hpr1_4.mul hpr2_4))
  have hslow4_poly : PolyC 6 (fun p : Plane × Plane => p.2.2 - slowCl (p.1.1 * p.1.2)) :=
    hpr4_4.sub (hslowCl_poly.comp (hpr1_4.mul hpr2_4))
  have hfst_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => q.1) :=
    PolyC.of_clm 6 (ContinuousLinearMap.fst ℝ (Plane × Plane) ℝ)
  have hsnd_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => q.2) :=
    PolyC.of_clm 6 (ContinuousLinearMap.snd ℝ (Plane × Plane) ℝ)
  have hUsc_poly : PolyC 6 (fun q : (Plane × Plane) × ℝ => Usc q.1 q.2) :=
    (((hpr1_4.comp hfst_q).pow 2).mul
      (((PolyC.const 6 (1 : ℝ)).sub (hpr3_4.comp hfst_q)).add
        (hsnd_q.mul ((hHsc4_poly.comp hfst_q).sub ((PolyC.const 6 (1 : ℝ)).sub (hpr3_4.comp hfst_q))))))
  exact ⟨{
    rxB := rxB, dCap := dCap, dB := dB, aB := aB
    rxB_pos := hrxB_pos, dCap_pos := hdCap_pos, dB_pos := hdB_pos, aB_pos := haB_pos
    dB_eq := rfl, rxB_le := min_le_left _ _, dCap_drop := hdCap_drop, dB_le_max := hdB_le_max, aB_le := min_le_left _ _
    drop_small := hdrop_sm, lin_box := hlin_box
    clX := clX, clD := clD, clA := clA
    clX_sm := hclX_sm, clD_sm := hclD_sm, clA_sm := hclA_sm
    clX_eq := hclX_eq, clD_eq := hclD_eq, clA_eq := hclA_eq
    clX_bd := hclX_bd, clD_bd := hclD_bd, clA_bd := hclA_bd
    clX_zero := hclX_zero, clD_zero := hclD_zero, clA_zero := hclA_zero
    clX_rx := hclX_rx, clD_drop := hclD_drop, clA_max := hclA_max
    phiCl := phiCl, phiCl_def := fun _ => rfl, phiCl_sm := hphiCl_sm, phiCl_pos := hphiCl_pos
    D1_cl := D1_cl, D1_cl_def := fun _ => rfl, D1_cl_cd := hD1_cd, D1_cl_pos := hD1_pos
    J0_cl := J0_cl, J0_cl_def := fun _ => rfl, J0_cl_cd := hJ0_cd, J0_cl_pos := hJ0_pos
    DL_cl := DL_cl, DL_cl_def := fun _ => rfl, DL_cl_cd := hDL_cd, DL_cl_pos := hDL_pos
    C_aRed := C_aRed, C_aRed_def := fun _ => rfl, C_aRed_cd := hCaRed_cd, C_aRed_poly := hCaRed_poly, Ca_red_eq := hCa_red_eq
    H_sc := H_sc, H_sc_def := fun _ _ => rfl, H_sc4_cd := hHsc4_cd, H_sc4_poly := hHsc4_poly
    dS_sc := dS_sc, dS_sc_def := fun _ _ => rfl, dS_sc_cd := hdSsc_cd
    F_odd := F_odd, F_odd_def := fun _ _ _ => rfl, F_odd_cd := hFodd_cd, F_odd_poly := hFodd_poly, F_odd_even := hFodd_even, F_odd_eq := hFodd_eq
    J1 := J1, J1_def := fun _ _ => rfl, J1_cd := hJ1_cd, J1_zero := hJ1_zero
    slowCl := slowCl, slowCl_def := fun _ => rfl, slowCl_sm := hslowCl_sm, slow4_cd := hslow4_cd, slow4_poly := hslow4_poly
    clD_poly := hclD_poly, clA_poly := hclA_poly
    Usc := Usc, Usc_def := fun _ _ => rfl, Usc_cd := hUsc_cd, Usc_poly := hUsc_poly }⟩

private theorem exists_factorData_ge2 (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (box : FactorBox s) (terms : ℕ → ℝ → ℝ) (hord : 2 ≤ order) :
    Nonempty (FactorData s terms) := by
  let P := s.periodPoly terms
  let A1 := s.A_coeff 1
  have hD1_ne (p : Plane) : box.D1_cl p ≠ 0 := by linarith [box.D1_cl_pos p]
  have hJ0_ne (p : Plane) : box.J0_cl p ≠ 0 := by linarith [box.J0_cl_pos p]
  have hDL_ne (p : Plane) : box.DL_cl p ≠ 0 := by linarith [box.DL_cl_pos p]
  let rxB := box.rxB
  let dCap := box.dCap
  let dB := box.dB
  let aB := box.aB
  have hrxB_pos : 0 < rxB := box.rxB_pos
  have hdCap_pos : 0 < dCap := box.dCap_pos
  have hdB_pos : 0 < dB := box.dB_pos
  have haB_pos : 0 < aB := box.aB_pos
  have hdCap_drop : 2 * dCap ≤ s.dDrop := box.dCap_drop
  have hdB_le_max : dB ≤ s.dMax / 2 := box.dB_le_max
  have hlin_box := box.lin_box
  have hdrop_sm := box.drop_small
  let clX := box.clX
  let clD := box.clD
  let clA := box.clA
  have hclX_sm := box.clX_sm
  have hclD_sm := box.clD_sm
  have hclA_sm := box.clA_sm
  have hclX_eq := box.clX_eq
  have hclD_eq := box.clD_eq
  have hclA_eq := box.clA_eq
  have hclD_bd := box.clD_bd
  have hclA_bd := box.clA_bd
  let phiCl := box.phiCl
  let D1_cl := box.D1_cl
  let J0_cl := box.J0_cl
  let DL_cl := box.DL_cl
  let L_lin : ℝ → ℝ := fun U => 1 + A1 * clD U
  have hD1_cd := box.D1_cl_cd
  have hJ0_cd := box.J0_cl_cd
  have hDL_cd := box.DL_cl_cd
  let H_sc := box.H_sc
  have hHsc4_cd := box.H_sc4_cd
  let slowCl := box.slowCl
  have hslow4_cd := box.slow4_cd
  let Usc := box.Usc
  have hUsc_cd := box.Usc_cd
  let F_odd := box.F_odd
  have hFodd_cd := box.F_odd_cd
  have hFodd_even := box.F_odd_even
  have hFodd_eq := box.F_odd_eq
  let J1 := box.J1
  have hJ1_cd := box.J1_cd
  have hJ1_zero := box.J1_zero
  have hCa_red_eq := box.Ca_red_eq
  have hbox_dB : dB = dCap / 2 := box.dB_eq
  have hDL_def (p : Plane) : DL_cl p = 1 + clA p.2 * L_lin p.1 := box.DL_cl_def p
  have hD1_def (p : Plane) : D1_cl p = 1 + clA p.2 * s.A0 (clD p.1) := box.D1_cl_def p
  have hJ0_def (p : Plane) : J0_cl p = D1_cl p ^ 2 - 2 * clA p.2 ^ 2 * clD p.1 * s.C0 (clD p.1) ^ 2 := box.J0_cl_def p
  · -- Case `2 ≤ order`: decompose `s.A0 U = 1 + A1 * U + U ^ (m + 2) * A_rem U`
    let m := P.mBeta
    have hm_le : m + 2 ≤ order + 1 := P.mBeta_le hord
    have hzero_rem : ∀ j < m + 2, iteratedDeriv j (fun U => s.A0 U - (1 + A1 * U)) 0 = 0 := by
      intro j hj
      have hcdA : ContDiffAt ℝ (j : WithTop ℕ∞) s.A0 0 :=
        s.A0_cd.contDiffAt.of_le (Nat.cast_le.mpr (by omega))
      have hcdL : ContDiffAt ℝ (j : WithTop ℕ∞) (fun U => 1 + A1 * U) 0 :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
      change iteratedDeriv j (s.A0 - fun U => 1 + A1 * U) 0 = 0
      rw [iteratedDeriv_sub hcdA hcdL]
      match j with
      | 0 => simp [s.A0_zero]
      | 1 =>
        simp [iteratedDeriv_one, A1, A_coeff]
      | j + 2 =>
        have hlin0 : iteratedDeriv (j + 2) (fun U => 1 + A1 * U) 0 = 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd1 : deriv (fun U => 1 + A1 * U) = fun _ => A1 := by
            funext x; simp [(((hasDerivAt_id' x).const_mul A1).const_add 1).deriv]
          rw [hd1, deriv_const']; simp
        rw [hlin0, sub_zero]
        have hAj : s.A_coeff (j + 2) = 0 := by
          by_cases hB : P.hasBeta
          · have hB' : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 := hB
            have hm_eq : m = P.jBeta - 2 := by dsimp only [m]; rw [P.mBeta_eq, ite_eq_left hB]
            have hjb : P.jBeta = Nat.find hB' := by
              change (if h : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 then Nat.find h else order + 1) = Nat.find hB'
              rw [dite_eq_left hB']
            have hlt : j + 2 < Nat.find hB' := by
              have hge := (P.jBeta_spec hB).1
              omega
            by_contra hne
            exact Nat.find_min hB' hlt ⟨by omega, by have := (P.jBeta_spec hB).2; omega, hne⟩
          · have hm_eq : m = order - 1 := by dsimp only [m]; rw [P.mBeta_eq, ite_eq_right hB]
            by_contra hne
            exact hB ⟨j + 2, by omega, by omega, hne⟩
        unfold A_coeff at hAj
        exact (div_eq_zero_iff.mp hAj).resolve_right (by positivity)
    have hsplit_cd : ContDiff ℝ (((2 * order + 12 - (m + 2)) + (m + 2) : ℕ) : WithTop ℕ∞)
        (fun U => s.A0 U - (1 + A1 * U)) := by
      have : (2 * order + 12 - (m + 2)) + (m + 2) = 2 * order + 12 := by omega
      rw [this]
      exact s.A0_cd.sub (contDiff_const.add (contDiff_const.mul contDiff_id))
    obtain ⟨A_rem, hArem_cd, hArem_eq, hArem_zero⟩ := contDiff_div_pow_nat hsplit_cd hzero_rem
    have hArem_0 : A_rem 0 = s.A_coeff (m + 2) := by
      rw [hArem_zero]
      have hlin0 : iteratedDeriv (m + 2) (fun U => 1 + A1 * U) 0 = 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv (fun U => 1 + A1 * U) = fun _ => A1 := by
          funext x; simp [(((hasDerivAt_id' x).const_mul A1).const_add 1).deriv]
        rw [hd1, deriv_const']; simp
      have hcdA : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) s.A0 0 :=
        s.A0_cd.contDiffAt.of_le (Nat.cast_le.mpr (by omega))
      have hcdL : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (fun U => 1 + A1 * U) 0 :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
      change iteratedDeriv (m + 2) (s.A0 - fun U => 1 + A1 * U) 0 / ((m + 2).factorial : ℝ) = s.A_coeff (m + 2)
      rw [iteratedDeriv_sub hcdA hcdL, hlin0, sub_zero]; rfl
    have hrem_exp : 1 ≤ 2 * order + 1 - (m + 2) := by omega
    let R_A : Plane → ℝ := fun p =>
      A_rem (clD p.1) / (D1_cl p * DL_cl p) -
      2 * clA p.2 * clD p.1 ^ (2 * order + 1 - (m + 2)) * s.C0Red (clD p.1) ^ 2 / (D1_cl p * J0_cl p)
    have hRA_cd : ContDiff ℝ 12 R_A := by
      have hclD12 : ContDiff ℝ 12 (fun p : Plane => clD p.1) :=
        (hclD_sm.comp contDiff_fst).of_le (nat_le_withTop_infty 12)
      have hclA12 : ContDiff ℝ 12 (fun p : Plane => clA p.2) :=
        (hclA_sm.comp contDiff_snd).of_le (nat_le_withTop_infty 12)
      have hD1_12 : ContDiff ℝ 12 D1_cl :=
        hD1_cd.of_le (show ((12 : ℕ) : WithTop ℕ∞) ≤ ((2 * order + 12 : ℕ) : WithTop ℕ∞) from Nat.cast_le.mpr (by omega))
      have hJ0_12 : ContDiff ℝ 12 J0_cl :=
        hJ0_cd.of_le (show ((12 : ℕ) : WithTop ℕ∞) ≤ ((2 * order + 12 : ℕ) : WithTop ℕ∞) from Nat.cast_le.mpr (by omega))
      have hDL_12 : ContDiff ℝ 12 DL_cl := hDL_cd.of_le (nat_le_withTop_infty 12)
      have hAr_12 : ContDiff ℝ 12 (fun p : Plane => A_rem (clD p.1)) :=
        (hArem_cd.of_le (show ((12 : ℕ) : WithTop ℕ∞) ≤ ((2 * order + 12 - (m + 2) : ℕ) : WithTop ℕ∞) from
          Nat.cast_le.mpr (by omega))).comp hclD12
      have hCr_12 : ContDiff ℝ 12 (fun p : Plane => s.C0Red (clD p.1)) :=
        (s.C0Red_cd.of_le (show ((12 : ℕ) : WithTop ℕ∞) ≤ ((order + 12 : ℕ) : WithTop ℕ∞) from
          Nat.cast_le.mpr (by omega))).comp hclD12
      exact (hAr_12.div (hD1_12.mul hDL_12) (fun p => mul_ne_zero (hD1_ne p) (hDL_ne p))).sub
        (((((contDiff_const.mul hclA12).mul (hclD12.pow _)).mul (hCr_12.pow 2))).div
          (hD1_12.mul hJ0_12) (fun p => mul_ne_zero (hD1_ne p) (hJ0_ne p)))
    let B1 : Plane → ℝ := fun p =>
      (((m + 2) * (m + 1) : ℕ) : ℝ) * R_A p +
      2 * ((m + 2 : ℕ) : ℝ) * p.1 * deriv (fun t => R_A (t, p.2)) p.1 +
      p.1 ^ 2 * deriv (deriv (fun t => R_A (t, p.2))) p.1
    have hB1_cd : ContDiff ℝ 10 B1 := by
      have hd1 : ContDiff ℝ 11 (fun p : Plane => deriv (fun t => R_A (t, p.2)) p.1) :=
        contDiff_fst_deriv_plane (n := 11) hRA_cd
      have hd2 : ContDiff ℝ 10 (fun p : Plane => deriv (deriv (fun t => R_A (t, p.2))) p.1) :=
        contDiff_fst_deriv2_plane (n := 10) hRA_cd
      exact ((contDiff_const.mul (hRA_cd.of_le (by norm_num))).add
        ((contDiff_const.mul contDiff_fst).mul (hd1.of_le (by norm_num)))).add
        ((contDiff_fst.pow 2).mul hd2)
    have hclD0 : clD 0 = 0 := hclD_eq 0 (by simpa using hdCap_pos.le)
    have hclA0 : clA 0 = 0 := hclA_eq 0 (by simpa using haB_pos.le)
    have hB1_zero : B1 (0, 0) = (((m + 2) * (m + 1) : ℕ) : ℝ) * s.A_coeff (m + 2) := by
      simp only [B1, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), R_A,
        hD1_def, hDL_def, hJ0_def, L_lin, hclD0, hclA0, s.A0_zero, hArem_0]
      simp
    -- Exact `A_a` decomposition and second `U`-derivative on `|U| < dCap, |a| ≤ aB`
    have hAa_decomp (U a : ℝ) (hU : |U| ≤ dCap) (ha : |a| ≤ aB) :
        s.A_a U a = (1 + A1 * U) / (1 + a * (1 + A1 * U)) + U ^ (m + 2) * R_A (U, a) := by
      have ha_m : |a| ≤ s.aMax := ha.trans (box.aB_le.trans (by linarith [s.aMax_pos]))
      have hden := s.denom_pos U a (by linarith [hdCap_drop]) ha_m
      have hDLp := hlin_box U a (by linarith) (by linarith)
      rw [s.A_a_formula U a (by linarith [hdCap_drop]) ha_m]
      simp only [R_A, hD1_def, hDL_def, hJ0_def, L_lin]
      rw [show clD U = U from hclD_eq U hU, show clA a = a from hclA_eq a ha]
      have hA0_eq : s.A0 U = 1 + A1 * U + U ^ (m + 2) * A_rem U := by linarith [hArem_eq U]
      have hC0_sq : U * s.C0 U ^ 2 = U ^ (m + 2) * U ^ (2 * order + 1 - (m + 2)) * s.C0Red U ^ 2 := by
        rw [s.C0_eq U, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ', ← pow_add,
          show m + 2 + (2 * order + 1 - (m + 2)) = 2 * order + 1 by omega]
        ring
      have h1ne : 1 + a * s.A0 U ≠ 0 := by linarith [hden.1]
      have h2ne : (1 + a * s.A0 U) ^ 2 - 2 * a ^ 2 * U * s.C0 U ^ 2 ≠ 0 := by linarith [hden.2]
      have h3ne : 1 + a * (1 + A1 * U) ≠ 0 := by linarith
      have hfrac : s.A0 U / (1 + a * s.A0 U) - (1 + A1 * U) / (1 + a * (1 + A1 * U)) =
          U ^ (m + 2) * (A_rem U / ((1 + a * s.A0 U) * (1 + a * (1 + A1 * U)))) := by
        have h1ne' : 1 + a * (1 + A1 * U + U ^ (m + 2) * A_rem U) ≠ 0 := by rwa [← hA0_eq]
        rw [hA0_eq, div_sub_div _ _ h1ne' h3ne, ← mul_div_assoc]; congr 1; ring
      have hsecond : 2 * a * U * s.C0 U ^ 2 /
            ((1 + a * s.A0 U) * ((1 + a * s.A0 U) ^ 2 - 2 * a ^ 2 * U * s.C0 U ^ 2)) =
          U ^ (m + 2) * (2 * a * U ^ (2 * order + 1 - (m + 2)) * s.C0Red U ^ 2 /
            ((1 + a * s.A0 U) * ((1 + a * s.A0 U) ^ 2 - 2 * a ^ 2 * U * s.C0 U ^ 2))) := by
        rw [show 2 * a * U * s.C0 U ^ 2 = 2 * a * (U * s.C0 U ^ 2) by ring, hC0_sq]; ring
      rw [show (1 + A1 * U) / (1 + a * (1 + A1 * U)) +
          U ^ (m + 2) * (A_rem U / ((1 + a * s.A0 U) * (1 + a * (1 + A1 * U))) -
            2 * a * U ^ (2 * order + 1 - (m + 2)) * s.C0Red U ^ 2 /
              ((1 + a * s.A0 U) * ((1 + a * s.A0 U) ^ 2 - 2 * a ^ 2 * U * s.C0 U ^ 2))) =
          (1 + A1 * U) / (1 + a * (1 + A1 * U)) +
          U ^ (m + 2) * (A_rem U / ((1 + a * s.A0 U) * (1 + a * (1 + A1 * U)))) -
          U ^ (m + 2) * (2 * a * U ^ (2 * order + 1 - (m + 2)) * s.C0Red U ^ 2 /
            ((1 + a * s.A0 U) * ((1 + a * s.A0 U) ^ 2 - 2 * a ^ 2 * U * s.C0 U ^ 2))) by ring,
        ← hsecond, ← hfrac]
      ring
    have hAa_d2_eq (U a : ℝ) (hU : |U| < dCap) (ha : |a| ≤ aB) :
        deriv (deriv (fun t => s.A_a t a)) U =
          U ^ m * B1 (U, a) - 2 * a * A1 ^ 2 / DL_cl (U, a) ^ 3 := by
      let g1 : ℝ → ℝ := fun t => (1 + A1 * t) / (1 + a * (1 + A1 * t))
      let g2 : ℝ → ℝ := fun t => t ^ (m + 2) * R_A (t, a)
      have hopen : Ioo (-dCap) dCap ∈ 𝓝 U := isOpen_Ioo.mem_nhds (abs_lt.mp hU)
      have heq_f : (fun t => s.A_a t a) =ᶠ[𝓝 U] fun t => g1 t + g2 t :=
        Filter.Eventually.mono hopen fun t ht => hAa_decomp t a (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) ha
      have hDL_t (t : ℝ) (ht : t ∈ Ioo (-dCap) dCap) : 0 < 1 + a * (1 + A1 * t) := by
        have := hlin_box t a (by have := abs_lt.mpr ht; linarith) (by linarith); linarith
      have hR_sm : ContDiff ℝ 12 (fun t : ℝ => R_A (t, a)) :=
        hRA_cd.comp (contDiff_id.prodMk contDiff_const)
      have hg1_d1 (t : ℝ) (ht : t ∈ Ioo (-dCap) dCap) :
          HasDerivAt g1 (A1 / (1 + a * (1 + A1 * t)) ^ 2) t := by
        have hpos := hDL_t t ht
        have hn : HasDerivAt (fun x : ℝ => 1 + A1 * x) A1 t := by
          simpa using ((hasDerivAt_id' t).const_mul A1).const_add 1
        have hd : HasDerivAt (fun x : ℝ => 1 + a * (1 + A1 * x)) (a * A1) t := by
          simpa using (hn.const_mul a).const_add 1
        exact (hn.div hd hpos.ne').congr_deriv (by field_simp; ring)
      have hg2_d1 (t : ℝ) :
          HasDerivAt g2 ((((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) * R_A (t, a) +
            t ^ (m + 2) * deriv (fun s => R_A (s, a)) t) t := by
        have hr := (hR_sm.differentiable (by simp) t).hasDerivAt
        have hp : HasDerivAt (fun x : ℝ => x ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) t :=
          hasDerivAt_pow (m + 2) t
        exact hp.fun_mul hr
      have heq_d1 : deriv (fun t => s.A_a t a) =ᶠ[𝓝 U]
          fun t => A1 / (1 + a * (1 + A1 * t)) ^ 2 +
            ((((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) * R_A (t, a) +
              t ^ (m + 2) * deriv (fun s => R_A (s, a)) t) := by
        filter_upwards [heq_f.eventuallyEq_nhds, hopen] with t ht htm
        rw [ht.deriv_eq]
        exact ((hg1_d1 t htm).add (hg2_d1 t)).deriv
      rw [heq_d1.deriv_eq]
      have hposU := hDL_t U (abs_lt.mp hU)
      have h1d2 : HasDerivAt (fun t : ℝ => A1 / (1 + a * (1 + A1 * t)) ^ 2)
          (-(2 * a * A1 ^ 2 / (1 + a * (1 + A1 * U)) ^ 3)) U := by
        have hn : HasDerivAt (fun x : ℝ => 1 + A1 * x) A1 U := by
          simpa using ((hasDerivAt_id' U).const_mul A1).const_add 1
        have hd : HasDerivAt (fun x : ℝ => 1 + a * (1 + A1 * x)) (a * A1) U := by
          simpa using (hn.const_mul a).const_add 1
        exact ((hasDerivAt_const U A1).div (hd.fun_pow 2) (pow_ne_zero 2 hposU.ne')).congr_deriv
          (by field_simp; ring)
      have hr1 := (hR_sm.differentiable (by simp) U).hasDerivAt
      have hr2 := ((contDiff_deriv_nat (n := 11) hR_sm).differentiable (by simp) U).hasDerivAt
      have h2d2 := (((hasDerivAt_pow (m + 1) U).const_mul ((m + 2 : ℕ) : ℝ)).fun_mul hr1).add
        ((hasDerivAt_pow (m + 2) U).fun_mul hr2)
      have hsum := h1d2.add h2d2
      have hder := hsum.deriv
      rw [show deriv (fun t => A1 / (1 + a * (1 + A1 * t)) ^ 2 +
            ((((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) * R_A (t, a) +
              t ^ (m + 2) * deriv (fun s => R_A (s, a)) t)) U = _ from hder]
      simp only [B1, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
      rw [hDL_def (U, a)]
      dsimp only [L_lin]
      rw [show clD U = U from hclD_eq U hU.le, show clA a = a from hclA_eq a ha]
      push_cast; ring
    -- Build `F_beta`, `F_gamma`
    let F_beta : ℝ → ℝ → ℝ → ℝ → ℝ := fun r_d Y w a =>
      let p : Plane × Plane := ((r_d, Y), (w, a))
      (a - slowCl (r_d * Y)) *
        ∫ u in (0 : ℝ)..1, (1 - u) *
          (((1 - w) + u * (H_sc r_d Y - (1 - w))) ^ m) * B1 (Usc p u, a)
    let F_gamma : ℝ → ℝ → ℝ → ℝ → ℝ := fun r_d Y w a =>
      let p : Plane × Plane := ((r_d, Y), (w, a))
      (a - slowCl (r_d * Y)) *
        ∫ u in (0 : ℝ)..1, (1 - u) * (-(2 * A1 ^ 2 / DL_cl (Usc p u, a) ^ 3))
    have hFb_cd : ContDiff ℝ 8 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2) := by
      have hfam : ContDiff ℝ 8 (fun q : (Plane × Plane) × ℝ =>
          (1 - q.2) * (((1 - q.1.2.1) + q.2 * (H_sc q.1.1.1 q.1.1.2 - (1 - q.1.2.1))) ^ m) *
            B1 (Usc q.1 q.2, q.1.2.2)) :=
        ((contDiff_const.sub contDiff_snd).mul
          (((contDiff_const.sub contDiff_fst.snd.fst).add
            (contDiff_snd.mul ((hHsc4_cd.comp contDiff_fst).sub (contDiff_const.sub contDiff_fst.snd.fst)))).pow m)).mul
          ((hB1_cd.of_le (by norm_num)).comp (hUsc_cd.prodMk contDiff_fst.snd.snd))
      exact hslow4_cd.mul hfam.parametric_intervalIntegral
    have hFg_cd : ContDiff ℝ 8 (fun p : Plane × Plane => F_gamma p.1.1 p.1.2 p.2.1 p.2.2) := by
      have hDLp : ContDiff ℝ 8 (fun q : (Plane × Plane) × ℝ => DL_cl (Usc q.1 q.2, q.1.2.2)) :=
        (hDL_cd.of_le (nat_le_withTop_infty 8)).comp (hUsc_cd.prodMk contDiff_fst.snd.snd)
      have hfam : ContDiff ℝ 8 (fun q : (Plane × Plane) × ℝ =>
          (1 - q.2) * (-(2 * A1 ^ 2 / DL_cl (Usc q.1 q.2, q.1.2.2) ^ 3))) :=
        (contDiff_const.sub contDiff_snd).mul
          ((contDiff_const.div (hDLp.pow 3) fun q => pow_ne_zero 3 (hDL_ne _)).neg)
      exact hslow4_cd.mul hfam.parametric_intervalIntegral
    have hRA_poly : PolyC 8 R_A :=
      PolyC.of_plane_clamped (Rx := 2 * dCap) (Ry := 2 * aB)
        (hRA_cd.of_le (by norm_num : (8 : WithTop ℕ∞) ≤ 12))
        (by linarith) (by linarith)
        (fun x y hx => by
          have h1 : clD x = 0 := box.clD_zero x hx
          have h2 : clD (2 * dCap + 1) = 0 := box.clD_zero (2 * dCap + 1) (by rw [abs_of_pos (by linarith)]; linarith)
          simp only [R_A, hD1_def, hDL_def, hJ0_def, L_lin, h1, h2])
        (fun x y hy => by
          have h1 : clA y = 0 := box.clA_zero y hy
          have h2 : clA (2 * aB + 1) = 0 := box.clA_zero (2 * aB + 1) (by rw [abs_of_pos (by linarith)]; linarith)
          simp only [R_A, hD1_def, hDL_def, hJ0_def, L_lin, h1, h2])
    have hB1_poly : PolyC 6 B1 := by
      have hp1 : PolyC 6 (fun p : Plane => p.1) := PolyC.of_clm 6 (ContinuousLinearMap.fst ℝ ℝ ℝ)
      have h0 := hRA_poly.of_le (by omega : 6 ≤ 8)
      have h1 := (hRA_poly.fst_deriv_plane).of_le (by omega : 6 ≤ 7)
      have h2 := ((hRA_poly.fst_deriv_plane).fst_deriv_plane)
      exact ((h0.const_mul (((m + 2) * (m + 1) : ℕ) : ℝ)).add
        ((hp1.const_mul (2 * ((m + 2 : ℕ) : ℝ))).mul h1)).add ((hp1.pow 2).mul h2)
    have hDL_inv3_poly : PolyC 6 (fun p : Plane => -(2 * A1 ^ 2 / DL_cl p ^ 3)) :=
      PolyC.of_plane_clamped (Rx := 2 * dCap) (Ry := 2 * aB)
        ((contDiff_const.div ((hDL_cd.of_le (nat_le_withTop_infty 6)).pow 3)
          fun p => pow_ne_zero 3 (hDL_ne p)).neg)
        (by linarith) (by linarith)
        (fun x y hx => by
          have h1 : clD x = 0 := box.clD_zero x hx
          have h2 : clD (2 * dCap + 1) = 0 := box.clD_zero (2 * dCap + 1) (by rw [abs_of_pos (by linarith)]; linarith)
          simp only [hDL_def, L_lin, h1, h2])
        (fun x y hy => by
          have h1 : clA y = 0 := box.clA_zero y hy
          have h2 : clA (2 * aB + 1) = 0 := box.clA_zero (2 * aB + 1) (by rw [abs_of_pos (by linarith)]; linarith)
          simp only [hDL_def, L_lin, h1, h2])
    have hfst_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => q.1) :=
      PolyC.of_clm 6 (ContinuousLinearMap.fst ℝ (Plane × Plane) ℝ)
    have hsnd_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => q.2) :=
      PolyC.of_clm 6 (ContinuousLinearMap.snd ℝ (Plane × Plane) ℝ)
    have hw_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => 1 - q.1.2.1) :=
      (PolyC.const 6 (1 : ℝ)).sub
        (PolyC.of_clm 6 (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)).comp
          (ContinuousLinearMap.fst ℝ (Plane × Plane) ℝ)))
    have ha_q : PolyC 6 (fun q : (Plane × Plane) × ℝ => q.1.2.2) :=
      PolyC.of_clm 6 (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)).comp
        (ContinuousLinearMap.fst ℝ (Plane × Plane) ℝ))
    have hFb_poly : PolyC 6 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2) := by
      have hfam : PolyC 6 (fun q : (Plane × Plane) × ℝ =>
          (1 - q.2) * (((1 - q.1.2.1) + q.2 * (H_sc q.1.1.1 q.1.1.2 - (1 - q.1.2.1))) ^ m) *
            B1 (Usc q.1 q.2, q.1.2.2)) :=
        (((PolyC.const 6 (1 : ℝ)).sub hsnd_q).mul
          ((hw_q.add (hsnd_q.mul ((box.H_sc4_poly.comp hfst_q).sub hw_q))).pow m)).mul
          (hB1_poly.comp (box.Usc_poly.prodMk ha_q))
      exact box.slow4_poly.mul hfam.parametric_intervalIntegral
    have hFg_poly : PolyC 6 (fun p : Plane × Plane => F_gamma p.1.1 p.1.2 p.2.1 p.2.2) := by
      have hfam : PolyC 6 (fun q : (Plane × Plane) × ℝ =>
          (1 - q.2) * (-(2 * A1 ^ 2 / DL_cl (Usc q.1 q.2, q.1.2.2) ^ 3))) :=
        ((PolyC.const 6 (1 : ℝ)).sub hsnd_q).mul
          (hDL_inv3_poly.comp (box.Usc_poly.prodMk ha_q))
      exact box.slow4_poly.mul hfam.parametric_intervalIntegral
    have hUsc_eq : ∀ p u, Usc p u = p.1.1 ^ 2 * ((1 - p.2.1) + u * (H_sc p.1.1 p.1.2 - (1 - p.2.1))) :=
      box.Usc_def
    have hFeven_eq (r_d Y w a : ℝ) (hz : |r_d * Y| ≤ rxB) (hdw : |r_d ^ 2 * (1 - w)| ≤ dB) (ha : |a| ≤ aB) :
        s.J_even (fold + r_d * Y) (r_d ^ 2 * (1 - w)) a =
          (r_d ^ 2) ^ m * F_beta r_d Y w a + a * F_gamma r_d Y w a := by
      have hH_eq : height - fast (fold + r_d * Y) = r_d ^ 2 * H_sc r_d Y := by
        rw [shape.fold_expand]; simp only [H_sc, box.H_sc_def, box.phiCl_def, hclX_eq _ hz]; ring
      have hH_bd : |r_d ^ 2 * H_sc r_d Y| ≤ dB := by rw [← hH_eq]; exact hdrop_sm _ hz
      have hU_lt (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : |Usc ((r_d, Y), (w, a)) u| < dCap := by
        rw [uIcc_of_le zero_le_one] at hu
        have heq : Usc ((r_d, Y), (w, a)) u = (1 - u) * (r_d ^ 2 * (1 - w)) + u * (r_d ^ 2 * H_sc r_d Y) := by
          rw [hUsc_eq]; ring
        rw [heq]
        have htri : |(1 - u) * (r_d ^ 2 * (1 - w)) + u * (r_d ^ 2 * H_sc r_d Y)| ≤
            (1 - u) * |r_d ^ 2 * (1 - w)| + u * |r_d ^ 2 * H_sc r_d Y| := by
          refine (abs_add_le ..).trans ?_
          rw [abs_mul (1 - u), abs_mul u, abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
        have hle : (1 - u) * |r_d ^ 2 * (1 - w)| + u * |r_d ^ 2 * H_sc r_d Y| ≤ dB := by
          nlinarith [hu.1, hu.2, hdw, hH_bd]
        exact htri.trans_lt (by rw [hbox_dB] at hle; exact hle.trans_lt (half_lt_self hdCap_pos))
      unfold J_even
      rw [s.E_a_derivD_integral, hH_eq]
      have hcongr : (∫ u in (0 : ℝ)..1,
          (1 - u) * deriv (deriv (fun t => s.A_a t a))
            (r_d ^ 2 * (1 - w) + u * (r_d ^ 2 * H_sc r_d Y - r_d ^ 2 * (1 - w)))) =
          ∫ u in (0 : ℝ)..1,
            ((r_d ^ 2) ^ m * ((1 - u) * ((1 - w) + u * (H_sc r_d Y - (1 - w))) ^ m *
              B1 (Usc ((r_d, Y), (w, a)) u, a)) +
             a * ((1 - u) * (-(2 * A1 ^ 2 / DL_cl (Usc ((r_d, Y), (w, a)) u, a) ^ 3)))) := by
        apply intervalIntegral.integral_congr; intro u hu; dsimp only
        have harg : r_d ^ 2 * (1 - w) + u * (r_d ^ 2 * H_sc r_d Y - r_d ^ 2 * (1 - w)) =
            Usc ((r_d, Y), (w, a)) u := by rw [hUsc_eq]; ring
        rw [harg, hAa_d2_eq _ a (hU_lt u hu) ha]
        have hpow : Usc ((r_d, Y), (w, a)) u ^ m =
            (r_d ^ 2) ^ m * ((1 - w) + u * (H_sc r_d Y - (1 - w))) ^ m := by
          rw [hUsc_eq, mul_pow]
        rw [hpow]; ring
      have hc1 : Continuous (fun u : ℝ =>
          (r_d ^ 2) ^ m * ((1 - u) * ((1 - w) + u * (H_sc r_d Y - (1 - w))) ^ m *
            B1 (Usc ((r_d, Y), (w, a)) u, a))) := by
        have hB := hB1_cd.continuous
        have hU : Continuous (fun u : ℝ => Usc ((r_d, Y), (w, a)) u) := by
          have : (fun u : ℝ => Usc ((r_d, Y), (w, a)) u) =
              fun u : ℝ => r_d ^ 2 * ((1 - w) + u * (H_sc r_d Y - (1 - w))) := funext fun u => box.Usc_def _ u
          rw [this]; fun_prop
        exact continuous_const.mul (by
          refine ((continuous_const.sub continuous_id).mul (by fun_prop)).mul
            (hB.comp (hU.prodMk continuous_const)))
      have hc2 : Continuous (fun u : ℝ =>
          a * ((1 - u) * (-(2 * A1 ^ 2 / DL_cl (Usc ((r_d, Y), (w, a)) u, a) ^ 3)))) := by
        have hD := hDL_cd.continuous
        have hU : Continuous (fun u : ℝ => Usc ((r_d, Y), (w, a)) u) := by
          have : (fun u : ℝ => Usc ((r_d, Y), (w, a)) u) =
              fun u : ℝ => r_d ^ 2 * ((1 - w) + u * (H_sc r_d Y - (1 - w))) := funext fun u => box.Usc_def _ u
          rw [this]; fun_prop
        exact continuous_const.mul ((continuous_const.sub continuous_id).mul
          ((continuous_const.div ((hD.comp (hU.prodMk continuous_const)).pow 3)
            fun u => pow_ne_zero 3 (hDL_ne _)).neg))
      rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [F_beta, F_gamma, slowCl, box.slowCl_def, hclX_eq _ hz]; ring
    -- Build `J2`, `J3`
    let J2 : ℝ → ℝ → ℝ := fun d a =>
      (1 / 2) * ∫ v in (-1 : ℝ)..1,
        (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m *
            B1 (d * (1 + u * (v ^ 2 - 1)), a)
    let J3 : ℝ → ℝ → ℝ := fun d a =>
      (1 / 2) * ∫ v in (-1 : ℝ)..1,
        (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
          ∫ u in (0 : ℝ)..1, (1 - u) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + u * (v ^ 2 - 1)), a) ^ 3))
    have hE1_8 : ContDiff ℝ 8 s.E1 := s.E1_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 12))
    have hE2_8 : ContDiff ℝ 8 s.E2 := s.E2_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 12))
    have hJ2_cd : ContDiff ℝ 8 (fun p : Plane => J2 p.1 p.2) := by
      have harg_u : ContDiff ℝ 8 (fun q : (Plane × ℝ) × ℝ =>
          (q.1.1.1 * (1 + q.2 * (q.1.2 ^ 2 - 1)), q.1.1.2)) :=
        (contDiff_fst.fst.fst.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.snd.pow 2).sub contDiff_const)))).prodMk
          contDiff_fst.fst.snd
      have hinner : ContDiff ℝ 8 (fun q : (Plane × ℝ) × ℝ =>
          (1 - q.2) * (1 + q.2 * (q.1.2 ^ 2 - 1)) ^ m *
            B1 (q.1.1.1 * (1 + q.2 * (q.1.2 ^ 2 - 1)), q.1.1.2)) :=
        ((contDiff_const.sub contDiff_snd).mul
          ((contDiff_const.add (contDiff_snd.mul ((contDiff_fst.snd.pow 2).sub contDiff_const))).pow m)).mul
          ((hB1_cd.of_le (by norm_num)).comp harg_u)
      have houter : ContDiff ℝ 8 (fun q : Plane × ℝ =>
          (q.1.2 * s.E1 (q.1.1 * q.2 ^ 2) + s.E2 (q.1.1 * q.2 ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (q.2 ^ 2 - 1)) ^ m *
              B1 (q.1.1 * (1 + u * (q.2 ^ 2 - 1)), q.1.2)) :=
        ((contDiff_fst.snd.mul (hE1_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).add
          (hE2_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).mul
          hinner.parametric_intervalIntegral
      exact contDiff_const.mul houter.parametric_intervalIntegral
    have hJ3_cd : ContDiff ℝ 8 (fun p : Plane => J3 p.1 p.2) := by
      have harg_u : ContDiff ℝ 8 (fun q : (Plane × ℝ) × ℝ =>
          (q.1.1.1 * (1 + q.2 * (q.1.2 ^ 2 - 1)), q.1.1.2)) :=
        (contDiff_fst.fst.fst.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.snd.pow 2).sub contDiff_const)))).prodMk
          contDiff_fst.fst.snd
      have hDLu : ContDiff ℝ 8 (fun q : (Plane × ℝ) × ℝ => DL_cl (q.1.1.1 * (1 + q.2 * (q.1.2 ^ 2 - 1)), q.1.1.2)) :=
        (hDL_cd.of_le (nat_le_withTop_infty 8)).comp harg_u
      have hinner : ContDiff ℝ 8 (fun q : (Plane × ℝ) × ℝ =>
          (1 - q.2) * (-(2 * A1 ^ 2 / DL_cl (q.1.1.1 * (1 + q.2 * (q.1.2 ^ 2 - 1)), q.1.1.2) ^ 3))) :=
        (contDiff_const.sub contDiff_snd).mul
          ((contDiff_const.div (hDLu.pow 3) fun q => pow_ne_zero 3 (hDL_ne _)).neg)
      have houter : ContDiff ℝ 8 (fun q : Plane × ℝ =>
          (q.1.2 * s.E1 (q.1.1 * q.2 ^ 2) + s.E2 (q.1.1 * q.2 ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * (-(2 * A1 ^ 2 / DL_cl (q.1.1 * (1 + u * (q.2 ^ 2 - 1)), q.1.2) ^ 3))) :=
        ((contDiff_fst.snd.mul (hE1_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).add
          (hE2_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).mul
          hinner.parametric_intervalIntegral
      exact contDiff_const.mul houter.parametric_intervalIntegral
    have hJ2_zero (hB : P.hasBeta) : J2 0 0 = P.betaCoeff := by
      have hval : J2 0 0 = (1 / 2) * ∫ v in (-1 : ℝ)..1,
          (∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) * B1 (0, 0) := by
        simp only [J2, zero_mul, zero_add, s.E2_zero, one_mul]
        congr 1; apply intervalIntegral.integral_congr; intro v _; dsimp only
        rw [← intervalIntegral.integral_mul_const]
      rw [hval, intervalIntegral.integral_mul_const, hB1_zero,
        show (1 / 2 : ℝ) * ((∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) *
          ((((m + 2) * (m + 1) : ℕ) : ℝ) * s.A_coeff (m + 2))) =
          s.A_coeff (m + 2) * (((m + 2) * (m + 1) : ℝ) * (1 / 2) *
            ∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) by push_cast; ring,
        evenHarmonic_integral m]
      have hm_eq : m + 2 = P.jBeta := by
        have hge := (P.jBeta_spec hB).1
        have : m = P.jBeta - 2 := by dsimp only [m]; rw [P.mBeta_eq, ite_eq_left hB]
        omega
      rw [hm_eq]
      have hB' : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 := hB
      change s.A_coeff P.jBeta * evenHarmonic P.jBeta =
        if ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 then
          s.A_coeff (if h : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 then Nat.find h else order + 1) *
            evenHarmonic (if h : ∃ j, 2 ≤ j ∧ j ≤ order ∧ s.A_coeff j ≠ 0 then Nat.find h else order + 1)
        else 0
      rw [ite_eq_left hB']; rfl
    have hJ3_zero : J3 0 0 = -A1 ^ 2 := by
      simp only [J3, zero_mul, zero_add, s.E2_zero, one_mul, hDL_def, L_lin, hclD0, hclA0]
      have hi1 : (∫ u in (0 : ℝ)..1, (1 - u) * -(2 * A1 ^ 2 / (1 + 0) ^ 3)) = -A1 ^ 2 := by
        have hsub : (∫ u in (0 : ℝ)..1, (1 - u)) = 1 / 2 := by
          have h1 := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
            (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => u)
            intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
          rw [intervalIntegral.integral_const, smul_eq_mul, integral_id] at h1
          linarith only [h1]
        have hmul_eq : (fun u : ℝ => (1 - u) * -(2 * A1 ^ 2 / (1 + 0) ^ 3)) =
            fun u : ℝ => (1 - u) * -(2 * A1 ^ 2) := by funext u; norm_num
        rw [hmul_eq, intervalIntegral.integral_mul_const, hsub]; ring
      have hcon : (fun _ : ℝ => ∫ u in (0 : ℝ)..1, (1 - u) * -(2 * A1 ^ 2 / (1 + 0) ^ 3)) = fun _ => -A1 ^ 2 :=
        funext fun _ => hi1
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hJ0_eq (d a eps : ℝ) (hd0 : 0 ≤ d) (hdd : d ≤ dB) (ha : |a| ≤ aB) :
        s.J0_fn d a eps = d ^ order * J1 d a + eps * d ^ m * J2 d a + eps * a * J3 d a := by
      have hd_cap : d < dCap := by rw [hbox_dB] at hdd; exact hdd.trans_lt (half_lt_self hdCap_pos)
      have hC_eq : s.C_a d a = d ^ order * J1 d a := by
        rw [hCa_red_eq d a (by rw [abs_of_nonneg hd0]; exact hd_cap.le) ha,
          show J1 d a = box.C_aRed (d, a) from box.J1_def d a]
      have hcongr : (∫ v in (-1 : ℝ)..1, (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
            s.E_a_derivD (d * v ^ 2) d a) =
          ∫ v in (-1 : ℝ)..1,
            (d ^ m * ((a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
              ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m *
                B1 (d * (1 + u * (v ^ 2 - 1)), a)) +
             a * ((a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
              ∫ u in (0 : ℝ)..1, (1 - u) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + u * (v ^ 2 - 1)), a) ^ 3)))) := by
        apply intervalIntegral.integral_congr; intro v hv; dsimp only
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        rw [s.E_a_derivD_integral]
        have hin : (∫ u in (0 : ℝ)..1,
            (1 - u) * deriv (deriv (fun t => s.A_a t a)) (d + u * (d * v ^ 2 - d))) =
            ∫ u in (0 : ℝ)..1,
              (d ^ m * ((1 - u) * (1 + u * (v ^ 2 - 1)) ^ m * B1 (d * (1 + u * (v ^ 2 - 1)), a)) +
               a * ((1 - u) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + u * (v ^ 2 - 1)), a) ^ 3)))) := by
          apply intervalIntegral.integral_congr; intro u hu; dsimp only
          rw [uIcc_of_le zero_le_one] at hu
          have harg : d + u * (d * v ^ 2 - d) = d * (1 + u * (v ^ 2 - 1)) := by ring
          have hU_lt : |d * (1 + u * (v ^ 2 - 1))| < dCap := by
            have h1u : 0 ≤ 1 + u * (v ^ 2 - 1) := by
              have : 1 + u * (v ^ 2 - 1) = (1 - u) + u * v ^ 2 := by ring
              rw [this]; exact add_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg hu.1 (sq_nonneg v))
            have h2u : 1 + u * (v ^ 2 - 1) ≤ 1 := by
              have : u * (v ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 (sub_nonpos.mpr hv2)
              linarith only [this]
            rw [abs_of_nonneg (mul_nonneg hd0 h1u)]
            exact (mul_le_of_le_one_right hd0 h2u).trans_lt hd_cap
          rw [harg, hAa_d2_eq _ a hU_lt ha, mul_pow]; ring
        have hci1 : Continuous (fun u : ℝ =>
            d ^ m * ((1 - u) * (1 + u * (v ^ 2 - 1)) ^ m * B1 (d * (1 + u * (v ^ 2 - 1)), a))) :=
          continuous_const.mul ((((continuous_const.sub continuous_id).mul (by fun_prop))).mul
            (hB1_cd.continuous.comp ((by fun_prop : Continuous fun u : ℝ => d * (1 + u * (v ^ 2 - 1))).prodMk continuous_const)))
        have hci2 : Continuous (fun u : ℝ =>
            a * ((1 - u) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + u * (v ^ 2 - 1)), a) ^ 3)))) :=
          continuous_const.mul ((continuous_const.sub continuous_id).mul
            ((continuous_const.div
              ((hDL_cd.continuous.comp ((continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).prodMk continuous_const)).pow 3)
              fun u => pow_ne_zero 3 (hDL_ne _)).neg))
        rw [hin, intervalIntegral.integral_add (hci1.intervalIntegrable 0 1) (hci2.intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have hco1 : Continuous (fun v : ℝ =>
          d ^ m * ((a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m *
              B1 (d * (1 + u * (v ^ 2 - 1)), a))) := by
        have harg_u : ContDiff ℝ 0 (fun qu : ℝ × ℝ => (d * (1 + qu.2 * (qu.1 ^ 2 - 1)), a)) :=
          (contDiff_const.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const)))).prodMk contDiff_const
        have hfi : ContDiff ℝ 0 (fun qu : ℝ × ℝ =>
            (1 - qu.2) * (1 + qu.2 * (qu.1 ^ 2 - 1)) ^ m *
              B1 (d * (1 + qu.2 * (qu.1 ^ 2 - 1)), a)) :=
          ((contDiff_const.sub contDiff_snd).mul
            ((contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const))).pow m)).mul
            ((hB1_cd.of_le (by norm_num)).comp harg_u)
        have hE1c := s.E1_cd.continuous
        have hE2c := s.E2_cd.continuous
        have hdv2 : Continuous (fun v : ℝ => d * v ^ 2) := continuous_const.mul (continuous_id.pow 2)
        exact continuous_const.mul
          (((continuous_const.mul (hE1c.comp hdv2)).add (hE2c.comp hdv2)).mul
            hfi.parametric_intervalIntegral.continuous)
      have hco2 : Continuous (fun v : ℝ =>
          a * ((a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) *
            ∫ u in (0 : ℝ)..1, (1 - u) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + u * (v ^ 2 - 1)), a) ^ 3)))) := by
        have harg_u : ContDiff ℝ 0 (fun qu : ℝ × ℝ => (d * (1 + qu.2 * (qu.1 ^ 2 - 1)), a)) :=
          (contDiff_const.mul (contDiff_const.add (contDiff_snd.mul ((contDiff_fst.pow 2).sub contDiff_const)))).prodMk contDiff_const
        have hfi : ContDiff ℝ 0 (fun qu : ℝ × ℝ =>
            (1 - qu.2) * (-(2 * A1 ^ 2 / DL_cl (d * (1 + qu.2 * (qu.1 ^ 2 - 1)), a) ^ 3))) :=
          (contDiff_const.sub contDiff_snd).mul
            ((contDiff_const.div (((hDL_cd.of_le (nat_le_withTop_infty 0)).comp harg_u).pow 3)
              fun q => pow_ne_zero 3 (hDL_ne _)).neg)
        have hE1c := s.E1_cd.continuous
        have hE2c := s.E2_cd.continuous
        have hdv2 : Continuous (fun v : ℝ => d * v ^ 2) := continuous_const.mul (continuous_id.pow 2)
        exact continuous_const.mul
          (((continuous_const.mul (hE1c.comp hdv2)).add (hE2c.comp hdv2)).mul
            hfi.parametric_intervalIntegral.continuous)
      unfold J0_fn
      rw [hC_eq, hcongr, intervalIntegral.integral_add (hco1.intervalIntegrable (-1) 1) (hco2.intervalIntegrable (-1) 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [J2, J3]; ring
    have hFb_even (Y w a : ℝ) : F_beta 0 (-Y) w a = F_beta 0 Y w a := by
      have hH : H_sc 0 (-Y) = H_sc 0 Y := by simp only [H_sc, box.H_sc_def, zero_mul, neg_sq]
      have hU (u : ℝ) : Usc ((0, -Y), (w, a)) u = Usc ((0, Y), (w, a)) u := by
        simp only [Usc, box.Usc_def, zero_pow (by decide : 2 ≠ 0), zero_mul]
      dsimp only [F_beta]; simp only [zero_mul, hH, hU]
    have hFg_even (Y w a : ℝ) : F_gamma 0 (-Y) w a = F_gamma 0 Y w a := by
      have hU (u : ℝ) : Usc ((0, -Y), (w, a)) u = Usc ((0, Y), (w, a)) u := by
        simp only [Usc, box.Usc_def, zero_pow (by decide : 2 ≠ 0), zero_mul]
      dsimp only [F_gamma]; simp only [zero_mul, hU]
    exact ⟨{
      rxB := rxB, dB := dB, aB := aB
      rxB_pos := hrxB_pos, dB_pos := hdB_pos, aB_pos := haB_pos
      rxB_le := box.rxB_le, dB_le := hdB_le_max, aB_le := box.aB_le
      drop_small := hdrop_sm
      F_odd := F_odd, F_odd_cd := hFodd_cd, F_odd_poly := box.F_odd_poly, F_odd_even := hFodd_even, F_odd_eq := hFodd_eq
      F_beta := F_beta, F_gamma := F_gamma
      F_beta_cd := hFb_cd, F_gamma_cd := hFg_cd
      F_beta_poly := hFb_poly, F_gamma_poly := hFg_poly
      F_beta_even := hFb_even
      F_gamma_even := hFg_even
      F_gamma_zero_of_A1 := fun h1 r_d Y w a => by simp [F_gamma, A1, h1]
      F_even_eq_ge2 := fun _ => hFeven_eq
      F_even_eq_le1 := fun h1 => by omega
      J1 := J1, J2 := J2, J3 := J3
      J1_cd := hJ1_cd, J2_cd := hJ2_cd, J3_cd := hJ3_cd
      J1_zero := hJ1_zero, J2_zero_of_hasBeta := hJ2_zero
      J3_zero := fun _ => hJ3_zero
      J3_zero_of_A1 := fun h1 d a => by simp [J3, A1, h1]
      J0_eq_ge2 := fun _ => hJ0_eq
      J0_eq_le1 := fun h1 => by omega }⟩

private theorem exists_factorData_le1 (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (box : FactorBox s) (terms : ℕ → ℝ → ℝ) (hord1 : order ≤ 1) :
    Nonempty (FactorData s terms) := by
  let P := s.periodPoly terms
  -- Case `order ≤ 1`: single even factor `F_beta = s.J_even`, `F_gamma = 0`, `J3 = 0`
  let F_beta : ℝ → ℝ → ℝ → ℝ → ℝ := fun r_d Y w a =>
    (a - box.slowCl (r_d * Y)) *
      s.E_a_derivD (box.clD (r_d ^ 2 * box.H_sc r_d Y)) (box.clD (r_d ^ 2 * (1 - w))) (box.clA a)
  have hFb_cd : ContDiff ℝ 8 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hEa8 : ContDiff ℝ 8 (fun q : (ℝ × ℝ) × ℝ => s.E_a_derivD q.1.1 q.1.2 q.2) :=
      s.E_a_derivD_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 10))
    have hH : ContDiff ℝ 8 (fun p : Plane × Plane => box.clD (p.1.1 ^ 2 * box.H_sc p.1.1 p.1.2)) :=
      (box.clD_sm.of_le (nat_le_withTop_infty 8)).comp ((contDiff_fst.fst.pow 2).mul box.H_sc4_cd)
    have hD : ContDiff ℝ 8 (fun p : Plane × Plane => box.clD (p.1.1 ^ 2 * (1 - p.2.1))) :=
      (box.clD_sm.of_le (nat_le_withTop_infty 8)).comp
        ((contDiff_fst.fst.pow 2).mul (contDiff_const.sub contDiff_snd.fst))
    have hA : ContDiff ℝ 8 (fun p : Plane × Plane => box.clA p.2.2) :=
      (box.clA_sm.of_le (nat_le_withTop_infty 8)).comp contDiff_snd.snd
    exact box.slow4_cd.mul (hEa8.comp ((hH.prodMk hD).prodMk hA))
  have hFb_poly : PolyC 6 (fun p : Plane × Plane => F_beta p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hr_p : PolyC 6 (fun p : Plane × Plane => p.1.1) :=
      PolyC.of_clm 6 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane))
    have hw_p : PolyC 6 (fun p : Plane × Plane => 1 - p.2.1) :=
      (PolyC.const 6 (1 : ℝ)).sub
        (PolyC.of_clm 6 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)))
    have ha_p : PolyC 6 (fun p : Plane × Plane => p.2.2) :=
      PolyC.of_clm 6 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane))
    have harg : PolyC 6 (fun p : Plane × Plane =>
        ((box.clD (p.1.1 ^ 2 * box.H_sc p.1.1 p.1.2), box.clD (p.1.1 ^ 2 * (1 - p.2.1))), box.clA p.2.2)) :=
      ((box.clD_poly.comp ((hr_p.pow 2).mul box.H_sc4_poly)).prodMk
        (box.clD_poly.comp ((hr_p.pow 2).mul hw_p))).prodMk (box.clA_poly.comp ha_p)
    have hEa6 : ContDiff ℝ (6 : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ => s.E_a_derivD q.1.1 q.1.2 q.2) :=
      s.E_a_derivD_cd.of_le (Nat.cast_le.mpr (by omega : 6 ≤ 2 * order + 10))
    have hcomp := PolyC.of_comp_compact (R := max (2 * box.dCap) (2 * box.aB)) hEa6 harg fun p => by
      change max (max ‖box.clD _‖ ‖box.clD _‖) ‖box.clA _‖ ≤ max (2 * box.dCap) (2 * box.aB)
      exact max_le (max_le ((box.clD_bd _).trans (le_max_left _ _)) ((box.clD_bd _).trans (le_max_left _ _)))
        ((box.clA_bd _).trans (le_max_right _ _))
    exact box.slow4_poly.mul hcomp
  let J2 : ℝ → ℝ → ℝ := fun d a =>
    (1 / 2) * ∫ v in (-1 : ℝ)..1,
      (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) * s.E_a_derivD (d * v ^ 2) d a
  have hJ2_cd : ContDiff ℝ 8 (fun p : Plane => J2 p.1 p.2) := by
    have hE1_8 : ContDiff ℝ 8 s.E1 := s.E1_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 12))
    have hE2_8 : ContDiff ℝ 8 s.E2 := s.E2_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 12))
    have hEa8 : ContDiff ℝ 8 (fun q : (ℝ × ℝ) × ℝ => s.E_a_derivD q.1.1 q.1.2 q.2) :=
      s.E_a_derivD_cd.of_le (Nat.cast_le.mpr (by omega : 8 ≤ 2 * order + 10))
    have houter : ContDiff ℝ 8 (fun q : Plane × ℝ =>
        (q.1.2 * s.E1 (q.1.1 * q.2 ^ 2) + s.E2 (q.1.1 * q.2 ^ 2)) *
          s.E_a_derivD (q.1.1 * q.2 ^ 2) q.1.1 q.1.2) :=
      ((contDiff_fst.snd.mul (hE1_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).add
        (hE2_8.comp (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).mul
        (hEa8.comp (((contDiff_fst.fst.mul (contDiff_snd.pow 2)).prodMk contDiff_fst.fst).prodMk contDiff_fst.snd))
    exact contDiff_const.mul houter.parametric_intervalIntegral
  exact ⟨{
    rxB := box.rxB, dB := box.dB, aB := box.aB
    rxB_pos := box.rxB_pos, dB_pos := box.dB_pos, aB_pos := box.aB_pos
    rxB_le := box.rxB_le, dB_le := box.dB_le_max, aB_le := box.aB_le
    drop_small := box.drop_small
    F_odd := box.F_odd, F_odd_cd := box.F_odd_cd, F_odd_poly := box.F_odd_poly, F_odd_even := box.F_odd_even, F_odd_eq := box.F_odd_eq
    F_beta := F_beta, F_gamma := fun _ _ _ _ => 0
    F_beta_cd := hFb_cd, F_gamma_cd := contDiff_const
    F_beta_poly := hFb_poly, F_gamma_poly := PolyC.const 6 0
    F_beta_even := fun Y w a => by
      have hH : box.H_sc 0 (-Y) = box.H_sc 0 Y := by simp only [box.H_sc_def, zero_mul, neg_sq]
      dsimp only [F_beta]; simp only [zero_mul, hH]
    F_gamma_even := fun _ _ _ => rfl
    F_gamma_zero_of_A1 := fun _ _ _ _ _ => rfl
    F_even_eq_ge2 := fun h2 => by omega
    F_even_eq_le1 := fun _ r_d Y w a hz hdw ha => by
      have hH_eq : height - fast (fold + r_d * Y) = r_d ^ 2 * box.H_sc r_d Y := by
        rw [shape.fold_expand]; simp only [box.H_sc_def, box.phiCl_def, box.clX_eq _ hz]; ring
      have hH_cap : |r_d ^ 2 * box.H_sc r_d Y| ≤ box.dCap := by
        rw [← hH_eq]; exact (box.drop_small _ hz).trans (by rw [box.dB_eq]; linarith [box.dCap_pos])
      have hD_cap : |r_d ^ 2 * (1 - w)| ≤ box.dCap :=
        hdw.trans (by rw [box.dB_eq]; linarith [box.dCap_pos])
      simp only [J_even, F_beta, box.slowCl_def, box.clX_eq _ hz,
        box.clD_eq _ hH_cap, box.clD_eq _ hD_cap, box.clA_eq _ ha, hH_eq]
    J1 := box.J1, J2 := J2, J3 := fun _ _ => 0
    J1_cd := box.J1_cd, J2_cd := hJ2_cd, J3_cd := contDiff_const
    J1_zero := box.J1_zero
    J2_zero_of_hasBeta := fun hB => by
      have := (P.jBeta_spec hB); omega
    J3_zero := fun h2 => by omega
    J3_zero_of_A1 := fun _ _ _ => rfl
    J0_eq_ge2 := fun h2 => by omega
    J0_eq_le1 := fun _ d a eps hd0 hdd ha => by
      have hd_cap : |d| ≤ box.dCap := by
        rw [abs_of_nonneg hd0]; rw [box.dB_eq] at hdd; linarith [box.dCap_pos]
      unfold J0_fn J2; rw [box.Ca_red_eq d a hd_cap ha, box.J1_def]; ring }⟩

/-- Construct the smooth factorization `(5.14)` and `J_0` representation `(5.15)` from `FoldSplit`. -/
theorem exists_factorData (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (terms : ℕ → ℝ → ℝ) :
    Nonempty (FactorData s terms) := by
  obtain ⟨box⟩ := exists_factorBox s shape control
  by_cases hord : 2 ≤ order
  · exact exists_factorData_ge2 s shape box terms hord
  · exact exists_factorData_le1 s shape box terms (by omega)

end FoldSplit

/-! ### Part 4: `Assembled.J0_leading_higher` (Proposition 15, equation `(5.12)`) -/

namespace Assembled

private theorem J0_leading_higher_frozen {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (terms : ℕ → ℝ → ℝ)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms) :
    let P := s.periodPoly terms
    let a := fun data : Plane => biasAt laps data.1 data.2
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
  intro P a
  have hc_ne : coeff ≠ 0 := inputs.positive.ne'
  -- Useful limits along `escaping`: `d → 0`, `eps → 0`, `a → 0`, `eps / d = delta / s → 0`.
  have hd_pos_ev : ∀ᶠ data : Plane in escaping, 0 < data.1 ^ 2 * data.2 :=
    built.scale.positive.and (built.scale.recedes.eventually_gt_atTop 0) |>.mono fun _ ⟨h1, h2⟩ => by positivity
  have hd_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
    ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
  have ha_tend : Tendsto a escaping (𝓝 0) := built.passage.entrance.escape.biasSmall
  have heps_tend : Tendsto (fun data : Plane => data.1 ^ 3) escaping (𝓝 0) :=
    built.scale.cube.mono_right nhdsWithin_le_nhds
  have heps_div_d : Tendsto (fun data : Plane => data.1 ^ 3 / (data.1 ^ 2 * data.2)) escaping (𝓝 0) := by
    have hmul : Tendsto (fun data : Plane => data.1 * data.2⁻¹) escaping (𝓝 0) := by
      have h0 := built.scale.small.mul (tendsto_inv_atTop_zero.comp built.scale.recedes)
      simpa only [Function.comp_apply, mul_zero] using h0
    refine hmul.congr' ?_
    filter_upwards [built.scale.positive, built.scale.recedes.eventually_gt_atTop 0] with data hd hs
    field_simp
  have hda_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2 + |a data|) escaping (𝓝 0) := by
    simpa only [abs_zero, add_zero] using hd_tend.add ha_tend.abs
  have hd_le_dB : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < fac.dB :=
    hd_tend.eventually (Iio_mem_nhds fac.dB_pos)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 ≤ 1 :=
    hd_tend.eventually (Iic_mem_nhds zero_lt_one)
  have ha_le_aB : ∀ᶠ data : Plane in escaping, |a data| < fac.aB :=
    ha_tend.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds fac.aB_pos)
  have heps_le_d : ∀ᶠ data : Plane in escaping, data.1 ^ 3 ≤ data.1 ^ 2 * data.2 := by
    filter_upwards [heps_div_d.eventually (Iic_mem_nhds zero_lt_one), hd_pos_ev] with data hle hdp
    exact (div_le_one hdp).mp hle
  -- Compact `logOp` bounds for `J1, J2, J3`
  obtain ⟨M1, hM1, hJ1_bd⟩ := plane_logOp_bound fac.dB_pos.le fac.aB_pos.le
    (fac.J1_cd.of_le (by norm_num))
  obtain ⟨M2, hM2, hJ2_bd⟩ := plane_logOp_bound fac.dB_pos.le fac.aB_pos.le
    (fac.J2_cd.of_le (by norm_num))
  obtain ⟨M3, hM3, hJ3_bd⟩ := plane_logOp_bound fac.dB_pos.le fac.aB_pos.le
    (fac.J3_cd.of_le (by norm_num))
  -- Bias expansion via `series.expansion`
  have hbias_exp (m : ℕ) :
      (fun data : Plane => a data - Central.partialBias terms m (data.1 ^ 3)) =O[escaping]
        (fun data : Plane => (data.1 ^ 3) ^ (m + 1)) :=
    series.expansion route.corridor (scale := route.scale) built.scale.cube
      (built.runs.mono fun _ run => run.tiny.le) (built.runs.mono fun _ run => run.matches) m
  -- Partial bias identities from `Nat.find_min`
  have hpb_gamma (hG : P.hasGamma) (eps : ℝ) :
      Central.partialBias terms P.pGamma eps =
        Central.convolution terms (P.pGamma - 1) 0 * eps ^ P.pGamma := by
    have hspec := P.pGamma_spec hG
    unfold Central.partialBias
    have hp_eq : P.pGamma = (P.pGamma - 1) + 1 := by omega
    rw [hp_eq, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range (P.pGamma - 1),
        eps ^ (i + 1) * Central.convolution terms i 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < P.pGamma - 1 := Finset.mem_range.mp hi
      have hlt : i + 1 < Nat.find hG.2 := by
        have hp_eq' : P.pGamma = Nat.find hG.2 := s.periodPoly_pGamma_eq terms hG
        omega
      have hc0 : Central.convolution terms i 0 = 0 := by
        by_contra hne
        exact Nat.find_min hG.2 hlt ⟨by omega, by omega, by simpa using hne⟩
      rw [hc0, mul_zero]
    rw [hzero, zero_add, Nat.add_sub_cancel]; ring
  have hpb_no_gamma (hord : 2 ≤ order) (hA1 : P.A1 ≠ 0) (hG : ¬ P.hasGamma) (eps : ℝ) :
      Central.partialBias terms (order - 1) eps = 0 := by
    unfold Central.partialBias
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i < order - 1 := Finset.mem_range.mp hi
    have hc0 : Central.convolution terms i 0 = 0 := by
      by_contra hne
      exact hG ⟨hA1, i + 1, by omega, by omega, by simpa using hne⟩
    rw [hc0, mul_zero]
  have hBg_ex : ∃ B_g : ℝ, 0 < B_g ∧ ∀ᶠ data : Plane in escaping,
      P.hasGamma → |a data - Central.partialBias terms P.pGamma (data.1 ^ 3)| ≤ B_g * (data.1 ^ 3) ^ (P.pGamma + 1) := by
    by_cases hG : P.hasGamma
    · obtain ⟨B, hB⟩ := (hbias_exp P.pGamma).bound
      refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, ?_⟩
      filter_upwards [hB, built.scale.positive] with data hb hd _
      have heps : 0 < data.1 ^ 3 := pow_pos hd 3
      simp only [Real.norm_eq_abs, abs_of_pos (pow_pos heps _)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos heps _).le)
    · exact ⟨1, zero_lt_one, .of_forall fun _ h => (hG h).elim⟩
  have hBng_ex : ∃ B_ng : ℝ, 0 < B_ng ∧ ∀ᶠ data : Plane in escaping,
      2 ≤ order → P.A1 ≠ 0 → ¬ P.hasGamma → |a data| ≤ B_ng * (data.1 ^ 3) ^ order := by
    by_cases h : 2 ≤ order ∧ P.A1 ≠ 0 ∧ ¬ P.hasGamma
    · obtain ⟨B, hB⟩ := (hbias_exp (order - 1)).bound
      refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, ?_⟩
      filter_upwards [hB, built.scale.positive] with data hb hd _ _ _
      have heps : 0 < data.1 ^ 3 := pow_pos hd 3
      rw [hpb_no_gamma h.1 h.2.1 h.2.2 (data.1 ^ 3), sub_zero, show order - 1 + 1 = order by omega] at hb
      simp only [Real.norm_eq_abs, abs_of_pos (pow_pos heps _)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos heps _).le)
    · exact ⟨1, zero_lt_one, .of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  obtain ⟨B_g, hBg_pos, hBg_ev⟩ := hBg_ex
  obtain ⟨B_ng, hBng_pos, hBng_ev⟩ := hBng_ex
  -- Unified small-majorant `err` tending to 0 along `escaping`
  let errFn : Plane → ℝ := fun data =>
    let d := data.1 ^ 2 * data.2
    let eps := data.1 ^ 3
    (4 * ((order : ℝ) ^ 2 + 1) * M1 * |coeff|⁻¹ +
      4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹)) * (d + |a data|) +
    (4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ + M2 * |coeff|⁻¹) * (eps / d) +
    (4 * M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * (|Central.convolution terms (P.pGamma - 1) 0| + B_g)) *
      (d + |a data|) +
    (P.A1 ^ 2 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng) * eps
  have herr_tend : Tendsto errFn escaping (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x :=
      4 * ((order : ℝ) ^ 2 + 1) * M1 * |coeff|⁻¹ +
        4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹))).mul hda_tend
    have h2 := (tendsto_const_nhds (x :=
      4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ + M2 * |coeff|⁻¹)).mul heps_div_d
    have h3 := (tendsto_const_nhds (x :=
      4 * M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * (|Central.convolution terms (P.pGamma - 1) 0| + B_g))).mul hda_tend
    have h4 := (tendsto_const_nhds (x :=
      P.A1 ^ 2 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng)).mul heps_tend
    have hsum := ((h1.add h2).add h3).add h4
    simpa only [mul_zero, add_zero] using hsum
  have hfrozen_bd : ∀ᶠ data : Plane in escaping, ∀ k ≤ 2,
      |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
        P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) ≤
        errFn data := by
    filter_upwards [built.scale.positive, hd_pos_ev, hd_le_dB, hd_le1, ha_le_aB, heps_le_d,
      heps_tend.eventually (Iic_mem_nhds zero_lt_one), hBg_ev, hBng_ev]
      with data hd hdp hdd hd1 ha hle heps1 hbg hbng k hk
    set d := data.1 ^ 2 * data.2
    set eps := data.1 ^ 3
    have heps_pos : 0 < eps := pow_pos hd 3
    have hV_pos : 0 < P.scaleV d eps := P.scaleV_pos hc_ne hdp heps_pos.le
    have herr_nn : 0 ≤ errFn data := by unfold errFn; positivity
    have hda_nn : 0 ≤ d + |a data| := by positivity
    have heps_d_nn : 0 ≤ eps / d := div_nonneg heps_pos.le hdp.le
    have heq_s : (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) eps - P.polyPi (data.1 ^ 2 * s') eps) =
        fun s' => (fun t => s.J0_fn t (a data) eps - P.polyPi t eps) (data.1 ^ 2 * s') := rfl
    have hopen : Ioo 0 fac.dB ∈ 𝓝 d := isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩
    have hJ0_cd_at (delta s₀ : ℝ) (aFn : ℝ → ℝ) (hba : ContDiffAt ℝ 2 aFn s₀)
        (hD : ∀ᶠ s' in 𝓝 s₀, 0 < delta ^ 2 * s' ∧ delta ^ 2 * s' < fac.dB ∧ |aFn s'| < fac.aB) :
        ContDiffAt ℝ 2 (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') (delta ^ 3)) s₀ := by
      have hds : ContDiffAt ℝ 2 (fun s' : ℝ => delta ^ 2 * s') s₀ := contDiffAt_const.mul contDiffAt_id
      have hpair : ContDiffAt ℝ 2 (fun s' : ℝ => (delta ^ 2 * s', aFn s')) s₀ := hds.prodMk hba
      have hJ1c : ContDiffAt ℝ 2 (fun s' => fac.J1 (delta ^ 2 * s') (aFn s')) s₀ :=
        (fac.J1_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
      have hJ2c : ContDiffAt ℝ 2 (fun s' => fac.J2 (delta ^ 2 * s') (aFn s')) s₀ :=
        (fac.J2_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
      have hJ3c : ContDiffAt ℝ 2 (fun s' => fac.J3 (delta ^ 2 * s') (aFn s')) s₀ :=
        (fac.J3_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
      by_cases hord : 2 ≤ order
      · refine (((hds.pow order).mul hJ1c).add
          (((contDiffAt_const (c := delta ^ 3)).mul (hds.pow P.mBeta)).mul hJ2c)).add
          (((contDiffAt_const (c := delta ^ 3)).mul hba).mul hJ3c) |>.congr_of_eventuallyEq
          (Filter.Eventually.mono hD fun s' ⟨h1, h2, h3⟩ =>
            fac.J0_eq_ge2 hord _ _ _ h1.le h2.le h3.le)
      · refine (((hds.pow order).mul hJ1c).add
          ((contDiffAt_const (c := delta ^ 3)).mul hJ2c)).congr_of_eventuallyEq
          (Filter.Eventually.mono hD fun s' ⟨h1, h2, h3⟩ =>
            fac.J0_eq_le1 (by omega) _ _ _ h1.le h2.le h3.le)
    have hcd_diff : ContDiffAt ℝ 2 (fun t => s.J0_fn t (a data) eps - P.polyPi t eps) d := by
      have hJ0_loc : ContDiffAt ℝ 2 (fun t => s.J0_fn t (a data) eps) d := by
        have hpair : ContDiffAt ℝ 2 (fun t : ℝ => (t, a data)) d := contDiffAt_id.prodMk contDiffAt_const
        have hJ1c : ContDiffAt ℝ 2 (fun t => fac.J1 t (a data)) d :=
          (fac.J1_cd.of_le (by norm_num)).contDiffAt.comp d hpair
        have hJ2c : ContDiffAt ℝ 2 (fun t => fac.J2 t (a data)) d :=
          (fac.J2_cd.of_le (by norm_num)).contDiffAt.comp d hpair
        have hJ3c : ContDiffAt ℝ 2 (fun t => fac.J3 t (a data)) d :=
          (fac.J3_cd.of_le (by norm_num)).contDiffAt.comp d hpair
        by_cases hord : 2 ≤ order
        · refine ((((contDiffAt_id.pow order).mul hJ1c).add
            (((contDiffAt_const (c := eps)).mul (contDiffAt_id.pow P.mBeta)).mul hJ2c)).add
            ((contDiffAt_const (c := eps * a data)).mul hJ3c)).congr_of_eventuallyEq
            (Filter.Eventually.mono hopen fun t ht =>
              fac.J0_eq_ge2 hord t (a data) eps ht.1.le ht.2.le ha.le)
        · refine (((contDiffAt_id.pow order).mul hJ1c).add
            ((contDiffAt_const (c := eps)).mul hJ2c)).congr_of_eventuallyEq
            (Filter.Eventually.mono hopen fun t ht =>
              fac.J0_eq_le1 (by omega) t (a data) eps ht.1.le ht.2.le ha.le)
      have hPi_loc : ContDiffAt ℝ 2 (fun t => P.polyPi t eps) d :=
        (((contDiffAt_const.mul (contDiffAt_id.pow order)).add
          (contDiffAt_const.mul (contDiffAt_id.pow P.mBeta))).add contDiffAt_const)
      exact hJ0_loc.sub hPi_loc
    rw [heq_s, logOp_iter_comp_mul_const (data.1 ^ 2) (hcd_diff.of_le (Nat.cast_le.mpr hk))]
    have hd_s := P.d_pow_le_scaleV hc_ne hdp.le heps_pos.le
    have hJ1_cd_d : ContDiffAt ℝ 2 (fun t => fac.J1 t (a data) - coeff) d :=
      (((fac.J1_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const).contDiffAt
    have hJ1_term : |logOp^[k] (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d| / P.scaleV d eps ≤
        4 * ((order : ℝ) ^ 2 + 1) * M1 * |coeff|⁻¹ * (d + |a data|) := by
      have hb := logOp_iter_bound_of_pow_mul_cd (c := 1) (m := order) hdp.le hJ1_cd_d
        (mul_nonneg hM1 hda_nn)
        (fun j hj => by simpa only [fac.J1_zero] using (hJ1_bd d (a data) hdp.le hdd.le ha.le).2 j hj) hk
      rw [abs_one, one_mul] at hb
      rw [div_le_iff₀ hV_pos]
      calc _ ≤ 4 * (((order : ℝ) ^ 2 + 1) * d ^ order) * (M1 * (d + |a data|)) := hb
        _ ≤ 4 * (((order : ℝ) ^ 2 + 1) * (|coeff|⁻¹ * P.scaleV d eps)) * (M1 * (d + |a data|)) := by gcongr
        _ = _ := by ring
    by_cases hord : 2 ≤ order
    · have heq_t : (fun t => s.J0_fn t (a data) eps - P.polyPi t eps) =ᶠ[𝓝 d]
          fun t => ((1 * t ^ order) * (fac.J1 t (a data) - coeff) +
            (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) +
            (eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) :=
        Filter.Eventually.mono hopen fun t ht => by
          dsimp only
          rw [fac.J0_eq_ge2 hord t (a data) eps ht.1.le ht.2.le ha.le]
          unfold PeriodPolyData.polyPi; ring
      have ht1 : ContDiffAt ℝ 2 (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d :=
        (contDiffAt_const.mul (contDiffAt_id.pow order)).mul hJ1_cd_d
      have hJ2_cd_d : ContDiffAt ℝ 2 (fun t => fac.J2 t (a data) - P.betaCoeff) d :=
        (((fac.J2_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const).contDiffAt
      have ht2 : ContDiffAt ℝ 2 (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d :=
        (contDiffAt_const.mul (contDiffAt_id.pow P.mBeta)).mul hJ2_cd_d
      have hJ3_cd_d : ContDiffAt ℝ 2 (fun t => fac.J3 t (a data)) d :=
        ((fac.J3_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
      have ht3 : ContDiffAt ℝ 2 (fun t => eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) d :=
        (contDiffAt_const.mul hJ3_cd_d).sub contDiffAt_const
      rw [(logOp_iter_congr heq_t k).eq_of_nhds,
        logOp_iter_add_cd (ht1.add ht2) ht3 hk, logOp_iter_add_cd ht1 ht2 hk]
      have hJ2_term : |logOp^[k] (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d| / P.scaleV d eps ≤
          4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * (d + |a data|) +
          4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ * (eps / d) := by
        by_cases hB : P.hasBeta
        · have hb := logOp_iter_bound_of_pow_mul_cd (c := eps) (m := P.mBeta) hdp.le hJ2_cd_d
            (mul_nonneg hM2 hda_nn)
            (fun j hj => by simpa only [fac.J2_zero_of_hasBeta hB] using (hJ2_bd d (a data) hdp.le hdd.le ha.le).2 j hj) hk
          rw [abs_of_pos heps_pos] at hb
          have hbs := P.beta_term_le_scaleV hc_ne hdp.le hd1 heps_pos.le hle
          have h1 : |logOp^[k] (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d| / P.scaleV d eps ≤
              4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * (d + |a data|) := by
            rw [div_le_iff₀ hV_pos]
            calc _ ≤ 4 * (((P.mBeta : ℝ) ^ 2 + 1) * (eps * d ^ P.mBeta)) * (M2 * (d + |a data|)) := hb
              _ ≤ 4 * (((P.mBeta : ℝ) ^ 2 + 1) * (max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * P.scaleV d eps)) *
                    (M2 * (d + |a data|)) := by gcongr
              _ = _ := by ring
          exact h1.trans (le_add_of_nonneg_right (by positivity))
        · have hm_eq : P.mBeta = order - 1 := by rw [P.mBeta_eq, ite_eq_right hB]
          have hb := logOp_iter_bound_of_pow_mul_cd (c := eps) (m := P.mBeta) hdp.le hJ2_cd_d
            hM2 (fun j hj => by
              rw [P.beta_zero_of_not hB]; simpa using (hJ2_bd d (a data) hdp.le hdd.le ha.le).1 j hj) hk
          rw [abs_of_pos heps_pos] at hb
          have hed : eps * d ^ P.mBeta = (eps / d) * d ^ order := by
            rw [hm_eq]; have : d ^ order = d * d ^ (order - 1) := by
              cases order with
              | zero => omega
              | succ n => rw [Nat.add_sub_cancel, pow_succ']
            rw [this]; field_simp
          have h2 : |logOp^[k] (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d| / P.scaleV d eps ≤
              4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ * (eps / d) := by
            rw [div_le_iff₀ hV_pos]
            calc _ ≤ 4 * (((P.mBeta : ℝ) ^ 2 + 1) * (eps * d ^ P.mBeta)) * M2 := hb
              _ = 4 * (((P.mBeta : ℝ) ^ 2 + 1) * ((eps / d) * d ^ order)) * M2 := by rw [hed]
              _ ≤ 4 * (((P.mBeta : ℝ) ^ 2 + 1) * ((eps / d) * (|coeff|⁻¹ * P.scaleV d eps))) * M2 := by gcongr
              _ = _ := by ring
          exact h2.trans (le_add_of_nonneg_left (by positivity))
      have hJ3_term : |logOp^[k] (fun t => eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) d| / P.scaleV d eps ≤
          4 * M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * (d + |a data|) +
          (P.A1 ^ 2 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng) * eps := by
        by_cases hG : P.hasGamma
        · have hgam_eq : P.gammaCoeff = -P.A1 ^ 2 * Central.convolution terms (P.pGamma - 1) 0 :=
            s.periodPoly_gammaCoeff_eq terms hG
          have hrew : (fun t => eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) =
              fun t => (eps * a data) * (fac.J3 t (a data) - (-P.A1 ^ 2)) +
                (-P.A1 ^ 2 * eps * (a data - Central.partialBias terms P.pGamma eps)) := by
            funext t; rw [hpb_gamma hG eps, hgam_eq]; ring
          have ha_bd : |a data| ≤ (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * eps ^ P.pGamma := by
            have h1 : |a data| ≤ |a data - Central.partialBias terms P.pGamma eps| +
                |Central.partialBias terms P.pGamma eps| := by
              have := abs_add_le (a data - Central.partialBias terms P.pGamma eps)
                (Central.partialBias terms P.pGamma eps)
              simpa only [sub_add_cancel] using this
            rw [hpb_gamma hG eps, abs_mul, abs_of_pos (pow_pos heps_pos P.pGamma)] at h1
            have h2 : eps ^ (P.pGamma + 1) ≤ eps ^ P.pGamma := by
              rw [pow_succ]; nlinarith [pow_pos heps_pos P.pGamma, heps1]
            have h3 : |a data - Central.convolution terms (P.pGamma - 1) 0 * eps ^ P.pGamma| ≤ B_g * eps ^ P.pGamma := by
              rw [← hpb_gamma hG eps]
              exact (hbg hG).trans (mul_le_mul_of_nonneg_left h2 hBg_pos.le)
            linarith
          have hJ3_sub : ContDiffAt ℝ 2 (fun t => fac.J3 t (a data) - (-P.A1 ^ 2)) d := hJ3_cd_d.sub contDiffAt_const
          rw [hrew, logOp_iter_add_cd (contDiffAt_const.mul hJ3_sub) contDiffAt_const hk,
            logOp_iter_const_mul_cd (eps * a data) hJ3_sub hk]
          have hc_bd : |logOp^[k] (fun _ : ℝ => -P.A1 ^ 2 * eps * (a data - Central.partialBias terms P.pGamma eps)) d| ≤
              P.A1 ^ 2 * B_g * eps * eps ^ (P.pGamma + 1) := by
            match k with
            | 0 =>
              change |-P.A1 ^ 2 * eps * (a data - Central.partialBias terms P.pGamma eps)| ≤ _
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos heps_pos]
              have := mul_le_mul_of_nonneg_left (hbg hG) (mul_nonneg (sq_nonneg P.A1) heps_pos.le)
              linarith
            | 1 => simp [logOp]; positivity
            | 2 =>
              change |d * deriv (fun x : ℝ => x * deriv (fun _ : ℝ => -P.A1 ^ 2 * eps * (a data - Central.partialBias terms P.pGamma eps)) x) d| ≤ _
              simp [deriv_const]; positivity
          have hf_bd : |eps * a data * logOp^[k] (fun t => fac.J3 t (a data) - (-P.A1 ^ 2)) d| ≤
              M3 * (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * eps ^ (P.pGamma + 1) * (d + |a data|) := by
            rw [abs_mul, abs_mul, abs_of_pos heps_pos]
            have h3 := (hJ3_bd d (a data) hdp.le hdd.le ha.le).2 k hk
            rw [fac.J3_zero hord] at h3
            calc eps * |a data| * |logOp^[k] (fun t => fac.J3 t (a data) - (-P.A1 ^ 2)) d|
                ≤ eps * ((|Central.convolution terms (P.pGamma - 1) 0| + B_g) * eps ^ P.pGamma) * (M3 * (d + |a data|)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ha_bd heps_pos.le) h3 (abs_nonneg _)
                    (mul_nonneg heps_pos.le (mul_nonneg (add_nonneg (abs_nonneg _) hBg_pos.le) (pow_pos heps_pos _).le))
              _ = _ := by rw [pow_succ']; ring
          have hgs := P.gamma_term_le_scaleV hc_ne hdp.le hd1 heps_pos.le hle
          have htri : |eps * a data * logOp^[k] (fun t => fac.J3 t (a data) - (-P.A1 ^ 2)) d +
              logOp^[k] (fun _ : ℝ => -P.A1 ^ 2 * eps * (a data - Central.partialBias terms P.pGamma eps)) d| ≤
              M3 * (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * eps ^ (P.pGamma + 1) * (d + |a data|) +
              P.A1 ^ 2 * B_g * eps * eps ^ (P.pGamma + 1) :=
            (abs_add_le _ _).trans (add_le_add hf_bd hc_bd)
          have hdiv := div_le_div_of_nonneg_right htri hV_pos.le
          refine hdiv.trans ?_
          rw [add_div]
          refine add_le_add ?_ ?_
          · rw [div_le_iff₀ hV_pos]
            have hconv_nn : 0 ≤ |Central.convolution terms (P.pGamma - 1) 0| + B_g :=
              add_nonneg (abs_nonneg _) hBg_pos.le
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgs (mul_nonneg hM3 hconv_nn))
              hda_nn
            have hterm_nn : 0 ≤ M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) *
                (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * (d + |a data|) * P.scaleV d eps := by positivity
            linarith only [h1, hterm_nn]
          · rw [div_le_iff₀ hV_pos]
            have h1 := mul_le_mul_of_nonneg_left hgs (mul_nonneg (mul_nonneg (sq_nonneg P.A1) hBg_pos.le) heps_pos.le)
            have hterm_nn : 0 ≤ M3 * |coeff|⁻¹ * B_ng * eps * P.scaleV d eps := by positivity
            linarith only [h1, hterm_nn]
        · simp only [P.gamma_zero_of_not hG, zero_mul, sub_zero]
          by_cases hA1 : P.A1 = 0
          · have hJ3z : (fun t => eps * a data * fac.J3 t (a data)) = fun _ => 0 := by
              funext t; rw [fac.J3_zero_of_A1 hA1 t (a data), mul_zero]
            have hz0 : logOp^[k] (fun _ : ℝ => (0 : ℝ)) d = 0 := by
              match k with
              | 0 => rfl
              | 1 => simp [logOp]
              | 2 => change d * deriv (fun x : ℝ => x * deriv (fun _ : ℝ => (0 : ℝ)) x) d = 0; simp [deriv_const]
            rw [hJ3z, hz0, abs_zero, zero_div]; positivity
          · rw [logOp_iter_const_mul_cd (eps * a data) hJ3_cd_d hk, abs_mul, abs_mul, abs_of_pos heps_pos]
            have h3 := (hJ3_bd d (a data) hdp.le hdd.le ha.le).1 k hk
            have heps_pow : eps ^ order ≤ d ^ order := pow_le_pow_left₀ heps_pos.le hle order
            have hbd_num : eps * |a data| * |logOp^[k] (fun t => fac.J3 t (a data)) d| ≤
                M3 * B_ng * eps * d ^ order := by
              calc eps * |a data| * |logOp^[k] (fun t => fac.J3 t (a data)) d|
                  ≤ eps * (B_ng * eps ^ order) * M3 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hbng hord hA1 hG) heps_pos.le) h3 (abs_nonneg _) (by positivity)
                _ = M3 * B_ng * eps * eps ^ order := by ring
                _ ≤ M3 * B_ng * eps * d ^ order := by gcongr
            have h2 : eps * |a data| * |logOp^[k] (fun t => fac.J3 t (a data)) d| / P.scaleV d eps ≤
                M3 * |coeff|⁻¹ * B_ng * eps := by
              rw [div_le_iff₀ hV_pos]
              calc _ ≤ M3 * B_ng * eps * d ^ order := hbd_num
                _ ≤ M3 * B_ng * eps * (|coeff|⁻¹ * P.scaleV d eps) := by gcongr
                _ = _ := by ring
            have hnn_l : 0 ≤ 4 * M3 * max (|coeff|⁻¹) (|0|⁻¹) *
                (|Central.convolution terms (P.pGamma - 1) 0| + B_g) * (d + |a data|) +
                P.A1 ^ 2 * max (|coeff|⁻¹) (|0|⁻¹) * B_g * eps := by positivity
            have hdist : (P.A1 ^ 2 * max (|coeff|⁻¹) (|0|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng) * eps =
                P.A1 ^ 2 * max (|coeff|⁻¹) (|0|⁻¹) * B_g * eps + M3 * |coeff|⁻¹ * B_ng * eps := by ring
            rw [hdist]
            linarith only [h2, hnn_l]
      have htri : |logOp^[k] (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d +
          logOp^[k] (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d +
          logOp^[k] (fun t => eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) d| ≤
          |logOp^[k] (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d| +
          |logOp^[k] (fun t => (eps * t ^ P.mBeta) * (fac.J2 t (a data) - P.betaCoeff)) d| +
          |logOp^[k] (fun t => eps * a data * fac.J3 t (a data) - P.gammaCoeff * eps ^ (P.pGamma + 1)) d| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hdiv := div_le_div_of_nonneg_right htri hV_pos.le
      rw [add_div, add_div] at hdiv
      refine (hdiv.trans (add_le_add (add_le_add hJ1_term hJ2_term) hJ3_term)).trans ?_
      unfold errFn
      have hnn1 : 0 ≤ 4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ * (eps / d) := by positivity
      have hnn2 : 0 ≤ M2 * |coeff|⁻¹ * (eps / d) := by positivity
      linarith
    · have hord1 : order ≤ 1 := by omega
      have heq_t : (fun t => s.J0_fn t (a data) eps - P.polyPi t eps) =ᶠ[𝓝 d]
          fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff) + eps * fac.J2 t (a data) :=
        Filter.Eventually.mono hopen fun t ht => by
          dsimp only
          rw [fac.J0_eq_le1 hord1 t (a data) eps ht.1.le ht.2.le ha.le]
          have hB : ¬ P.hasBeta := fun h => by have := P.jBeta_spec h; omega
          have hG : ¬ P.hasGamma := fun h => by have := P.pGamma_spec h; omega
          unfold PeriodPolyData.polyPi
          rw [P.beta_zero_of_not hB, P.gamma_zero_of_not hG]; ring
      have ht1 : ContDiffAt ℝ 2 (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d :=
        (contDiffAt_const.mul (contDiffAt_id.pow order)).mul hJ1_cd_d
      have hJ2_cd_d : ContDiffAt ℝ 2 (fun t => fac.J2 t (a data)) d :=
        ((fac.J2_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
      have ht2 : ContDiffAt ℝ 2 (fun t => eps * fac.J2 t (a data)) d := contDiffAt_const.mul hJ2_cd_d
      rw [(logOp_iter_congr heq_t k).eq_of_nhds, logOp_iter_add_cd ht1 ht2 hk]
      have htri : |logOp^[k] (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d +
          logOp^[k] (fun t => eps * fac.J2 t (a data)) d| ≤
          |logOp^[k] (fun t => (1 * t ^ order) * (fac.J1 t (a data) - coeff)) d| +
          |logOp^[k] (fun t => eps * fac.J2 t (a data)) d| := abs_add_le _ _
      have hdiv := div_le_div_of_nonneg_right htri hV_pos.le
      rw [add_div] at hdiv
      have hJ2_term_le : |logOp^[k] (fun t => eps * fac.J2 t (a data)) d| / P.scaleV d eps ≤
          M2 * |coeff|⁻¹ * (eps / d) := by
        rw [logOp_iter_const_mul_cd eps hJ2_cd_d hk, abs_mul, abs_of_pos heps_pos]
        have h2 := (hJ2_bd d (a data) hdp.le hdd.le ha.le).1 k hk
        have hscale_div : eps / P.scaleV d eps ≤ |coeff|⁻¹ * (eps / d) := by
          rw [div_le_iff₀ hV_pos]
          have hd_le_pow : d ≤ d ^ order := by
            cases order with
            | zero => simpa using hd1
            | succ n =>
              have hn0 : n = 0 := by omega
              rw [hn0, pow_one]
          have h2' : d ≤ |coeff|⁻¹ * P.scaleV d eps := hd_le_pow.trans hd_s
          calc eps = (eps / d) * d := by field_simp
            _ ≤ (eps / d) * (|coeff|⁻¹ * P.scaleV d eps) := mul_le_mul_of_nonneg_left h2' heps_d_nn
            _ = |coeff|⁻¹ * (eps / d) * P.scaleV d eps := by ring
        calc eps * |logOp^[k] (fun t => fac.J2 t (a data)) d| / P.scaleV d eps
            = |logOp^[k] (fun t => fac.J2 t (a data)) d| * (eps / P.scaleV d eps) := by ring
          _ ≤ M2 * (|coeff|⁻¹ * (eps / d)) := mul_le_mul h2 hscale_div (by positivity) hM2
          _ = M2 * |coeff|⁻¹ * (eps / d) := by ring
      have herr_nn_rest : 0 ≤ 4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * (d + |a data|) +
          4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ * (eps / d) +
          4 * M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * (|Central.convolution terms (P.pGamma - 1) 0| + B_g) *
            (d + |a data|) +
          (P.A1 ^ 2 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng) * eps := by positivity
      have herr_eq : errFn data =
          4 * ((order : ℝ) ^ 2 + 1) * M1 * |coeff|⁻¹ * (d + |a data|) +
          M2 * |coeff|⁻¹ * (eps / d) +
          (4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * (d + |a data|) +
            4 * ((P.mBeta : ℝ) ^ 2 + 1) * M2 * |coeff|⁻¹ * (eps / d) +
            4 * M3 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * (|Central.convolution terms (P.pGamma - 1) 0| + B_g) *
              (d + |a data|) +
            (P.A1 ^ 2 * max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹) * B_g + M3 * |coeff|⁻¹ * B_ng) * eps) := by
        unfold errFn; ring
      rw [herr_eq]
      linarith only [hdiv, hJ1_term, hJ2_term_le, herr_nn_rest]
  refine squeeze_zero' ?_ ?_ herr_tend
  · filter_upwards [hd_pos_ev, built.scale.positive] with data hdp hd
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by omega : 0 < 3))
      (div_nonneg (abs_nonneg _) (P.scaleV_pos hc_ne hdp (by positivity)).le)
  · filter_upwards [hfrozen_bd] with data hbd
    exact Finset.sup'_le _ _ fun k hk => hbd k (by have := Finset.mem_range.mp hk; omega)

private theorem J0_leading_higher_freeze_diff {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (terms : ℕ → ℝ → ℝ)
    (fac : s.FactorData terms) :
    let P := s.periodPoly terms
    let a := fun data : Plane => biasAt laps data.1 data.2
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| /
            P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
  intro P a
  have hc_ne : coeff ≠ 0 := inputs.positive.ne'
  have hshape := inputs.shape
  have hcontrol := inputs.bias
  have hunits := inputs.units
  have hd_pos_ev : ∀ᶠ data : Plane in escaping, 0 < data.1 ^ 2 * data.2 :=
    built.scale.positive.and (built.scale.recedes.eventually_gt_atTop 0) |>.mono fun _ ⟨h1, h2⟩ => by positivity
  have hd_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
    ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
  have ha_tend : Tendsto a escaping (𝓝 0) := built.passage.entrance.escape.biasSmall
  have hd_le_dB : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < fac.dB :=
    hd_tend.eventually (Iio_mem_nhds fac.dB_pos)
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 ≤ 1 :=
    hd_tend.eventually (Iic_mem_nhds zero_lt_one)
  have ha_le_aB : ∀ᶠ data : Plane in escaping, |a data| < fac.aB :=
    ha_tend.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds fac.aB_pos)
  -- Difference between closed family `a(s') = biasAt laps delta s'` and frozen `a₀ = a data` is flat!
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher hshape hcontrol hunits
  have hT1_cd : ContDiff ℝ 8 (fun q : Plane => q.1 ^ order * fac.J1 q.1 q.2) :=
    (contDiff_fst.pow order).mul fac.J1_cd
  have hT2_cd : ContDiff ℝ 8 (fun q : Plane => q.1 ^ P.mBeta * fac.J2 q.1 q.2) :=
    (contDiff_fst.pow P.mBeta).mul fac.J2_cd
  have hT2s_cd : ContDiff ℝ 8 (fun q : Plane => fac.J2 q.1 q.2) := fac.J2_cd
  have hT3_cd : ContDiff ℝ 8 (fun q : Plane => q.2 * fac.J3 q.1 q.2) :=
    contDiff_snd.mul fac.J3_cd
  obtain ⟨P1, hP1, hbP1⟩ := plane_compact_C2_bound (dB := fac.dB) (aB := fac.aB) hT1_cd
  obtain ⟨P2, hP2, hbP2⟩ := plane_compact_C2_bound (dB := fac.dB) (aB := fac.aB) hT2_cd
  obtain ⟨P2s, hP2s, hbP2s⟩ := plane_compact_C2_bound (dB := fac.dB) (aB := fac.aB) hT2s_cd
  obtain ⟨P3, hP3, hbP3⟩ := plane_compact_C2_bound (dB := fac.dB) (aB := fac.aB) hT3_cd
  let M_tot := P1 + P2 + P2s + P3
  have hMtot : 0 ≤ M_tot := by unfold M_tot; positivity
  let C_corr : ℝ := (4 * (1 + route.eta) ^ 2 * |coeff|⁻¹) * (16 * M_tot * C_a)
  have hexp_flat_loc (N : ℕ) {c : ℝ} (hc : 0 < c) :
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
  have hdiff_flat : ∀ᶠ data : Plane in escaping, ∀ k ≤ 2,
      |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
        s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| /
          P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) ≤
        C_corr * ((1 / data.1) ^ (2 * order + 4) * Real.exp (-(c_a / data.1 ^ 3))) := by
    have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
      have ht := (hexp_flat_loc 0 hc_a).const_mul C_a
      rw [mul_zero] at ht
      filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one)] with data h
      simpa only [pow_zero, one_mul] using h
    have hdepth_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [built.passage.entrance.inside.1] : (0 : ℝ) < route.eta / 4)))
    have hd1_ev : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
      (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
    filter_upwards [ha_ev, built.scale.positive, built.scale.recedes.eventually_ge_atTop 1,
      hd_pos_ev, hd_le_dB, hd_le1, ha_le_aB, hdepth_lt, hd1_ev, hCa_exp]
      with data ha_fl hd hs1 hdp hdd hd1 ha hdep_lt hd1' hCae k hk
    set delta := data.1
    set s₀ := data.2
    set d := delta ^ 2 * s₀
    set eps := delta ^ 3
    set a₀ := a data
    set aFn := biasAt laps delta
    have heps_pos : 0 < eps := pow_pos hd 3
    have heps_le1 : eps ≤ 1 := pow_le_one₀ hd.le hd1'
    have hV_pos : 0 < P.scaleV d eps := P.scaleV_pos hc_ne hdp heps_pos.le
    have ha1_bd : |deriv aFn s₀| ≤ C_a * Real.exp (-(c_a / eps)) := by
      simpa only [iteratedDeriv_one] using ha_fl.2 1 (by omega) (by omega)
    have ha2_bd : |iteratedDeriv 2 aFn s₀| ≤ C_a * Real.exp (-(c_a / eps)) :=
      ha_fl.2 2 (by omega) (by omega)
    have hd_mem : d ∈ Icc (-fac.dB) fac.dB := ⟨by linarith, hdd.le⟩
    have ha_mem : a₀ ∈ Icc (-fac.aB) fac.aB := abs_le.mp ha.le
    have hV_lb : |coeff| * delta ^ (2 * order) ≤ P.scaleV d eps := by
      have hd_lb : delta ^ 2 ≤ d := by dsimp [d]; nlinarith [hs1, sq_nonneg delta]
      have hp : (delta ^ 2) ^ order ≤ d ^ order := pow_le_pow_left₀ (sq_nonneg delta) hd_lb order
      rw [← pow_mul] at hp
      unfold PeriodPolyData.scaleV
      have h2 : 0 ≤ |P.betaCoeff| * eps * d ^ P.mBeta := by positivity
      have h3 : 0 ≤ |P.gammaCoeff| * eps ^ (P.pGamma + 1) := by positivity
      nlinarith [abs_nonneg coeff]
    have hs2_le : s₀ ^ 2 ≤ (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by
      have hs_ub : s₀ ≤ (1 + route.eta) * (1 / delta) ^ 2 := by
        have h1 : s₀ ≤ route.eta / 4 / delta ^ 2 := (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by linarith [hdep_lt])
        have h2 : route.eta / 4 ≤ 1 + route.eta := by linarith [built.passage.entrance.inside.1]
        have heq : route.eta / 4 / delta ^ 2 = (route.eta / 4) * (1 / delta) ^ 2 := by
          rw [one_div_pow]; field_simp
        rw [heq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      calc s₀ ^ 2 ≤ ((1 + route.eta) * (1 / delta) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hs_ub 2
        _ = (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by rw [mul_pow, ← pow_mul]
    have hD_ev : ∀ᶠ s' in 𝓝 s₀, 0 < delta ^ 2 * s' ∧ delta ^ 2 * s' < fac.dB ∧ |aFn s'| < fac.aB := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩),
        ha_fl.1.self.continuousAt.abs.tendsto.eventually (Iio_mem_nhds ha)] with s' h1 h2
      exact ⟨h1.1, h1.2, h2⟩
    let Dfn (F : Plane → ℝ) (s' : ℝ) : ℝ := F (delta ^ 2 * s', aFn s') - F (delta ^ 2 * s', a₀)
    have hDfn_cd (F : Plane → ℝ) (hF_cd : ContDiff ℝ 8 F) : ContDiffAt ℝ 2 (Dfn F) s₀ :=
      ((hF_cd.of_le (by norm_num)).contDiffAt.comp s₀
        ((contDiffAt_const.mul contDiffAt_id).prodMk (ha_fl.1.self.of_le (by simp)))).sub
        ((hF_cd.of_le (by norm_num)).contDiffAt.comp s₀
          ((contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const))
    have hlog_bd_tot : ∀ j ≤ 2,
        |iteratedDeriv j (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') eps -
          s.J0_fn (delta ^ 2 * s') a₀ eps) s₀| ≤
          16 * M_tot * C_a * Real.exp (-(c_a / eps)) := by
      intro j hj
      by_cases hord : 2 ≤ order
      · have heq_s' : (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') eps -
            s.J0_fn (delta ^ 2 * s') a₀ eps) =ᶠ[𝓝 s₀]
            fun s' => (Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) s' +
              eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) s') +
              eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) s' :=
          hD_ev.mono fun s' ⟨h1, h2, h3⟩ => by
            dsimp only [Dfn]
            rw [fac.J0_eq_ge2 hord _ _ eps h1.le h2.le h3.le,
              fac.J0_eq_ge2 hord _ _ eps h1.le h2.le ha.le]; ring
        have hc1 := hDfn_cd _ hT1_cd
        have hc2 := hDfn_cd _ hT2_cd
        have hc3 := hDfn_cd _ hT3_cd
        rw [heq_s'.iteratedDeriv_eq j]
        change |iteratedDeriv j
          ((fun s' => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) s' +
              eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) s') +
            (fun s' => eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) s')) s₀| ≤ _
        rw [iteratedDeriv_add ((hc1.add ((contDiffAt_const (c := eps)).mul hc2)).of_le (Nat.cast_le.mpr hj))
            (((contDiffAt_const (c := eps)).mul hc3).of_le (Nat.cast_le.mpr hj))]
        change |iteratedDeriv j
            ((Dfn fun q => q.1 ^ order * fac.J1 q.1 q.2) +
              (fun s' => eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) s')) s₀ +
          iteratedDeriv j (fun s' => eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) s') s₀| ≤ _
        rw [iteratedDeriv_add (hc1.of_le (Nat.cast_le.mpr hj))
            (((contDiffAt_const (c := eps)).mul hc2).of_le (Nat.cast_le.mpr hj)),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
        have hb1 := plane_freeze_bound hT1_cd ha_fl.1 hd hd1' hP1 (by positivity) hCae ha1_bd ha2_bd
          (hbP1 (d, a₀) hd_mem ha_mem) j hj
        have hb2 := plane_freeze_bound hT2_cd ha_fl.1 hd hd1' hP2 (by positivity) hCae ha1_bd ha2_bd
          (hbP2 (d, a₀) hd_mem ha_mem) j hj
        have hb3 := plane_freeze_bound hT3_cd ha_fl.1 hd hd1' hP3 (by positivity) hCae ha1_bd ha2_bd
          (hbP3 (d, a₀) hd_mem ha_mem) j hj
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos heps_pos]
        have hm2 : eps * |iteratedDeriv j (Dfn fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) s₀| ≤
            16 * P2 * C_a * Real.exp (-(c_a / eps)) := by
          have hnn : 0 ≤ 16 * P2 * C_a * Real.exp (-(c_a / eps)) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hb2 heps_pos.le
          nlinarith only [h1, hnn, heps_le1]
        have hm3 : eps * |iteratedDeriv j (Dfn fun q => q.2 * fac.J3 q.1 q.2) s₀| ≤
            16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
          have hnn : 0 ≤ 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hb3 heps_pos.le
          nlinarith only [h1, hnn, heps_le1]
        have hP2s_nn : 0 ≤ 16 * P2s * C_a * Real.exp (-(c_a / eps)) := by positivity
        have hsum_eq : 16 * M_tot * C_a * Real.exp (-(c_a / eps)) =
            16 * P1 * C_a * Real.exp (-(c_a / eps)) + 16 * P2 * C_a * Real.exp (-(c_a / eps)) +
            16 * P2s * C_a * Real.exp (-(c_a / eps)) + 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
          unfold M_tot; ring
        rw [hsum_eq]; linarith only [hb1, hm2, hm3, hP2s_nn]
      · have hord1 : order ≤ 1 := by omega
        have heq_s' : (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') eps -
            s.J0_fn (delta ^ 2 * s') a₀ eps) =ᶠ[𝓝 s₀]
            fun s' => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) s' +
              eps * Dfn (fun q => fac.J2 q.1 q.2) s' :=
          hD_ev.mono fun s' ⟨h1, h2, h3⟩ => by
            dsimp only [Dfn]
            rw [fac.J0_eq_le1 hord1 _ _ eps h1.le h2.le h3.le,
              fac.J0_eq_le1 hord1 _ _ eps h1.le h2.le ha.le]; ring
        have hc1 := hDfn_cd _ hT1_cd
        have hc2 := hDfn_cd _ hT2s_cd
        have hrew_j : (fun s' => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) s' +
            eps * Dfn (fun q => fac.J2 q.1 q.2) s') =
            (Dfn fun q => q.1 ^ order * fac.J1 q.1 q.2) + (fun s' => eps * Dfn (fun q => fac.J2 q.1 q.2) s') := rfl
        rw [heq_s'.iteratedDeriv_eq j, hrew_j,
          iteratedDeriv_add (hc1.of_le (Nat.cast_le.mpr hj))
            ((contDiffAt_const.mul hc2).of_le (Nat.cast_le.mpr hj)),
          iteratedDeriv_const_mul_field]
        have hb1 := plane_freeze_bound hT1_cd ha_fl.1 hd hd1' hP1 (by positivity) hCae ha1_bd ha2_bd
          (hbP1 (d, a₀) hd_mem ha_mem) j hj
        have hb2 := plane_freeze_bound hT2s_cd ha_fl.1 hd hd1' hP2s (by positivity) hCae ha1_bd ha2_bd
          (hbP2s (d, a₀) hd_mem ha_mem) j hj
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_of_pos heps_pos]
        have hm2 : eps * |iteratedDeriv j (Dfn fun q => fac.J2 q.1 q.2) s₀| ≤
            16 * P2s * C_a * Real.exp (-(c_a / eps)) := by
          have hnn : 0 ≤ 16 * P2s * C_a * Real.exp (-(c_a / eps)) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hb2 heps_pos.le
          nlinarith only [h1, hnn, heps_le1]
        have hP2_nn : 0 ≤ 16 * P2 * C_a * Real.exp (-(c_a / eps)) := by positivity
        have hP3_nn : 0 ≤ 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by positivity
        have hsum_eq : 16 * M_tot * C_a * Real.exp (-(c_a / eps)) =
            16 * P1 * C_a * Real.exp (-(c_a / eps)) + 16 * P2 * C_a * Real.exp (-(c_a / eps)) +
            16 * P2s * C_a * Real.exp (-(c_a / eps)) + 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
          unfold M_tot; ring
        rw [hsum_eq]; linarith only [hb1, hm2, hP2_nn, hP3_nn]
    have hcd_diff_tot : ContDiffAt ℝ 2 (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') eps -
        s.J0_fn (delta ^ 2 * s') a₀ eps) s₀ := by
      by_cases hord : 2 ≤ order
      · refine (((hDfn_cd _ hT1_cd).add ((contDiffAt_const (c := eps)).mul (hDfn_cd _ hT2_cd))).add
          ((contDiffAt_const (c := eps)).mul (hDfn_cd _ hT3_cd))).congr_of_eventuallyEq (hD_ev.mono fun s' ⟨h1, h2, h3⟩ => by
            dsimp only [Dfn]
            rw [fac.J0_eq_ge2 hord _ _ eps h1.le h2.le h3.le,
              fac.J0_eq_ge2 hord _ _ eps h1.le h2.le ha.le]
            simp only [P]; ring)
      · refine ((hDfn_cd _ hT1_cd).add ((contDiffAt_const (c := eps)).mul (hDfn_cd _ hT2s_cd))).congr_of_eventuallyEq
          (hD_ev.mono fun s' ⟨h1, h2, h3⟩ => by
            dsimp only [Dfn]
            rw [fac.J0_eq_le1 (by omega) _ _ eps h1.le h2.le h3.le,
              fac.J0_eq_le1 (by omega) _ _ eps h1.le h2.le ha.le]
            ring)
    have hlog := logOp_bound_of_iteratedDeriv_cd hcd_diff_tot (by linarith only [hs1]) hlog_bd_tot hk
    have h1s_sq : (1 + s₀) ^ 2 ≤ 4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by
      have h1 : 1 + s₀ ≤ 2 * s₀ := by linarith only [hs1]
      have h2 : (1 + s₀) ^ 2 ≤ 4 * s₀ ^ 2 := by nlinarith only [h1, hs1]
      linarith only [h2, hs2_le]
    have hpow_comb : (1 / delta) ^ 4 * (1 / delta) ^ (2 * order) = (1 / delta) ^ (2 * order + 4) := by
      rw [← pow_add, add_comm]
    rw [div_le_iff₀ hV_pos]
    have hinv_d : (delta ^ (2 * order))⁻¹ = (1 / delta) ^ (2 * order) := by rw [one_div_pow, one_div]
    have h1_le_V : 1 ≤ |coeff|⁻¹ * (1 / delta) ^ (2 * order) * P.scaleV d eps := by
      have hca : 0 < |coeff| := abs_pos.mpr hc_ne
      rw [← hinv_d, show |coeff|⁻¹ * (delta ^ (2 * order))⁻¹ * P.scaleV d eps =
        P.scaleV d eps / (|coeff| * delta ^ (2 * order)) by field_simp]
      exact (one_le_div (mul_pos hca (pow_pos hd _))).mpr hV_lb
    have hE_nn : 0 ≤ 16 * M_tot * C_a * Real.exp (-(c_a / eps)) := by positivity
    have h4_nn : 0 ≤ 4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by positivity
    calc |logOp^[k] (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') eps -
            s.J0_fn (delta ^ 2 * s') a₀ eps) s₀|
        ≤ (1 + s₀) ^ 2 * (16 * M_tot * C_a * Real.exp (-(c_a / eps))) := hlog
      _ ≤ (4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4) * (16 * M_tot * C_a * Real.exp (-(c_a / eps))) :=
          mul_le_mul_of_nonneg_right h1s_sq hE_nn
      _ ≤ (4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4) * (16 * M_tot * C_a * Real.exp (-(c_a / eps))) *
            (|coeff|⁻¹ * (1 / delta) ^ (2 * order) * P.scaleV d eps) :=
          le_mul_of_one_le_right (mul_nonneg h4_nn hE_nn) h1_le_V
      _ = C_corr * ((1 / delta) ^ (2 * order + 4) * Real.exp (-(c_a / eps))) * P.scaleV d eps := by
          unfold C_corr; rw [← hpow_comb]; ring
  have hmaj := (hexp_flat_loc (2 * order + 4) hc_a).const_mul C_corr
  rw [mul_zero] at hmaj
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [hd_pos_ev, built.scale.positive] with data hdp hd
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by omega : 0 < 3))
      (div_nonneg (abs_nonneg _) (P.scaleV_pos hc_ne hdp (by positivity)).le)
  · filter_upwards [hdiff_flat] with data hbd
    exact Finset.sup'_le _ _ fun k hk => hbd k (by have := Finset.mem_range.mp hk; omega)

theorem J0_leading_higher {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (terms : ℕ → ℝ → ℝ)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms) :
    let P := s.periodPoly terms
    let a := fun data : Plane => biasAt laps data.1 data.2
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) ∧
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
  intro P a
  have hc_ne : coeff ≠ 0 := inputs.positive.ne'
  have hpart1 := J0_leading_higher_frozen built inputs s terms series fac
  have hpart2_corr := J0_leading_higher_freeze_diff built inputs s terms fac
  have hd_pos_ev : ∀ᶠ data : Plane in escaping, 0 < data.1 ^ 2 * data.2 :=
    built.scale.positive.and (built.scale.recedes.eventually_gt_atTop 0) |>.mono fun _ ⟨h1, h2⟩ => by positivity
  have hd_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
    ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
  have ha_tend : Tendsto a escaping (𝓝 0) := built.passage.entrance.escape.biasSmall
  have hd_le_dB : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < fac.dB :=
    hd_tend.eventually (Iio_mem_nhds fac.dB_pos)
  have ha_le_aB : ∀ᶠ data : Plane in escaping, |a data| < fac.aB :=
    ha_tend.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds fac.aB_pos)
  obtain ⟨_, _, _, _, ha_ev⟩ := built.flat_bias_higher inputs.shape inputs.bias inputs.units
  have hJ0_cd_at' (delta s₀ : ℝ) (aFn : ℝ → ℝ) (hba : ContDiffAt ℝ 2 aFn s₀)
      (hD : ∀ᶠ s' in 𝓝 s₀, 0 < delta ^ 2 * s' ∧ delta ^ 2 * s' < fac.dB ∧ |aFn s'| < fac.aB) :
      ContDiffAt ℝ 2 (fun s' => s.J0_fn (delta ^ 2 * s') (aFn s') (delta ^ 3)) s₀ := by
    have hds : ContDiffAt ℝ 2 (fun s' : ℝ => delta ^ 2 * s') s₀ := contDiffAt_const.mul contDiffAt_id
    have hpair : ContDiffAt ℝ 2 (fun s' : ℝ => (delta ^ 2 * s', aFn s')) s₀ := hds.prodMk hba
    have hJ1c : ContDiffAt ℝ 2 (fun s' => fac.J1 (delta ^ 2 * s') (aFn s')) s₀ :=
      (fac.J1_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    have hJ2c : ContDiffAt ℝ 2 (fun s' => fac.J2 (delta ^ 2 * s') (aFn s')) s₀ :=
      (fac.J2_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    have hJ3c : ContDiffAt ℝ 2 (fun s' => fac.J3 (delta ^ 2 * s') (aFn s')) s₀ :=
      (fac.J3_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    by_cases hord : 2 ≤ order
    · refine ((((hds.pow order).mul hJ1c).add
        (((contDiffAt_const (c := delta ^ 3)).mul (hds.pow P.mBeta)).mul hJ2c)).add
        (((contDiffAt_const (c := delta ^ 3)).mul hba).mul hJ3c)).congr_of_eventuallyEq
        (Filter.Eventually.mono hD fun s' ⟨h1, h2, h3⟩ =>
          fac.J0_eq_ge2 hord _ _ _ h1.le h2.le h3.le)
    · refine (((hds.pow order).mul hJ1c).add
        ((contDiffAt_const (c := delta ^ 3)).mul hJ2c)).congr_of_eventuallyEq
        (Filter.Eventually.mono hD fun s' ⟨h1, h2, h3⟩ =>
          fac.J0_eq_le1 (by omega) _ _ _ h1.le h2.le h3.le)
  have hsum0 : Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) +
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
    have h0 := hpart1.add hpart2_corr
    rw [add_zero] at h0
    exact h0
  refine ⟨hpart1, ?_⟩
  refine squeeze_zero' ?_ ?_ hsum0
  · filter_upwards [hd_pos_ev, built.scale.positive] with data hdp hd
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by omega : 0 < 3))
      (div_nonneg (abs_nonneg _) (P.scaleV_pos hc_ne hdp (by positivity)).le)
  · filter_upwards [ha_ev, hd_pos_ev, hd_le_dB, ha_le_aB, built.scale.positive]
      with data ha_fl hdp hdd ha hd
    have hV_pos : 0 < P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) := P.scaleV_pos hc_ne hdp (by positivity)
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk2 : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
    have hD_ev : ∀ᶠ s' in 𝓝 data.2, 0 < data.1 ^ 2 * s' ∧ data.1 ^ 2 * s' < fac.dB ∧ |biasAt laps data.1 s'| < fac.aB := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩),
        ha_fl.1.self.continuousAt.abs.tendsto.eventually (Iio_mem_nhds ha)] with s' h1 h2
      exact ⟨h1.1, h1.2, h2⟩
    have hD0_ev : ∀ᶠ s' in 𝓝 data.2, 0 < data.1 ^ 2 * s' ∧ data.1 ^ 2 * s' < fac.dB ∧ |a data| < fac.aB := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩)] with s' h1
      exact ⟨h1.1, h1.2, ha⟩
    have hJ0_cd : ContDiffAt ℝ 2 (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2 :=
      hJ0_cd_at' data.1 data.2 (fun _ => a data) contDiffAt_const hD0_ev
    have hJ_cd : ContDiffAt ℝ 2 (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3)) data.2 :=
      hJ0_cd_at' data.1 data.2 (biasAt laps data.1) (ha_fl.1.self.of_le (by simp)) hD_ev
    have hP_cd : ContDiffAt ℝ 2 (fun s' => P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2 :=
      (((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow order)).add
        (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow P.mBeta))).add contDiffAt_const)
    have hcd1 : ContDiffAt ℝ 2 (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
        P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2 := hJ0_cd.sub hP_cd
    have hcd2 : ContDiffAt ℝ 2 (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
        s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2 := hJ_cd.sub hJ0_cd
    have hsplit : (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
        P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) =
        fun s' => (s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) - P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) +
          (s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
            s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) := by funext s'; ring
    rw [hsplit, logOp_iter_add_cd hcd1 hcd2 hk2]
    have htri : |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2 +
        logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| ≤
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| +
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| := abs_add_le _ _
    have htri_div := div_le_div_of_nonneg_right htri hV_pos.le
    rw [add_div] at htri_div
    exact htri_div.trans (add_le_add (Finset.le_sup' (fun k =>
      |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3) -
        P.polyPi (data.1 ^ 2 * s') (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) hk)
      (Finset.le_sup' (fun k =>
        |logOp^[k] (fun s' => s.J0_fn (data.1 ^ 2 * s') (biasAt laps data.1 s') (data.1 ^ 3) -
          s.J0_fn (data.1 ^ 2 * s') (a data) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) hk))

end Assembled
end LongestPeriod.Passage

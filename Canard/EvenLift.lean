module

public import Canard.ExactVariation
public import Canard.BiasExpansion
public import Canard.ClosingHigher
public import Canard.WindowSection
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

/-! ### Part 1: Finite-order divided differences and 1D even-function lift -/

namespace LongestPeriod.Higher

theorem nat_le_withTop_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by simp

theorem dslope_integral_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f)
    (a b : ℝ) : dslope f a b = ∫ u in (0 : ℝ)..1, deriv f (a + u * (b - a)) := by
  by_cases h : b = a
  · simp [h, dslope_same, intervalIntegral.integral_const]
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hdiff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hcont_d : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf1).2
  have hstep : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => f (a + t * (b - a))) (deriv f (a + u * (b - a)) * (b - a)) u := by
    intro u _
    have harg : HasDerivAt (fun t => a + t * (b - a)) (b - a) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (b - a)).const_add a
    exact (hdiff _).hasDerivAt.comp u harg
  have hint : IntervalIntegrable (fun u => deriv f (a + u * (b - a)) * (b - a)) volume 0 1 :=
    (by fun_prop : Continuous fun u => deriv f (a + u * (b - a)) * (b - a)).intervalIntegrable 0 1
  have res := intervalIntegral.integral_eq_sub_of_hasDerivAt hstep hint
  rw [dslope_of_ne _ h, slope_def_field, div_eq_iff (sub_ne_zero.mpr h)]
  simpa [intervalIntegral.integral_mul_const] using res.symm

theorem contDiff_deriv_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (deriv f) :=
  (contDiff_succ_iff_deriv.mp (by rwa [Nat.cast_succ] at hf)).2.2

theorem contDiff_chord_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ => dslope f p.1 p.2) := by
  have hd : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) := contDiff_deriv_nat hf
  have hfam : ContDiff ℝ (n : WithTop ℕ∞) (fun data : (ℝ × ℝ) × ℝ =>
      deriv f (data.1.1 + data.2 * (data.1.2 - data.1.1))) :=
    hd.comp (contDiff_fst.fst.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_fst.fst)))
  simp_rw [dslope_integral_nat hf]
  exact hfam.parametric_intervalIntegral

theorem contDiff_dslope_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f)
    (a : ℝ) : ContDiff ℝ (n : WithTop ℕ∞) (dslope f a) :=
  (contDiff_chord_nat hf).comp (contDiff_const.prodMk contDiff_id)

theorem chordFirst_integral_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f)
    (a b : ℝ) :
    Passage.chordFirst f a b = ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv f) (a + u * (b - a)) := by
  have hd1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv f) := contDiff_deriv_nat hf
  have hd2 : ContDiff ℝ (n : WithTop ℕ∞) (deriv (deriv f)) := contDiff_deriv_nat hd1
  have hdd_cont : Continuous (deriv (deriv f)) := hd2.continuous
  have hfam : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv f (p.1 + p.2 * (b - p.1))) :=
    (hd1.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))).comp
      (contDiff_fst.add (contDiff_snd.mul (contDiff_const.sub contDiff_fst)))
  have hfd : HasFDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..1, deriv f (x + u * (b - x)))
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => deriv f (x + u * (b - x))) a) a :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (ball_mem_nhds a zero_lt_one) hfam.contDiffOn
  have heq_fn : (fun x : ℝ => dslope f x b) =
      fun x : ℝ => ∫ u in (0 : ℝ)..1, deriv f (x + u * (b - x)) :=
    funext fun x => dslope_integral_nat (hf.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))) x b
  have hdiff_d : Differentiable ℝ (deriv f) :=
    (hd1.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))).differentiable one_ne_zero
  have hclm_eq (u : ℝ) :
      fderiv ℝ (fun x : ℝ => deriv f (x + u * (b - x))) a =
        ((1 - u) * deriv (deriv f) (a + u * (b - a))) • ContinuousLinearMap.id ℝ ℝ := by
    have harg : HasDerivAt (fun x : ℝ => x + u * (b - x)) (1 - u) a :=
      ((hasDerivAt_id' a).add (((hasDerivAt_id' a).const_sub b).const_mul u)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun x : ℝ => deriv f (x + u * (b - x)))
        ((1 - u) * deriv (deriv f) (a + u * (b - a))) a :=
      ((hdiff_d _).hasDerivAt.comp a harg).congr_deriv (by ring)
    rw [hcomp.hasFDerivAt.fderiv]
    ext; simp [smul_eq_mul]
  have hcont_clm : Continuous (fun u : ℝ => fderiv ℝ (fun x : ℝ => deriv f (x + u * (b - x))) a) := by
    simp_rw [hclm_eq]; fun_prop
  unfold Passage.chordFirst
  rw [heq_fn, hfd.hasDerivAt.deriv,
    ContinuousLinearMap.intervalIntegral_apply (hcont_clm.intervalIntegrable 0 1) (1 : ℝ)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [hclm_eq u]; simp

theorem contDiff_chordFirst_nat {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ => Passage.chordFirst f p.1 p.2) := by
  have hd : ContDiff ℝ (n : WithTop ℕ∞) (deriv (deriv f)) := contDiff_deriv_nat (contDiff_deriv_nat hf)
  have hfam : ContDiff ℝ (n : WithTop ℕ∞) (fun data : (ℝ × ℝ) × ℝ =>
      (1 - data.2) * deriv (deriv f) (data.1.1 + data.2 * (data.1.2 - data.1.1))) :=
    (contDiff_const.sub contDiff_snd).mul
      (hd.comp (contDiff_fst.fst.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_fst.fst))))
  simp_rw [chordFirst_integral_nat hf]
  exact hfam.parametric_intervalIntegral

theorem iteratedDeriv_id_mul_zero {g : ℝ → ℝ} {j : ℕ} (hg : ContDiffAt ℝ (j : WithTop ℕ∞) g 0)
    (h1 : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (fun x => x * g x) 0) :
    iteratedDeriv (j + 1) (fun x => x * g x) 0 = ((j + 1 : ℕ) : ℝ) * iteratedDeriv j g 0 := by
  induction j generalizing g with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_one]
    have hd : HasDerivAt (fun x : ℝ => x * g x) (g 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      simp [hx]
    simpa using hd.deriv
  | succ j ih =>
    have hg1 : ContDiffAt ℝ (j : WithTop ℕ∞) (deriv g) 0 := by
      have hg' : ContDiffAt ℝ ((j : WithTop ℕ∞) + 1) g 0 := by rwa [← Nat.cast_succ]
      exact hg'.derivWithin (by simp)
    have heq : deriv (fun x => x * g x) =ᶠ[𝓝 (0 : ℝ)] fun x => g x + x * deriv g x := by
      have hcd1 : ContDiffAt ℝ 1 g 0 := hg.of_le (by exact_mod_cast (by omega : 1 ≤ j + 1))
      filter_upwards [hcd1.eventually (by simp)] with x hx
      have hd := (hasDerivAt_id' x).fun_mul (hx.differentiableAt one_ne_zero).hasDerivAt
      simpa [one_mul] using hd.deriv
    have hdg : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (deriv (fun x => x * g x)) 0 := by
      have h1' : ContDiffAt ℝ (((j + 1 : ℕ) : WithTop ℕ∞) + 1) (fun x => x * g x) 0 := by rwa [← Nat.cast_succ]
      exact h1'.derivWithin (by simp)
    have hadd_cd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (fun x => x * deriv g x) 0 :=
      ((hdg.congr_of_eventuallyEq heq.symm).sub hg).congr_of_eventuallyEq (.of_forall fun _ => by simp)
    have hlhs : iteratedDeriv (j + 1 + 1) (fun x => x * g x) 0 =
        iteratedDeriv (j + 1) (deriv (fun x => x * g x)) 0 := by rw [iteratedDeriv_succ']
    have hrhs : iteratedDeriv (j + 1 + 1) (fun x => x * g x) 0 =
        iteratedDeriv (j + 1) (fun x => g x + x * deriv g x) 0 :=
      hlhs.trans (heq.iteratedDeriv_eq (j + 1))
    have hadd : iteratedDeriv (j + 1) (fun x => g x + x * deriv g x) 0 =
        iteratedDeriv (j + 1) g 0 + iteratedDeriv (j + 1) (fun x => x * deriv g x) 0 :=
      iteratedDeriv_add hg hadd_cd
    have hdg0 : iteratedDeriv (j + 1) g 0 = iteratedDeriv j (deriv g) 0 := by rw [iteratedDeriv_succ']
    rw [hrhs, hadd, ih hg1 hadd_cd, hdg0]
    push_cast; ring

theorem contDiff_dslope_iter_zero {f : ℝ → ℝ} {K m : ℕ} (hm : m ≤ K)
    (hf : ContDiff ℝ (K : WithTop ℕ∞) f) (hzero : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ((K - m : ℕ) : WithTop ℕ∞) g ∧ (∀ x, f x = x ^ m * g x) ∧
      g 0 = iteratedDeriv m f 0 / (m.factorial : ℝ) := by
  induction m generalizing f K with
  | zero =>
    exact ⟨f, by simpa using hf, fun _ => by simp, by simp⟩
  | succ m ih =>
    cases K with
    | zero => omega
    | succ K =>
      have hf0 : f 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ m)
      have hg1 : ContDiff ℝ (K : WithTop ℕ∞) (dslope f 0) := contDiff_dslope_nat hf 0
      have hfac (x : ℝ) : f x = x * dslope f 0 x := by
        have h := sub_smul_dslope f 0 x
        simp only [hf0, sub_zero, smul_eq_mul] at h
        exact h.symm
      have hg1_d (j : ℕ) (hj : j ≤ m) :
          iteratedDeriv (j + 1) f 0 = ((j + 1 : ℕ) : ℝ) * iteratedDeriv j (dslope f 0) 0 := by
        have hfn : f = fun x => x * dslope f 0 x := funext hfac
        have hg_cd : ContDiffAt ℝ (j : WithTop ℕ∞) (dslope f 0) 0 :=
          hg1.contDiffAt.of_le (Nat.cast_le.mpr (by omega : j ≤ K))
        have hf_cd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (fun x => x * dslope f 0 x) 0 := by
          have : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f 0 :=
            hf.contDiffAt.of_le (Nat.cast_le.mpr (by omega : j + 1 ≤ K + 1))
          rwa [← hfn]
        have res := iteratedDeriv_id_mul_zero hg_cd hf_cd
        rwa [← hfn] at res
      have hg1_zero : ∀ j < m, iteratedDeriv j (dslope f 0) 0 = 0 := by
        intro j hj
        have hz := hzero (j + 1) (Nat.succ_lt_succ hj)
        rw [hg1_d j hj.le] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by positivity)
      obtain ⟨g, hcg, hfg, hg0⟩ := ih (Nat.le_of_succ_le_succ hm) hg1 hg1_zero
      refine ⟨g, by simpa [Nat.succ_sub_succ_eq_sub] using hcg, fun x => ?_, ?_⟩
      · rw [hfac x, hfg x, pow_succ']; ring
      · rw [hg0, hg1_d m le_rfl, Nat.factorial_succ, Nat.cast_mul]; field_simp

/-! ### Exact 1D even-function lift `e(z) = E(z^2/2)` -/

def evenDeriv (e : ℝ → ℝ) : ℝ → ℝ := dslope (deriv e) 0

theorem evenDeriv_smooth_even {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e) (hev : ∀ z, e (-z) = e z) :
    ContDiff ℝ ∞ (evenDeriv e) ∧ ∀ z, evenDeriv e (-z) = evenDeriv e z := by
  have hd_odd (z : ℝ) : deriv e (-z) = -deriv e z := by
    have h1 : HasDerivAt (fun t => e (-t)) (-deriv e (-z)) z :=
      ((hsm.differentiable (by simp) (-z)).hasDerivAt.comp z (hasDerivAt_id' z).fun_neg).congr_deriv (by ring)
    have h2 : HasDerivAt e (deriv e z) z := (hsm.differentiable (by simp) z).hasDerivAt
    have heq : (fun t => e (-t)) = e := funext hev
    rw [heq] at h1
    linarith [h1.unique h2]
  have hd0 : deriv e 0 = 0 := by
    have := hd_odd 0; rw [neg_zero] at this; linarith
  refine ⟨smooth_dslope (contDiff_infty_iff_deriv.mp hsm).2 0, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simp only [evenDeriv, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz),
      slope_def_field, hd0, sub_zero, hd_odd]
    field_simp

theorem evenDeriv_mul {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e) (hev : ∀ z, e (-z) = e z) (z : ℝ) :
    z * evenDeriv e z = deriv e z := by
  have hd0 : deriv e 0 = 0 := by
    have h1 : HasDerivAt (fun t => e (-t)) (-deriv e 0) (0 : ℝ) := by
      have hc := (hsm.differentiable (by simp) (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).fun_neg
      exact hc.congr_deriv (by simp)
    have heq : (fun t => e (-t)) = e := funext hev
    rw [heq] at h1
    linarith [h1.unique (hsm.differentiable (by simp) (0 : ℝ)).hasDerivAt]
  have h := sub_smul_dslope (deriv e) 0 z
  simp only [hd0, sub_zero, smul_eq_mul] at h
  exact h

def evenLift (K : ℕ) (e : ℝ → ℝ) (D : ℝ) : ℝ :=
  if 0 ≤ D then e (√(2 * D))
  else ∑ k ∈ Finset.range (K + 1), (evenDeriv^[k] e 0 / (k.factorial : ℝ)) * D ^ k

theorem evenLift_nonneg (K : ℕ) (e : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    evenLift K e D = e (√(2 * D)) := by unfold evenLift; exact ite_eq_left hD

theorem evenLift_zero (K : ℕ) (e : ℝ → ℝ) : evenLift K e 0 = e 0 := by
  simp [evenLift]

theorem evenLift_hasDerivAt (K : ℕ) {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e) (hev : ∀ z, e (-z) = e z)
    (D : ℝ) : HasDerivAt (evenLift (K + 1) e) (evenLift K (evenDeriv e) D) D := by
  rcases lt_trichotomy D 0 with hneg | rfl | hpos
  · let P : ℝ → ℝ := fun t =>
      ∑ k ∈ Finset.range (K + 2), (evenDeriv^[k] e 0 / (k.factorial : ℝ)) * t ^ k
    have heq : evenLift (K + 1) e =ᶠ[𝓝 D] P :=
      (isOpen_Iio.eventually_mem hneg).mono fun t (ht : t < 0) => by
        unfold evenLift; exact ite_eq_right (not_le.mpr ht)
    have hP : HasDerivAt P (∑ k ∈ Finset.range (K + 1),
        (evenDeriv^[k] (evenDeriv e) 0 / (k.factorial : ℝ)) * D ^ k) D := by
      have hs : HasDerivAt P (∑ k ∈ Finset.range (K + 2),
          (evenDeriv^[k] e 0 / (k.factorial : ℝ)) * ((k : ℝ) * D ^ (k - 1))) D :=
        HasDerivAt.fun_sum fun k _ => (((hasDerivAt_id' D).fun_pow k).congr_deriv (mul_one _)).const_mul _
      refine hs.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hval : evenLift K (evenDeriv e) D = ∑ k ∈ Finset.range (K + 1),
        (evenDeriv^[k] (evenDeriv e) 0 / (k.factorial : ℝ)) * D ^ k := by
      unfold evenLift; exact ite_eq_right (not_le.mpr hneg)
    rw [hval]
    exact hP.congr_of_eventuallyEq heq
  · have hval : evenLift K (evenDeriv e) 0 = evenDeriv e 0 := evenLift_zero K _
    rw [hval]
    have hleft : HasDerivWithinAt (evenLift (K + 1) e) (evenDeriv e 0) (Iic 0) 0 := by
      let P : ℝ → ℝ := fun t =>
        ∑ k ∈ Finset.range (K + 2), (evenDeriv^[k] e 0 / (k.factorial : ℝ)) * t ^ k
      have hP : HasDerivAt P (evenDeriv e 0) 0 := by
        have hs : HasDerivAt P (∑ k ∈ Finset.range (K + 2),
            (evenDeriv^[k] e 0 / (k.factorial : ℝ)) * ((k : ℝ) * (0 : ℝ) ^ (k - 1))) 0 :=
          HasDerivAt.fun_sum fun k _ => (((hasDerivAt_id' (0 : ℝ)).fun_pow k).congr_deriv (mul_one _)).const_mul _
        refine hs.congr_deriv ?_
        rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
        · simp
        · intro k _ hne
          match k with
          | 0 => simp
          | 1 => exact (hne rfl).elim
          | k + 2 => simp
      refine hP.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · rcases lt_or_eq_of_le (show t ≤ 0 from ht) with hlt | rfl
        · unfold evenLift; exact ite_eq_right (not_le.mpr hlt)
        · rw [evenLift_zero]; dsimp only [P]
          rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
          · simp
          · intro k _ hne; simp [zero_pow hne]
      · rw [evenLift_zero]; dsimp only [P]
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
        · simp
        · intro k _ hne; simp [zero_pow hne]
    have hright : HasDerivWithinAt (evenLift (K + 1) e) (evenDeriv e 0) (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hsqrt_t : Tendsto (fun D : ℝ => √(2 * D)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun D : ℝ => √(2 * D)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcont : Continuous (fun z : ℝ => 2 * dslope (dslope e 0) 0 z) :=
        continuous_const.mul (smooth_dslope (smooth_dslope hsm 0) 0).continuous
      have hlim : Tendsto (fun D : ℝ => 2 * dslope (dslope e 0) 0 (√(2 * D))) (𝓝[>] 0)
          (𝓝 (2 * dslope (dslope e 0) 0 0)) := (hcont.tendsto 0).comp hsqrt_t
      have hlim_eq : 2 * dslope (dslope e 0) 0 0 = evenDeriv e 0 := by
        simp only [evenDeriv, dslope_same]
        exact chord_center hsm 0
      rw [hlim_eq] at hlim
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, eq_comm]
      rw [hset]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
      have hz_pos : 0 < √(2 * D) := Real.sqrt_pos_of_pos (by linarith)
      have hd0 : deriv e 0 = 0 := by
        have := evenDeriv_mul hsm hev 0; simpa using this.symm
      rw [slope_def_field, evenLift_nonneg _ _ hD.le, evenLift_zero, sub_zero,
        dslope_of_ne _ hz_pos.ne', slope_def_field, dslope_same, hd0, sub_zero,
        dslope_of_ne _ hz_pos.ne', slope_def_field, sub_zero, div_div, ← sq,
        Real.sq_sqrt (by linarith : 0 ≤ 2 * D)]
      field_simp
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    exact hu
  · have heq : evenLift (K + 1) e =ᶠ[𝓝 D] fun t => e (√(2 * t)) :=
      (isOpen_Ioi.eventually_mem hpos).mono fun t (ht : 0 < t) => evenLift_nonneg (K + 1) e ht.le
    have hsqrt : HasDerivAt (fun t => √(2 * t)) ((√(2 * D))⁻¹) D := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 D := by
        simpa using (hasDerivAt_id' D).const_mul 2
      exact (h1.sqrt (by linarith : 2 * D ≠ 0)).congr_deriv (by field_simp)
    have hd := (hsm.differentiable (by simp) (√(2 * D))).hasDerivAt.comp D hsqrt
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [evenLift_nonneg _ _ hpos.le, ← evenDeriv_mul hsm hev (√(2 * D))]
    have hz_ne : √(2 * D) ≠ 0 := (Real.sqrt_pos_of_pos (by linarith)).ne'
    field_simp

theorem evenLift_deriv (K : ℕ) {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e) (hev : ∀ z, e (-z) = e z) :
    deriv (evenLift (K + 1) e) = evenLift K (evenDeriv e) :=
  funext fun D => (evenLift_hasDerivAt K hsm hev D).deriv

theorem evenLift_contDiff (K : ℕ) {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e) (hev : ∀ z, e (-z) = e z) :
    ContDiff ℝ (K : WithTop ℕ∞) (evenLift K e) := by
  induction K generalizing e with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have hc1 : Continuous (fun D : ℝ => e (√(2 * D))) := by have := hsm.continuous; fun_prop
    refine continuous_iff_continuousAt.mpr fun D => ?_
    rcases lt_trichotomy D 0 with hneg | rfl | hpos
    · have heq : evenLift 0 e =ᶠ[𝓝 D] fun _ => e 0 :=
        (isOpen_Iio.eventually_mem hneg).mono fun t (ht : t < 0) => by simp [evenLift, not_le.mpr ht]
      exact continuousAt_const.congr heq.symm
    · have hl : ContinuousWithinAt (evenLift 0 e) (Iic 0) 0 :=
        continuousWithinAt_const.congr (fun t ht => by
          rcases lt_or_eq_of_le (show t ≤ 0 from ht) with hlt | rfl
          · unfold evenLift; rw [ite_eq_right (not_le.mpr hlt)]
            simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero,
              id_eq, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
          · exact evenLift_zero 0 e) (evenLift_zero 0 e)
      have hr : ContinuousWithinAt (evenLift 0 e) (Ici 0) 0 :=
        hc1.continuousWithinAt.congr (fun t ht => evenLift_nonneg 0 e ht) (by simp [evenLift])
      exact continuousAt_iff_continuous_left'_right'.mpr
        ⟨hl.mono Iio_subset_Iic_self, hr.mono Ioi_subset_Ici_self⟩
    · have heq : evenLift 0 e =ᶠ[𝓝 D] fun t => e (√(2 * t)) :=
        (isOpen_Ioi.eventually_mem hpos).mono fun t (ht : 0 < t) => evenLift_nonneg 0 e ht.le
      exact hc1.continuousAt.congr heq.symm
  | succ K ih =>
    have hsm_d := evenDeriv_smooth_even hsm hev
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun D => (evenLift_hasDerivAt K hsm hev D).differentiableAt, by simp, ?_⟩
    rw [evenLift_deriv K hsm hev]; exact ih hsm_d.1 hsm_d.2

theorem evenLift_iteratedDeriv_zero (K : ℕ) {e : ℝ → ℝ} (hsm : ContDiff ℝ ∞ e)
    (hev : ∀ z, e (-z) = e z) {j : ℕ} (hj : j ≤ K) :
    iteratedDeriv j (evenLift K e) 0 = evenDeriv^[j] e 0 := by
  induction j generalizing K e with
  | zero => simp [evenLift]
  | succ j ih =>
    cases K with
    | zero => omega
    | succ K =>
      have hsm_d := evenDeriv_smooth_even hsm hev
      rw [iteratedDeriv_succ', evenLift_deriv K hsm hev, ih K hsm_d.1 hsm_d.2 (Nat.le_of_succ_le_succ hj),
        Function.iterate_succ_apply]

end LongestPeriod.Higher

/-! ### Part 2: Signed coordinate, exact even/odd split `(5.1)–(5.2)`, and `J_fn` -/

namespace LongestPeriod.Passage
open LongestPeriod.Higher

def signedCoord (fast : ℝ → ℝ) (fold x : ℝ) : ℝ :=
  (x - fold) * √(2 * phi fast fold (x - fold))

theorem signedCoord_fold (fast : ℝ → ℝ) (fold : ℝ) : signedCoord fast fold fold = 0 := by
  simp [signedCoord]

theorem signedCoord_sq_div_two {fast : ℝ → ℝ} {fold height x : ℝ}
    (shape : H1 fast fold height) (hphi : 0 ≤ phi fast fold (x - fold)) :
    signedCoord fast fold x ^ 2 / 2 = height - fast x := by
  have h := shape.fold_expand (x - fold)
  rw [add_sub_cancel] at h
  unfold signedCoord
  rw [mul_pow, Real.sq_sqrt (by linarith), show ((x - fold) ^ 2 * (2 * phi fast fold (x - fold))) / 2 =
    (x - fold) ^ 2 * phi fast fold (x - fold) by ring]
  linarith

theorem signedCoord_smoothAt {fast slow : ℝ → ℝ} {fold height : ℝ}
    (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    SmoothAt (signedCoord fast fold) fold := by
  have hnear : ∀ᶠ x in 𝓝 fold, 0 < 2 * phi fast fold (x - fold) := by
    have hcont : Continuous (fun x : ℝ => 2 * phi fast fold (x - fold)) := by
      have := shape.phi_smooth.continuous; fun_prop
    have ht := hcont.tendsto fold
    rw [sub_self, shape.phi_zero units] at ht
    exact ht.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hnear.eventually_nhds] with x hx
  have hpos : 0 < 2 * phi fast fold (x - fold) := hx.self_of_nhds
  exact (contDiffAt_id.sub contDiffAt_const).mul
    ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).sqrt hpos.ne')

theorem signedCoord_hasDerivAt_fold {fast slow : ℝ → ℝ} {fold height : ℝ}
    (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    HasDerivAt (signedCoord fast fold) 1 fold := by
  have hphi0 : 2 * phi fast fold (fold - fold) = 1 := by
    rw [sub_self, shape.phi_zero units]; norm_num
  have hd_phi : DifferentiableAt ℝ (fun x => √(2 * phi fast fold (x - fold))) fold := by
    have hcomp : ContDiffAt ℝ ∞ (fun x => 2 * phi fast fold (x - fold)) fold :=
      contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp fold (contDiffAt_id.sub contDiffAt_const))
    exact (hcomp.sqrt (by rw [hphi0]; norm_num)).differentiableAt (by simp)
  have h := ((hasDerivAt_id' fold).sub_const fold).fun_mul hd_phi.hasDerivAt
  refine h.congr_deriv ?_
  rw [show fold - fold = 0 by ring, shape.phi_zero units]
  norm_num

def evenHarmonic (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j - 1), ((j - 1 - i : ℕ) : ℝ) / ((2 * i + 1 : ℕ) : ℝ)

theorem evenHarmonic_four : evenHarmonic 4 = 58 / 15 := by
  simp [evenHarmonic, Finset.sum_range_succ]
  norm_num

theorem geom_deriv_sum (m : ℕ) {v : ℝ} :
    ((m + 2) * (m + 1) : ℝ) * (∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) =
      ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * v ^ (2 * i) := by
  by_cases hv : v ^ 2 = 1
  · have hpow (i : ℕ) : v ^ (2 * i) = 1 := by rw [pow_mul, hv, one_pow]
    simp only [hv, sub_self, mul_zero, add_zero, one_pow, mul_one, hpow]
    have hl : (∫ u in (0 : ℝ)..1, (1 - u : ℝ)) = 1 / 2 := by
      have hd (u : ℝ) : HasDerivAt (fun t => t - t ^ 2 / 2) (1 - u) u :=
        ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).fun_pow 2).div_const 2)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((by fun_prop : Continuous fun u : ℝ => 1 - u).intervalIntegrable 0 1)]
      norm_num
    rw [hl]
    have hr : (∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ)) =
        ((m + 2) * (m + 1) : ℝ) / 2 := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hshift : (∑ i ∈ Finset.range (m + 1), ((m + 1 + 1 - (i + 1) : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun i _ => by congr 1; omega
        rw [hshift, Nat.sub_zero, ih]; push_cast; ring
    rw [hr]; ring
  · have hne : v ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hv
    let F : ℝ → ℝ := fun u =>
      (1 - u) * (1 + u * (v ^ 2 - 1)) ^ (m + 1) / (v ^ 2 - 1) +
        (1 + u * (v ^ 2 - 1)) ^ (m + 2) / ((m + 2 : ℝ) * (v ^ 2 - 1) ^ 2)
    have hF (u : ℝ) : HasDerivAt F ((m + 1 : ℝ) * (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) u := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t * (v ^ 2 - 1)) (v ^ 2 - 1) u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (v ^ 2 - 1)).const_add 1
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) * (1 + t * (v ^ 2 - 1)) ^ (m + 1) / (v ^ 2 - 1))
          ((-(1 + u * (v ^ 2 - 1)) ^ (m + 1) +
            (1 - u) * ((m + 1 : ℝ) * (1 + u * (v ^ 2 - 1)) ^ m * (v ^ 2 - 1))) / (v ^ 2 - 1)) u :=
        ((((hasDerivAt_id' u).const_sub 1).mul (ha.fun_pow (m + 1))).div_const (v ^ 2 - 1)).congr_deriv (by
          push_cast; ring)
      have h2 : HasDerivAt (fun t : ℝ => (1 + t * (v ^ 2 - 1)) ^ (m + 2) / ((m + 2 : ℝ) * (v ^ 2 - 1) ^ 2))
          ((1 + u * (v ^ 2 - 1)) ^ (m + 1) / (v ^ 2 - 1)) u := by
        refine ((ha.fun_pow (m + 2)).div_const ((m + 2 : ℝ) * (v ^ 2 - 1) ^ 2)).congr_deriv ?_
        have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      refine (h1.add h2).congr_deriv ?_
      field_simp; ring
    have hint : (∫ u in (0 : ℝ)..1, (m + 1 : ℝ) * (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
        ((by fun_prop : Continuous fun u => _).intervalIntegrable 0 1)
    have hmul_int : ((m + 2) * (m + 1) : ℝ) *
        (∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) =
        (m + 2 : ℝ) * (F 1 - F 0) := by
      rw [← hint, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hmul_int]
    have hF10 : (m + 2 : ℝ) * (F 1 - F 0) =
        ((v ^ 2) ^ (m + 2) - 1 - (m + 2 : ℝ) * (v ^ 2 - 1)) / (v ^ 2 - 1) ^ 2 := by
      dsimp only [F]
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      have h1v : 1 + 1 * (v ^ 2 - 1) = v ^ 2 := by ring
      rw [h1v]
      simp only [sub_self, zero_mul, zero_div, zero_add, one_pow, mul_one, sub_zero, add_zero]
      field_simp; ring
    rw [hF10, div_eq_iff (pow_ne_zero 2 hne)]
    have hpoly : ∀ n : ℕ, ∀ x : ℝ,
        (∑ i ∈ Finset.range (n + 1), ((n + 1 - i : ℕ) : ℝ) * x ^ i) * (x - 1) ^ 2 =
          x ^ (n + 2) - 1 - (n + 2 : ℝ) * (x - 1) := by
      intro n x
      induction n with
      | zero => norm_num; ring
      | succ n ih =>
        have hstep : (∑ i ∈ Finset.range (n + 2), ((n + 2 - i : ℕ) : ℝ) * x ^ i) =
            (∑ i ∈ Finset.range (n + 1), ((n + 1 - i : ℕ) : ℝ) * x ^ i) +
            ∑ i ∈ Finset.range (n + 2), x ^ i := by
          rw [Finset.sum_range_succ (f := fun i => ((n + 2 - i : ℕ) : ℝ) * x ^ i),
              Finset.sum_range_succ (f := fun i => x ^ i)]
          have : ∑ i ∈ Finset.range (n + 1), ((n + 2 - i : ℕ) : ℝ) * x ^ i =
              (∑ i ∈ Finset.range (n + 1), ((n + 1 - i : ℕ) : ℝ) * x ^ i) +
              ∑ i ∈ Finset.range (n + 1), x ^ i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hlt : i < n + 1 := Finset.mem_range.mp hi
            rw [show n + 2 - i = (n + 1 - i) + 1 by omega]; push_cast; ring
          rw [this, show n + 2 - (n + 1) = 1 by omega]; push_cast; ring
        have hgeom2 : (∑ i ∈ Finset.range (n + 2), x ^ i) * (x - 1) ^ 2 =
            (x ^ (n + 2) - 1) * (x - 1) := by
          rw [sq, ← mul_assoc, geom_sum_mul x (n + 2)]
        rw [hstep, add_mul, ih, hgeom2]; push_cast; ring
    simpa [pow_mul] using (hpoly m (v ^ 2)).symm

theorem evenHarmonic_integral (m : ℕ) :
    ((m + 2) * (m + 1) : ℝ) * (1 / 2) *
      (∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) =
        evenHarmonic (m + 2) := by
  have h1 : ((m + 2) * (m + 1) : ℝ) *
      (∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m) =
      ∫ v in (-1 : ℝ)..1, ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * v ^ (2 * i) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => geom_deriv_sum m
  have h2 : (∫ v in (-1 : ℝ)..1,
      ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * v ^ (2 * i)) =
      ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) * (2 / ((2 * i + 1 : ℕ) : ℝ)) := by
    have hsum : ∀ n : ℕ, (∫ v in (-1 : ℝ)..1,
        ∑ i ∈ Finset.range n, ((m + 1 - i : ℕ) : ℝ) * v ^ (2 * i)) =
        ∑ i ∈ Finset.range n, ((m + 1 - i : ℕ) : ℝ) * (2 / ((2 * i + 1 : ℕ) : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hc1 : Continuous (fun v : ℝ => ∑ i ∈ Finset.range n, ((m + 1 - i : ℕ) : ℝ) * v ^ (2 * i)) := by fun_prop
        have hc2 : Continuous (fun v : ℝ => ((m + 1 - n : ℕ) : ℝ) * v ^ (2 * n)) := by fun_prop
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1), ih,
          intervalIntegral.integral_const_mul, integral_pow]
        have hodd : ((-1 : ℝ) ^ (2 * n + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [one_pow, hodd]; push_cast; ring
    exact hsum (m + 1)
  calc ((m + 2) * (m + 1) : ℝ) * (1 / 2) *
        (∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m)
      = (1 / 2) * (((m + 2) * (m + 1) : ℝ) *
        (∫ v in (-1 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - u) * (1 + u * (v ^ 2 - 1)) ^ m)) := by ring
    _ = (1 / 2) * ∑ i ∈ Finset.range (m + 1),
          ((m + 1 - i : ℕ) : ℝ) * (2 / ((2 * i + 1 : ℕ) : ℝ)) := by rw [h1, h2]
    _ = ∑ i ∈ Finset.range (m + 1), ((m + 1 - i : ℕ) : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = evenHarmonic (m + 2) := by simp [evenHarmonic]

theorem smooth_clamp {r : ℝ} (hr : 0 < r) :
    ∃ cl : ℝ → ℝ, ContDiff ℝ ∞ cl ∧ (∀ x, |x| ≤ r → cl x = x) ∧ (∀ x, |cl x| ≤ 2 * r) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  have hsm : ContDiff ℝ ∞ b := b.contDiff
  refine ⟨fun x => b x * x, hsm.mul contDiff_id, ?_, ?_⟩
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

/-- Smooth fold decomposition `(5.1)–(5.2)` and exact fixed-height average `J_0`. -/
structure FoldSplit (fast slow : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ) where
  rx : ℝ
  rz : ℝ
  dMax : ℝ
  dDrop : ℝ
  aMax : ℝ
  rx_pos : 0 < rx
  rz_pos : 0 < rz
  dMax_pos : 0 < dMax
  dMax_le_dDrop : dMax ≤ dDrop
  aMax_pos : 0 < aMax
  dMax_lt_half : dMax < height / 2
  dMax_le_rz : √(2 * dMax) ≤ rz
  aMax_le : aMax ≤ 1 / 4
  xInv : ℝ → ℝ
  xInv_smooth : ContDiff ℝ ∞ xInv
  xInv_zero : xInv 0 = fold
  xInv_deriv_zero : deriv xInv 0 = 1
  signed_xInv : ∀ z, |z| ≤ rz → signedCoord fast fold (xInv z) = z
  xInv_signed : ∀ x, |x - fold| ≤ rx → xInv (signedCoord fast fold x) = x
  xInv_range : ∀ z, |z| ≤ rz → |xInv z - fold| ≤ rx
  xInv_mid : ∀ D ∈ Icc 0 dMax, xInv (√(2 * D)) = middle fast fold (height - D)
  xInv_left : ∀ D ∈ Icc 0 dMax, xInv (-√(2 * D)) = left fast fold (height - D)
  phi_in_band : ∀ x, |x - fold| ≤ rx → phi fast fold (x - fold) ∈ foldBand
  slow_in_band : ∀ x, |x - fold| ≤ rx → -slow x ∈ foldBand
  A0 : ℝ → ℝ
  C0 : ℝ → ℝ
  C0Red : ℝ → ℝ
  A0_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) A0
  C0_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) C0
  C0Red_cd : ContDiff ℝ ((order + 12 : ℕ) : WithTop ℕ∞) C0Red
  A0_zero : A0 0 = 1
  C0_eq : ∀ D, C0 D = D ^ order * C0Red D
  C0Red_zero : C0Red 0 = coeff
  E1 : ℝ → ℝ
  E2 : ℝ → ℝ
  E1_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) E1
  E2_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) E2
  E1_zero : E1 0 = 1
  E2_zero : E2 0 = 1
  E1_eval : ∀ D ∈ Icc 0 dMax, E1 D = (deriv xInv (√(2 * D)) + deriv xInv (-√(2 * D))) / 2
  E2_eval : ∀ D ∈ Icc 0 dMax, E2 D =
    (-slow (xInv (√(2 * D))) * deriv xInv (√(2 * D)) +
     -slow (xInv (-√(2 * D))) * deriv xInv (-√(2 * D))) / 2
  A_a : ℝ → ℝ → ℝ
  C_a : ℝ → ℝ → ℝ
  A_a_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) (fun p : Plane => A_a p.1 p.2)
  C_a_cd : ContDiff ℝ ((2 * order + 12 : ℕ) : WithTop ℕ∞) (fun p : Plane => C_a p.1 p.2)
  A_a_zero : ∀ D, |D| ≤ dDrop → A_a D 0 = A0 D
  C_a_zero : ∀ D, |D| ≤ dDrop → C_a D 0 = C0 D
  denom_pos : ∀ D a, |D| ≤ dDrop → |a| ≤ aMax →
    1 / 2 ≤ 1 + a * A0 D ∧ 1 / 4 ≤ (1 + a * A0 D) ^ 2 - 2 * a ^ 2 * D * C0 D ^ 2
  A_a_formula : ∀ D a, |D| ≤ dDrop → |a| ≤ aMax →
    A_a D a = A0 D / (1 + a * A0 D) -
      2 * a * D * C0 D ^ 2 / ((1 + a * A0 D) * ((1 + a * A0 D) ^ 2 - 2 * a ^ 2 * D * C0 D ^ 2))
  C_a_formula : ∀ D a, |D| ≤ dDrop → |a| ≤ aMax →
    C_a D a = C0 D / ((1 + a * A0 D) ^ 2 - 2 * a ^ 2 * D * C0 D ^ 2)
  density_split : ∀ x a, |x - fold| ≤ rx → |a| ≤ aMax →
    density slow a x = A_a (height - fast x) a + signedCoord fast fold x * C_a (height - fast x) a
  drop_bound : ∀ x, |x - fold| ≤ rx → |height - fast x| ≤ dDrop

namespace FoldSplit

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

def E_a (s : FoldSplit fast slow fold height order coeff) (U D a : ℝ) : ℝ :=
  dslope (fun u => s.A_a u a) D U

def E_a_derivD (s : FoldSplit fast slow fold height order coeff) (U D a : ℝ) : ℝ :=
  chordFirst (fun u => s.A_a u a) D U

def J_odd (s : FoldSplit fast slow fold height order coeff) (x a : ℝ) : ℝ :=
  deriv (fun t => signedCoord fast fold t * s.C_a (height - fast t) a) x

def J_even (s : FoldSplit fast slow fold height order coeff) (x D a : ℝ) : ℝ :=
  (a - slow x) * s.E_a_derivD (height - fast x) D a

def J_fn (s : FoldSplit fast slow fold height order coeff) (x D a eps : ℝ) : ℝ :=
  s.J_odd x a + eps * s.J_even x D a

def J0_fn (s : FoldSplit fast slow fold height order coeff) (d a eps : ℝ) : ℝ :=
  s.C_a d a + (eps / 2) * ∫ v in (-1 : ℝ)..1,
    (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) * s.E_a_derivD (d * v ^ 2) d a

def A_coeff (s : FoldSplit fast slow fold height order coeff) (j : ℕ) : ℝ :=
  iteratedDeriv j s.A0 0 / (j.factorial : ℝ)

theorem A_a_deriv1_cd (s : FoldSplit fast slow fold height order coeff) :
    ContDiff ℝ ((2 * order + 11 : ℕ) : WithTop ℕ∞)
      (fun pa : Plane => deriv (fun t => s.A_a t pa.2) pa.1) := by
  have h1 : ContDiff ℝ (((2 * order + 11 : ℕ) : WithTop ℕ∞) + 1)
      (fun p : Plane => s.A_a p.1 p.2) := by
    rw [← Nat.cast_succ]; exact s.A_a_cd
  have hfd := h1.fderiv_right (m := ((2 * order + 11 : ℕ) : WithTop ℕ∞)) le_rfl
  have hne : ((2 * order + 11 : ℕ) : WithTop ℕ∞) + 1 ≠ 0 := by simp
  have heq : (fun pa : Plane => deriv (fun t => s.A_a t pa.2) pa.1) =
      fun pa : Plane => fderiv ℝ (fun p : Plane => s.A_a p.1 p.2) pa (1, 0) := by
    funext ⟨t, a⟩
    have hd := (h1.differentiable hne (t, a)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))).deriv
  rw [heq]; exact hfd.clm_apply contDiff_const

theorem A_a_deriv2_cd (s : FoldSplit fast slow fold height order coeff) :
    ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞)
      (fun pa : Plane => deriv (deriv (fun t => s.A_a t pa.2)) pa.1) := by
  have h1 : ContDiff ℝ (((2 * order + 10 : ℕ) : WithTop ℕ∞) + 1)
      (fun pa : Plane => deriv (fun t => s.A_a t pa.2) pa.1) := by
    rw [← Nat.cast_succ]; exact s.A_a_deriv1_cd
  have hfd := h1.fderiv_right (m := ((2 * order + 10 : ℕ) : WithTop ℕ∞)) le_rfl
  have hne : ((2 * order + 10 : ℕ) : WithTop ℕ∞) + 1 ≠ 0 := by simp
  have heq : (fun pa : Plane => deriv (deriv (fun t => s.A_a t pa.2)) pa.1) =
      fun pa : Plane => fderiv ℝ (fun p : Plane => deriv (fun t => s.A_a t p.2) p.1) pa (1, 0) := by
    funext ⟨t, a⟩
    have hd := (h1.differentiable hne (t, a)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))).deriv
  rw [heq]; exact hfd.clm_apply contDiff_const

theorem E_a_derivD_integral (s : FoldSplit fast slow fold height order coeff) (U D a : ℝ) :
    s.E_a_derivD U D a =
      ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv (fun t => s.A_a t a)) (D + u * (U - D)) :=
  chordFirst_integral_nat (n := 2 * order + 10)
    (s.A_a_cd.comp (contDiff_id.prodMk contDiff_const)) D U

theorem E_a_derivD_cd (s : FoldSplit fast slow fold height order coeff) :
    ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => s.E_a_derivD p.1.1 p.1.2 p.2) := by
  have hdd := s.A_a_deriv2_cd
  have hfam : ContDiff ℝ ((2 * order + 10 : ℕ) : WithTop ℕ∞) (fun data : ((ℝ × ℝ) × ℝ) × ℝ =>
      (1 - data.2) * deriv (deriv (fun t => s.A_a t data.1.2))
        (data.1.1.2 + data.2 * (data.1.1.1 - data.1.1.2))) :=
    (contDiff_const.sub contDiff_snd).mul
      (hdd.comp ((contDiff_fst.fst.snd.add (contDiff_snd.mul (contDiff_fst.fst.fst.sub contDiff_fst.fst.snd))).prodMk
        contDiff_fst.snd))
  simp_rw [s.E_a_derivD_integral]
  exact hfam.parametric_intervalIntegral

theorem J_odd_eq (s : FoldSplit fast slow fold height order coeff) (shape : H1 fast fold height)
    (x a : ℝ) (hx : |x - fold| ≤ s.rx) :
    s.J_odd x a = deriv (signedCoord fast fold) x *
      (s.C_a (height - fast x) a + 2 * (height - fast x) * deriv (fun D => s.C_a D a) (height - fast x)) := by
  have hphi_pos : 0 < phi fast fold (x - fold) := foldBand_pos (s.phi_in_band x hx)
  have hsq : signedCoord fast fold x ^ 2 = 2 * (height - fast x) := by
    have := signedCoord_sq_div_two shape hphi_pos.le; linarith
  have hdiff_z : DifferentiableAt ℝ (signedCoord fast fold) x :=
    ((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).sqrt
        (show 2 * phi fast fold (x - fold) ≠ 0 by linarith))).differentiableAt (by simp)
  have hdiff_f : HasDerivAt (fun t => height - fast t) (-deriv fast x) x :=
    (shape.diff x).hasDerivAt.const_sub height
  have hdiff_C : DifferentiableAt ℝ (fun D => s.C_a D a) (height - fast x) :=
    (s.C_a_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have hdz_sq : signedCoord fast fold x * deriv (signedCoord fast fold) x = -deriv fast x := by
    have h1 : HasDerivAt (fun t => signedCoord fast fold t ^ 2 / 2)
        (signedCoord fast fold x * deriv (signedCoord fast fold) x) x :=
      ((hdiff_z.hasDerivAt.fun_pow 2).div_const 2).congr_deriv (by ring)
    have hnear : ∀ᶠ t in 𝓝 x, phi fast fold (t - fold) ∈ foldBand :=
      ((shape.phi_smooth.continuous.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (foldBand_open.eventually_mem (s.phi_in_band x hx)))
    have heq : (fun t => signedCoord fast fold t ^ 2 / 2) =ᶠ[𝓝 x] fun t => height - fast t :=
      hnear.mono fun t ht => signedCoord_sq_div_two shape (foldBand_pos ht).le
    exact (h1.congr_of_eventuallyEq heq.symm).unique hdiff_f
  unfold J_odd
  have hprod := hdiff_z.hasDerivAt.fun_mul (hdiff_C.hasDerivAt.comp x hdiff_f)
  change deriv (fun t => signedCoord fast fold t * s.C_a (height - fast t) a) x = _
  rw [show (fun t => signedCoord fast fold t * s.C_a (height - fast t) a) =
    (fun t => signedCoord fast fold t * ((fun D => s.C_a D a) ∘ fun t => height - fast t) t) from rfl,
    hprod.deriv]
  dsimp only [Function.comp_def]
  have hterm : deriv (fun D => s.C_a D a) (height - fast x) * -deriv fast x =
      deriv (fun D => s.C_a D a) (height - fast x) * (signedCoord fast fold x * deriv (signedCoord fast fold) x) := by
    rw [hdz_sq]
  linear_combination signedCoord fast fold x * hterm +
    deriv (signedCoord fast fold) x * deriv (fun D => s.C_a D a) (height - fast x) * hsq

theorem J_integral_eq_J0 (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) {d a eps : ℝ}
    (hd : d ∈ Ioc 0 s.dMax) (_ha : |a| ≤ s.aMax) :
    (1 / (2 * √(2 * d))) *
      (∫ x in left fast fold (height - d)..middle fast fold (height - d), s.J_fn x d a eps) =
      s.J0_fn d a eps := by
  have hroot : 0 < √(2 * d) := Real.sqrt_pos_of_pos (by linarith [hd.1])
  have hrad : √(2 * d) ≤ s.rz :=
    (Real.sqrt_le_sqrt (by linarith [hd.2])).trans s.dMax_le_rz
  have hx_bound (x : ℝ) (hx : x ∈ uIcc (s.xInv (-√(2 * d))) (s.xInv (√(2 * d)))) : |x - fold| ≤ s.rx := by
    have hl := s.xInv_range (-√(2 * d)) (by rwa [abs_neg, abs_of_pos hroot])
    have hr := s.xInv_range (√(2 * d)) (by rwa [abs_of_pos hroot])
    rw [uIcc] at hx
    have h1 : fold - s.rx ≤ min (s.xInv (-√(2 * d))) (s.xInv (√(2 * d))) :=
      le_min (by linarith [(abs_le.mp hl).1]) (by linarith [(abs_le.mp hr).1])
    have h2 : max (s.xInv (-√(2 * d))) (s.xInv (√(2 * d))) ≤ fold + s.rx :=
      max_le (by linarith [(abs_le.mp hl).2]) (by linarith [(abs_le.mp hr).2])
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_odd : ContinuousOn (fun x => s.J_odd x a)
      (uIcc (left fast fold (height - d)) (middle fast fold (height - d))) := by
    rw [← s.xInv_left d ⟨hd.1.le, hd.2⟩, ← s.xInv_mid d ⟨hd.1.le, hd.2⟩]
    intro x hx
    have hphi_pos : 0 < phi fast fold (x - fold) := foldBand_pos (s.phi_in_band x (hx_bound x hx))
    have hcd_z : ContDiffAt ℝ 2 (signedCoord fast fold) x :=
      ((contDiffAt_id.sub contDiffAt_const).mul
        ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).sqrt
          (show 2 * phi fast fold (x - fold) ≠ 0 by linarith))).of_le (by simp)
    have hcd_c : ContDiffAt ℝ 2 (fun t => s.C_a (height - fast t) a) x :=
      ((s.C_a_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
        (Nat.cast_le.mpr (by omega : 2 ≤ 2 * order + 12))).contDiffAt.comp x
        (contDiffAt_const.sub (shape.smooth.contDiffAt.of_le (by simp)))
    have hcd_d : ContDiffAt ℝ 1 (fun t => s.J_odd t a) x := (hcd_z.mul hcd_c).derivWithin (by norm_num)
    exact hcd_d.continuousAt.continuousWithinAt
  have hcont_ev : Continuous (fun x => s.J_even x d a) :=
    (continuous_const.sub control.smooth.continuous).mul
      (s.E_a_derivD_cd.continuous.comp
        (((continuous_const.sub shape.smooth.continuous).prodMk continuous_const).prodMk continuous_const))
  have hodd : (1 / (2 * √(2 * d))) *
      (∫ x in left fast fold (height - d)..middle fast fold (height - d), s.J_odd x a) = s.C_a d a := by
    rw [← s.xInv_left d ⟨hd.1.le, hd.2⟩, ← s.xInv_mid d ⟨hd.1.le, hd.2⟩] at hcont_odd ⊢
    have hdiff_on : ∀ x ∈ uIcc (s.xInv (-√(2 * d))) (s.xInv (√(2 * d))),
        HasDerivAt (fun t => signedCoord fast fold t * s.C_a (height - fast t) a) (s.J_odd x a) x := by
      intro x hx
      have hphi_pos : 0 < phi fast fold (x - fold) := foldBand_pos (s.phi_in_band x (hx_bound x hx))
      have hz_d : DifferentiableAt ℝ (signedCoord fast fold) x :=
        ((contDiffAt_id.sub contDiffAt_const).mul
          ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).sqrt
            (show 2 * phi fast fold (x - fold) ≠ 0 by linarith))).differentiableAt (by simp)
      have hc_d : DifferentiableAt ℝ (fun t => s.C_a (height - fast t) a) x :=
        ((s.C_a_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).comp x
          ((shape.diff x).const_sub height)
      exact (hz_d.mul hc_d).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hcont_odd.intervalIntegrable]
    have hsm : signedCoord fast fold (s.xInv (√(2 * d))) = √(2 * d) :=
      s.signed_xInv _ (by rwa [abs_of_pos hroot])
    have hsl : signedCoord fast fold (s.xInv (-√(2 * d))) = -√(2 * d) :=
      s.signed_xInv _ (by rwa [abs_neg, abs_of_pos hroot])
    have hfm : height - fast (s.xInv (√(2 * d))) = d := by
      rw [s.xInv_mid d ⟨hd.1.le, hd.2⟩,
        (shape.middle_spec ⟨by linarith [hd.2, s.dMax_lt_half, shape.positive], by linarith [hd.1]⟩).2]; ring
    have hfl : height - fast (s.xInv (-√(2 * d))) = d := by
      rw [s.xInv_left d ⟨hd.1.le, hd.2⟩,
        (shape.left_spec ⟨by linarith [hd.2, s.dMax_lt_half, shape.positive], by linarith [hd.1]⟩).2]; ring
    rw [hsm, hsl, hfm, hfl]; field_simp; ring
  have heven : (1 / (2 * √(2 * d))) *
      (∫ x in left fast fold (height - d)..middle fast fold (height - d), s.J_even x d a) =
      (1 / 2) * ∫ v in (-1 : ℝ)..1,
        (a * s.E1 (d * v ^ 2) + s.E2 (d * v ^ 2)) * s.E_a_derivD (d * v ^ 2) d a := by
    rw [← s.xInv_left d ⟨hd.1.le, hd.2⟩, ← s.xInv_mid d ⟨hd.1.le, hd.2⟩]
    let φ : ℝ → ℝ := fun v => s.xInv (√(2 * d) * v)
    have hφ_d (v : ℝ) : HasDerivAt φ (√(2 * d) * deriv s.xInv (√(2 * d) * v)) v :=
      ((s.xInv_smooth.differentiable (by simp) _).hasDerivAt.comp v
        ((hasDerivAt_id' v).const_mul (√(2 * d)))).congr_deriv (by ring)
    have hφ_c : ContinuousOn (fun v => √(2 * d) * deriv s.xInv (√(2 * d) * v)) (uIcc (-1 : ℝ) 1) := by
      have := (contDiff_infty_iff_deriv.mp s.xInv_smooth).2.continuous
      exact (by fun_prop : Continuous fun v => √(2 * d) * deriv s.xInv (√(2 * d) * v)).continuousOn
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (-1 : ℝ)) (b := 1)
      (f := φ) (f' := fun v => √(2 * d) * deriv s.xInv (√(2 * d) * v))
      (g := fun x => s.J_even x d a) (fun v _ => hφ_d v) hφ_c hcont_ev
    rw [show φ (-1) = s.xInv (-√(2 * d)) by simp [φ], show φ 1 = s.xInv (√(2 * d)) by simp [φ]] at hsub
    simp only [Function.comp_def] at hsub
    rw [← hsub]
    let integrand : ℝ → ℝ := fun v =>
      (a - slow (s.xInv (√(2 * d) * v))) * deriv s.xInv (√(2 * d) * v) * s.E_a_derivD (d * v ^ 2) d a
    have heq_in (v : ℝ) (hv : v ∈ uIcc (-1 : ℝ) 1) :
        s.J_even (φ v) d a * (√(2 * d) * deriv s.xInv (√(2 * d) * v)) = √(2 * d) * integrand v := by
      have hv_abs : |v| ≤ 1 := by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv; exact abs_le.mpr hv
      have hzv : |√(2 * d) * v| ≤ s.rz := by
        rw [abs_mul, abs_of_pos hroot]
        exact (mul_le_of_le_one_right hroot.le hv_abs).trans hrad
      have hphi_nn : 0 ≤ phi fast fold (s.xInv (√(2 * d) * v) - fold) :=
        (foldBand_pos (s.phi_in_band _ (s.xInv_range _ hzv))).le
      have hdrop : height - fast (s.xInv (√(2 * d) * v)) = d * v ^ 2 := by
        rw [← signedCoord_sq_div_two shape hphi_nn, s.signed_xInv _ hzv, mul_pow,
          Real.sq_sqrt (by linarith [hd.1] : 0 ≤ 2 * d)]; ring
      simp only [J_even, φ, integrand, hdrop]; ring
    have hint_cont : Continuous integrand :=
      ((continuous_const.sub (control.smooth.continuous.comp (s.xInv_smooth.continuous.comp
          (continuous_const.mul continuous_id)))).mul
        ((contDiff_infty_iff_deriv.mp s.xInv_smooth).2.continuous.comp (continuous_const.mul continuous_id))).mul
        (s.E_a_derivD_cd.continuous.comp
          (((continuous_const.mul (continuous_pow 2)).prodMk continuous_const).prodMk continuous_const))
    have hsym : (∫ v in (-1 : ℝ)..1, integrand v) =
        ∫ v in (-1 : ℝ)..1, (integrand v + integrand (-v)) / 2 := by
      have hneg : (∫ v in (-1 : ℝ)..1, integrand (-v)) = ∫ v in (-1 : ℝ)..1, integrand v := by
        rw [intervalIntegral.integral_comp_neg integrand, neg_neg]
      rw [intervalIntegral.integral_div]
      have hadd := intervalIntegral.integral_add (a := (-1 : ℝ)) (b := 1) (μ := volume)
        (hint_cont.intervalIntegrable (-1) 1)
        ((hint_cont.comp continuous_neg).intervalIntegrable (-1) 1)
      have hsum : (∫ x in (-1 : ℝ)..1, integrand x + integrand (-x)) =
          (∫ x in (-1 : ℝ)..1, integrand x) + ∫ x in (-1 : ℝ)..1, integrand (-x) := hadd
      rw [hsum, hneg]; ring
    rw [intervalIntegral.integral_congr heq_in, intervalIntegral.integral_const_mul,
      show (1 / (2 * √(2 * d))) * (√(2 * d) * ∫ v in (-1 : ℝ)..1, integrand v) =
        (1 / 2) * ∫ v in (-1 : ℝ)..1, integrand v by field_simp, hsym]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have hdv_mem : d * v ^ 2 ∈ Icc 0 s.dMax :=
      ⟨mul_nonneg hd.1.le (sq_nonneg v), by
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        exact (mul_le_of_le_one_right hd.1.le hv2).trans hd.2⟩
    have hsqrt_dv : √(2 * (d * v ^ 2)) = √(2 * d) * |v| := by
      rw [show 2 * (d * v ^ 2) = (2 * d) * v ^ 2 by ring, Real.sqrt_mul (by linarith [hd.1] : 0 ≤ 2 * d),
        Real.sqrt_sq_eq_abs]
    have hE1 := s.E1_eval (d * v ^ 2) hdv_mem
    have hE2 := s.E2_eval (d * v ^ 2) hdv_mem
    rw [hsqrt_dv] at hE1 hE2
    rcases le_or_gt 0 v with hvn | hvp
    · rw [abs_of_nonneg hvn] at hE1 hE2
      simp only [integrand, neg_sq, mul_neg]; rw [hE1, hE2]; ring
    · rw [abs_of_neg hvp, mul_neg, neg_neg] at hE1 hE2
      simp only [integrand, neg_sq, mul_neg]; rw [hE1, hE2]; ring
  unfold J_fn J0_fn
  rw [intervalIntegral.integral_add hcont_odd.intervalIntegrable
      ((hcont_ev.intervalIntegrable _ _).const_mul eps),
    intervalIntegral.integral_const_mul, mul_add, hodd, mul_left_comm, heven]
  ring

theorem exists_of_localData (inputs : LocalData fast slow fold height lower upper order coeff) :
    Nonempty (FoldSplit fast slow fold height order coeff) := by
  have shape := inputs.shape
  have control := inputs.bias
  have units := inputs.units
  have hζ_sm : SmoothAt (signedCoord fast fold) fold := signedCoord_smoothAt shape units
  have hζ_d : HasDerivAt (signedCoord fast fold) 1 fold := signedCoord_hasDerivAt_fold shape units
  have heq_sm : SmoothAt (fun p : Plane => signedCoord fast fold p.2 - p.1) (0, fold) :=
    (SmoothAt.comp (g := signedCoord fast fold) (f := Prod.snd) hζ_sm
      (SmoothAt.of_contDiff contDiff_snd)).sub (SmoothAt.of_contDiff contDiff_fst)
  have heq_d : HasDerivAt (fun x => signedCoord fast fold x - 0) 1 fold := by
    simpa using hζ_d.sub_const 0
  obtain ⟨invLoc, hinv_sec⟩ := implicit_section heq_sm heq_d one_ne_zero
  have hinv0 : invLoc 0 = fold := hinv_sec.center
  have hinv_sm : SmoothAt invLoc 0 := hinv_sec.smooth
  have hinv_eq : ∀ᶠ z in 𝓝 (0 : ℝ), signedCoord fast fold (invLoc z) = z :=
    hinv_sec.satisfies.mono fun z hz => sub_eq_zero.mp (hz.trans (by simp [signedCoord_fold]))
  have hinv_uniq : ∀ᶠ p : Plane in 𝓝 (0, fold), signedCoord fast fold p.2 = p.1 ↔ invLoc p.1 = p.2 :=
    hinv_sec.unique.mono fun p hp => by
      simpa only [signedCoord_fold, sub_zero, sub_eq_zero] using hp
  have hinv_d : HasDerivAt invLoc 1 0 := by
    have hcomp : HasDerivAt (fun z => signedCoord fast fold (invLoc z)) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hinv_eq
    have hd_inv := (hinv_sm.self.differentiableAt (by simp)).hasDerivAt
    have hchain : HasDerivAt (fun z => signedCoord fast fold (invLoc z)) (1 * deriv invLoc 0) 0 := by
      have hζ' : HasDerivAt (signedCoord fast fold) 1 (invLoc 0) := by rwa [hinv0]
      exact hζ'.comp (0 : ℝ) hd_inv
    exact hd_inv.congr_deriv (by linarith [hchain.unique hcomp])
  have hinv_ev : ∀ᶠ z in 𝓝 (0 : ℝ),
      ContDiffAt ℝ ∞ invLoc z ∧ signedCoord fast fold (invLoc z) = z ∧
      invLoc z ∈ Ioo (2 * fold) 0 ∧ 0 < deriv invLoc z ∧
      phi fast fold (invLoc z - fold) ∈ foldBand ∧ -slow (invLoc z) ∈ foldBand := by
    have hinv_mem0 : invLoc 0 ∈ Ioo (2 * fold) 0 := by
      rw [hinv0]; exact ⟨by linarith [shape.negative], shape.negative⟩
    have hinv_in : ∀ᶠ z in 𝓝 (0 : ℝ), invLoc z ∈ Ioo (2 * fold) 0 :=
      hinv_sm.self.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hinv_mem0)
    have hd_pos : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < deriv invLoc z := by
      have hc : ContinuousAt (deriv invLoc) 0 := (hinv_sm.self.derivWithin (m := 0) (by simp)).continuousAt
      exact hc.tendsto.eventually (Ioi_mem_nhds (by rw [hinv_d.deriv]; norm_num))
    have hphi0 : phi fast fold (invLoc 0 - fold) ∈ foldBand := by
      rw [hinv0, sub_self, shape.phi_zero units]; norm_num [foldBand]
    have hphi_ev := ((shape.phi_smooth.continuous.comp (continuous_id.sub continuous_const)).continuousAt.comp
      hinv_sm.self.continuousAt).tendsto.eventually (foldBand_open.eventually_mem hphi0)
    have hslow0 : -slow (invLoc 0) ∈ foldBand := by
      rw [hinv0, show -slow fold = 1 by linarith [units.2]]; norm_num [foldBand]
    have hslow_ev := (control.smooth.continuous.neg.continuousAt.comp hinv_sm.self.continuousAt).tendsto.eventually
      (foldBand_open.eventually_mem hslow0)
    filter_upwards [hinv_sec.smooth, hinv_eq, hinv_in, hd_pos, hphi_ev, hslow_ev] with z hz heq hin hdp hph hsl
    exact ⟨hz, heq, hin, hdp, hph, hsl⟩
  obtain ⟨r0, hr0, hr0_sub⟩ := Metric.eventually_nhds_iff.mp hinv_ev
  have hrx_ev : ∀ᶠ x in 𝓝 fold,
      |signedCoord fast fold x| < r0 / 2 ∧ invLoc (signedCoord fast fold x) = x ∧
      phi fast fold (x - fold) ∈ foldBand ∧ -slow x ∈ foldBand ∧
      |height - fast x| < height / 2 := by
    have h1 : ∀ᶠ x in 𝓝 fold, |signedCoord fast fold x| < r0 / 2 := by
      have ht := (hζ_sm.self.continuousAt.abs).tendsto
      rw [signedCoord_fold, abs_zero] at ht
      exact ht.eventually (Iio_mem_nhds (half_pos hr0))
    have h2 : ∀ᶠ x in 𝓝 fold, invLoc (signedCoord fast fold x) = x := by
      have hpair : Tendsto (fun x => (signedCoord fast fold x, x)) (𝓝 fold) (𝓝 (0, fold)) := by
        have h := hζ_sm.self.continuousAt.prodMk (continuousAt_id (x := fold))
        change Tendsto (fun x => (signedCoord fast fold x, x)) (𝓝 fold) (𝓝 (signedCoord fast fold fold, fold)) at h
        rwa [signedCoord_fold] at h
      exact (hpair.eventually hinv_uniq).mono fun x hx => hx.mp rfl
    have h3 : ∀ᶠ x in 𝓝 fold, phi fast fold (x - fold) ∈ foldBand := shape.near_phi units
    have h4 : ∀ᶠ x in 𝓝 fold, -slow x ∈ foldBand :=
      (control.smooth.continuous.neg.tendsto fold).eventually
        (foldBand_open.eventually_mem (by
          change -slow fold ∈ foldBand
          rw [show -slow fold = 1 by linarith [units.2]]; norm_num [foldBand]))
    have h5 : ∀ᶠ x in 𝓝 fold, |height - fast x| < height / 2 := by
      have hc : Continuous (fun x : ℝ => |height - fast x|) :=
        (continuous_const.sub shape.smooth.continuous).abs
      have ht := hc.tendsto fold
      rw [shape.top, sub_self, abs_zero] at ht
      exact ht.eventually (Iio_mem_nhds (half_pos shape.positive))
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    exact ⟨hx1, hx2, hx3, hx4, hx5⟩
  obtain ⟨rx0, hrx0, hrx0_sub⟩ := Metric.eventually_nhds_iff.mp hrx_ev
  let rx := rx0 / 2
  have hrx_pos : 0 < rx := half_pos hrx0
  have hrx_ok (x : ℝ) (hx : |x - fold| ≤ rx) :=
    hrx0_sub (by rw [Real.dist_eq]; linarith [hrx0, show rx = rx0 / 2 from rfl])
  have hrz_ev : ∀ᶠ z in 𝓝 (0 : ℝ), |invLoc z - fold| < rx := by
    have ht : Tendsto (fun z : ℝ => |invLoc z - fold|) (𝓝 0) (𝓝 |invLoc 0 - fold|) :=
      ((hinv_sm.self.continuousAt.sub continuousAt_const).abs).tendsto
    rw [hinv0, sub_self, abs_zero] at ht
    exact ht.eventually (Iio_mem_nhds hrx_pos)
  obtain ⟨rz0, hrz0, hrz0_sub⟩ := Metric.eventually_nhds_iff.mp hrz_ev
  let rz' := min (rz0 / 2) (r0 / 4)
  have hrz'_pos : 0 < rz' := lt_min (half_pos hrz0) (by linarith)
  have hrz'_r0 : ∀ z, |z| ≤ 2 * rz' → dist z 0 < r0 := fun z hz => by
    rw [Real.dist_eq, sub_zero]
    have : rz' ≤ r0 / 4 := min_le_right _ _
    linarith [hr0]
  let bumpZ : ContDiffBump (0 : ℝ) := ⟨rz', 2 * rz', hrz'_pos, by linarith⟩
  let xInv : ℝ → ℝ := fun z => bumpZ z * invLoc z + (1 - bumpZ z) * fold
  have hxInv_sm : ContDiff ℝ ∞ xInv := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases ho : 2 * rz' < |z|
    · have heq : xInv =ᶠ[𝓝 z] fun _ => fold :=
        ((continuous_abs.continuousAt (x := z)).tendsto.eventually (Ioi_mem_nhds ho)).mono fun w hw => by
          have hb := bumpZ.zero_of_le_dist (by simpa [bumpZ, Real.dist_eq] using hw.le)
          simp [xInv, hb]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hz_eq : dist z 0 < r0 := hrz'_r0 z (le_of_not_gt ho)
      exact (bumpZ.contDiff.contDiffAt.mul (hr0_sub hz_eq).1).add
        ((contDiffAt_const.sub bumpZ.contDiff.contDiffAt).mul contDiffAt_const)
  have hxInv_eq_on : ∀ z, |z| ≤ rz' → xInv z = invLoc z := fun z hz => by
    have hm : z ∈ closedBall (0 : ℝ) bumpZ.rIn := by simpa [bumpZ, Real.dist_eq] using hz
    simp [xInv, bumpZ.one_of_mem_closedBall hm]
  have hxInv_eq_nhds : xInv =ᶠ[𝓝 (0 : ℝ)] invLoc :=
    Filter.Eventually.mono (Icc_mem_nhds (neg_neg_of_pos hrz'_pos) hrz'_pos) fun z hz =>
      hxInv_eq_on z (abs_le.mpr hz)
  obtain ⟨safe, hsafe_sm, hsafe_eq⟩ := smooth_reciprocal
  let rzF := rz' / 2
  have hrzF_pos : 0 < rzF := half_pos hrz'_pos
  let bumpZ2 : ContDiffBump (0 : ℝ) := ⟨rzF, rz', hrzF_pos, by dsimp [rzF]; linarith [hrz'_pos]⟩
  let gSafe : ℝ → ℝ := fun z => safe (-slow (xInv (bumpZ2 z * z)))
  have hgSafe_sm : ContDiff ℝ ∞ gSafe :=
    hsafe_sm.comp (control.smooth.neg.comp (hxInv_sm.comp (bumpZ2.contDiff.mul contDiff_id)))
  have hgSafe_eq (z : ℝ) (hz : |z| ≤ rzF) : gSafe z = density slow 0 (xInv z) := by
    have hm : z ∈ closedBall (0 : ℝ) bumpZ2.rIn := by simpa [bumpZ2, Real.dist_eq] using hz
    have hbz : bumpZ2 z = 1 := bumpZ2.one_of_mem_closedBall hm
    have hz_rz' : |z| ≤ rz' := by dsimp [rzF] at hz; linarith [hrz'_pos]
    have hsl := (hr0_sub (hrz'_r0 z (by linarith))).2.2.2.2.2
    rw [← hxInv_eq_on z hz_rz'] at hsl
    simp only [gSafe, hbz, one_mul, hsafe_eq _ hsl, density, zero_sub]
  let eA : ℝ → ℝ := fun z => (gSafe z + gSafe (-z)) / 2
  let gOdd : ℝ → ℝ := fun z => (gSafe z - gSafe (-z)) / 2
  let eC : ℝ → ℝ := dslope gOdd 0
  have heA_sm : ContDiff ℝ ∞ eA := (hgSafe_sm.add (hgSafe_sm.comp contDiff_neg)).div_const 2
  have heA_ev (z : ℝ) : eA (-z) = eA z := by simp [eA]; ring
  have hgOdd_sm : ContDiff ℝ ∞ gOdd := (hgSafe_sm.sub (hgSafe_sm.comp contDiff_neg)).div_const 2
  have hgOdd_zero : gOdd 0 = 0 := by simp [gOdd]
  have hgOdd_odd (z : ℝ) : gOdd (-z) = -gOdd z := by simp [gOdd]; ring
  have heC_sm : ContDiff ℝ ∞ eC := smooth_dslope hgOdd_sm 0
  have heC_ev (z : ℝ) : eC (-z) = eC z := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [eC, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz),
        slope_def_field, hgOdd_zero, sub_zero, hgOdd_odd]
      field_simp
  let f1 : ℝ → ℝ := fun z => (deriv xInv z + deriv xInv (-z)) / 2
  let f2 : ℝ → ℝ := fun z => (-slow (xInv z) * deriv xInv z + -slow (xInv (-z)) * deriv xInv (-z)) / 2
  have hf1_sm : ContDiff ℝ ∞ f1 := by
    have hd := (contDiff_infty_iff_deriv.mp hxInv_sm).2
    exact (hd.add (hd.comp contDiff_neg)).div_const 2
  have hf1_ev (z : ℝ) : f1 (-z) = f1 z := by simp [f1]; ring
  have hf2_sm : ContDiff ℝ ∞ f2 := by
    have hd := (contDiff_infty_iff_deriv.mp hxInv_sm).2
    have hs : ContDiff ℝ ∞ (fun z => -slow (xInv z) * deriv xInv z) :=
      (control.smooth.neg.comp hxInv_sm).mul hd
    exact (hs.add (hs.comp contDiff_neg)).div_const 2
  have hf2_ev (z : ℝ) : f2 (-z) = f2 z := by simp [f2]; ring
  let K := 2 * order + 12
  let A0 : ℝ → ℝ := evenLift K eA
  let C0 : ℝ → ℝ := evenLift K eC
  let E1 : ℝ → ℝ := evenLift K f1
  let E2 : ℝ → ℝ := evenLift K f2
  have hA0_cd : ContDiff ℝ (K : WithTop ℕ∞) A0 := evenLift_contDiff K heA_sm heA_ev
  have hC0_cd : ContDiff ℝ (K : WithTop ℕ∞) C0 := evenLift_contDiff K heC_sm heC_ev
  have hE1_cd : ContDiff ℝ (K : WithTop ℕ∞) E1 := evenLift_contDiff K hf1_sm hf1_ev
  have hE2_cd : ContDiff ℝ (K : WithTop ℕ∞) E2 := evenLift_contDiff K hf2_sm hf2_ev
  have hA0_zero : A0 0 = 1 := by
    dsimp only [A0]; rw [evenLift_zero]; simp only [eA, neg_zero]
    rw [hgSafe_eq 0 (by simpa using hrzF_pos.le), hxInv_eq_on 0 (by simpa using hrz'_pos.le), hinv0,
      density, zero_sub, units.2]; norm_num
  have hE1_zero : E1 0 = 1 := by
    dsimp only [E1]; rw [evenLift_zero]; simp only [f1, neg_zero, hxInv_eq_nhds.deriv_eq, hinv_d.deriv]; norm_num
  have hE2_zero : E2 0 = 1 := by
    dsimp only [E2]; rw [evenLift_zero]; simp only [f2, neg_zero, hxInv_eq_nhds.deriv_eq, hinv_d.deriv,
      hxInv_eq_on 0 (by simpa using hrz'_pos.le), hinv0, mul_one,
      show -slow fold = 1 by linarith [units.2]]; norm_num
  let d0 := min (height / 4) (rzF ^ 2 / 4)
  have hd0_pos : 0 < d0 := lt_min (by linarith [shape.positive]) (by positivity)
  have hd0_h : d0 < height / 2 := (min_le_left _ _).trans_lt (by linarith [shape.positive])
  have hd0_rz : √(2 * d0) ≤ rzF := Real.sqrt_le_iff.mpr ⟨hrzF_pos.le, by
    have := min_le_right (height / 4) (rzF ^ 2 / 4); linarith⟩
  have hinv_mono : MonotoneOn invLoc (Icc (-rz') rz') :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun w hw => (hr0_sub (hrz'_r0 w (by have := abs_le.mpr hw; linarith [hrz'_pos]))).1.continuousAt.continuousWithinAt)
      (fun w hw => ((hr0_sub (hrz'_r0 w (by have := abs_le.mpr (interior_subset hw); linarith [hrz'_pos]))).1.differentiableAt
        (by simp)).differentiableWithinAt)
      (fun w hw => (hr0_sub (hrz'_r0 w (by have := abs_le.mpr (interior_subset hw); linarith [hrz'_pos]))).2.2.2.1.le)
  have hxInv_mid_all (D : ℝ) (hD : D ∈ Icc 0 d0) : xInv (√(2 * D)) = middle fast fold (height - D) := by
    have hzr : √(2 * D) ≤ rz' := by
      have h1 := (Real.sqrt_le_sqrt (show 2 * D ≤ 2 * d0 by linarith [hD.2])).trans hd0_rz
      dsimp only [rzF] at h1; linarith [hrz'_pos]
    have habs : |√(2 * D)| ≤ rz' := by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hxInv_eq_on _ habs]
    have hmem := hr0_sub (hrz'_r0 _ (by linarith [hrz'_pos]))
    have hpos_ge : fold ≤ invLoc (√(2 * D)) := by
      have := hinv_mono ⟨by linarith, hrz'_pos.le⟩ ⟨by linarith [Real.sqrt_nonneg (2 * D)],
        by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs⟩ (Real.sqrt_nonneg _)
      rwa [hinv0] at this
    have hsq : fast (invLoc (√(2 * D))) = height - D := by
      have h := signedCoord_sq_div_two shape (foldBand_pos hmem.2.2.2.2.1).le
      rw [hmem.2.1, Real.sq_sqrt (by linarith [hD.1])] at h; linarith
    rw [← hsq, shape.mid_inverse ⟨hpos_ge, hmem.2.2.1.2.le⟩]
  have hxInv_left_all (D : ℝ) (hD : D ∈ Icc 0 d0) : xInv (-√(2 * D)) = left fast fold (height - D) := by
    have hzr : √(2 * D) ≤ rz' := by
      have h1 := (Real.sqrt_le_sqrt (show 2 * D ≤ 2 * d0 by linarith [hD.2])).trans hd0_rz
      dsimp only [rzF] at h1; linarith [hrz'_pos]
    have habs : |-√(2 * D)| ≤ rz' := by rwa [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hxInv_eq_on _ habs]
    have hmem := hr0_sub (hrz'_r0 _ (by linarith [hrz'_pos]))
    have hneg_le : invLoc (-√(2 * D)) ≤ fold := by
      have := hinv_mono ⟨by linarith [(abs_le.mp habs).1], by linarith [Real.sqrt_nonneg (2 * D)]⟩
        ⟨by linarith, hrz'_pos.le⟩ (neg_nonpos.mpr (Real.sqrt_nonneg _))
      rwa [hinv0] at this
    have hsq : fast (invLoc (-√(2 * D))) = height - D := by
      have h := signedCoord_sq_div_two shape (foldBand_pos hmem.2.2.2.2.1).le
      rw [hmem.2.1, neg_sq, Real.sq_sqrt (by linarith [hD.1])] at h; linarith
    rw [← hsq, shape.left_inverse hneg_le]
  have hC0_lim : Tendsto (fun D : ℝ => C0 D / D ^ order) (𝓝[>] 0) (𝓝 coeff) := by
    let xOdd : ℝ → ℝ := fun z => (xInv z - xInv (-z)) / 2
    let eX : ℝ → ℝ := dslope xOdd 0
    have heX_cont : Continuous eX :=
      (smooth_dslope ((hxInv_sm.sub (hxInv_sm.comp contDiff_neg)).div_const 2) 0).continuous
    have heX0 : eX 0 = 1 := by
      rw [show eX = dslope xOdd 0 from rfl, dslope_same]
      have hd : HasDerivAt xOdd 1 0 := by
        have h1 : HasDerivAt xInv (deriv xInv 0) 0 := (hxInv_sm.differentiable (by simp) (0 : ℝ)).hasDerivAt
        have h2 : HasDerivAt (fun z => xInv (-z)) (-deriv xInv 0) 0 := by
          have hc := (hxInv_sm.differentiable (by simp) (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).fun_neg
          exact hc.congr_deriv (by simp)
        refine ((h1.sub h2).div_const 2).congr_deriv ?_
        rw [hxInv_eq_nhds.deriv_eq, hinv_d.deriv]; norm_num
      exact hd.deriv
    have hlim_div : Tendsto (fun D : ℝ => divided fast slow fold height D / D ^ order) (𝓝[>] 0) (𝓝 coeff) :=
      inputs.finite.fold_order
    have hlim_eX : Tendsto (fun D : ℝ => eX (√(2 * D))) (𝓝[>] 0) (𝓝 1) := by
      rw [← heX0]
      exact (heX_cont.tendsto 0).comp (by
        have hc : Continuous (fun D : ℝ => √(2 * D)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hprod := hlim_eX.mul hlim_div
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    have hlt_d0 : ∀ᶠ D : ℝ in 𝓝[>] 0, D < d0 := nhdsWithin_le_nhds (Iio_mem_nhds hd0_pos)
    filter_upwards [self_mem_nhdsWithin, hlt_d0] with D (hDp : 0 < D) hDl
    have hz_pos : 0 < √(2 * D) := Real.sqrt_pos_of_pos (by linarith)
    have hz_rzF : |√(2 * D)| ≤ rzF := by
      rw [abs_of_pos hz_pos]; exact (Real.sqrt_le_sqrt (by linarith [hDl.le])).trans hd0_rz
    have hm_eq := hxInv_mid_all D ⟨hDp.le, hDl.le⟩
    have hl_eq := hxInv_left_all D ⟨hDp.le, hDl.le⟩
    have hne_ml : middle fast fold (height - D) - left fast fold (height - D) ≠ 0 := by
      have hDl' : D < d0 := hDl
      have hDp' : 0 < D := hDp
      have hi := shape.interior ⟨sub_pos.mpr (hDl'.trans (hd0_h.trans (half_lt_self shape.positive))),
        sub_lt_self height hDp'⟩
      linarith [hi.1, hi.2.1.1]
    have hC0_val : C0 D = (density slow 0 (xInv (√(2 * D))) - density slow 0 (xInv (-√(2 * D)))) / (2 * √(2 * D)) := by
      dsimp only [C0]; rw [evenLift_nonneg K eC hDp.le]
      simp only [eC, dslope_of_ne _ hz_pos.ne', slope_def_field, hgOdd_zero, sub_zero, gOdd,
        hgSafe_eq _ hz_rzF, hgSafe_eq _ (by rwa [abs_neg])]
      ring
    have heX_val : eX (√(2 * D)) = (xInv (√(2 * D)) - xInv (-√(2 * D))) / (2 * √(2 * D)) := by
      simp only [eX, dslope_of_ne _ hz_pos.ne', slope_def_field, show xOdd 0 = 0 by simp [xOdd],
        sub_zero, xOdd]
      ring
    rw [hC0_val, heX_val, hm_eq, hl_eq, divided]
    field_simp
  have hC0_zero : ∀ j < order, iteratedDeriv j C0 0 = 0 := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨g, hcg, hfg, hg0⟩ := contDiff_dslope_iter_zero (K := K) (m := j) (by omega) hC0_cd
        (fun m hm => ih m hm (hm.trans hj))
      have hgt0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        (hcg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      have hzero_lim : Tendsto (fun D : ℝ => C0 D / D ^ j) (𝓝[>] 0) (𝓝 0) := by
        have h1 := hC0_lim.mul ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).pow (order - j))
        rw [zero_pow (by omega : order - j ≠ 0), mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with D (hDp : 0 < D)
        simp only [id_eq]
        have : D ^ order = D ^ j * D ^ (order - j) := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
        rw [this]; field_simp
      have heq_g : (fun D : ℝ => C0 D / D ^ j) =ᶠ[𝓝[>] 0] g := by
        filter_upwards [self_mem_nhdsWithin] with D (hDp : 0 < D)
        rw [hfg D, mul_div_cancel_left₀ _ (pow_ne_zero j hDp.ne')]
      have hg_eq0 : g 0 = 0 := tendsto_nhds_unique (hgt0.congr' heq_g.symm) hzero_lim
      rw [hg_eq0] at hg0
      exact (div_eq_zero_iff.mp hg0.symm).resolve_right (by positivity)
  obtain ⟨C0Red, hC0Red_cd0, hC0_eq, _⟩ :=
    contDiff_dslope_iter_zero (K := K) (m := order) (by omega) hC0_cd hC0_zero
  have hC0Red_cd : ContDiff ℝ ((order + 12 : ℕ) : WithTop ℕ∞) C0Red := by
    rwa [show K - order = order + 12 by omega] at hC0Red_cd0
  have hC0Red_zero : C0Red 0 = coeff := by
    have hgt0 : Tendsto C0Red (𝓝[>] 0) (𝓝 (C0Red 0)) :=
      (hC0Red_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : (fun D : ℝ => C0 D / D ^ order) =ᶠ[𝓝[>] 0] C0Red := by
      filter_upwards [self_mem_nhdsWithin] with D (hDp : 0 < D)
      rw [hC0_eq D, mul_div_cancel_left₀ _ (pow_ne_zero order hDp.ne')]
    exact tendsto_nhds_unique (hgt0.congr' heq.symm) hC0_lim
  have hden_ev : ∀ᶠ pa : Plane in 𝓝 (0, 0),
      1 / 2 < 1 + pa.2 * A0 pa.1 ∧ 1 / 4 < (1 + pa.2 * A0 pa.1) ^ 2 - 2 * pa.2 ^ 2 * pa.1 * C0 pa.1 ^ 2 := by
    have hc1 : Continuous (fun pa : Plane => 1 + pa.2 * A0 pa.1) := by have := hA0_cd.continuous; fun_prop
    have hc2 : Continuous (fun pa : Plane => (1 + pa.2 * A0 pa.1) ^ 2 - 2 * pa.2 ^ 2 * pa.1 * C0 pa.1 ^ 2) := by
      have := hA0_cd.continuous; have := hC0_cd.continuous; fun_prop
    exact (hc1.tendsto (0, 0) |>.eventually (Ioi_mem_nhds (by norm_num))).and
      (hc2.tendsto (0, 0) |>.eventually (Ioi_mem_nhds (by norm_num)))
  obtain ⟨r_den, hr_den, hden_ball⟩ := Metric.eventually_nhds_iff.mp hden_ev
  let dDrop := min d0 (r_den / 4)
  let aMax := min (1 / 4) (r_den / 4)
  have hdDrop_pos : 0 < dDrop := lt_min hd0_pos (by linarith)
  have haMax_pos : 0 < aMax := lt_min (by norm_num) (by linarith)
  have hden_box (D a : ℝ) (hD : |D| ≤ 2 * dDrop) (ha : |a| ≤ 2 * aMax) :
      1 / 2 < 1 + a * A0 D ∧ 1 / 4 < (1 + a * A0 D) ^ 2 - 2 * a ^ 2 * D * C0 D ^ 2 := by
    have hdist : dist ((D, a) : Plane) (0, 0) < r_den := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      exact ⟨by have : dDrop ≤ r_den / 4 := min_le_right _ _; linarith,
             by have : aMax ≤ r_den / 4 := min_le_right _ _; linarith⟩
    exact hden_ball hdist
  obtain ⟨clD, hclD_sm, hclD_eq, hclD_bd⟩ := smooth_clamp hdDrop_pos
  obtain ⟨clA, hclA_sm, hclA_eq, hclA_bd⟩ := smooth_clamp haMax_pos
  have hclD_cd : ContDiff ℝ (K : WithTop ℕ∞) clD := hclD_sm.of_le (nat_le_withTop_infty K)
  have hclA_cd : ContDiff ℝ (K : WithTop ℕ∞) clA := hclA_sm.of_le (nat_le_withTop_infty K)
  let D1a : Plane → ℝ := fun p => 1 + clA p.2 * A0 (clD p.1)
  let J0a : Plane → ℝ := fun p => D1a p ^ 2 - 2 * clA p.2 ^ 2 * clD p.1 * C0 (clD p.1) ^ 2
  have hD1a_ne (p : Plane) : D1a p ≠ 0 :=
    (lt_trans (by norm_num) (hden_box (clD p.1) (clA p.2) (hclD_bd p.1) (hclA_bd p.2)).1).ne'
  have hJ0a_ne (p : Plane) : J0a p ≠ 0 :=
    (lt_trans (by norm_num) (hden_box (clD p.1) (clA p.2) (hclD_bd p.1) (hclA_bd p.2)).2).ne'
  let A_a : ℝ → ℝ → ℝ := fun D a =>
    A0 (clD D) / D1a (D, a) - 2 * clA a * clD D * C0 (clD D) ^ 2 / (D1a (D, a) * J0a (D, a))
  let C_a : ℝ → ℝ → ℝ := fun D a => C0 (clD D) / J0a (D, a)
  have hD1a_cd : ContDiff ℝ (K : WithTop ℕ∞) D1a :=
    contDiff_const.add ((hclA_cd.comp contDiff_snd).mul (hA0_cd.comp (hclD_cd.comp contDiff_fst)))
  have hJ0a_cd : ContDiff ℝ (K : WithTop ℕ∞) J0a :=
    (hD1a_cd.pow 2).sub
      (((contDiff_const.mul ((hclA_cd.comp contDiff_snd).pow 2)).mul (hclD_cd.comp contDiff_fst)).mul
        ((hC0_cd.comp (hclD_cd.comp contDiff_fst)).pow 2))
  have hAa_cd : ContDiff ℝ (K : WithTop ℕ∞) (fun p : Plane => A_a p.1 p.2) :=
    ((hA0_cd.comp (hclD_cd.comp contDiff_fst)).div hD1a_cd hD1a_ne).sub
      ((((contDiff_const.mul (hclA_cd.comp contDiff_snd)).mul (hclD_cd.comp contDiff_fst)).mul
        ((hC0_cd.comp (hclD_cd.comp contDiff_fst)).pow 2)).div
        (hD1a_cd.mul hJ0a_cd) (fun p => mul_ne_zero (hD1a_ne p) (hJ0a_ne p)))
  have hCa_cd : ContDiff ℝ (K : WithTop ℕ∞) (fun p : Plane => C_a p.1 p.2) :=
    (hC0_cd.comp (hclD_cd.comp contDiff_fst)).div hJ0a_cd hJ0a_ne
  have hrx2_ev : ∀ᶠ x in 𝓝 fold, |height - fast x| < dDrop ∧ |signedCoord fast fold x| < rzF := by
    have h1 : Tendsto (fun x : ℝ => |height - fast x|) (𝓝 fold) (𝓝 |height - fast fold|) :=
      ((continuous_const.sub shape.smooth.continuous).abs).tendsto fold
    rw [shape.top, sub_self, abs_zero] at h1
    have h2 : Tendsto (fun x : ℝ => |signedCoord fast fold x|) (𝓝 fold) (𝓝 |signedCoord fast fold fold|) :=
      hζ_sm.self.continuousAt.abs.tendsto
    rw [signedCoord_fold, abs_zero] at h2
    exact (h1.eventually (Iio_mem_nhds hdDrop_pos)).and (h2.eventually (Iio_mem_nhds hrzF_pos))
  obtain ⟨rx2, hrx2, hrx2_sub⟩ := Metric.eventually_nhds_iff.mp hrx2_ev
  let rxF := min rx (rx2 / 2)
  have hrxF_pos : 0 < rxF := lt_min hrx_pos (half_pos hrx2)
  have hrzF2_ev : ∀ᶠ z in 𝓝 (0 : ℝ), |xInv z - fold| < rxF := by
    have ht : Tendsto (fun z : ℝ => |xInv z - fold|) (𝓝 0) (𝓝 |xInv 0 - fold|) :=
      ((hxInv_sm.continuous.sub (continuous_const (y := fold))).abs).tendsto 0
    rw [hxInv_eq_on 0 (by simpa using hrz'_pos.le), hinv0, sub_self, abs_zero] at ht
    exact ht.eventually (Iio_mem_nhds hrxF_pos)
  obtain ⟨rz2, hrz2, hrz2_sub⟩ := Metric.eventually_nhds_iff.mp hrzF2_ev
  let rzFinal := min rzF (rz2 / 2)
  let dMaxFinal := min dDrop (rzFinal ^ 2 / 4)
  have hrzFinal_pos : 0 < rzFinal := lt_min hrzF_pos (half_pos hrz2)
  have hdMaxFinal_pos : 0 < dMaxFinal := lt_min hdDrop_pos (by positivity)
  have hdrop_rxF (x : ℝ) (hx : |x - fold| ≤ rxF) : |height - fast x| ≤ dDrop :=
    (hrx2_sub (by rw [Real.dist_eq]; have := min_le_right rx (rx2 / 2); linarith)).1.le
  exact ⟨{
    rx := rxF
    rz := rzFinal
    dMax := dMaxFinal
    dDrop := dDrop
    aMax := aMax
    rx_pos := hrxF_pos
    rz_pos := hrzFinal_pos
    dMax_pos := hdMaxFinal_pos
    dMax_le_dDrop := min_le_left _ _
    aMax_pos := haMax_pos
    dMax_lt_half := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt hd0_h)
    dMax_le_rz := Real.sqrt_le_iff.mpr ⟨hrzFinal_pos.le, by
      have := min_le_right dDrop (rzFinal ^ 2 / 4); linarith⟩
    aMax_le := min_le_left _ _
    xInv := xInv
    xInv_smooth := hxInv_sm
    xInv_zero := by rw [hxInv_eq_on 0 (by simpa using hrz'_pos.le), hinv0]
    xInv_deriv_zero := by rw [hxInv_eq_nhds.deriv_eq, hinv_d.deriv]
    signed_xInv := fun z hz => by
      have hz' : |z| ≤ rz' := hz.trans ((min_le_left _ _).trans (by linarith [hrzF_pos, show rzF = rz' / 2 from rfl]))
      rw [hxInv_eq_on z hz']
      exact (hr0_sub (hrz'_r0 z (by linarith [hrz'_pos]))).2.1
    xInv_signed := fun x hx => by
      have hx0 := hrx_ok x (hx.trans (min_le_left _ _))
      have hz_abs : |signedCoord fast fold x| ≤ rzF :=
        (hrx2_sub (by rw [Real.dist_eq]; have := min_le_right rx (rx2 / 2); linarith [hrx2])).2.le
      rw [hxInv_eq_on _ (by linarith [hrzF_pos, show rzF = rz' / 2 from rfl])]
      exact hx0.2.1
    xInv_range := fun z hz => (hrz2_sub (by
      rw [Real.dist_eq, sub_zero]
      have := min_le_right rzF (rz2 / 2); linarith)).le
    xInv_mid := fun D hD => hxInv_mid_all D ⟨hD.1, hD.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    xInv_left := fun D hD => hxInv_left_all D ⟨hD.1, hD.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    phi_in_band := fun x hx => (hrx_ok x (hx.trans (min_le_left _ _))).2.2.1
    slow_in_band := fun x hx => (hrx_ok x (hx.trans (min_le_left _ _))).2.2.2.1
    A0 := A0
    C0 := C0
    C0Red := C0Red
    A0_cd := hA0_cd
    C0_cd := hC0_cd
    C0Red_cd := hC0Red_cd
    A0_zero := hA0_zero
    C0_eq := hC0_eq
    C0Red_zero := hC0Red_zero
    E1 := E1
    E2 := E2
    E1_cd := hE1_cd
    E2_cd := hE2_cd
    E1_zero := hE1_zero
    E2_zero := hE2_zero
    E1_eval := fun D hD => by dsimp only [E1, f1]; rw [evenLift_nonneg K f1 hD.1]
    E2_eval := fun D hD => by dsimp only [E2, f2]; rw [evenLift_nonneg K f2 hD.1]
    A_a := A_a
    C_a := C_a
    A_a_cd := hAa_cd
    C_a_cd := hCa_cd
    A_a_zero := fun D hD => by
      change A0 (clD D) / D1a (D, 0) - 2 * clA 0 * clD D * C0 (clD D) ^ 2 / (D1a (D, 0) * J0a (D, 0)) = A0 D
      simp only [D1a, J0a, hclD_eq D hD, hclA_eq 0 (by simpa using haMax_pos.le)]
      ring
    C_a_zero := fun D hD => by
      change C0 (clD D) / J0a (D, 0) = C0 D
      simp only [J0a, D1a, hclD_eq D hD, hclA_eq 0 (by simpa using haMax_pos.le)]
      ring
    denom_pos := fun D a hD ha => by
      have hDa : |D| ≤ 2 * dDrop := by linarith [abs_nonneg D]
      have haa : |a| ≤ 2 * aMax := by linarith [abs_nonneg a]
      exact ⟨(hden_box D a hDa haa).1.le, (hden_box D a hDa haa).2.le⟩
    A_a_formula := fun D a hD ha => by
      change A0 (clD D) / D1a (D, a) - 2 * clA a * clD D * C0 (clD D) ^ 2 / (D1a (D, a) * J0a (D, a)) = _
      simp only [D1a, J0a, hclD_eq D hD, hclA_eq a ha]
    C_a_formula := fun D a hD ha => by
      change C0 (clD D) / J0a (D, a) = _
      simp only [J0a, D1a, hclD_eq D hD, hclA_eq a ha]
    density_split := fun x a hx ha => by
      have hD_abs := hdrop_rxF x hx
      have hx0 := hrx_ok x (hx.trans (min_le_left _ _))
      have hz_abs : |signedCoord fast fold x| ≤ rzF :=
        (hrx2_sub (by rw [Real.dist_eq]; have := min_le_right rx (rx2 / 2); linarith [hrx2])).2.le
      have hphi_pos : 0 < phi fast fold (x - fold) := foldBand_pos hx0.2.2.1
      have hsq_z : signedCoord fast fold x ^ 2 = 2 * (height - fast x) := by
        have := signedCoord_sq_div_two shape hphi_pos.le; linarith
      have hD_nn : 0 ≤ height - fast x := by nlinarith [sq_nonneg (signedCoord fast fold x)]
      have hsq : √(2 * (height - fast x)) = |signedCoord fast fold x| := by
        rw [← hsq_z, Real.sqrt_sq_eq_abs]
      have hA0_val : A0 (height - fast x) = eA (signedCoord fast fold x) := by
        dsimp only [A0]; rw [evenLift_nonneg K eA hD_nn, hsq]
        rcases le_or_gt 0 (signedCoord fast fold x) with hz | hz
        · rw [abs_of_nonneg hz]
        · rw [abs_of_neg hz, heA_ev]
      have hC0_val : signedCoord fast fold x * C0 (height - fast x) = gOdd (signedCoord fast fold x) := by
        dsimp only [C0]; rw [evenLift_nonneg K eC hD_nn, hsq]
        have hC_ev : eC |signedCoord fast fold x| = eC (signedCoord fast fold x) := by
          rcases le_or_gt 0 (signedCoord fast fold x) with hz | hz
          · rw [abs_of_nonneg hz]
          · rw [abs_of_neg hz, heC_ev]
        rw [hC_ev]
        have hs := sub_smul_dslope gOdd 0 (signedCoord fast fold x)
        simp only [hgOdd_zero, sub_zero, smul_eq_mul] at hs
        exact hs
      have hg_eq : density slow 0 x = A0 (height - fast x) + signedCoord fast fold x * C0 (height - fast x) := by
        rw [hA0_val, hC0_val]; dsimp only [eA, gOdd]
        have hxinv := hx0.2.1
        rw [← hxInv_eq_on _ (by linarith [hrzF_pos, show rzF = rz' / 2 from rfl])] at hxinv
        have hgs := hgSafe_eq (signedCoord fast fold x) hz_abs
        rw [hxinv] at hgs
        rw [← hgs]; ring
      have h1_pos := (hden_box (height - fast x) a (by linarith [abs_nonneg (height - fast x)])
        (by linarith [abs_nonneg a])).1
      have h2_pos := (hden_box (height - fast x) a (by linarith [abs_nonneg (height - fast x)])
        (by linarith [abs_nonneg a])).2
      have hbase_pos : 0 < -slow x := foldBand_pos hx0.2.2.2.1
      have hden_a_pos : 0 < a + (-slow x) := by
        have := (abs_le.mp (ha.trans (min_le_left _ _))).1
        linarith [hx0.2.2.2.1.1]
      have hg0_eq : (-slow x)⁻¹ = A0 (height - fast x) + signedCoord fast fold x * C0 (height - fast x) := by
        simpa [density, zero_sub] using hg_eq
      set A := A0 (height - fast x)
      set C := C0 (height - fast x)
      set ζ := signedCoord fast fold x
      set D := height - fast x
      have hrat : (1 + a * A + a * ζ * C) * (1 + a * A - a * ζ * C) = (1 + a * A) ^ 2 - 2 * a ^ 2 * D * C ^ 2 := by
        linear_combination -a ^ 2 * C ^ 2 * hsq_z
      have hpos1 : 1 + a * A + a * ζ * C ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hrat; linarith
      have hg_mul := congrArg ((-slow x) * ·) hg0_eq
      rw [mul_inv_cancel₀ hbase_pos.ne'] at hg_mul
      have hstep : (a + -slow x)⁻¹ = (A + ζ * C) / (1 + a * A + a * ζ * C) := by
        field_simp; linear_combination hg_mul
      have hAa_val : A_a D a = A / (1 + a * A) -
          2 * a * D * C ^ 2 / ((1 + a * A) * ((1 + a * A) ^ 2 - 2 * a ^ 2 * D * C ^ 2)) := by
        change A0 (clD D) / D1a (D, a) - 2 * clA a * clD D * C0 (clD D) ^ 2 / (D1a (D, a) * J0a (D, a)) = _
        simp only [D1a, J0a, hclD_eq D hD_abs, hclA_eq a ha, A, C, D]
      have hCa_val : C_a D a = C / ((1 + a * A) ^ 2 - 2 * a ^ 2 * D * C ^ 2) := by
        change C0 (clD D) / J0a (D, a) = _
        simp only [J0a, D1a, hclD_eq D hD_abs, hclA_eq a ha, A, C, D]
      change density slow a x = A_a D a + ζ * C_a D a
      rw [hAa_val, hCa_val, density, show a - slow x = a + -slow x by ring, hstep]
      have h1ne : 1 + a * A ≠ 0 := by linarith
      have h2ne : (1 + a * A) ^ 2 - 2 * a ^ 2 * D * C ^ 2 ≠ 0 := by linarith
      have h3ne : 1 + a * A - a * ζ * C ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hrat; linarith
      have h2D : 2 * D = ζ ^ 2 := hsq_z.symm
      rw [show 2 * a * D * C ^ 2 = a * ζ ^ 2 * C ^ 2 by rw [show 2 * a * D = a * (2 * D) by ring, h2D],
        show 2 * a ^ 2 * D * C ^ 2 = a ^ 2 * ζ ^ 2 * C ^ 2 by rw [show 2 * a ^ 2 * D = a ^ 2 * (2 * D) by ring, h2D]]
      have hfac : (1 + a * A) ^ 2 - a ^ 2 * ζ ^ 2 * C ^ 2 =
          (1 + a * A + a * ζ * C) * (1 + a * A - a * ζ * C) := by ring
      rw [hfac]
      set p := 1 + a * A
      set q := 1 + a * A + a * ζ * C
      set r := 1 + a * A - a * ζ * C
      have hp : p ≠ 0 := h1ne
      have hq : q ≠ 0 := hpos1
      have hr : r ≠ 0 := h3ne
      field_simp [hp, hq, hr]
      dsimp only [p, q, r]
      ring
    drop_bound := hdrop_rxF
  }⟩

end FoldSplit

end LongestPeriod.Passage

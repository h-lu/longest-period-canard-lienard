module

public import Canard.DirDeriv
public import Canard.InwardKernel
public import Canard.ScalarRead
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LongestPeriod.Higher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dirDeriv_time_smooth {u : E × ℝ → ℝ} {p : E} {t : ℝ} {vs : List E}
    (hu : SmoothAt u (p, t)) :
    SmoothAt (fun qt : E × ℝ => dirDeriv vs (fun q => u (q, qt.2)) qt.1) (p, t) := by
  induction vs with
  | nil => simpa [dirDeriv] using hu
  | cons v vs ih =>
    have heq : (fun qt : E × ℝ => dirDeriv (v :: vs) (fun q => u (q, qt.2)) qt.1) =ᶠ[𝓝 (p, t)]
        fun qt => fderiv ℝ (fun qt' : E × ℝ => dirDeriv vs (fun q => u (q, qt'.2)) qt'.1) qt (v, 0) :=
      ih.mono fun _ hqt => fderiv_fst_eq hqt
    exact (ih.fderiv_apply (v, 0)).congr heq.symm

theorem dirDeriv_hasDerivAt_time {u : E × ℝ → ℝ} {rhs : E × ℝ → ℝ} {p : E} {t : ℝ} {vs : List E}
    (hu : SmoothAt u (p, t))
    (hode : ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (rhs (q, t)) t) :
    HasDerivAt (fun τ => dirDeriv vs (fun q => u (q, τ)) p)
      (dirDeriv vs (fun q => rhs (q, t)) p) t := by
  induction vs generalizing p with
  | nil => exact hode.self_of_nhds
  | cons v vs ih =>
    have hH := dirDeriv_time_smooth (vs := vs) hu
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun qt : E × ℝ =>
        dirDeriv vs (fun q => u (q, qt.2)) qt.1)) (p, t) :=
      (hH.self.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun τ : ℝ => (p, τ)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id' t)
    have hderiv_step : HasDerivAt (fun τ => fderiv ℝ (fun qt : E × ℝ =>
        dirDeriv vs (fun q => u (q, qt.2)) qt.1) (p, τ) (v, 0))
        ((fderiv ℝ (fderiv ℝ (fun qt : E × ℝ =>
          dirDeriv vs (fun q => u (q, qt.2)) qt.1)) (p, t) (0, 1)) (v, 0)) t := by
      have h := (hd.hasFDerivAt.comp_hasDerivAt t hc).clm_apply
        (hasDerivAt_const t ((v, (0 : ℝ)) : E × ℝ))
      simpa only [Function.comp_def, map_zero, add_zero] using h
    have heq_t : (fun τ => dirDeriv (v :: vs) (fun q => u (q, τ)) p) =ᶠ[𝓝 t]
        fun τ => fderiv ℝ (fun qt : E × ℝ => dirDeriv vs (fun q => u (q, qt.2)) qt.1) (p, τ) (v, 0) :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hH.eventually).mono
        fun _ hτ => fderiv_fst_eq hτ.self
    have heq_p : (fun q => dirDeriv vs (fun q' => rhs (q', t)) q) =ᶠ[𝓝 p]
        fun q => fderiv ℝ (fun qt : E × ℝ => dirDeriv vs (fun q' => u (q', qt.2)) qt.1) (q, t) (0, 1) := by
      have hp_near : ∀ᶠ q in 𝓝 p, SmoothAt u (q, t) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hu.eventually
      filter_upwards [hp_near, hode.eventually_nhds] with q hqu hqode
      have h1 := ih hqu hqode
      have h2 := deriv_snd_eq (dirDeriv_time_smooth (vs := vs) hqu).self
      exact h1.deriv.symm.trans h2
    have hval : (fderiv ℝ (fderiv ℝ (fun qt : E × ℝ =>
          dirDeriv vs (fun q => u (q, qt.2)) qt.1)) (p, t) (0, 1)) (v, 0) =
        dirDeriv (v :: vs) (fun q => rhs (q, t)) p := by
      rw [hH.self.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (0, 1) (v, 0)]
      have hc1 : HasFDerivAt (fun x : E => (x, t)) ((ContinuousLinearMap.id ℝ E).prod 0) p :=
        (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
      have hf := ((hd.hasFDerivAt.comp p hc1).clm_apply
        (hasFDerivAt_const ((0 : E), (1 : ℝ)) p)).fderiv
      have heval : fderiv ℝ (fun q => fderiv ℝ (fun qt : E × ℝ =>
            dirDeriv vs (fun q' => u (q', qt.2)) qt.1) (q, t) (0, 1)) p v =
          (fderiv ℝ (fderiv ℝ (fun qt : E × ℝ =>
            dirDeriv vs (fun q' => u (q', qt.2)) qt.1)) (p, t) (v, 0)) (0, 1) := by
        change fderiv ℝ (fun y => ((fderiv ℝ (fun qt : E × ℝ =>
            dirDeriv vs (fun q' => u (q', qt.2)) qt.1) ∘ fun x => (x, t)) y) (0, 1)) p v = _
        rw [hf]; simp
      rw [← heval]
      change _ = fderiv ℝ (dirDeriv vs (fun q' => rhs (q', t))) p v
      rw [heq_p.fderiv_eq]
    exact (hderiv_step.congr_of_eventuallyEq heq_t).congr_deriv hval

omit [NormedSpace ℝ E] in
theorem tube_ball {P : E × ℝ → Prop} {p : E} {a b : ℝ}
    (hopen : IsOpen {qt : E × ℝ | P qt}) (hmem : ∀ t ∈ uIcc a b, P (p, t)) :
    ∃ r > 0, ∀ q ∈ ball p r, ∀ t ∈ uIcc a b, P (q, t) := by
  have hsub : {p} ×ˢ uIcc a b ⊆ {qt : E × ℝ | P qt} := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩; obtain rfl : q = p := hq; exact hmem t ht
  obtain ⟨U, V, hUo, _, hpU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc hopen hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p (hpU (mem_singleton p))
  exact ⟨r, hr, fun q hq t ht => hUV ⟨hball hq, hKV ht⟩⟩

theorem dirDeriv_integral_step {f : E × ℝ → ℝ} {p : E} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, SmoothAt f (p, t)) :
    HasFDerivAt (fun q => ∫ t in a..b, f (q, t))
      (∫ t in a..b, fderiv ℝ (fun q => f (q, t)) p) p := by
  have hopen : IsOpen {qt : E × ℝ | SmoothAt f qt} :=
    isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
  obtain ⟨r, hr, htube⟩ := tube_ball hopen hf
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun q t => f (q, t)) (ball p r ×ˢ uIcc a b) :=
    fun qt hqt => ((htube qt.1 hqt.1 qt.2 hqt.2).self.of_le (by simp)).contDiffWithinAt
  exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (ball_mem_nhds p hr) hcd

theorem dirDeriv_integral {f : E × ℝ → ℝ} {p : E} {a b : ℝ} {vs : List E}
    (hf : ∀ t ∈ uIcc a b, SmoothAt f (p, t)) :
    dirDeriv vs (fun q => ∫ t in a..b, f (q, t)) p =
      ∫ t in a..b, dirDeriv vs (fun q => f (q, t)) p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have hopen : IsOpen {qt : E × ℝ | SmoothAt f qt} :=
      isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
    obtain ⟨r, hr, htube⟩ := tube_ball hopen hf
    have heq : dirDeriv vs (fun q => ∫ t in a..b, f (q, t)) =ᶠ[𝓝 p]
        fun q => ∫ t in a..b, dirDeriv vs (fun q' => f (q', t)) q :=
      (eventually_mem_set.mpr (ball_mem_nhds p hr)).mono fun q hq => ih (fun t ht => htube q hq t ht)
    change fderiv ℝ (dirDeriv vs (fun q => ∫ t in a..b, f (q, t))) p v = _
    rw [heq.fderiv_eq]
    have hstep := dirDeriv_integral_step (f := fun qt : E × ℝ => dirDeriv vs (fun q => f (q, qt.2)) qt.1)
      (p := p) (a := a) (b := b) (fun t ht => dirDeriv_time_smooth (hf t ht))
    rw [hstep.fderiv]
    have hcont : ContinuousOn (fun t => fderiv ℝ (fun q => dirDeriv vs (fun q' => f (q', t)) q) p) (uIcc a b) := by
      have hds (t : ℝ) (ht : t ∈ uIcc a b) : SmoothAt (fun qt : E × ℝ => dirDeriv vs (fun q => f (q, qt.2)) qt.1) (p, t) :=
        dirDeriv_time_smooth (hf t ht)
      let incl : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
      have h1 : ContinuousOn (fun t => fderiv ℝ (fun qt : E × ℝ => dirDeriv vs (fun q => f (q, qt.2)) qt.1) (p, t)) (uIcc a b) :=
        fun t ht => ((hds t ht).self.fderiv_right (m := 1) (by simp)).continuousAt.comp_continuousWithinAt
          (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
      have heq' : EqOn (fun t => fderiv ℝ (fun q => dirDeriv vs (fun q' => f (q', t)) q) p)
          (fun t => (fderiv ℝ (fun qt : E × ℝ => dirDeriv vs (fun q => f (q, qt.2)) qt.1) (p, t)).comp incl) (uIcc a b) := by
        intro t ht
        have hc := (hds t ht).self
        have hcf : HasFDerivAt (fun x : E => (x, t)) incl p :=
          (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
        exact ((hc.differentiableAt (by simp)).hasFDerivAt.comp p hcf).fderiv
      exact (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip incl).continuous.comp_continuousOn h1).congr heq'
    exact ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hcont.intervalIntegrable).symm

theorem integral_smooth {f : E × ℝ → ℝ} {p : E} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, SmoothAt f (p, t)) :
    SmoothAt (fun q => ∫ t in a..b, f (q, t)) p := by
  have hopen : IsOpen {qt : E × ℝ | SmoothAt f qt} :=
    isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
  obtain ⟨r, hr, htube⟩ := tube_ball hopen hf
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun q t => f (q, t)) (ball p r ×ˢ uIcc a b) :=
    fun qt hqt => ((htube qt.1 hqt.1 qt.2 hqt.2).self.of_le (by simp)).contDiffWithinAt
  have hres : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∫ t in a..b, f (q, t)) (ball p r) :=
    hcd.parametric_intervalIntegral isOpen_ball
  exact (eventually_mem_set.mpr (ball_mem_nhds p hr)).mono fun q hq =>
    (hres.contDiffAt (isOpen_ball.mem_nhds hq)).of_le (by simp)

theorem forward_recover {path rate source : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (regular : ContinuousOn rate (Icc a b)) (forcing : ContinuousOn source (Icc a b))
    (ode : ∀ t ∈ Icc a b, HasDerivAt path (rate t * path t + source t) t) :
    path b = Real.exp (∫ τ in a..b, rate τ) * path a +
      ∫ τ in a..b, Real.exp (∫ σ in τ..b, rate σ) * source τ := by
  have hm : MapsTo (fun s => a + b - s) (Icc a b) (Icc a b) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev := Inward.recover (path := fun s => path (a + b - s))
    (rate := fun s => -rate (a + b - s)) (source := fun s => -source (a + b - s))
    order (regular.comp (by fun_prop) hm).neg (forcing.comp (by fun_prop) hm).neg
    (fun s hs => by
      have hd : HasDerivAt (fun x => a + b - x) (-1) s := (hasDerivAt_id' s).const_sub (a + b)
      exact ((ode _ (hm hs)).comp s hd).congr_deriv (by ring))
  simp only [add_sub_cancel_left, add_sub_cancel_right] at hrev
  have hk_end : Inward.kernel (fun s => -rate (a + b - s)) a b = Real.exp (∫ τ in a..b, rate τ) := by
    simp only [Inward.kernel, intervalIntegral.integral_neg, neg_neg]
    congr 1
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_left rate (a + b) (a := a) (b := b)
  have hk_pt (s : ℝ) : Inward.kernel (fun x => -rate (a + b - x)) a s =
      Real.exp (∫ σ in (a + b - s)..b, rate σ) := by
    simp only [Inward.kernel, intervalIntegral.integral_neg, neg_neg]
    congr 1
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_left rate (a + b) (a := a) (b := s)
  rw [hk_end] at hrev
  have hint_eq : (∫ s in a..b, Inward.kernel (fun x => -rate (a + b - x)) a s * -source (a + b - s)) =
      -(∫ τ in a..b, Real.exp (∫ σ in τ..b, rate σ) * source τ) := by
    simp_rw [hk_pt, mul_neg, intervalIntegral.integral_neg]
    congr 1
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_left (fun τ => Real.exp (∫ σ in τ..b, rate σ) * source τ)
        (a + b) (a := a) (b := b)
  rw [hint_eq, sub_neg_eq_add] at hrev
  exact hrev

theorem forward_bound {path rate source : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (regular : ContinuousOn rate (Icc a b)) (forcing : ContinuousOn source (Icc a b))
    (ode : ∀ t ∈ Icc a b, HasDerivAt path (rate t * path t + source t) t) :
    |path b| ≤ Real.exp (∫ τ in a..b, rate τ) * |path a| +
      ∫ τ in a..b, Real.exp (∫ σ in τ..b, rate σ) * |source τ| := by
  rw [forward_recover order regular forcing ode]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  · have hcont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..b, rate σ) * |source τ|) (Icc a b) := by
      have hint : IntegrableOn rate (uIcc a b) volume := by
        rw [uIcc_of_le order]; exact regular.integrableOn_compact isCompact_Icc
      have hP : ContinuousOn (fun τ => ∫ σ in τ..b, rate σ) (Icc a b) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint
        rw [uIcc_of_le order] at hprim
        have hsub : ∀ τ ∈ Icc a b, (∫ σ in τ..b, rate σ) = (∫ σ in a..b, rate σ) - ∫ σ in a..τ, rate σ := by
          intro τ hτ
          have h1 := hint.mono_set (s := uIcc a τ) (by rw [uIcc_of_le hτ.1, uIcc_of_le order]; exact Icc_subset_Icc_right hτ.2)
          have h2 := hint.mono_set (s := uIcc τ b) (by rw [uIcc_of_le hτ.2, uIcc_of_le order]; exact Icc_subset_Icc_left hτ.1)
          linarith [intervalIntegral.integral_add_adjacent_intervals h1.intervalIntegrable h2.intervalIntegrable]
        exact (continuousOn_const.sub hprim).congr hsub
      exact (Real.continuous_exp.comp_continuousOn hP).mul forcing.abs
    refine (intervalIntegral.abs_integral_le_integral_abs order).trans ?_
    exact intervalIntegral.integral_mono_on order
      (hcont.congr (fun τ _ => by simp [abs_mul, abs_of_pos (Real.exp_pos _)]) |>.intervalIntegrable_of_Icc order)
      (hcont.intervalIntegrable_of_Icc order)
      (fun τ _ => by simp [abs_mul, abs_of_pos (Real.exp_pos _)])

theorem backward_bound {path rate source : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (regular : ContinuousOn rate (Icc a b)) (forcing : ContinuousOn source (Icc a b))
    (ode : ∀ t ∈ Icc a b, HasDerivAt path (rate t * path t + source t) t) :
    |path a| ≤ Inward.kernel rate a b * |path b| +
      ∫ τ in a..b, Inward.kernel rate a τ * |source τ| := by
  rw [Inward.recover order regular forcing ode]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Inward.kernel_pos rate a b)]
  · have hcont : ContinuousOn (fun τ => Inward.kernel rate a τ * |source τ|) (Icc a b) :=
      (Inward.kernel_continuous order regular).mul forcing.abs
    refine (intervalIntegral.abs_integral_le_integral_abs order).trans ?_
    exact intervalIntegral.integral_mono_on order
      (hcont.congr (fun τ _ => by simp [abs_mul, abs_of_pos (Inward.kernel_pos rate a τ)]) |>.intervalIntegrable_of_Icc order)
      (hcont.intervalIntegrable_of_Icc order)
      (fun τ _ => by simp [abs_mul, abs_of_pos (Inward.kernel_pos rate a τ)])

theorem dirDeriv_ode_forward_bound {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b : ℝ} {vs : List E} (order : a ≤ b) (_hne : vs ≠ [])
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t) :
    let r := fun t => deriv (fun w => G ((p, t), w)) (u (p, t))
    let f := fun t => lowerComp (fun qz : E × ℝ => G ((qz.1, t), qz.2)) vs (fun q => u (q, t)) p
    |dirDeriv vs (fun q => u (q, b)) p| ≤
      Real.exp (∫ τ in a..b, r τ) * |dirDeriv vs (fun q => u (q, a)) p| +
      ∫ τ in a..b, Real.exp (∫ σ in τ..b, r σ) * |f τ| := by
  intro r f
  have hr_cont : ContinuousOn r (Icc a b) := by
    intro t ht
    have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG t ht)
    have hcomp : ContinuousAt (fun τ : ℝ => evalPartial G [] 1 (p, τ) (u (p, τ))) t :=
      hs.self.continuousAt.comp (f := fun τ : ℝ => ((p, τ), u (p, τ)))
        ((continuousAt_const.prodMk continuousAt_id).prodMk
          ((hu t ht).self.continuousAt.comp (f := fun τ : ℝ => (p, τ))
            (continuousAt_const.prodMk continuousAt_id)))
    exact (show (fun τ => evalPartial G [] 1 (p, τ) (u (p, τ))) = r by
      funext τ; simp [evalPartial, dirDeriv, iteratedDeriv_one, r]) ▸ hcomp.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc a b) := by
    intro t ht
    have hpath : ContinuousAt (fun τ : ℝ => (p, τ)) t := continuousAt_const.prodMk continuousAt_id
    have h1 : ContinuousAt (fun τ => dirDeriv vs (fun q => G ((q, τ), u (q, τ))) p) t :=
      (dirDeriv_time_smooth (vs := vs)
        (SmoothAt.comp (g := G) (f := fun qt : E × ℝ => (qt, u qt)) (hG t ht)
          ((SmoothAt.of_contDiff contDiff_id).prodMk (hu t ht)))).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath
    have h2 : ContinuousAt (fun τ => r τ * dirDeriv vs (fun q => u (q, τ)) p) t := by
      have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG t ht)
      have hrt : ContinuousAt r t := by
        have := hs.self.continuousAt.comp (f := fun τ : ℝ => ((p, τ), u (p, τ)))
          (hpath.prodMk ((hu t ht).self.continuousAt.comp (f := fun τ : ℝ => (p, τ)) hpath))
        simpa [evalPartial, dirDeriv, iteratedDeriv_one, Function.comp_def, r] using this
      exact hrt.mul ((dirDeriv_time_smooth (vs := vs) (hu t ht)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath)
    exact (h1.sub h2).continuousWithinAt
  exact forward_bound order hr_cont hf_cont (fun t ht =>
    (dirDeriv_hasDerivAt_time (vs := vs) (rhs := fun qt => G (qt, u qt)) (hu t ht) (hode t ht)).congr_deriv
      (by simp [f, r, lowerComp]))

theorem dirDeriv_ode_backward_bound {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b : ℝ} {vs : List E} (order : a ≤ b) (_hne : vs ≠ [])
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t) :
    let r := fun t => deriv (fun w => G ((p, t), w)) (u (p, t))
    let f := fun t => lowerComp (fun qz : E × ℝ => G ((qz.1, t), qz.2)) vs (fun q => u (q, t)) p
    |dirDeriv vs (fun q => u (q, a)) p| ≤
      Inward.kernel r a b * |dirDeriv vs (fun q => u (q, b)) p| +
      ∫ τ in a..b, Inward.kernel r a τ * |f τ| := by
  intro r f
  have hr_cont : ContinuousOn r (Icc a b) := by
    intro t ht
    have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG t ht)
    have hcomp : ContinuousAt (fun τ : ℝ => evalPartial G [] 1 (p, τ) (u (p, τ))) t :=
      hs.self.continuousAt.comp (f := fun τ : ℝ => ((p, τ), u (p, τ)))
        ((continuousAt_const.prodMk continuousAt_id).prodMk
          ((hu t ht).self.continuousAt.comp (f := fun τ : ℝ => (p, τ))
            (continuousAt_const.prodMk continuousAt_id)))
    exact (show (fun τ => evalPartial G [] 1 (p, τ) (u (p, τ))) = r by
      funext τ; simp [evalPartial, dirDeriv, iteratedDeriv_one, r]) ▸ hcomp.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc a b) := by
    intro t ht
    have hpath : ContinuousAt (fun τ : ℝ => (p, τ)) t := continuousAt_const.prodMk continuousAt_id
    have h1 : ContinuousAt (fun τ => dirDeriv vs (fun q => G ((q, τ), u (q, τ))) p) t :=
      (dirDeriv_time_smooth (vs := vs)
        (SmoothAt.comp (g := G) (f := fun qt : E × ℝ => (qt, u qt)) (hG t ht)
          ((SmoothAt.of_contDiff contDiff_id).prodMk (hu t ht)))).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath
    have h2 : ContinuousAt (fun τ => r τ * dirDeriv vs (fun q => u (q, τ)) p) t := by
      have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG t ht)
      have hrt : ContinuousAt r t := by
        have := hs.self.continuousAt.comp (f := fun τ : ℝ => ((p, τ), u (p, τ)))
          (hpath.prodMk ((hu t ht).self.continuousAt.comp (f := fun τ : ℝ => (p, τ)) hpath))
        simpa [evalPartial, dirDeriv, iteratedDeriv_one, Function.comp_def, r] using this
      exact hrt.mul ((dirDeriv_time_smooth (vs := vs) (hu t ht)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) hpath)
    exact (h1.sub h2).continuousWithinAt
  exact backward_bound order hr_cont hf_cont (fun t ht =>
    (dirDeriv_hasDerivAt_time (vs := vs) (rhs := fun qt => G (qt, u qt)) (hu t ht) (hode t ht)).congr_deriv
      (by simp [f, r, lowerComp]))

theorem exp_integral_le_inv_rate {a t rate : ℝ} (hr : 0 < rate) (_hat : a ≤ t) :
    (∫ τ in a..t, Real.exp (-(rate * (t - τ)))) ≤ 1 / rate := by
  have hd (τ : ℝ) : HasDerivAt (fun s => Real.exp (-(rate * (t - s))) / rate)
      (Real.exp (-(rate * (t - τ)))) τ := by
    have h1 := (((hasDerivAt_id' τ).const_sub t).const_mul (-rate)).exp.div_const rate
    refine (h1.congr_of_eventuallyEq (.of_forall fun s => by simp [neg_mul])).congr_deriv ?_
    simp only [neg_mul]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
    ((by fun_prop : Continuous fun τ => Real.exp (-(rate * (t - τ)))).intervalIntegrable a t)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  have hpos : 0 ≤ Real.exp (-(rate * (t - a))) / rate := by positivity
  linarith

theorem exp_damped_integral_le {a t rate : ℝ} {k : ℕ} (hr : 0 < rate) (hat : a ≤ t) :
    (∫ τ in a..t, Real.exp (-(rate * (t - τ))) *
      ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a))))) ≤
      (1 / rate) * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) := by
  have hle (τ : ℝ) (hτ : τ ∈ Icc a t) :
      Real.exp (-(rate * (t - τ))) * ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a)))) ≤
      Real.exp (-(rate * (t - a))) * (1 + rate * (t - a)) ^ k := by
    have hexp : Real.exp (-(rate * (t - τ))) * Real.exp (-(rate * (τ - a))) =
        Real.exp (-(rate * (t - a))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbase : (1 + rate * (τ - a)) ^ k ≤ (1 + rate * (t - a)) ^ k :=
      pow_le_pow_left₀ (by nlinarith [hτ.1]) (by nlinarith [hτ.2]) k
    calc Real.exp (-(rate * (t - τ))) * ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a))))
        = (Real.exp (-(rate * (t - τ))) * Real.exp (-(rate * (τ - a)))) * (1 + rate * (τ - a)) ^ k := by ring
      _ = Real.exp (-(rate * (t - a))) * (1 + rate * (τ - a)) ^ k := by rw [hexp]
      _ ≤ Real.exp (-(rate * (t - a))) * (1 + rate * (t - a)) ^ k :=
          mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
  have hcont : Continuous (fun τ : ℝ => Real.exp (-(rate * (t - τ))) *
      ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a))))) := by fun_prop
  have hint := intervalIntegral.integral_mono_on hat (hcont.intervalIntegrable a t)
    (intervalIntegrable_const (μ := volume)) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  refine hint.trans ?_
  have hstep : t - a ≤ (1 / rate) * (1 + rate * (t - a)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr]
    linarith
  calc (t - a) * (Real.exp (-(rate * (t - a))) * (1 + rate * (t - a)) ^ k)
      ≤ ((1 / rate) * (1 + rate * (t - a))) * (Real.exp (-(rate * (t - a))) * (1 + rate * (t - a)) ^ k) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = (1 / rate) * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) := by
        rw [pow_succ]; ring

theorem rate_integral_le {r : ℝ → ℝ} {s t rate : ℝ} (hst : s ≤ t)
    (hr_cont : ContinuousOn r (Icc s t)) (hcontract : ∀ τ ∈ Icc s t, r τ ≤ -rate) :
    Real.exp (∫ τ in s..t, r τ) ≤ Real.exp (-(rate * (t - s))) := by
  refine Real.exp_le_exp.mpr ?_
  have hint := intervalIntegral.integral_mono_on hst (hr_cont.intervalIntegrable_of_Icc hst)
    (intervalIntegrable_const (μ := volume)) hcontract
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, neg_mul] using hint

def contractConst (M I₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (contractConst M I₀ k)
      (I₀ + (lowerCount (k + 1) : ℝ) * M * (1 + contractConst M I₀ k) ^ (k + 1))

theorem contractConst_nonneg {M I₀ : ℝ} (K : ℕ) : 0 ≤ contractConst M I₀ K := by
  induction K with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left ..)

theorem dirDeriv_contracting_bound_explicit {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b rate M I₀ : ℝ} {K : ℕ} (hr : 0 < rate) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hcontract : ∀ t ∈ Icc a b, deriv (fun w => G ((p, t), w)) (u (p, t)) ≤ -rate)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * rate * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ contractConst M I₀ K * prodNorm vs := by
  induction K with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht α β h1 h2 => hbG t ht α β h1 (Nat.le_succ_of_le h2))
      (fun vs h1 h2 => hbInit vs h1 (Nat.le_succ_of_le h2))
    have hCk : 0 ≤ contractConst M I₀ k := contractConst_nonneg k
    intro t ht vs h1 h2
    rcases lt_or_eq_of_le h2 with hlt | heq
    · exact (hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (prodNorm_nonneg vs))
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hode_b := dirDeriv_ode_forward_bound (vs := vs) ht.1 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      have hr_cont : ContinuousOn (fun τ => deriv (fun w => G ((p, τ), w)) (u (p, τ))) (Icc a t) := by
        intro τ hτ
        have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG τ (hsub hτ))
        have hcomp : ContinuousAt (fun σ : ℝ => evalPartial G [] 1 (p, σ) (u (p, σ))) τ :=
          hs.self.continuousAt.comp (f := fun σ : ℝ => ((p, σ), u (p, σ)))
            ((continuousAt_const.prodMk continuousAt_id).prodMk
              ((hu τ (hsub hτ)).self.continuousAt.comp (f := fun σ : ℝ => (p, σ))
                (continuousAt_const.prodMk continuousAt_id)))
        exact (show (fun σ => evalPartial G [] 1 (p, σ) (u (p, σ))) =
          fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ)) by
          funext σ; simp [evalPartial, dirDeriv, iteratedDeriv_one]) ▸ hcomp.continuousWithinAt
      have hK_end : Real.exp (∫ τ in a..t, deriv (fun w => G ((p, τ), w)) (u (p, τ))) ≤ 1 :=
        (rate_integral_le ht.1 hr_cont (fun τ hτ => hcontract τ (hsub hτ))).trans
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
      have hf_bound (τ : ℝ) (hτ : τ ∈ Icc a t) :
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤
          ((lowerCount (k + 1) : ℝ) * M * (1 + contractConst M I₀ k) ^ (k + 1) * prodNorm vs) * rate := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        have hlc := lowerComp_bound (M := M * rate) (Y := contractConst M I₀ k) hsmG hsmU hne
          (mul_nonneg hM hr.le) hCk
          (fun α β ha hb => hbG τ (hsub hτ) α β ha (heq ▸ hb))
          (fun us ha hb => hprev τ (hsub hτ) us ha (by omega))
        rw [heq] at hlc
        linarith only [hlc]
      have hf_cont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) (Icc a t) := by
        have hint_r : IntegrableOn (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) (uIcc a t) volume := by
          rw [uIcc_of_le ht.1]; exact hr_cont.integrableOn_compact isCompact_Icc
        have hP : ContinuousOn (fun τ => ∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) := by
          have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint_r
          rw [uIcc_of_le ht.1] at hprim
          have hconst : ContinuousOn (fun _ : ℝ => ∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) :=
            continuousOn_const
          exact (hconst.sub hprim).congr fun τ hτ => by
            have h1' := hint_r.mono_set (s := uIcc a τ) (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
            have h2' := hint_r.mono_set (s := uIcc τ t) (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
            change (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) = (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) - ∫ σ in a..τ, deriv (fun w => G ((p, σ), w)) (u (p, σ))
            linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
        have hf_c : ContinuousOn (fun τ => lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p) (Icc a t) := by
          intro τ hτ
          have hpath : ContinuousAt (fun σ : ℝ => (p, σ)) τ := continuousAt_const.prodMk continuousAt_id
          have hc1 := (dirDeriv_time_smooth (vs := vs)
            (SmoothAt.comp (g := G) (f := fun qt : E × ℝ => (qt, u qt)) (hG τ (hsub hτ))
              ((SmoothAt.of_contDiff contDiff_id).prodMk (hu τ (hsub hτ))))).self.continuousAt.comp
            (f := fun σ : ℝ => (p, σ)) hpath
          have hc2 := (hr_cont.continuousWithinAt hτ).mul
            ((dirDeriv_time_smooth (vs := vs) (hu τ (hsub hτ))).self.continuousAt.comp
              (f := fun σ : ℝ => (p, σ)) hpath).continuousWithinAt
          exact (hc1.continuousWithinAt.sub hc2)
        exact (Real.continuous_exp.comp_continuousOn hP).mul hf_c.abs
      set S := (lowerCount (k + 1) : ℝ) * M * (1 + contractConst M I₀ k) ^ (k + 1) * prodNorm vs
      have hS_nn : 0 ≤ S := by unfold S; have := prodNorm_nonneg vs; positivity
      have hint_le : (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤ S := by
        have hstep := intervalIntegral.integral_mono_on ht.1 (hf_cont.intervalIntegrable_of_Icc (μ := volume) ht.1)
          ((by fun_prop : Continuous fun τ => Real.exp (-(rate * (t - τ))) * (S * rate)).intervalIntegrable a t)
          (fun τ hτ => mul_le_mul (rate_integral_le hτ.2 (hr_cont.mono (Icc_subset_Icc_left hτ.1))
            (fun σ hσ => hcontract σ (hsub ⟨hτ.1.trans hσ.1, hσ.2⟩))) (hf_bound τ hτ) (abs_nonneg _)
            (Real.exp_pos _).le)
        refine hstep.trans ?_
        rw [intervalIntegral.integral_mul_const]
        calc (∫ τ in a..t, Real.exp (-(rate * (t - τ)))) * (S * rate)
            ≤ (1 / rate) * (S * rate) := mul_le_mul_of_nonneg_right (exp_integral_le_inv_rate hr ht.1) (by positivity)
          _ = S := by field_simp
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ 1 * (I₀ * prodNorm vs) + S := hode_b.trans (add_le_add
            (mul_le_mul hK_end (hbInit vs h1 h2) (abs_nonneg _) zero_le_one) hint_le)
        _ = (I₀ + (lowerCount (k + 1) : ℝ) * M * (1 + contractConst M I₀ k) ^ (k + 1)) * prodNorm vs := by unfold S; ring
        _ ≤ contractConst M I₀ (k + 1) * prodNorm vs :=
            mul_le_mul_of_nonneg_right (le_max_right ..) (prodNorm_nonneg vs)

theorem dirDeriv_contracting_bound {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b rate M I₀ : ℝ} {K : ℕ} (_order : a ≤ b) (hr : 0 < rate) (hM : 0 ≤ M) (_hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hcontract : ∀ t ∈ Icc a b, deriv (fun w => G ((p, t), w)) (u (p, t)) ≤ -rate)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * rate * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ C * prodNorm vs :=
  ⟨contractConst M I₀ K, contractConst_nonneg K,
    dirDeriv_contracting_bound_explicit hr hM hu hG hode hcontract hbG hbInit⟩

def contractDampedConst (M Y I₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (contractDampedConst M Y I₀ k)
      (I₀ + (lowerCount (k + 1) : ℝ) * M * (1 + Y) ^ (k + 1) * contractDampedConst M Y I₀ k)

theorem contractDampedConst_nonneg {M Y I₀ : ℝ} (K : ℕ) : 0 ≤ contractDampedConst M Y I₀ K := by
  induction K with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left ..)

theorem dirDeriv_contracting_damped_explicit {damped : E → Prop} {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b rate M Y I₀ : ℝ} {K : ℕ} (hr : 0 < rate) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hcontract : ∀ t ∈ Icc a b, deriv (fun w => G ((p, t), w)) (u (p, t)) ≤ -rate)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * rate * prodNorm α)
    (hbG_zero : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K → hasDamped damped α →
      evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t)) = 0)
    (hby : ∀ t ∈ Icc a b, ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y * prodNorm us)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        contractDampedConst M Y I₀ K * (1 + rate * (t - a)) ^ K * Real.exp (-(rate * (t - a))) * prodNorm vs := by
  induction K with
  | zero => intro _ _ _ h1 h2 _; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht α β h1 h2 => hbG t ht α β h1 (Nat.le_succ_of_le h2))
      (fun t ht α β h1 h2 hd => hbG_zero t ht α β h1 (Nat.le_succ_of_le h2) hd)
      (fun t ht us h1 h2 => hby t ht us h1 (Nat.lt_succ_of_lt h2))
      (fun vs h1 h2 hd => hbInit vs h1 (Nat.le_succ_of_le h2) hd)
    have hCk : 0 ≤ contractDampedConst M Y I₀ k := contractDampedConst_nonneg k
    intro t ht vs h1 h2 hd
    have hone_ge : 1 ≤ 1 + rate * (t - a) := by nlinarith [ht.1]
    rcases lt_or_eq_of_le h2 with hlt | heq
    · have hbase := hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt) hd
      have hpow : (1 + rate * (t - a)) ^ k ≤ (1 + rate * (t - a)) ^ (k + 1) :=
        pow_le_pow_right₀ hone_ge (Nat.le_succ k)
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ contractDampedConst M Y I₀ k * (1 + rate * (t - a)) ^ k * Real.exp (-(rate * (t - a))) * prodNorm vs := hbase
        _ ≤ contractDampedConst M Y I₀ (k + 1) * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left ..) hpow (by positivity) (contractDampedConst_nonneg (k + 1)))
              (Real.exp_pos _).le) (prodNorm_nonneg vs)
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hode_b := dirDeriv_ode_forward_bound (vs := vs) ht.1 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      have hr_cont : ContinuousOn (fun τ => deriv (fun w => G ((p, τ), w)) (u (p, τ))) (Icc a t) := by
        intro τ hτ
        have hs := evalPartial_smooth (G := G) (α := []) (β := 1) (hG τ (hsub hτ))
        have hcomp : ContinuousAt (fun σ : ℝ => evalPartial G [] 1 (p, σ) (u (p, σ))) τ :=
          hs.self.continuousAt.comp (f := fun σ : ℝ => ((p, σ), u (p, σ)))
            ((continuousAt_const.prodMk continuousAt_id).prodMk
              ((hu τ (hsub hτ)).self.continuousAt.comp (f := fun σ : ℝ => (p, σ))
                (continuousAt_const.prodMk continuousAt_id)))
        exact (show (fun σ => evalPartial G [] 1 (p, σ) (u (p, σ))) =
          fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ)) by
          funext σ; simp [evalPartial, dirDeriv, iteratedDeriv_one]) ▸ hcomp.continuousWithinAt
      have hK_end := rate_integral_le ht.1 hr_cont (fun τ hτ => hcontract τ (hsub hτ))
      set A := (lowerCount (k + 1) : ℝ) * M * (1 + Y) ^ (k + 1) * contractDampedConst M Y I₀ k * prodNorm vs
      have hA_nn : 0 ≤ A := by unfold A; have := prodNorm_nonneg vs; positivity
      have hf_bound (τ : ℝ) (hτ : τ ∈ Icc a t) :
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤
          A * rate * ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a)))) := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        set Ye := contractDampedConst M Y I₀ k * (1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a)))
        have hlc := lowerComp_tagged_bound (damped := damped) (M := M * rate) (Y := Y) (M_exp := 0) (Y_exp := Ye)
          hsmG hsmU hne hd (mul_nonneg hM hr.le) hY le_rfl (by unfold Ye; have := hτ.1; positivity)
          (fun α β ha hb => hbG τ (hsub hτ) α β ha (by omega))
          (fun α β ha hb hda => by rw [hbG_zero τ (hsub hτ) α β ha (by omega) hda, abs_zero, zero_mul])
          (fun us ha hb => hby τ (hsub hτ) us ha (by omega))
          (fun us ha hb hdu => hprev τ (hsub hτ) us ha (by omega) hdu)
        rw [heq, zero_mul, zero_add] at hlc
        exact hlc.trans_eq (by unfold A Ye; ring)
      have hf_cont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) (Icc a t) := by
        have hint_r : IntegrableOn (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) (uIcc a t) volume := by
          rw [uIcc_of_le ht.1]; exact hr_cont.integrableOn_compact isCompact_Icc
        have hP : ContinuousOn (fun τ => ∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) := by
          have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint_r
          rw [uIcc_of_le ht.1] at hprim
          have hconst : ContinuousOn (fun _ : ℝ => ∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) :=
            continuousOn_const
          exact (hconst.sub hprim).congr fun τ hτ => by
            have h1' := hint_r.mono_set (s := uIcc a τ) (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
            have h2' := hint_r.mono_set (s := uIcc τ t) (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
            change (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) = (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) - ∫ σ in a..τ, deriv (fun w => G ((p, σ), w)) (u (p, σ))
            linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
        have hf_c : ContinuousOn (fun τ => lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p) (Icc a t) := by
          intro τ hτ
          have hpath : ContinuousAt (fun σ : ℝ => (p, σ)) τ := continuousAt_const.prodMk continuousAt_id
          have hc1 := (dirDeriv_time_smooth (vs := vs)
            (SmoothAt.comp (g := G) (f := fun qt : E × ℝ => (qt, u qt)) (hG τ (hsub hτ))
              ((SmoothAt.of_contDiff contDiff_id).prodMk (hu τ (hsub hτ))))).self.continuousAt.comp
            (f := fun σ : ℝ => (p, σ)) hpath
          have hc2 := (hr_cont.continuousWithinAt hτ).mul
            ((dirDeriv_time_smooth (vs := vs) (hu τ (hsub hτ))).self.continuousAt.comp
              (f := fun σ : ℝ => (p, σ)) hpath).continuousWithinAt
          exact (hc1.continuousWithinAt.sub hc2)
        exact (Real.continuous_exp.comp_continuousOn hP).mul hf_c.abs
      have hint_le : (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          A * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) := by
        have hstep := intervalIntegral.integral_mono_on ht.1 (hf_cont.intervalIntegrable_of_Icc (μ := volume) ht.1)
          ((by fun_prop : Continuous fun τ => A * rate * (Real.exp (-(rate * (t - τ))) *
            ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a)))))).intervalIntegrable a t)
          (fun τ hτ => (mul_le_mul (rate_integral_le hτ.2 (hr_cont.mono (Icc_subset_Icc_left hτ.1))
            (fun σ hσ => hcontract σ (hsub ⟨hτ.1.trans hσ.1, hσ.2⟩))) (hf_bound τ hτ) (abs_nonneg _)
            (Real.exp_pos _).le).trans_eq (by ring))
        refine hstep.trans ?_
        rw [intervalIntegral.integral_const_mul]
        calc A * rate * (∫ τ in a..t, Real.exp (-(rate * (t - τ))) *
              ((1 + rate * (τ - a)) ^ k * Real.exp (-(rate * (τ - a)))))
            ≤ A * rate * ((1 / rate) * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a)))) :=
              mul_le_mul_of_nonneg_left (exp_damped_integral_le hr ht.1) (mul_nonneg hA_nn hr.le)
          _ = A * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) := by field_simp
      have hterm1 : Real.exp (∫ τ in a..t, deriv (fun w => G ((p, τ), w)) (u (p, τ))) *
            |dirDeriv vs (fun q => u (q, a)) p| ≤
          I₀ * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs := by
        have h1' : 1 ≤ (1 + rate * (t - a)) ^ (k + 1) := one_le_pow₀ hone_ge
        calc Real.exp (∫ τ in a..t, deriv (fun w => G ((p, τ), w)) (u (p, τ))) * |dirDeriv vs (fun q => u (q, a)) p|
            ≤ Real.exp (-(rate * (t - a))) * (I₀ * prodNorm vs) :=
              mul_le_mul hK_end (hbInit vs h1 h2 hd) (abs_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (-(rate * (t - a))) * (I₀ * (1 + rate * (t - a)) ^ (k + 1) * prodNorm vs) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs)) (Real.exp_pos _).le
              exact le_mul_of_one_le_right hI h1'
          _ = I₀ * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs := by ring
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ I₀ * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs +
              A * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) := hode_b.trans (add_le_add hterm1 hint_le)
        _ = (I₀ + (lowerCount (k + 1) : ℝ) * M * (1 + Y) ^ (k + 1) * contractDampedConst M Y I₀ k) *
              (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs := by unfold A; ring
        _ ≤ contractDampedConst M Y I₀ (k + 1) * (1 + rate * (t - a)) ^ (k + 1) * Real.exp (-(rate * (t - a))) * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
              (Real.exp_pos _).le) (prodNorm_nonneg vs)

theorem dirDeriv_contracting_damped {damped : E → Prop} {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b rate M Y I₀ : ℝ} {K : ℕ} (_order : a ≤ b) (hr : 0 < rate) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hcontract : ∀ t ∈ Icc a b, deriv (fun w => G ((p, t), w)) (u (p, t)) ≤ -rate)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * rate * prodNorm α)
    (hbG_zero : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K → hasDamped damped α →
      evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t)) = 0)
    (hby : ∀ t ∈ Icc a b, ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y * prodNorm us)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        C * (1 + rate * (t - a)) ^ K * Real.exp (-(rate * (t - a))) * prodNorm vs :=
  ⟨contractDampedConst M Y I₀ K, contractDampedConst_nonneg K,
    dirDeriv_contracting_damped_explicit hr hM hY hI hu hG hode hcontract hbG hbG_zero hby hbInit⟩

/-! ### Smooth ODE parameter reader, bounded-kernel and Gaussian higher-order bounds -/

theorem smooth_ode_read {State : Type} [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
    {rhs : Plane × State → State} {tube : Set (Plane × State)} {params : Plane → Plane}
    {paths : Plane → ℝ → State} {base : Plane} {start stop pivot : ℝ}
    (opened : IsOpen tube) (reg : ContDiffOn ℝ ∞ rhs tube) (within : pivot ∈ Icc start stop)
    (family : ∀ᶠ data in 𝓝 base,
      ContDiffAt ℝ ∞ (fun input => (params input, paths input pivot)) data ∧
      (∀ time ∈ Icc start stop, (params data, paths data time) ∈ tube) ∧
      Follows (fun state => rhs (params data, state)) (paths data) (Icc start stop)) :
    ∃ read : Plane × ℝ → State,
      (∀ᶠ data in 𝓝 base, ∀ time ∈ Icc start stop,
        read (data, time) = paths data time ∧
        HasDerivAt (fun τ => read (data, τ)) (rhs (params data, read (data, time))) time) ∧
      (∀ time ∈ Icc start stop, SmoothAt read (base, time)) := by
  let shifted := fun data time => paths data (time + pivot)
  let seed := fun data => (params data, shifted data 0)
  have zero : (0 : ℝ) ∈ Icc (start - pivot) (stop - pivot) := ⟨sub_nonpos.mpr within.1, sub_nonneg.mpr within.2⟩
  have shift (time : ℝ) (mem : time ∈ Icc (start - pivot) (stop - pivot)) : time + pivot ∈ Icc start stop :=
    ⟨sub_le_iff_le_add.mp mem.1, le_sub_iff_add_le.mp mem.2⟩
  have prepared : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ seed data ∧
      (∀ time ∈ Icc (start - pivot) (stop - pivot), (params data, shifted data time) ∈ tube) ∧
      Follows (fun state => rhs (params data, state)) (shifted data) (Icc (start - pivot) (stop - pivot)) := by
    filter_upwards [family] with data info
    refine ⟨by simpa only [seed, shifted, zero_add] using info.1, fun _ mem => info.2.1 _ (shift _ mem), ?_⟩
    intro time mem
    simpa [shifted, Function.comp_def] using (info.2.2 _ (shift _ mem)).scomp time ((hasDerivAt_id' time).add_const pivot)
  obtain ⟨past, future, evolve, window⟩ := smooth_window opened reg zero prepared.self_of_nhds.2.1
    prepared.self_of_nhds.2.2
  refine ⟨fun pair => evolve (seed pair.1) (pair.2 - pivot), ?_, ?_⟩
  · filter_upwards [prepared, prepared.self_of_nhds.1.continuousAt.tendsto.eventually window.nearby]
      with data info available time mem
    have hit : time - pivot ∈ Icc (start - pivot) (stop - pivot) :=
      ⟨sub_le_sub mem.1 le_rfl, sub_le_sub mem.2 le_rfl⟩
    have hit_o : time - pivot ∈ Ioo past future :=
      ⟨window.before.trans_le hit.1, hit.2.trans_lt window.after⟩
    have same := Runs.identify (path := shifted data) available.1 opened reg window.before window.after zero
      info.2.1 info.2.2 hit
    refine ⟨same.trans (by simp [shifted]), ?_⟩
    have hd := (available.1.2.1 (time - pivot) hit_o).scomp time ((hasDerivAt_id' time).sub_const pivot)
    simpa only [Function.comp_def, one_smul, seed] using hd
  · intro time mem
    have hit : time - pivot ∈ Ioo past future :=
      ⟨window.before.trans_le (sub_le_sub mem.1 le_rfl), (sub_le_sub mem.2 le_rfl).trans_lt window.after⟩
    have hseed : SmoothAt seed base := prepared.mono fun _ h => h.1
    have hnear : ∀ᶠ q in 𝓝 base,
        Runs rhs tube past future evolve (seed q) ∧
          ∀ time ∈ Ioo past future, ContDiffAt ℝ ∞ (fun p => evolve p.2 p.1) (time, seed q) :=
      prepared.self_of_nhds.1.continuousAt.tendsto.eventually window.nearby
    have hf : Tendsto (Prod.fst : Plane × ℝ → Plane) (𝓝 (base, time)) (𝓝 base) := continuousAt_fst
    filter_upwards [hf.eventually hseed, hf.eventually hnear,
      ((continuousAt_snd.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds hit))]
      with pair hps hpa hpt
    exact (hpa.2 _ hpt).comp pair
      (f := fun q : Plane × ℝ => (q.2 - pivot, seed q.1))
      ((contDiffAt_snd.sub contDiffAt_const).prodMk (hps.comp pair (f := Prod.fst) contDiffAt_fst))

theorem smooth_scalar_ode_read {tube : Set ScalarRead.Variable} {rate : ScalarRead.Variable → ℝ}
    {params : Plane → Plane} {paths : Plane → ℝ → ℝ} {base : Plane} {start stop pivot : ℝ}
    (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ rate tube) (within : pivot ∈ Icc start stop)
    (family : ∀ᶠ data in 𝓝 base,
      ContDiffAt ℝ ∞ params data ∧
      ContDiffAt ℝ ∞ (fun input => paths input pivot) data ∧
      ∀ time ∈ Icc start stop, (params data, time, paths data time) ∈ tube ∧
        HasDerivAt (paths data) (rate (params data, time, paths data time)) time) :
    ∃ u : Plane × ℝ → ℝ,
      (∀ᶠ data in 𝓝 base, ∀ time ∈ Icc start stop,
        u (data, time) = paths data time ∧
        HasDerivAt (fun τ => u (data, τ)) (rate (params data, time, u (data, time))) time) ∧
      (∀ time ∈ Icc start stop, SmoothAt u (base, time)) := by
  let proj := ScalarRead.project
  let sys := ScalarRead.system rate (fun _ => 0)
  have hproj : ContDiff ℝ ∞ proj := by unfold proj ScalarRead.project; fun_prop
  have hsys : ContDiffOn ℝ ∞ sys (proj ⁻¹' tube) :=
    contDiffOn_const.prodMk ((smooth.comp hproj.contDiffOn (fun _ m => m)).prodMk contDiffOn_const)
  obtain ⟨read, hread_eq, hread_sm⟩ := smooth_ode_read (base := base) (params := params)
    (paths := fun data time => (time, paths data time, (0 : ℝ)))
    (opened.preimage hproj.continuous) hsys within (by
      filter_upwards [family] with data hdata
      refine ⟨hdata.1.prodMk (contDiffAt_const.prodMk (hdata.2.1.prodMk contDiffAt_const)),
        fun t ht => (hdata.2.2 t ht).1,
        fun t ht => (hasDerivAt_id' t).prodMk ((hdata.2.2 t ht).2.prodMk (hasDerivAt_const t 0))⟩)
  refine ⟨fun pair => (read pair).2.1, ?_, ?_⟩
  · filter_upwards [hread_eq] with data hdata time ht
    obtain ⟨heq, hder⟩ := hdata time ht
    refine ⟨by rw [heq], ?_⟩
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt time hder
    have hfst : (read (data, time)).1 = time := by rw [heq]
    simpa only [Function.comp_def, sys, ScalarRead.system, proj, ScalarRead.project, hfst,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] using h1
  · intro time ht
    exact (hread_sm time ht).mono fun _ h => h.snd.fst

def polyExp : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 + (k + 1) * polyExp k

private theorem rate_and_lowerComp_cont {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E} {a b : ℝ} {vs : List E}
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

def polyBoundConst (B L M I₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let Ck := polyBoundConst B L M I₀ k
    max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1))

theorem polyBoundConst_nonneg (B L M I₀ : ℝ) (K : ℕ) : 0 ≤ polyBoundConst B L M I₀ K := by
  induction K with
  | zero => simp [polyBoundConst]
  | succ k ih => exact le_trans ih (le_max_left ..)

def gaussExp (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (max (gaussExp P k) P) (1 + (k + 1) * P + gaussExp P k)

def gaussConst (span M Y₀ I₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let Ck := gaussConst span M Y₀ I₀ k
    max Ck (I₀ + span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck)

theorem gaussConst_nonneg (span M Y₀ I₀ : ℝ) (K : ℕ) : 0 ≤ gaussConst span M Y₀ I₀ K := by
  induction K with
  | zero => simp [gaussConst]
  | succ k ih => exact le_trans ih (le_max_left ..)

theorem dirDeriv_forward_bounded_kernel_explicit {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R B L M I₀ : ℝ} {K : ℕ}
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
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * R ^ vs.length * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ polyBoundConst B L M I₀ K * R ^ polyExp K * prodNorm vs := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction K with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht α β h1 h2 => hbG t ht α β h1 (Nat.le_succ_of_le h2))
      (fun vs h1 h2 => hbInit vs h1 (Nat.le_succ_of_le h2))
    set Ck := polyBoundConst B L M I₀ k
    have hCk : 0 ≤ Ck := polyBoundConst_nonneg B L M I₀ k
    have hpe : polyExp k ≤ polyExp (k + 1) := by
      simp only [polyExp]
      calc polyExp k = 1 * polyExp k := (one_mul _).symm
        _ ≤ (k + 1) * polyExp k := Nat.mul_le_mul_right _ (Nat.succ_pos k)
        _ ≤ 2 + (k + 1) * polyExp k := Nat.le_add_left _ _
    have hk_le : k + 1 ≤ polyExp (k + 1) := by
      cases k with
      | zero => simp [polyExp]
      | succ m =>
        have h1 : 1 ≤ polyExp (m + 1) := by simp only [polyExp]; omega
        simp only [polyExp]
        calc m + 2 = (m + 2) * 1 := (mul_one _).symm
          _ ≤ (m + 2) * polyExp (m + 1) := Nat.mul_le_mul_left _ h1
          _ ≤ 2 + (m + 2) * polyExp (m + 1) := Nat.le_add_left _ _
    intro t ht vs h1 h2
    change |dirDeriv vs (fun q => u (q, t)) p| ≤
      max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) * R ^ polyExp (k + 1) * prodNorm vs
    rcases lt_or_eq_of_le h2 with hlt | heq
    · calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ Ck * R ^ polyExp k * prodNorm vs := hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt)
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR hpe) (by positivity) (le_trans hCk (le_max_left ..)))
              (prodNorm_nonneg vs)
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hode_b := dirDeriv_ode_forward_bound (vs := vs) ht.1 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      obtain ⟨hr_cont, hf_cont⟩ := rate_and_lowerComp_cont (vs := vs)
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ))
      have hint_r : IntegrableOn (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) (uIcc a t) volume := by
        rw [uIcc_of_le ht.1]; exact hr_cont.integrableOn_compact isCompact_Icc
      have hP : ContinuousOn (fun τ => ∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) hint_r
        rw [uIcc_of_le ht.1] at hprim
        have hconst : ContinuousOn (fun _ : ℝ => ∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) (Icc a t) :=
          continuousOn_const
        exact (hconst.sub hprim).congr fun τ hτ => by
          have h1' := hint_r.mono_set (s := uIcc a τ) (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
          have h2' := hint_r.mono_set (s := uIcc τ t) (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
          change (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) = (∫ σ in a..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) - ∫ σ in a..τ, deriv (fun w => G ((p, σ), w)) (u (p, σ))
          linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
      have hK_cont : ContinuousOn (fun τ => Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) (Icc a t) :=
        (Real.continuous_exp.comp_continuousOn hP).mul hf_cont.abs
      set S := (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ (1 + (k + 1) * polyExp k) * prodNorm vs
      have hS_nn : 0 ≤ S := by unfold S; have := prodNorm_nonneg vs; positivity
      have hf_bound (τ : ℝ) (hτ : τ ∈ Icc a t) :
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤ S := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        have hlc := lowerComp_bound (M := M * R) (Y := Ck * R ^ polyExp k) hsmG hsmU hne
          (mul_nonneg hM hR_pos.le) (by positivity)
          (fun α β ha hb => hbG τ (hsub hτ) α β ha (heq ▸ hb))
          (fun us ha hb => hprev τ (hsub hτ) us ha (by omega))
        rw [heq] at hlc
        have h1Y : 1 + Ck * R ^ polyExp k ≤ (1 + Ck) * R ^ polyExp k := by
          have : 1 ≤ R ^ polyExp k := one_le_pow₀ hR
          nlinarith
        have hpow : (1 + Ck * R ^ polyExp k) ^ (k + 1) ≤ (1 + Ck) ^ (k + 1) * (R ^ polyExp k) ^ (k + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h1Y _
        calc |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|
            ≤ (lowerCount (k + 1) : ℝ) * (M * R) * (1 + Ck * R ^ polyExp k) ^ (k + 1) * prodNorm vs := hlc
          _ ≤ (lowerCount (k + 1) : ℝ) * (M * R) * ((1 + Ck) ^ (k + 1) * (R ^ polyExp k) ^ (k + 1)) * prodNorm vs := by
              have := prodNorm_nonneg vs; gcongr
          _ = S := by unfold S; rw [← pow_mul, pow_add, pow_one, mul_comm (polyExp k) (k + 1)]; ring
      have hint_le : (∫ τ in a..t, Real.exp (∫ σ in τ..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          B * L * R * S := by
        have hstep := intervalIntegral.integral_mono_on ht.1 (hK_cont.intervalIntegrable_of_Icc ht.1)
          (intervalIntegrable_const (μ := volume))
          (fun τ hτ => mul_le_mul (hker τ (hsub hτ) t ⟨hτ.2, ht.2⟩) (hf_bound τ hτ) (abs_nonneg _) (by linarith))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        refine hstep.trans ?_
        have hta : t - a ≤ L * R := by linarith [ht.2, hlen]
        exact (mul_le_mul_of_nonneg_right hta (by positivity)).trans_eq (by ring)
      have hterm1 : Real.exp (∫ τ in a..t, deriv (fun w => G ((p, τ), w)) (u (p, τ))) *
            |dirDeriv vs (fun q => u (q, a)) p| ≤
          B * I₀ * R ^ polyExp (k + 1) * prodNorm vs := by
        have hinit := hbInit vs h1 h2
        rw [heq] at hinit
        calc Real.exp (∫ τ in a..t, deriv (fun w => G ((p, τ), w)) (u (p, τ))) * |dirDeriv vs (fun q => u (q, a)) p|
            ≤ B * (I₀ * R ^ (k + 1) * prodNorm vs) :=
              mul_le_mul (hker a ⟨le_rfl, order⟩ t ht) hinit (abs_nonneg _) (by linarith)
          _ ≤ B * (I₀ * R ^ polyExp (k + 1) * prodNorm vs) := by
              have := prodNorm_nonneg vs; gcongr
          _ = B * I₀ * R ^ polyExp (k + 1) * prodNorm vs := by ring
      have hterm2 : B * L * R * S =
          B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ polyExp (k + 1) * prodNorm vs := by
        unfold S; simp only [polyExp, pow_add, pow_two]; ring
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ B * I₀ * R ^ polyExp (k + 1) * prodNorm vs + B * L * R * S := hode_b.trans (add_le_add hterm1 hint_le)
        _ = (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs := by rw [hterm2]; ring
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (prodNorm_nonneg vs)

theorem dirDeriv_forward_bounded_kernel {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R B L M I₀ : ℝ} {K : ℕ}
    (order : a ≤ b) (hR : 1 ≤ R) (hB : 1 ≤ B) (hL : 0 ≤ L) (hlen : b - a ≤ L * R)
    (hM : 0 ≤ M) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hker : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Real.exp (∫ σ in s..t, deriv (fun w => G ((p, σ), w)) (u (p, σ))) ≤ B)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * R * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, a)) p| ≤ I₀ * R ^ vs.length * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ C * R ^ polyExp K * prodNorm vs :=
  ⟨polyBoundConst B L M I₀ K, polyBoundConst_nonneg B L M I₀ K,
    dirDeriv_forward_bounded_kernel_explicit order hR hB hL hlen hM hI hu hG hode hker hbG hbInit⟩

theorem dirDeriv_backward_bounded_kernel_explicit {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R B L M I₀ : ℝ} {K : ℕ}
    (_order : a ≤ b) (hR : 1 ≤ R) (hB : 1 ≤ B) (_hL : 0 ≤ L) (hlen : b - a ≤ L * R)
    (hM : 0 ≤ M) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hker : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b,
      Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t s ≤ B)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * R * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, b)) p| ≤ I₀ * R ^ vs.length * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ polyBoundConst B L M I₀ K * R ^ polyExp K * prodNorm vs := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction K with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht α β h1 h2 => hbG t ht α β h1 (Nat.le_succ_of_le h2))
      (fun vs h1 h2 => hbInit vs h1 (Nat.le_succ_of_le h2))
    set Ck := polyBoundConst B L M I₀ k
    have hCk : 0 ≤ Ck := polyBoundConst_nonneg B L M I₀ k
    have hpe : polyExp k ≤ polyExp (k + 1) := by
      simp only [polyExp]
      calc polyExp k = 1 * polyExp k := (one_mul _).symm
        _ ≤ (k + 1) * polyExp k := Nat.mul_le_mul_right _ (Nat.succ_pos k)
        _ ≤ 2 + (k + 1) * polyExp k := Nat.le_add_left _ _
    have hk_le : k + 1 ≤ polyExp (k + 1) := by
      cases k with
      | zero => simp [polyExp]
      | succ m =>
        have h1 : 1 ≤ polyExp (m + 1) := by simp only [polyExp]; omega
        simp only [polyExp]
        calc m + 2 = (m + 2) * 1 := (mul_one _).symm
          _ ≤ (m + 2) * polyExp (m + 1) := Nat.mul_le_mul_left _ h1
          _ ≤ 2 + (m + 2) * polyExp (m + 1) := Nat.le_add_left _ _
    intro t ht vs h1 h2
    change |dirDeriv vs (fun q => u (q, t)) p| ≤
      max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) * R ^ polyExp (k + 1) * prodNorm vs
    rcases lt_or_eq_of_le h2 with hlt | heq
    · calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ Ck * R ^ polyExp k * prodNorm vs := hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt)
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ hR hpe) (by positivity) (le_trans hCk (le_max_left ..)))
              (prodNorm_nonneg vs)
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      have hode_b := dirDeriv_ode_backward_bound (vs := vs) ht.2 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      obtain ⟨hr_cont, hf_cont⟩ := rate_and_lowerComp_cont (vs := vs)
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ))
      have hK_cont := (Inward.kernel_continuous ht.2 hr_cont).mul hf_cont.abs
      set S := (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ (1 + (k + 1) * polyExp k) * prodNorm vs
      have hS_nn : 0 ≤ S := by unfold S; have := prodNorm_nonneg vs; positivity
      have hf_bound (τ : ℝ) (hτ : τ ∈ Icc t b) :
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤ S := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        have hlc := lowerComp_bound (M := M * R) (Y := Ck * R ^ polyExp k) hsmG hsmU hne
          (mul_nonneg hM hR_pos.le) (by positivity)
          (fun α β ha hb => hbG τ (hsub hτ) α β ha (heq ▸ hb))
          (fun us ha hb => hprev τ (hsub hτ) us ha (by omega))
        rw [heq] at hlc
        have h1Y : 1 + Ck * R ^ polyExp k ≤ (1 + Ck) * R ^ polyExp k := by
          have : 1 ≤ R ^ polyExp k := one_le_pow₀ hR
          nlinarith
        have hpow : (1 + Ck * R ^ polyExp k) ^ (k + 1) ≤ (1 + Ck) ^ (k + 1) * (R ^ polyExp k) ^ (k + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h1Y _
        calc |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|
            ≤ (lowerCount (k + 1) : ℝ) * (M * R) * (1 + Ck * R ^ polyExp k) ^ (k + 1) * prodNorm vs := hlc
          _ ≤ (lowerCount (k + 1) : ℝ) * (M * R) * ((1 + Ck) ^ (k + 1) * (R ^ polyExp k) ^ (k + 1)) * prodNorm vs := by
              have := prodNorm_nonneg vs; gcongr
          _ = S := by unfold S; rw [← pow_mul, pow_add, pow_one, mul_comm (polyExp k) (k + 1)]; ring
      have hint_le : (∫ τ in t..b, Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t τ *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          B * L * R * S := by
        have hstep := intervalIntegral.integral_mono_on ht.2 (hK_cont.intervalIntegrable_of_Icc ht.2)
          (intervalIntegrable_const (μ := volume))
          (fun τ hτ => mul_le_mul (hker t ht τ hτ) (hf_bound τ hτ) (abs_nonneg _) (by linarith))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        refine hstep.trans ?_
        have hbt : b - t ≤ L * R := by linarith [ht.1, hlen]
        exact (mul_le_mul_of_nonneg_right hbt (by positivity)).trans_eq (by ring)
      have hterm1 : Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t b *
            |dirDeriv vs (fun q => u (q, b)) p| ≤
          B * I₀ * R ^ polyExp (k + 1) * prodNorm vs := by
        have hinit := hbInit vs h1 h2
        rw [heq] at hinit
        calc Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t b * |dirDeriv vs (fun q => u (q, b)) p|
            ≤ B * (I₀ * R ^ (k + 1) * prodNorm vs) :=
              mul_le_mul (hker t ht b ⟨ht.2, le_rfl⟩) hinit (abs_nonneg _) (by linarith)
          _ ≤ B * (I₀ * R ^ polyExp (k + 1) * prodNorm vs) := by have := prodNorm_nonneg vs; gcongr
          _ = B * I₀ * R ^ polyExp (k + 1) * prodNorm vs := by ring
      have hterm2 : B * L * R * S =
          B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1) * R ^ polyExp (k + 1) * prodNorm vs := by
        unfold S; simp only [polyExp, pow_add, pow_two]; ring
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ B * I₀ * R ^ polyExp (k + 1) * prodNorm vs + B * L * R * S := hode_b.trans (add_le_add hterm1 hint_le)
        _ = (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs := by rw [hterm2]; ring
        _ ≤ max Ck (B * I₀ + B * L * (lowerCount (k + 1) : ℝ) * M * (1 + Ck) ^ (k + 1)) *
              R ^ polyExp (k + 1) * prodNorm vs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (prodNorm_nonneg vs)

theorem dirDeriv_backward_bounded_kernel {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R B L M I₀ : ℝ} {K : ℕ}
    (order : a ≤ b) (hR : 1 ≤ R) (hB : 1 ≤ B) (hL : 0 ≤ L) (hlen : b - a ≤ L * R)
    (hM : 0 ≤ M) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hker : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b,
      Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t s ≤ B)
    (hbG : ∀ t ∈ Icc a b, ∀ α β, 1 ≤ α.length + β → α.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤ M * R * prodNorm α)
    (hbInit : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, b)) p| ≤ I₀ * R ^ vs.length * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ C * R ^ polyExp K * prodNorm vs :=
  ⟨polyBoundConst B L M I₀ K, polyBoundConst_nonneg B L M I₀ K,
    dirDeriv_backward_bounded_kernel_explicit order hR hB hL hlen hM hI hu hG hode hker hbG hbInit⟩

theorem dirDeriv_gaussian_damped_explicit {damped : E → Prop} {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b span R α L M Y₀ I₀ : ℝ} {K P : ℕ}
    (_ha_nn : 0 ≤ a) (order : a ≤ b) (hspan : b - a ≤ span) (hR : 1 ≤ R) (_hα : 0 < α) (_hL : 0 ≤ L)
    (hM : 0 ≤ M) (hY : 0 ≤ Y₀) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hgauss : ∀ t ∈ Icc a b, 2 * (α * R) * t - L ≤ deriv (fun w => G ((p, t), w)) (u (p, t)))
    (hbG : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t))| ≤ M * R * prodNorm γ)
    (hbG_zero : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K → hasDamped damped γ →
      evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t)) = 0)
    (hby : ∀ t ∈ Icc a b, ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y₀ * R ^ P * prodNorm us)
    (hbEnd : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, b)) p| ≤ I₀ * R ^ P * prodNorm vs) :
    ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        gaussConst span M Y₀ I₀ K * R ^ gaussExp P K *
          Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2))) * prodNorm vs := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hspan_nn : 0 ≤ span := (sub_nonneg.mpr order).trans hspan
  induction K with
  | zero => intro _ _ _ h1 h2 _; omega
  | succ k ih =>
    have hprev := ih
      (fun t ht γ β h1 h2 => hbG t ht γ β h1 (Nat.le_succ_of_le h2))
      (fun t ht γ β h1 h2 hd => hbG_zero t ht γ β h1 (Nat.le_succ_of_le h2) hd)
      (fun t ht us h1 h2 => hby t ht us h1 (Nat.lt_succ_of_lt h2))
      (fun vs h1 h2 hd => hbEnd vs h1 (Nat.le_succ_of_le h2) hd)
    set Ck := gaussConst span M Y₀ I₀ k
    set Nk := gaussExp P k
    have hCk : 0 ≤ Ck := gaussConst_nonneg span M Y₀ I₀ k
    set N := max (max Nk P) (1 + (k + 1) * P + Nk)
    set C := max Ck (I₀ + span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck)
    intro t ht vs h1 h2 hd
    rcases lt_or_eq_of_le h2 with hlt | heq
    · have hNk : Nk ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ Ck * R ^ Nk * Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2))) * prodNorm vs :=
            hprev t ht vs h1 (Nat.lt_succ_iff.mp hlt) hd
        _ ≤ C * R ^ N * Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2))) * prodNorm vs := by
            have := prodNorm_nonneg vs; gcongr; exact le_max_left ..
    · have hne : vs ≠ [] := by intro h; simp [h] at h1
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      have hode_b := dirDeriv_ode_backward_bound (vs := vs) ht.2 hne
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ)) (fun τ hτ => hode τ (hsub hτ))
      obtain ⟨hr_cont, hf_cont⟩ := rate_and_lowerComp_cont (vs := vs)
        (fun τ hτ => hu τ (hsub hτ)) (fun τ hτ => hG τ (hsub hτ))
      have hK_cont := (Inward.kernel_continuous ht.2 hr_cont).mul hf_cont.abs
      have hK_pt (s : ℝ) (hs : s ∈ Icc t b) :
          Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t s ≤
          Real.exp (L * (s - t)) * Real.exp (-(α * R * (s ^ 2 - t ^ 2))) :=
        Inward.kernel_upper hs.1 (hr_cont.mono (Icc_subset_Icc_right hs.2))
          (fun σ hσ => hgauss σ (hsub ⟨hσ.1, hσ.2.trans hs.2⟩))
      set W := Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2)))
      have hW_pos : 0 < W := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      set A := (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck * R ^ (1 + (k + 1) * P + Nk) * prodNorm vs
      have hterm_pt (τ : ℝ) (hτ : τ ∈ Icc t b) :
          Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t τ *
          |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p| ≤ W * A := by
        have hsmG : SmoothAt (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) (p, u (p, τ)) :=
          SmoothAt.comp (g := G) (f := fun qz : E × ℝ => ((qz.1, τ), qz.2)) (hG τ (hsub hτ))
            (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const τ _)).prodMk
              (SmoothAt.of_contDiff contDiff_snd))
        have hsmU : SmoothAt (fun q => u (q, τ)) p :=
          SmoothAt.comp (g := u) (f := fun q : E => (q, τ)) (hu τ (hsub hτ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _))
        set Ye := Ck * R ^ Nk * (Real.exp (L * (b - τ)) * Real.exp (-(α * R * (b ^ 2 - τ ^ 2))))
        have hlc := lowerComp_tagged_bound (damped := damped) (M := M * R) (Y := Y₀ * R ^ P)
          (M_exp := 0) (Y_exp := Ye) hsmG hsmU hne hd
          (mul_nonneg hM hR_pos.le) (by positivity) le_rfl (by unfold Ye; positivity)
          (fun γ β ha hb => hbG τ (hsub hτ) γ β ha (heq ▸ hb))
          (fun γ β ha hb hda => by rw [hbG_zero τ (hsub hτ) γ β ha (heq ▸ hb) hda, abs_zero, zero_mul])
          (fun us ha hb => hby τ (hsub hτ) us ha (by omega))
          (fun us ha hb hdu => (hprev τ (hsub hτ) us ha (by omega) hdu).trans_eq (by unfold Ye; ring))
        rw [heq, zero_mul, zero_add] at hlc
        have h1Y : 1 + Y₀ * R ^ P ≤ (1 + Y₀) * R ^ P := by
          have : 1 ≤ R ^ P := one_le_pow₀ hR
          nlinarith
        have hpow : (1 + Y₀ * R ^ P) ^ (k + 1) ≤ (1 + Y₀) ^ (k + 1) * (R ^ P) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1Y _
        have hexp_merge :
            (Real.exp (L * (τ - t)) * Real.exp (-(α * R * (τ ^ 2 - t ^ 2)))) *
            (Real.exp (L * (b - τ)) * Real.exp (-(α * R * (b ^ 2 - τ ^ 2)))) = W := by
          unfold W
          rw [show (Real.exp (L * (τ - t)) * Real.exp (-(α * R * (τ ^ 2 - t ^ 2)))) *
              (Real.exp (L * (b - τ)) * Real.exp (-(α * R * (b ^ 2 - τ ^ 2)))) =
            (Real.exp (L * (τ - t)) * Real.exp (L * (b - τ))) *
            (Real.exp (-(α * R * (τ ^ 2 - t ^ 2))) * Real.exp (-(α * R * (b ^ 2 - τ ^ 2)))) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> ring
        calc Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t τ *
              |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|
            ≤ (Real.exp (L * (τ - t)) * Real.exp (-(α * R * (τ ^ 2 - t ^ 2)))) *
              ((lowerCount (k + 1) : ℝ) * (M * R * (1 + Y₀ * R ^ P) ^ (k + 1) * Ye) * prodNorm vs) :=
              mul_le_mul (hK_pt τ hτ) hlc (abs_nonneg _) (by positivity)
          _ ≤ (Real.exp (L * (τ - t)) * Real.exp (-(α * R * (τ ^ 2 - t ^ 2)))) *
              ((lowerCount (k + 1) : ℝ) * (M * R * ((1 + Y₀) ^ (k + 1) * (R ^ P) ^ (k + 1)) * Ye) * prodNorm vs) := by
              have := prodNorm_nonneg vs; gcongr
          _ = ((Real.exp (L * (τ - t)) * Real.exp (-(α * R * (τ ^ 2 - t ^ 2)))) *
               (Real.exp (L * (b - τ)) * Real.exp (-(α * R * (b ^ 2 - τ ^ 2))))) * A := by
              unfold Ye A
              rw [← pow_mul, pow_add, pow_add, pow_one, mul_comm P (k + 1)]
              ring
          _ = W * A := by rw [hexp_merge]
      have hint_le : (∫ τ in t..b, Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t τ *
            |lowerComp (fun qz : E × ℝ => G ((qz.1, τ), qz.2)) vs (fun q => u (q, τ)) p|) ≤
          span * A * W := by
        have hstep := intervalIntegral.integral_mono_on ht.2 (hK_cont.intervalIntegrable_of_Icc ht.2)
          (intervalIntegrable_const (μ := volume)) hterm_pt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        refine hstep.trans ?_
        have hbt : b - t ≤ span := by linarith [ht.1, hspan]
        have hAnn : 0 ≤ A := by unfold A; have := prodNorm_nonneg vs; positivity
        exact (mul_le_mul_of_nonneg_right hbt (by positivity)).trans_eq (by ring)
      have hPN : P ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      have hAN : 1 + (k + 1) * P + Nk ≤ N := le_max_right _ _
      have hterm1 : Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t b *
            |dirDeriv vs (fun q => u (q, b)) p| ≤
          I₀ * R ^ N * W * prodNorm vs := by
        calc Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t b * |dirDeriv vs (fun q => u (q, b)) p|
            ≤ W * (I₀ * R ^ P * prodNorm vs) :=
              mul_le_mul (hK_pt b ⟨ht.2, le_rfl⟩) (hbEnd vs h1 h2 hd) (abs_nonneg _) hW_pos.le
          _ ≤ W * (I₀ * R ^ N * prodNorm vs) := by have := prodNorm_nonneg vs; gcongr
          _ = I₀ * R ^ N * W * prodNorm vs := by ring
      have hterm2 : span * A * W ≤
          (span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) * R ^ N * W * prodNorm vs := by
        unfold A
        have hpow_le : R ^ (1 + (k + 1) * P + Nk) ≤ R ^ N := pow_le_pow_right₀ hR hAN
        calc span * ((lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck *
              R ^ (1 + (k + 1) * P + Nk) * prodNorm vs) * W
            = (span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ (1 + (k + 1) * P + Nk) * W * prodNorm vs := by ring
          _ ≤ (span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ N * W * prodNorm vs := by
                have := prodNorm_nonneg vs
                gcongr
      calc |dirDeriv vs (fun q => u (q, t)) p|
          ≤ I₀ * R ^ N * W * prodNorm vs +
            (span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) * R ^ N * W * prodNorm vs :=
            hode_b.trans (add_le_add hterm1 (hint_le.trans hterm2))
        _ = (I₀ + span * (lowerCount (k + 1) : ℝ) * M * (1 + Y₀) ^ (k + 1) * Ck) *
              R ^ N * W * prodNorm vs := by ring
        _ ≤ C * R ^ N * W * prodNorm vs :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hW_pos.le)
                (prodNorm_nonneg vs)
        _ = C * R ^ N * Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2))) * prodNorm vs := by
            unfold W; ring

theorem dirDeriv_gaussian_damped {damped : E → Prop} {u : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ} {p : E}
    {a b R α L M Y₀ I₀ : ℝ} {K P : ℕ}
    (ha_nn : 0 ≤ a) (order : a ≤ b) (hR : 1 ≤ R) (hα : 0 < α) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hY : 0 ≤ Y₀) (hI : 0 ≤ I₀)
    (hu : ∀ t ∈ Icc a b, SmoothAt u (p, t))
    (hG : ∀ t ∈ Icc a b, SmoothAt G ((p, t), u (p, t)))
    (hode : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p, HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t)
    (hgauss : ∀ t ∈ Icc a b, 2 * (α * R) * t - L ≤ deriv (fun w => G ((p, t), w)) (u (p, t)))
    (hbG : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K →
      |evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t))| ≤ M * R * prodNorm γ)
    (hbG_zero : ∀ t ∈ Icc a b, ∀ γ β, 1 ≤ γ.length + β → γ.length + β ≤ K → hasDamped damped γ →
      evalPartial (fun qz : E × ℝ => G ((qz.1, t), qz.2)) γ β p (u (p, t)) = 0)
    (hby : ∀ t ∈ Icc a b, ∀ us : List E, 1 ≤ us.length → us.length < K →
      |dirDeriv us (fun q => u (q, t)) p| ≤ Y₀ * R ^ P * prodNorm us)
    (hbEnd : ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K → hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, b)) p| ≤ I₀ * R ^ P * prodNorm vs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ t ∈ Icc a b, ∀ vs : List E, 1 ≤ vs.length → vs.length ≤ K →
      hasDamped damped vs →
      |dirDeriv vs (fun q => u (q, t)) p| ≤
        C * R ^ N * Real.exp (L * (b - t)) * Real.exp (-(α * R * (b ^ 2 - t ^ 2))) * prodNorm vs :=
  ⟨gaussConst (b - a) M Y₀ I₀ K, gaussConst_nonneg (b - a) M Y₀ I₀ K, gaussExp P K,
    dirDeriv_gaussian_damped_explicit ha_nn order le_rfl hR hα hL hM hY hI hu hG hode hgauss hbG hbG_zero hby hbEnd⟩

end LongestPeriod.Higher
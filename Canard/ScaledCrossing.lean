module

public import Canard.PeriodPoly
public import Canard.MovingPulse
public import Canard.PulseWindow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

/-! ### Part 1: Elementary integral, clamp, and derivative bridge helpers -/

namespace LongestPeriod.Higher

/-- Elementary bound `u * exp (-c * u) ≤ 1 / c` for `c > 0`, `u ≥ 0`. -/
theorem mul_exp_neg_le {c u : ℝ} (hc : 0 < c) (_hu : 0 ≤ u) :
    u * Real.exp (-(c * u)) ≤ 1 / c := by
  have h1 : c * u ≤ Real.exp (c * u) := (by linarith [Real.add_one_le_exp (c * u)] : c * u ≤ Real.exp (c * u))
  have h2 : c * u * Real.exp (-(c * u)) ≤ 1 := by
    calc c * u * Real.exp (-(c * u))
        ≤ Real.exp (c * u) * Real.exp (-(c * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ hc]; linarith

/-- Elementary bound `(1 + u) ^ N * exp (-c * u) ≤ C` on `[0, ∞)`. -/
theorem pow_mul_exp_neg_le (N : ℕ) {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ N * Real.exp (-(c * u)) ≤ (1 + (N : ℝ) / c) ^ N := by
  by_cases hN : N = 0
  · subst hN; simp only [pow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hu))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hstep : (1 + u) * Real.exp (-(c / N * u)) ≤ 1 + (N : ℝ) / c := by
    have h1 : Real.exp (-(c / N * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : u * Real.exp (-(c / N * u)) ≤ 1 / (c / N) :=
      mul_exp_neg_le (div_pos hc hNpos) hu
    rw [one_div_div] at h2
    have hdist : (1 + u) * Real.exp (-(c / N * u)) =
        Real.exp (-(c / N * u)) + u * Real.exp (-(c / N * u)) := by ring
    rw [hdist]; linarith
  have hpow := pow_le_pow_left₀ (by positivity) hstep N
  have hexp : (Real.exp (-(c / N * u))) ^ N = Real.exp (-(c * u)) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rwa [mul_pow, hexp] at hpow

/-- Uniform FTC upper bound for `∫ u in a..b, (1 + u) ^ N * exp (-c * u)`. -/
theorem integral_pow_mul_exp_neg_le (N : ℕ) {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, (1 + u) ^ N * Real.exp (-(c * u))) ≤
      (2 / c) * (1 + 2 * (N : ℝ) / c) ^ N * Real.exp (-(c / 2 * a)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  let M : ℝ := (1 + 2 * (N : ℝ) / c) ^ N
  have hpt (u : ℝ) (hu : u ∈ Icc a b) :
      (1 + u) ^ N * Real.exp (-(c * u)) ≤ M * Real.exp (-(c / 2 * u)) := by
    have hu0 : 0 ≤ u := ha.trans hu.1
    have hsplit : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb := pow_mul_exp_neg_le N hc2 hu0
    have hrew : (N : ℝ) / (c / 2) = 2 * (N : ℝ) / c := by field_simp
    rw [hrew] at hb
    calc (1 + u) ^ N * Real.exp (-(c * u))
        = ((1 + u) ^ N * Real.exp (-(c / 2 * u))) * Real.exp (-(c / 2 * u)) := by rw [hsplit]; ring
      _ ≤ M * Real.exp (-(c / 2 * u)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    ((by fun_prop : Continuous fun u : ℝ => (1 + u) ^ N * Real.exp (-(c * u))).intervalIntegrable a b)
    ((by fun_prop : Continuous fun u : ℝ => M * Real.exp (-(c / 2 * u))).intervalIntegrable a b)
    hpt
  have hprim : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -((2 / c) * M * Real.exp (-(c / 2 * t))))
        (M * Real.exp (-(c / 2 * u))) u := fun u _ =>
    ((((hasDerivAt_id' u).const_mul (c / 2)).neg.exp.const_mul ((2 / c) * M)).neg).congr_deriv
      (by
        have h2 : (2 / c) * M * (Real.exp (-(c / 2 * u)) * -(c / 2 * 1)) = -(M * Real.exp (-(c / 2 * u))) := by
          field_simp
        change -((2 / c) * M * (Real.exp (-(c / 2 * u)) * -(c / 2 * 1))) = M * Real.exp (-(c / 2 * u))
        rw [h2, neg_neg])
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun u : ℝ => M * Real.exp (-(c / 2 * u))).intervalIntegrable a b)
  rw [hval] at h1
  have hneg : 0 ≤ (2 / c) * M * Real.exp (-(c / 2 * b)) := by positivity
  linarith only [h1, hneg]

/-- Odd smooth bump clamp: odd, equals `id` on `[-1/2, 1/2]`, bounded by `5/9` everywhere. -/
theorem smooth_clamp_window :
    ∃ clW : ℝ → ℝ, ContDiff ℝ ∞ clW ∧ (∀ u, clW (-u) = -clW u) ∧
      (∀ u, |u| ≤ 1 / 2 → clW u = u) ∧ (∀ u, |clW u| ≤ 5 / 9) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 5 / 9, by norm_num, by norm_num⟩
  let clW : ℝ → ℝ := fun u => ((b u + b (-u)) / 2) * u
  refine ⟨clW, (((b.contDiff.add (b.contDiff.comp contDiff_neg)).div_const 2).mul contDiff_id),
    fun u => by dsimp only [clW]; rw [neg_neg]; ring, ?_, ?_⟩
  · intro u hu
    have hm1 : u ∈ closedBall (0 : ℝ) b.rIn := by simpa [b, Real.dist_eq] using hu
    have hm2 : -u ∈ closedBall (0 : ℝ) b.rIn := by simpa [b, Real.dist_eq, abs_neg] using hu
    simp [clW, b.one_of_mem_closedBall hm1, b.one_of_mem_closedBall hm2]
  · intro u
    by_cases ho : b.rOut ≤ |u|
    have h1 : b.rOut ≤ dist u 0 := by simpa [Real.dist_eq] using ho
    have h2 : b.rOut ≤ dist (-u) 0 := by simpa [Real.dist_eq, abs_neg] using ho
    simp only [clW, b.zero_of_le_dist h1, b.zero_of_le_dist h2]
    norm_num
    · have hlt : |u| < 5 / 9 := lt_of_not_ge ho
      have hnn : 0 ≤ (b u + b (-u)) / 2 := by linarith [b.nonneg' u, b.nonneg' (-u)]
      have hle1 : (b u + b (-u)) / 2 ≤ 1 := by linarith [b.le_one (x := u), b.le_one (x := -u)]
      rw [show clW u = ((b u + b (-u)) / 2) * u from rfl, abs_mul, abs_of_nonneg hnn]
      exact (mul_le_of_le_one_left (abs_nonneg u) hle1).trans hlt.le

/-- Exponent for `contractConst (M₀ * T ^ 4) I₀ K`. -/
def contractExp : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (contractExp k) (4 + (k + 1) * contractExp k)

/-- Polynomial upper bound for `contractConst (M₀ * T ^ 4) I₀ K` for `T ≥ 1`. -/
theorem contractConst_poly_le {M₀ I₀ : ℝ} (hM₀ : 0 ≤ M₀) (hI₀ : 0 ≤ I₀) :
    ∀ K : ℕ, ∃ C ≥ 0, ∀ (T : ℝ), 1 ≤ T →
      contractConst (M₀ * T ^ 4) I₀ K ≤ C * T ^ contractExp K := by
  intro K
  induction K with
  | zero => exact ⟨0, le_rfl, fun _ _ => by simp [contractConst]⟩
  | succ k ih =>
    obtain ⟨Ck, hCk, hbd⟩ := ih
    let Ck1 := max Ck (I₀ + (lowerCount (k + 1) : ℝ) * M₀ * (1 + Ck) ^ (k + 1))
    refine ⟨Ck1, le_max_of_le_left hCk, fun T hT => ?_⟩
    have hprev := hbd T hT
    have hpow_mono : T ^ contractExp k ≤ T ^ contractExp (k + 1) :=
      pow_le_pow_right₀ hT (le_max_left _ _)
    have h1 : contractConst (M₀ * T ^ 4) I₀ k ≤ Ck1 * T ^ contractExp (k + 1) :=
      hprev.trans (mul_le_mul (le_max_left _ _) hpow_mono (by positivity) (le_max_of_le_left hCk))
    have h1Ck : 1 + contractConst (M₀ * T ^ 4) I₀ k ≤ (1 + Ck) * T ^ contractExp k := by
      have hp1 : 1 ≤ T ^ contractExp k := one_le_pow₀ hT
      calc 1 + contractConst (M₀ * T ^ 4) I₀ k
          ≤ 1 * T ^ contractExp k + Ck * T ^ contractExp k :=
            add_le_add (by simpa only [one_mul] using hp1) hprev
        _ = (1 + Ck) * T ^ contractExp k := by ring
    have h2 : I₀ + (lowerCount (k + 1) : ℝ) * (M₀ * T ^ 4) *
        (1 + contractConst (M₀ * T ^ 4) I₀ k) ^ (k + 1) ≤
        Ck1 * T ^ contractExp (k + 1) := by
      have hp1 : 1 ≤ T ^ contractExp (k + 1) := one_le_pow₀ hT
      have hterm : (1 + contractConst (M₀ * T ^ 4) I₀ k) ^ (k + 1) ≤
          (1 + Ck) ^ (k + 1) * T ^ ((k + 1) * contractExp k) := by
        calc (1 + contractConst (M₀ * T ^ 4) I₀ k) ^ (k + 1)
            ≤ ((1 + Ck) * T ^ contractExp k) ^ (k + 1) :=
              pow_le_pow_left₀ (add_nonneg zero_le_one (contractConst_nonneg k)) h1Ck _
          _ = (1 + Ck) ^ (k + 1) * T ^ ((k + 1) * contractExp k) := by
              rw [mul_pow, ← pow_mul, mul_comm (contractExp k) (k + 1)]
      have hmul : T ^ 4 * T ^ ((k + 1) * contractExp k) ≤ T ^ contractExp (k + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hT (le_max_right _ _)
      calc I₀ + (lowerCount (k + 1) : ℝ) * (M₀ * T ^ 4) *
              (1 + contractConst (M₀ * T ^ 4) I₀ k) ^ (k + 1)
          ≤ I₀ * T ^ contractExp (k + 1) +
              (lowerCount (k + 1) : ℝ) * (M₀ * T ^ 4) *
                ((1 + Ck) ^ (k + 1) * T ^ ((k + 1) * contractExp k)) :=
            add_le_add (le_mul_of_one_le_right hI₀ hp1)
              (mul_le_mul_of_nonneg_left hterm (by positivity))
        _ = I₀ * T ^ contractExp (k + 1) +
              (lowerCount (k + 1) : ℝ) * M₀ * (1 + Ck) ^ (k + 1) *
                (T ^ 4 * T ^ ((k + 1) * contractExp k)) := by ring
        _ ≤ I₀ * T ^ contractExp (k + 1) +
              (lowerCount (k + 1) : ℝ) * M₀ * (1 + Ck) ^ (k + 1) *
                T ^ contractExp (k + 1) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmul (by positivity))
        _ = (I₀ + (lowerCount (k + 1) : ℝ) * M₀ * (1 + Ck) ^ (k + 1)) *
              T ^ contractExp (k + 1) := by ring
        _ ≤ Ck1 * T ^ contractExp (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact max_le h1 h2

/-- Convert `dirDeriv` bound into `‖iteratedFDeriv‖` or vice versa: `|dirDeriv vs f p| ≤ ‖iteratedFDeriv ℝ vs.length f p‖ * prodNorm vs`. -/
theorem abs_dirDeriv_le_norm_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (hf : SmoothAt f p) :
    ∀ vs : List E, |dirDeriv vs f p| ≤ ‖iteratedFDeriv ℝ vs.length f p‖ * prodNorm vs
  | [] => by simp [dirDeriv, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | v :: vs => by
    have hfd : SmoothAt (dirDeriv vs f) p := dirDeriv_smooth hf
    -- Prove equality `dirDeriv vs f p = iteratedFDeriv ℝ vs.length f p (fun i => vs.get i)`
    have heq_val : ∀ (us : List E) {g : E → ℝ} {q : E}, SmoothAt g q →
        dirDeriv us g q = iteratedFDeriv ℝ us.length g q (fun i => us.get i) := by
      intro us
      induction us with
      | nil => intro g q _; simp [dirDeriv, iteratedFDeriv_zero_apply]
      | cons w ws ih =>
        intro g q hg
        have hloc : dirDeriv ws g =ᶠ[𝓝 q]
            fun y => iteratedFDeriv ℝ ws.length g y (fun i => ws.get i) :=
          hg.eventually.mono fun y hy => ih hy
        change fderiv ℝ (dirDeriv ws g) q w =
          iteratedFDeriv ℝ (ws.length + 1) g q (fun i => (w :: ws).get i)
        rw [hloc.fderiv_eq]
        let ev : (E [×ws.length]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          LinearMap.mkContinuous
            { toFun := fun m => m (fun i => ws.get i)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            (∏ i : Fin ws.length, ‖ws.get i‖)
            (fun m => m.le_opNorm (fun i => ws.get i) |>.trans_eq (by ring))
        have hd_it : DifferentiableAt ℝ (iteratedFDeriv ℝ ws.length g) q :=
          hg.self.differentiableAt_iteratedFDeriv (by exact_mod_cast (WithTop.coe_lt_top _))
        have hcomp := (ev.hasFDerivAt.comp q hd_it.hasFDerivAt).fderiv
        change fderiv ℝ (ev ∘ iteratedFDeriv ℝ ws.length g) q w = _
        rw [hcomp, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (iteratedFDeriv ℝ ws.length g) q w (fun i => ws.get i) = _
        rw [iteratedFDeriv_succ_apply_left]; rfl
    rw [heq_val (v :: vs) hf, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ (v :: vs).length f p).le_opNorm _).trans_eq ?_
    congr 1
    have hprod : ∀ us : List E, (∏ i : Fin us.length, ‖us.get i‖) = prodNorm us := by
      intro us
      induction us with
      | nil => simp [prodNorm]
      | cons w ws ih =>
        rw [prodNorm_cons, ← ih]
        calc (∏ i : Fin (w :: ws).length, ‖(w :: ws).get i‖)
            = ‖(w :: ws).get ⟨0, by simp⟩‖ * ∏ i : Fin ws.length, ‖(w :: ws).get i.succ‖ :=
              Fin.prod_univ_succ _
          _ = ‖w‖ * ∏ i : Fin ws.length, ‖ws.get i‖ := rfl
    exact hprod (v :: vs)

/-- Bridge from `PolyC K` on `(E × ℝ)` to `evalPartial` bound. -/
theorem evalPartial_le_of_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℝ} {p : E} {z : ℝ} (hG : SmoothAt G (p, z)) (α : List E) (β : ℕ) :
    |evalPartial G α β p z| ≤ ‖iteratedFDeriv ℝ (α.length + β) G (p, z)‖ * prodNorm α := by
  let vs : List (E × ℝ) := α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ))
  have hlen : vs.length = α.length + β := by simp [vs]
  have hpn : prodNorm vs = prodNorm α := by
    rw [show vs = α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ)) from rfl,
      prodNorm_append]
    have h1 : ∀ γ : List E, prodNorm (γ.map (fun v => (v, (0 : ℝ)))) = prodNorm γ := by
      intro γ
      induction γ with
      | nil => simp [prodNorm]
      | cons w ws ih =>
        simp only [List.map_cons, prodNorm_cons, ih]
        congr 1; change max ‖w‖ ‖(0 : ℝ)‖ = ‖w‖
        rw [norm_zero]; exact max_eq_left (norm_nonneg w)
    have h2 : ∀ b : ℕ, prodNorm (List.replicate b ((0 : E), (1 : ℝ))) = 1 := by
      intro b
      induction b with
      | zero => simp [prodNorm]
      | succ k ih =>
        simp only [List.replicate_succ, prodNorm_cons, ih, mul_one]
        change max ‖(0 : E)‖ ‖(1 : ℝ)‖ = 1
        rw [norm_zero, norm_one]; exact max_eq_right zero_le_one
    rw [h1 α, h2 β, mul_one]
  have hstep : ∀ (γ : List E) {H : E × ℝ → ℝ} {q : E} {w : ℝ}, SmoothAt H (q, w) →
      dirDeriv γ (fun q' => H (q', w)) q = dirDeriv (γ.map fun v => (v, (0 : ℝ))) H (q, w) := by
    intro γ
    induction γ with
    | nil => intro H q w _; rfl
    | cons v vs' ih =>
      intro H q w hH
      have hloc : dirDeriv vs' (fun q' => H (q', w)) =ᶠ[𝓝 q]
          fun q' => dirDeriv (vs'.map fun u => (u, (0 : ℝ))) H (q', w) := by
        have ht : Tendsto (fun q' : E => (q', w)) (𝓝 q) (𝓝 (q, w)) :=
          tendsto_id.prodMk_nhds tendsto_const_nhds
        exact (ht.eventually hH.eventually).mono fun q' hq' => ih hq'
      change fderiv ℝ (dirDeriv vs' (fun q' => H (q', w))) q v =
        fderiv ℝ (dirDeriv (vs'.map fun u => (u, (0 : ℝ))) H) (q, w) (v, 0)
      rw [hloc.fderiv_eq]
      have hd := ((dirDeriv_smooth (vs := vs'.map fun u => (u, (0 : ℝ))) hH).self.differentiableAt (by simp)).hasFDerivAt
      have harg : HasFDerivAt (fun q' : E => (q', w)) (ContinuousLinearMap.inl ℝ E ℝ) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const w q)
      have hc := (hd.comp q harg).fderiv
      change fderiv ℝ ((dirDeriv (vs'.map fun u => (u, (0 : ℝ))) H) ∘ fun q' => (q', w)) q v = _
      rw [hc, ContinuousLinearMap.comp_apply]; rfl
  have hbeta : ∀ (b : ℕ) {H : E × ℝ → ℝ} {q : E} {w : ℝ}, SmoothAt H (q, w) →
      iteratedDeriv b (fun y => H (q, y)) w = dirDeriv (List.replicate b ((0 : E), (1 : ℝ))) H (q, w) := by
    intro b
    induction b with
    | zero => intro H q w _; simp [dirDeriv]
    | succ b ih =>
      intro H q w hH
      have hloc : iteratedDeriv b (fun y => H (q, y)) =ᶠ[𝓝 w]
          fun y => dirDeriv (List.replicate b ((0 : E), (1 : ℝ))) H (q, y) := by
        have ht : Tendsto (fun y : ℝ => (q, y)) (𝓝 w) (𝓝 (q, w)) :=
          tendsto_const_nhds.prodMk_nhds tendsto_id
        exact (ht.eventually hH.eventually).mono fun y hy => ih hy
      rw [iteratedDeriv_succ, hloc.deriv_eq]
      have hd := ((dirDeriv_smooth (vs := List.replicate b ((0 : E), (1 : ℝ))) hH).self.differentiableAt (by simp)).hasFDerivAt
      have harg : HasDerivAt (fun y : ℝ => (q, y)) ((0 : E), (1 : ℝ)) w :=
        (hasDerivAt_const w q).prodMk (hasDerivAt_id w)
      exact (hd.comp_hasDerivAt w harg).deriv
  have hcomp_eq : dirDeriv vs G (p, z) = evalPartial G α β p z := by
    have hdd_append : ∀ (a b : List (E × ℝ)) (F : E × ℝ → ℝ) (q : E × ℝ),
        dirDeriv (a ++ b) F q = dirDeriv a (dirDeriv b F) q := by
      intro a b F
      induction a with
      | nil => intro q; rfl
      | cons v vs' ih =>
        intro q
        change fderiv ℝ (dirDeriv (vs' ++ b) F) q v = fderiv ℝ (dirDeriv vs' (dirDeriv b F)) q v
        rw [show dirDeriv (vs' ++ b) F = dirDeriv vs' (dirDeriv b F) from funext fun y => ih y]
    rw [show vs = α.map (fun v => (v, (0 : ℝ))) ++ List.replicate β ((0 : E), (1 : ℝ)) from rfl,
      hdd_append, ← hstep α (dirDeriv_smooth hG)]
    unfold evalPartial
    refine (dirDeriv_congr ?_).self_of_nhds
    have ht : Tendsto (fun q' : E => (q', z)) (𝓝 p) (𝓝 (p, z)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (ht.eventually hG.eventually).mono fun q' hq' => (hbeta β hq').symm
  rw [← hcomp_eq, ← hlen, ← hpn]
  exact abs_dirDeriv_le_norm_iteratedFDeriv hG vs

/-- Bounds `|∂_s^j (F (s, a))|` for `j ≤ 2` from `PolyC 2` on `F`. -/
theorem norm_eval_le_of_polyC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {f : E → ℝ} (hf : PolyC K f) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ x : E, ∀ n ≤ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ M := hf.2

/-- Bound `logOp^[k] f s` (`k ≤ 2`) in terms of `|iteratedDeriv j f s|` (`j ≤ 2`). -/
theorem logOp_bound_of_iteratedDeriv_nat {f : ℝ → ℝ} {s M : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hs : 1 ≤ s) (hM : 0 ≤ M)
    (hbd : ∀ j ≤ 2, |iteratedDeriv j f s| ≤ M) {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] f s| ≤ 2 * s ^ 2 * M := by
  have hs0 : 0 ≤ s := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs_le : s ≤ s ^ 2 := by nlinarith
  match k with
  | 0 =>
    change |f s| ≤ _
    have h0 := hbd 0 (by omega); simp only [iteratedDeriv_zero] at h0
    nlinarith
  | 1 =>
    change |s * deriv f s| ≤ _
    rw [abs_mul, abs_of_nonneg hs0]
    have h1 := hbd 1 (by omega); rw [iteratedDeriv_one] at h1
    nlinarith
  | 2 =>
    have hf1 : ContDiffAt ℝ 1 (deriv f) s := contDiffAt_deriv_nat (n := 1) hf
    change |logOp (logOp f) s| ≤ _
    unfold logOp
    have hd := (hasDerivAt_id' s).fun_mul (hf1.differentiableAt one_ne_zero).hasDerivAt
    rw [hd.deriv, one_mul]
    have h1 := hbd 1 (by omega); rw [iteratedDeriv_one] at h1
    have h2 := hbd 2 (by omega)
    rw [show iteratedDeriv 2 f s = deriv (deriv f) s by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h2
    have htri : |s * (deriv f s + s * deriv (deriv f) s)| ≤
        s * |deriv f s| + s ^ 2 * |deriv (deriv f) s| := by
      rw [abs_mul, abs_of_nonneg hs0]
      have h := abs_add_le (deriv f s) (s * deriv (deriv f) s)
      rw [abs_mul, abs_of_nonneg hs0] at h
      have := mul_le_mul_of_nonneg_left h hs0
      nlinarith
    nlinarith
  | _ + 3 => omega

end LongestPeriod.Higher

/-! ### Part 2: Regime A — Actual crossing derivatives and outer tail `logOp` bounds -/

namespace LongestPeriod.Passage
open LongestPeriod.Higher

/-- Uniform derivative bounds for `slope fast slow fold (inner delta a) v x` on `|delta * x| ≤ rx`. -/
theorem regimeA_slope_deriv_bounds {fast slow : ℝ → ℝ} {fold height lower upper rx : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (_hrx : 0 < rx)
    (hsp_lb : ∀ z a, |z| ≤ rx → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z)) :
    ∃ M_G ≥ 0, ∀ delta a v x : ℝ, 0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → |delta * x| ≤ rx →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDeriv j (slope fast slow fold (inner delta a) v) x| ≤ M_G * (1 + |v| + x ^ 2)) := by
  let S : Set ℝ := Icc (-rx) rx
  have hcomp_bd (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
      ∃ B ≥ 0, ∀ z ∈ S, ∀ j ≤ 3, |iteratedDeriv j g z| ≤ B := by
    have h1 (j : ℕ) : ∃ B ≥ 0, ∀ z ∈ S, |iteratedDeriv j g z| ≤ B := by
      have hc : Continuous (fun z => |iteratedDeriv j g z|) :=
        (hg.continuous_iteratedDeriv j (by simp)).abs
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
      have := hB z hz; rw [Real.norm_of_nonneg (abs_nonneg _)] at this; exact this.trans (le_max_left _ _)
    choose Bf hBf_nn hBf using fun j : Fin 4 => h1 j.val
    exact ⟨∑ j : Fin 4, Bf j, Finset.sum_nonneg fun j _ => hBf_nn j, fun z hz j hj =>
      (hBf ⟨j, by omega⟩ z hz).trans (Finset.single_le_sum (fun m _ => hBf_nn m) (Finset.mem_univ _))⟩
  obtain ⟨Bφ, hBφ, hφ_bd⟩ := hcomp_bd (phi fast fold) shape.phi_smooth
  obtain ⟨Bs, hBs, hs_bd⟩ := hcomp_bd (fun z => slow (fold + z)) (control.smooth.comp (contDiff_const.add contDiff_id))
  -- Safe reciprocal `safe` agreeing with `t⁻¹` on `[1/2, ∞)` (via `smooth_reciprocal` on `foldBand`)
  have hinv_bd : ∃ Bi ≥ 0, ∀ delta a x : ℝ, 0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → |delta * x| ≤ rx →
      ∀ j ≤ 3, |iteratedDeriv j (fun y => (a - slow (fold + delta * y))⁻¹) x| ≤ Bi := by
    -- Compute explicitly by quotient/chain rule using `speed ≥ 1/2` and `|∂_y^k speed| ≤ Bs`
    let B0 : ℝ := 2
    let B1 : ℝ := 4 * Bs
    let B2 : ℝ := 4 * Bs + 16 * Bs ^ 2
    let B3 : ℝ := 4 * Bs + 48 * Bs ^ 2 + 96 * Bs ^ 3
    refine ⟨max (max B0 B1) (max B2 B3), by positivity, fun delta a x hd hd1 ha hz j hj => ?_⟩
    set sp : ℝ → ℝ := fun y => a - slow (fold + delta * y)
    have hsp_pos : 1 / 2 ≤ sp x := hsp_lb (delta * x) a hz ha
    have hsp_ne : sp x ≠ 0 := by linarith
    have hsp_d (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : |iteratedDeriv k sp x| ≤ Bs := by
      have hcd : ContDiff ℝ ∞ (fun z => slow (fold + z)) := control.smooth.comp (contDiff_const.add contDiff_id)
      have hlin : iteratedDeriv k (fun y => (fun z => slow (fold + z)) (delta * y)) x =
          delta ^ k * iteratedDeriv k (fun z => slow (fold + z)) (delta * x) :=
        congrFun (iteratedDeriv_comp_const_mul (hcd.of_le (by simp)) delta) x
      have hsub : iteratedDeriv k sp x = -iteratedDeriv k (fun y => (fun z => slow (fold + z)) (delta * y)) x := by
        have h1 := iteratedDeriv_sub (n := k) (x := x) (f := fun _ : ℝ => a)
          (g := fun y => (fun z => slow (fold + z)) (delta * y))
          (contDiffAt_const (c := a))
          (((hcd.comp (contDiff_const.mul contDiff_id)).of_le (nat_le_withTop_infty k)).contDiffAt)
        have hc0 : iteratedDeriv k (fun _ : ℝ => a) x = 0 := by
          rw [iteratedDeriv_const, ite_eq_right (by omega)]
        change iteratedDeriv k ((fun _ : ℝ => a) - fun y => (fun z => slow (fold + z)) (delta * y)) x = _
        rw [h1, hc0, zero_sub]
      rw [hsub, abs_neg, hlin, abs_mul, abs_of_pos (pow_pos hd k)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.le hd1)).trans
        (hs_bd (delta * x) (abs_le.mp hz) k hk3)
    have hsp_sm : ContDiff ℝ ∞ sp := contDiff_const.sub (control.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    have hinv_d (y : ℝ) (hy : sp y ≠ 0) :
        HasDerivAt (fun t => (sp t)⁻¹) (-(deriv sp y) * (sp y)⁻¹ ^ 2) y :=
      ((hsp_sm.differentiable (by simp) y).hasDerivAt.inv hy).congr_deriv (by rw [div_eq_mul_inv, inv_pow])
    have hinv_le : |(sp x)⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    match j with
    | 0 =>
      simp only [iteratedDeriv_zero]
      exact hinv_le.trans ((le_max_left B0 B1).trans (le_max_left _ _))
    | 1 =>
      rw [iteratedDeriv_one, (hinv_d x hsp_ne).deriv, abs_mul, abs_neg, abs_pow]
      have hs1 : |deriv sp x| ≤ Bs := by rw [← iteratedDeriv_one]; exact hsp_d 1 le_rfl (by omega)
      calc |deriv sp x| * |(sp x)⁻¹| ^ 2 ≤ Bs * 2 ^ 2 := by gcongr
        _ = B1 := by unfold B1; ring
        _ ≤ _ := (le_max_right B0 B1).trans (le_max_left _ _)
    | 2 =>
      have hopen : ∀ᶠ y in 𝓝 x, sp y ≠ 0 := hsp_sm.continuous.continuousAt.eventually_ne hsp_ne
      have hdeq : deriv (fun y => (sp y)⁻¹) =ᶠ[𝓝 x] fun y => -(deriv sp y * (sp y)⁻¹ ^ 2) :=
        hopen.mono fun y hy => by rw [(hinv_d y hy).deriv]; ring
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq]
      have hs1_d : HasDerivAt (deriv sp) (deriv (deriv sp) x) x :=
        ((contDiff_infty_iff_deriv.mp hsp_sm).2.differentiable (by simp) x).hasDerivAt
      have hi_d : HasDerivAt (fun y => (sp y)⁻¹ ^ 2) (2 * (sp x)⁻¹ * (-(deriv sp x) * (sp x)⁻¹ ^ 2)) x :=
        ((hinv_d x hsp_ne).fun_pow 2).congr_deriv (by ring)
      have htot := (hs1_d.fun_mul hi_d).neg
      have htot' : deriv (fun y => -(deriv sp y * (sp y)⁻¹ ^ 2)) x =
          -(deriv (deriv sp) x * (sp x)⁻¹ ^ 2 +
            deriv sp x * (2 * (sp x)⁻¹ * (-deriv sp x * (sp x)⁻¹ ^ 2))) := htot.deriv
      rw [htot']
      have hs1 : |deriv sp x| ≤ Bs := by rw [← iteratedDeriv_one]; exact hsp_d 1 le_rfl (by omega)
      have hs2 : |deriv (deriv sp) x| ≤ Bs := by
        have := hsp_d 2 (by omega) (by omega); rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
      have htri : |-(deriv (deriv sp) x * (sp x)⁻¹ ^ 2 +
          deriv sp x * (2 * (sp x)⁻¹ * (-deriv sp x * (sp x)⁻¹ ^ 2)))| ≤
          |deriv (deriv sp) x| * |(sp x)⁻¹| ^ 2 + 2 * |deriv sp x| ^ 2 * |(sp x)⁻¹| ^ 3 := by
        rw [abs_neg]
        refine (abs_add_le _ _).trans (add_le_add (by simp [abs_mul, abs_pow]) ?_)
        simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact le_of_eq (by ring)
      calc _ ≤ Bs * 2 ^ 2 + 2 * Bs ^ 2 * 2 ^ 3 := htri.trans (by gcongr)
        _ = B2 := by unfold B2; ring
        _ ≤ _ := (le_max_left B2 B3).trans (le_max_right _ _)
    | 3 =>
      have hopen : ∀ᶠ y in 𝓝 x, sp y ≠ 0 := hsp_sm.continuous.continuousAt.eventually_ne hsp_ne
      have hdeq1 : deriv (fun y => (sp y)⁻¹) =ᶠ[𝓝 x] fun y => -(deriv sp y * (sp y)⁻¹ ^ 2) :=
        hopen.mono fun y hy => by rw [(hinv_d y hy).deriv]; ring
      have hdeq2 : deriv (deriv (fun y => (sp y)⁻¹)) =ᶠ[𝓝 x]
          fun y => -(deriv (deriv sp) y) * (sp y)⁻¹ ^ 2 + 2 * (deriv sp y) ^ 2 * (sp y)⁻¹ ^ 3 := by
        filter_upwards [hdeq1.eventuallyEq_nhds, hopen] with y hy hny
        rw [hy.deriv_eq]
        have hs1_d := ((contDiff_infty_iff_deriv.mp hsp_sm).2.differentiable (by simp) y).hasDerivAt
        have hi_d := ((hinv_d y hny).fun_pow 2).congr_deriv (show (2 : ℝ) * (sp y)⁻¹ ^ (2 - 1) * (-deriv sp y * (sp y)⁻¹ ^ 2) =
          -(2 * deriv sp y * (sp y)⁻¹ ^ 3) by ring)
        exact ((hs1_d.fun_mul hi_d).neg).congr_deriv (by ring) |>.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdeq2.deriv_eq]
      have hs_d1 := ((contDiff_infty_iff_deriv.mp hsp_sm).2.differentiable (by simp) x).hasDerivAt
      have hs_d2 := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hsp_sm).2).2.differentiable (by simp) x).hasDerivAt
      have hi1 := hinv_d x hsp_ne
      have htot := ((hs_d2.neg).fun_mul (hi1.fun_pow 2)).add (((hs_d1.fun_pow 2).const_mul 2).fun_mul (hi1.fun_pow 3))
      have htot' : deriv (fun y => -(deriv (deriv sp) y) * (sp y)⁻¹ ^ 2 + 2 * (deriv sp y) ^ 2 * (sp y)⁻¹ ^ 3) x =
          -deriv (deriv (deriv sp)) x * (sp x)⁻¹ ^ 2 +
          -deriv (deriv sp) x * (2 * (sp x)⁻¹ ^ 1 * (-deriv sp x * (sp x)⁻¹ ^ 2)) +
          (2 * (2 * deriv sp x ^ 1 * deriv (deriv sp) x) * (sp x)⁻¹ ^ 3 +
          2 * deriv sp x ^ 2 * (3 * (sp x)⁻¹ ^ 2 * (-deriv sp x * (sp x)⁻¹ ^ 2))) := htot.deriv
      rw [htot']
      have hs1 : |deriv sp x| ≤ Bs := by rw [← iteratedDeriv_one]; exact hsp_d 1 le_rfl (by omega)
      have hs2 : |deriv (deriv sp) x| ≤ Bs := by
        have := hsp_d 2 (by omega) (by omega); rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
      have hs3 : |deriv (deriv (deriv sp)) x| ≤ Bs := by
        have := hsp_d 3 (by omega) (by omega); rwa [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at this
      have htri : |-deriv (deriv (deriv sp)) x * (sp x)⁻¹ ^ 2 +
          -deriv (deriv sp) x * (2 * (sp x)⁻¹ ^ 1 * (-deriv sp x * (sp x)⁻¹ ^ 2)) +
          (2 * (2 * deriv sp x ^ 1 * deriv (deriv sp) x) * (sp x)⁻¹ ^ 3 +
          2 * deriv sp x ^ 2 * (3 * (sp x)⁻¹ ^ 2 * (-deriv sp x * (sp x)⁻¹ ^ 2)))| ≤
          |deriv (deriv (deriv sp)) x| * |(sp x)⁻¹| ^ 2 +
          6 * |deriv (deriv sp) x| * |deriv sp x| * |(sp x)⁻¹| ^ 3 +
          6 * |deriv sp x| ^ 3 * |(sp x)⁻¹| ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        have h1 := abs_add_le (-deriv (deriv (deriv sp)) x * (sp x)⁻¹ ^ 2)
          (-deriv (deriv sp) x * (2 * (sp x)⁻¹ ^ 1 * (-deriv sp x * (sp x)⁻¹ ^ 2)))
        have h2 := abs_add_le (2 * (2 * deriv sp x ^ 1 * deriv (deriv sp) x) * (sp x)⁻¹ ^ 3)
          (2 * deriv sp x ^ 2 * (3 * (sp x)⁻¹ ^ 2 * (-deriv sp x * (sp x)⁻¹ ^ 2)))
        simp only [abs_mul, abs_neg, abs_pow, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1 h2 ⊢
        linarith
      calc _ ≤ Bs * 2 ^ 2 + 6 * Bs * Bs * 2 ^ 3 + 6 * Bs ^ 3 * 2 ^ 4 := htri.trans (by gcongr)
        _ = B3 := by unfold B3; ring
        _ ≤ _ := (le_max_right B2 B3).trans (le_max_right _ _)
  obtain ⟨Bi, hBi, hinv⟩ := hinv_bd
  refine ⟨8 * (16 * (1 + Bφ)) * Bi, by positivity, fun delta a v x hd hd1 ha hz j hj1 hj3 => ?_⟩
  let num : ℝ → ℝ := fun y => v + y ^ 2 * phi fast fold (delta * y)
  let invs : ℝ → ℝ := fun y => (a - slow (fold + delta * y))⁻¹
  have hnum_cd : ContDiff ℝ ∞ num :=
    contDiff_const.add ((contDiff_id.pow 2).mul (shape.phi_smooth.comp (contDiff_const.mul contDiff_id)))
  have hsp_pos : 1 / 2 ≤ a - slow (fold + delta * x) := hsp_lb (delta * x) a hz ha
  have hinvs_cd : ContDiffAt ℝ ∞ invs x := by
    have hsp_ne : a - slow (fold + delta * x) ≠ 0 := by linarith
    exact (contDiffAt_const.sub (control.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt).inv hsp_ne
  have hnum_bd (r : ℕ) (hr : r ≤ 3) : |iteratedDeriv r num x| ≤ 16 * (1 + Bφ) * (1 + |v| + x ^ 2) := by
    have hφ_d (m : ℕ) (hm : m ≤ 3) : |iteratedDeriv m (fun y => phi fast fold (delta * y)) x| ≤ Bφ := by
      have hlin := congrFun (iteratedDeriv_comp_const_mul (shape.phi_smooth.of_le (nat_le_withTop_infty m)) delta) x
      rw [hlin, abs_mul, abs_of_pos (pow_pos hd m)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.le hd1)).trans
        (hφ_bd (delta * x) (abs_le.mp hz) m hm)
    have hsum_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hprod_le : |iteratedDeriv r (fun y => y ^ 2 * phi fast fold (delta * y)) x| ≤
        16 * Bφ * (1 + x ^ 2) := by
      have hmul : iteratedDeriv r (fun y => y ^ 2 * phi fast fold (delta * y)) x =
          ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * iteratedDeriv i (fun y : ℝ => y ^ 2) x *
            iteratedDeriv (r - i) (fun y => phi fast fold (delta * y)) x :=
        iteratedDeriv_mul ((contDiff_id.pow 2).contDiffAt (x := x) |>.of_le (nat_le_withTop_infty r))
          (((shape.phi_smooth.comp (contDiff_const.mul contDiff_id)).of_le (nat_le_withTop_infty r)).contDiffAt)
      have hsq_d (m : ℕ) (hm : m ≤ 3) : |iteratedDeriv m (fun y : ℝ => y ^ 2) x| ≤ 2 * (1 + x ^ 2) := by
        match m with
        | 0 => rw [iteratedDeriv_zero, abs_of_nonneg (sq_nonneg x)]; linarith [sq_nonneg x]
        | 1 =>
          have hd1 : deriv (fun y : ℝ => y ^ 2) x = 2 * x := by
            have := (hasDerivAt_pow 2 x).deriv; simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using this
          rw [iteratedDeriv_one, hd1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        | 2 =>
          have : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := funext fun y => by
            have := (hasDerivAt_pow 2 y).deriv; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at this; exact this
          rw [iteratedDeriv_succ, iteratedDeriv_one, this, ((hasDerivAt_id' x).const_mul 2).deriv]
          simp; linarith [sq_nonneg x]
        | 3 =>
          have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := funext fun y => by
            have := (hasDerivAt_pow 2 y).deriv; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at this; exact this
          have h2 : deriv (fun y : ℝ => 2 * y) = fun _ => 2 := funext fun y =>
            (((hasDerivAt_id' y).const_mul 2).congr_deriv (mul_one 2)).deriv
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, deriv_const]
          rw [abs_zero]; positivity
      have hterm : ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * |iteratedDeriv i (fun y : ℝ => y ^ 2) x| *
          |iteratedDeriv (r - i) (fun y => phi fast fold (delta * y)) x| ≤
          (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (2 * (1 + x ^ 2) * Bφ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hm := mul_le_mul (hsq_d i (hi_le.trans hr)) (hφ_d (r - i) ((Nat.sub_le r i).trans hr))
          (abs_nonneg _) (by positivity)
        calc (r.choose i : ℝ) * |iteratedDeriv i (fun y : ℝ => y ^ 2) x| *
                |iteratedDeriv (r - i) (fun y => phi fast fold (delta * y)) x|
            = (r.choose i : ℝ) * (|iteratedDeriv i (fun y : ℝ => y ^ 2) x| *
                |iteratedDeriv (r - i) (fun y => phi fast fold (delta * y)) x|) := by ring
          _ ≤ (r.choose i : ℝ) * (2 * (1 + x ^ 2) * Bφ) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by exact_mod_cast Nat.sum_range_choose r
      have h2r : (2 : ℝ) ^ r ≤ 8 := (pow_le_pow_right₀ (by norm_num) hr).trans_eq (by norm_num)
      rw [hmul]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (hterm.trans ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (r.choose i : ℝ) from Nat.cast_nonneg _)]
      · rw [hch]
        calc (2 : ℝ) ^ r * (2 * (1 + x ^ 2) * Bφ) ≤ 8 * (2 * (1 + x ^ 2) * Bφ) :=
              mul_le_mul_of_nonneg_right h2r (by positivity)
          _ = 16 * Bφ * (1 + x ^ 2) := by ring
    have hadd : iteratedDeriv r num x = iteratedDeriv r (fun _ : ℝ => v) x +
        iteratedDeriv r (fun y => y ^ 2 * phi fast fold (delta * y)) x :=
      iteratedDeriv_add contDiffAt_const
        (((contDiff_id.pow 2).mul (shape.phi_smooth.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le (by simp))
    rw [hadd]
    refine (abs_add_le _ _).trans ?_
    have hv_bd : |iteratedDeriv r (fun _ : ℝ => v) x| ≤ 16 * (1 + |v| + x ^ 2) := by
      cases r with
      | zero => simp; linarith [sq_nonneg x, abs_nonneg v]
      | succ k => rw [iteratedDeriv_const]; simp; positivity
    have hpr_bd : 16 * Bφ * (1 + x ^ 2) ≤ 16 * Bφ * (1 + |v| + x ^ 2) := by
      have : 0 ≤ 16 * Bφ * |v| := by positivity
      linarith
    have htot := add_le_add hv_bd (hprod_le.trans hpr_bd)
    linarith
  have heq : slope fast slow fold (inner delta a) v = fun y => num y * invs y := by
    funext y; simp only [slope, numerator, speed, inner, num, invs, zero_add, one_mul, div_eq_mul_inv]
  rw [heq]
  have hleib : |iteratedDeriv j (fun y => num y * invs y) x| ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |iteratedDeriv i num x| * |iteratedDeriv (j - i) invs x| := by
    have h1 : iteratedDeriv j (fun y => num y * invs y) x =
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i num x * iteratedDeriv (j - i) invs x :=
      iteratedDeriv_mul (hnum_cd.contDiffAt.of_le (by simp)) (hinvs_cd.of_le (by simp))
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (j.choose i : ℝ) from Nat.cast_nonneg _)]
  refine hleib.trans ?_
  have hterm : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |iteratedDeriv i num x| * |iteratedDeriv (j - i) invs x| ≤
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (16 * (1 + Bφ) * (1 + |v| + x ^ 2) * Bi) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm := mul_le_mul (hnum_bd i (hi_le.trans hj3)) (hinv delta a x hd hd1 ha hz (j - i) ((Nat.sub_le j i).trans hj3))
      (abs_nonneg _) (by positivity)
    calc (j.choose i : ℝ) * |iteratedDeriv i num x| * |iteratedDeriv (j - i) invs x|
        = (j.choose i : ℝ) * (|iteratedDeriv i num x| * |iteratedDeriv (j - i) invs x|) := by ring
      _ ≤ (j.choose i : ℝ) * (16 * (1 + Bφ) * (1 + |v| + x ^ 2) * Bi) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have hch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
  have h2j : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj3).trans_eq (by norm_num)
  refine hterm.trans ?_
  rw [hch]
  calc (2 : ℝ) ^ j * (16 * (1 + Bφ) * (1 + |v| + x ^ 2) * Bi)
      ≤ 8 * (16 * (1 + Bφ) * (1 + |v| + x ^ 2) * Bi) := mul_le_mul_of_nonneg_right h2j (by positivity)
    _ = 8 * (16 * (1 + Bφ)) * Bi * (1 + |v| + x ^ 2) := by ring

/-! #### Regime A: smooth ODE reader, `∂_s^k X(s, v)` (`k = 1, 2, 3`), and tail `logOp` bounds -/

/-- Smooth dependence of `shot fast slow fold delta cap (s', a) v` in `(s', v)` on `[-cap, 0]`. -/
theorem regimeA_crossing_smooth {fast slow : ℝ → ℝ} {fold height lower upper delta a cap s : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta a cap) (hs : s ∈ Ioo 0 cap) :
    ∃ u : Plane × ℝ → ℝ,
      (∀ᶠ q : Plane in 𝓝 (s, 0), ∀ v ∈ Icc (-cap) 0,
        u (q, v) = shot fast slow fold delta cap (q.1, a) v ∧
        HasDerivAt (fun τ => u (q, τ)) (slope fast slow fold (inner delta a) v (u (q, v))) v) ∧
      (∀ v ∈ Icc (-cap) 0, SmoothAt u ((s, 0), v)) := by
  let tube : Set (Plane × Plane) := {q | (inner q.1.1 q.1.2, q.2) ∈ domain slow fold}
  let vec : Plane × Plane → Plane := fun q => rhs fast slow fold (inner q.1.1 q.1.2, q.2)
  have hlift_cd : ContDiff ℝ ∞ (fun q : Plane × Plane => (inner q.1.1 q.1.2, q.2)) := by
    unfold inner; fun_prop
  have hopen : IsOpen tube := (domain_open control).preimage hlift_cd.continuous
  have hsmooth : ContDiffOn ℝ ∞ vec tube :=
    (rhs_smooth shape control).comp hlift_cd.contDiffOn (fun _ h => h)
  let shiftPath : ℝ → Plane := fun t => (t - s, shot fast slow fold delta cap (s, a) (t - s))
  have harc0 := shot_spec shape control box (Ioo_subset_Icc_self hs)
  have hzero : (0 : ℝ) ∈ Icc (s - cap) s := ⟨by linarith [hs.2], hs.1.le⟩
  have hshift_mem (t : ℝ) (ht : t ∈ Icc (s - cap) s) : t - s ∈ Icc (-cap) 0 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsafe (t : ℝ) (ht : t ∈ Icc (s - cap) s) : ((delta, a), shiftPath t) ∈ tube :=
    harc0.regular box (hshift_mem t ht)
  have hsol : Follows (fun state => vec ((delta, a), state)) shiftPath (Icc (s - cap) s) := by
    intro t ht
    refine ((hasDerivAt_id' t).sub_const s).prodMk ?_
    have heq := harc0.equation (t - s) (hshift_mem t ht)
    simpa [shiftPath, Function.comp_def] using heq.scomp t ((hasDerivAt_id' t).sub_const s)
  obtain ⟨left, right, flow, win⟩ := smooth_window hopen hsmooth hzero hsafe hsol
  have hp0 : shiftPath 0 = (-s, 0) := by
    refine Prod.ext (by simp [shiftPath]) ?_
    simpa [shiftPath] using harc0.initial
  let u : Plane × ℝ → ℝ := fun qv => (flow ((delta, a), (-qv.1.1, 0)) (qv.2 + qv.1.1)).2
  have hseed_c : Continuous (fun q : Plane => ((delta, a), (-q.1, (0 : ℝ)))) := by fun_prop
  have hseed_cd : ContDiff ℝ ∞ (fun q : Plane => ((delta, a), (-q.1, (0 : ℝ)))) := by fun_prop
  have hseed_eq : ((delta, a), (-s, (0 : ℝ))) = ((delta, a), shiftPath 0) := by rw [hp0]
  have hnear_q : ∀ᶠ q : Plane in 𝓝 (s, 0),
      Runs vec tube left right flow ((delta, a), (-q.1, 0)) ∧
        ∀ time ∈ Ioo left right, ContDiffAt ℝ ∞
          (fun pair : ℝ × (Plane × Plane) => flow pair.2 pair.1)
          (time, ((delta, a), (-q.1, 0))) := by
    have ht : Tendsto (fun q : Plane => ((delta, a), (-q.1, (0 : ℝ)))) (𝓝 (s, 0))
        (𝓝 ((delta, a), shiftPath 0)) := by
      rw [← hseed_eq]; exact hseed_c.continuousAt
    exact ht.eventually win.nearby
  refine ⟨u, ?_, ?_⟩
  · have hs_ev : ∀ᶠ q : Plane in 𝓝 (s, 0),
        q.1 ∈ Ioo 0 cap ∧ left < q.1 - cap ∧ q.1 < right := by
      filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hs),
        (continuousAt_fst.sub continuousAt_const).eventually (isOpen_Ioi.mem_nhds win.before),
        continuousAt_fst.eventually (isOpen_Iio.mem_nhds win.after)] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hnear_q, hs_ev] with q hrun ⟨hq, hlq, hrq⟩ v hv
    have hqarc := shot_spec shape control box (Ioo_subset_Icc_self hq)
    let qPath : ℝ → Plane := fun t => (t - q.1, shot fast slow fold delta cap (q.1, a) (t - q.1))
    have hq0 : (0 : ℝ) ∈ Icc (q.1 - cap) q.1 := ⟨by linarith [hq.2], hq.1.le⟩
    have hqp0 : qPath 0 = (-q.1, 0) := by
      refine Prod.ext (by simp [qPath]) ?_
      simpa [qPath] using hqarc.initial
    have hqmem (t : ℝ) (ht : t ∈ Icc (q.1 - cap) q.1) : t - q.1 ∈ Icc (-cap) 0 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hqsafe (t : ℝ) (ht : t ∈ Icc (q.1 - cap) q.1) : ((delta, a), qPath t) ∈ tube :=
      hqarc.regular box (hqmem t ht)
    have hqsol : Follows (fun state => vec ((delta, a), state)) qPath (Icc (q.1 - cap) q.1) := by
      intro t ht
      refine ((hasDerivAt_id' t).sub_const q.1).prodMk ?_
      simpa [qPath, Function.comp_def] using
        (hqarc.equation (t - q.1) (hqmem t ht)).scomp t ((hasDerivAt_id' t).sub_const q.1)
    have ht_mem : v + q.1 ∈ Icc (q.1 - cap) q.1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have ht_oo : v + q.1 ∈ Ioo left right := ⟨by linarith [hv.1, hlq], by linarith [hv.2, hrq]⟩
    have hrun_q : Runs vec tube left right flow ((delta, a), qPath 0) := by
      have hr := hrun.1; rwa [← hqp0] at hr
    have hident := Runs.identify hrun_q hopen hsmooth hlq hrq hq0 hqsafe hqsol ht_mem
    have hval : u (q, v) = shot fast slow fold delta cap (q.1, a) v := by
      have h2 := congrArg Prod.snd hident
      simpa [u, qPath, hqp0] using h2
    have hfst : (flow ((delta, a), (-q.1, 0)) (v + q.1)).1 = v := by
      have h1 := congrArg Prod.fst hident
      simpa [qPath, hqp0] using h1
    refine ⟨hval, ?_⟩
    have hd : HasDerivAt (fun x => (flow ((delta, a), (-q.1, 0)) x).2)
        (slope fast slow fold (inner delta a) (flow ((delta, a), (-q.1, 0)) (v + q.1)).1
          (flow ((delta, a), (-q.1, 0)) (v + q.1)).2) (v + q.1) :=
      (hrun.1.2.1 (v + q.1) ht_oo).snd
    have hd' := hd.comp v ((hasDerivAt_id' v).add_const q.1)
    refine hd'.congr_deriv ?_
    simp only [mul_one, hfst, u]
  · intro v hv
    have hv_oo : v + s ∈ Ioo left right :=
      ⟨win.before.trans_le (by linarith [hv.1]), (by linarith [hv.2] : v + s ≤ s).trans_lt win.after⟩
    have hq_ev : ∀ᶠ qv : Plane × ℝ in 𝓝 ((s, 0), v),
        (Runs vec tube left right flow ((delta, a), (-qv.1.1, 0)) ∧
          ∀ time ∈ Ioo left right, ContDiffAt ℝ ∞
            (fun pair : ℝ × (Plane × Plane) => flow pair.2 pair.1)
            (time, ((delta, a), (-qv.1.1, 0)))) ∧
        qv.2 + qv.1.1 ∈ Ioo left right := by
      filter_upwards [continuousAt_fst.eventually hnear_q,
        (continuousAt_snd.add (continuousAt_fst.comp continuousAt_fst)).eventually
          (isOpen_Ioo.mem_nhds hv_oo)] with qv h1 h2
      exact ⟨h1, h2⟩
    refine hq_ev.mono fun qv ⟨hrun, htime⟩ => ?_
    have hc := hrun.2 (qv.2 + qv.1.1) htime
    have harg : ContDiffAt ℝ ∞
        (fun pair : Plane × ℝ => (pair.2 + pair.1.1, ((delta, a), (-pair.1.1, (0 : ℝ))))) qv :=
      (contDiffAt_snd.add (contDiffAt_fst.comp qv contDiffAt_fst)).prodMk
        (hseed_cd.contDiffAt.comp qv contDiffAt_fst)
    exact (hc.comp qv harg).snd

/-- Weighted linear ODE bound on `[-cap, 0]` for `W'(v) = r(v) * W(v) + f(v)` using `VariationBounds`. -/
theorem regimeA_linear_ode_bound {fast slow : ℝ → ℝ}
    {fold height lower upper delta a cap s small large I₀ F₀ : ℝ} {P : ℕ} {path W f : ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta a cap)
    (var : VariationBounds fast slow fold delta a cap s small large path)
    (hs1 : 1 ≤ s) (hsmall : 0 < small) (_hI₀ : 0 ≤ I₀) (hF₀ : 0 ≤ F₀)
    (_hWc : ContinuousOn W (Icc (-cap) 0)) (hfc : ContinuousOn f (Icc (-cap) 0))
    (hode : ∀ v ∈ Icc (-cap) 0, HasDerivAt W (linearRate fast slow fold delta a path v * W v + f v) v)
    (hinit : |W (-s)| ≤ I₀)
    (hfbd : ∀ τ ∈ Icc (-cap) 0, |f τ| ≤ F₀ * (1 + |τ|) ^ P * Real.exp (-(small * |depthPower (-τ) - depthPower s|))) :
    let K_int := 2 + (4 / small) * (1 + 4 * (P : ℝ) / small) ^ P
    ∀ v ∈ Icc (-cap) 0,
      |W v| ≤ 3 * Real.exp (4 * small) * (I₀ + K_int * F₀ * (1 + s) ^ P) *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
  intro K_int v hv
  set r : ℝ → ℝ := linearRate fast slow fold delta a path
  have hrc : ContinuousOn r (Icc (-cap) 0) := by
    have hcomp := (var.arc.response_continuous box shape control).add (var.arc.change_continuous box shape control)
    refine (hcomp.comp continuous_neg.continuousOn (fun t ht => depth_mem_of_level ht)).congr fun t ht => ?_
    have eq := linearRate_eq shape control (var.arc.drift_pos box (depth_mem_of_level ht))
    rwa [neg_neg] at eq
  have hs_mem : s ∈ Icc 0 cap := var.arc.whereAt
  have hs_le : -cap ≤ -s := neg_le_neg hs_mem.2
  have hs_neg : -s ≤ 0 := neg_nonpos.mpr hs_mem.1
  have hK_nn : 0 ≤ K_int := by unfold K_int; positivity
  have htri_exp (τ : ℝ) :
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|)) *
        Real.exp (-(small * |depthPower (-τ) - depthPower s|)) ≤
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) *
        Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |depthPower (-v) - depthPower s| ≤
        |depthPower (-v) - depthPower (-τ)| + |depthPower (-τ) - depthPower s| := by
      have := abs_add_le (depthPower (-v) - depthPower (-τ)) (depthPower (-τ) - depthPower s)
      simpa only [sub_add_sub_cancel] using this
    nlinarith [hsmall]
  have hint_pos (c_len : ℝ) (hc_nn : 0 ≤ c_len) :
      (∫ u in (0 : ℝ)..c_len, (1 + u) ^ P * Real.exp (-(small / 2 * u))) ≤
        (4 / small) * (1 + 4 * (P : ℝ) / small) ^ P := by
    have h := integral_pow_mul_exp_neg_le P (half_pos hsmall) le_rfl hc_nn
    have hrew1 : 2 / (small / 2) = 4 / small := by field_simp; ring
    have hrew2 : 2 * (P : ℝ) / (small / 2) = 4 * (P : ℝ) / small := by field_simp; ring
    rw [hrew1, hrew2, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact h
  have h1sP : 0 ≤ (1 + s) ^ P := pow_nonneg (by linarith) P
  rcases le_total (-s) v with hge | hle
  · have hsub : Icc (-s) v ⊆ Icc (-cap) 0 := Icc_subset_Icc hs_le hv.2
    have hfb := forward_bound hge (hrc.mono hsub) (hfc.mono hsub) (fun t ht => hode t (hsub ht))
    have hprop (τ : ℝ) (hτ : τ ∈ Icc (-s) v) :
        Real.exp (∫ σ in τ..v, r σ) ≤
          3 * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|)) := by
      have h1 := var.propagation (-τ) ⟨by linarith [hτ.2, hv.2], by linarith [hτ.1, hs_mem.2]⟩
        (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (Or.inr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      simpa only [neg_neg] using h1
    have hterm1 : Real.exp (∫ σ in (-s)..v, r σ) * |W (-s)| ≤
        3 * Real.exp (4 * small) * I₀ * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hp := hprop (-s) ⟨le_rfl, hge⟩
      rw [neg_neg] at hp
      exact (mul_le_mul hp hinit (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcont_l : ContinuousOn (fun τ => Real.exp (∫ σ in τ..v, r σ) * |f τ|) (Icc (-s) v) := by
      have hint_r : IntegrableOn r (uIcc (-s) v) volume := by
        rw [uIcc_of_le hge]; exact (hrc.mono hsub).integrableOn_compact isCompact_Icc
      have hP : ContinuousOn (fun τ => ∫ σ in τ..v, r σ) (Icc (-s) v) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := -s) hint_r
        rw [uIcc_of_le hge] at hprim
        have hc : ContinuousOn (fun _ : ℝ => ∫ σ in (-s)..v, r σ) (Icc (-s) v) := continuousOn_const
        refine (hc.sub hprim).congr fun τ hτ => ?_
        have h1' := hint_r.mono_set (s := uIcc (-s) τ) (by rw [uIcc_of_le hτ.1, uIcc_of_le hge]; exact Icc_subset_Icc_right hτ.2)
        have h2' := hint_r.mono_set (s := uIcc τ v) (by rw [uIcc_of_le hτ.2, uIcc_of_le hge]; exact Icc_subset_Icc_left hτ.1)
        change (∫ σ in τ..v, r σ) = (∫ σ in (-s)..v, r σ) - ∫ σ in (-s)..τ, r σ
        linarith [intervalIntegral.integral_add_adjacent_intervals h1'.intervalIntegrable h2'.intervalIntegrable]
      exact (Real.continuous_exp.comp_continuousOn hP).mul (hfc.mono hsub).abs
    let g_maj : ℝ → ℝ := fun τ =>
      (1 + s) ^ P * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|))
    have hg_cont : Continuous g_maj :=
      continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul
        ((depthPower_cont.comp continuous_neg).sub continuous_const).abs).neg))
    have hmaj_pt (τ : ℝ) (hτ : τ ∈ Icc (-s) v) :
        Real.exp (∫ σ in τ..v, r σ) * |f τ| ≤
          3 * Real.exp (4 * small) * F₀ * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) * g_maj τ := by
      have hp := hprop τ hτ
      have hfb' := hfbd τ (hsub hτ)
      have htau_le : 1 + |τ| ≤ 1 + s := by
        rw [abs_of_nonpos (hτ.2.trans hv.2)]; linarith [hτ.1]
      have hpow_le : (1 + |τ|) ^ P ≤ (1 + s) ^ P := pow_le_pow_left₀ (by positivity) htau_le P
      calc Real.exp (∫ σ in τ..v, r σ) * |f τ|
          ≤ (3 * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|))) *
              (F₀ * (1 + |τ|) ^ P * Real.exp (-(small * |depthPower (-τ) - depthPower s|))) :=
            mul_le_mul hp hfb' (abs_nonneg _) (by positivity)
        _ = 3 * Real.exp (4 * small) * F₀ * (1 + |τ|) ^ P *
              (Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|)) *
                Real.exp (-(small * |depthPower (-τ) - depthPower s|))) := by ring
        _ ≤ 3 * Real.exp (4 * small) * F₀ * (1 + s) ^ P *
              (Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) *
                Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (htri_exp τ) (by positivity) (by positivity)
        _ = _ := by unfold g_maj; ring
    have hint_g : (∫ τ in (-s)..v, g_maj τ) ≤ K_int * (1 + s) ^ P := by
      have heq_f : (∫ τ in (-s)..v, g_maj τ) ≤ ∫ τ in (-s)..0, g_maj τ := by
        have h1' := intervalIntegral.integral_add_adjacent_intervals
          (μ := MeasureTheory.volume) (hg_cont.intervalIntegrable (-s) v) (hg_cont.intervalIntegrable v 0)
        have hnn : 0 ≤ ∫ τ in v..0, g_maj τ :=
          intervalIntegral.integral_nonneg hv.2 fun τ _ => by unfold g_maj; positivity
        linarith only [h1', hnn]
      refine heq_f.trans ?_
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (hg_cont.intervalIntegrable (-s) (-1)) (hg_cont.intervalIntegrable (-1) 0)
      rw [← hsplit]
      have hb1 : (∫ τ in (-s)..(-1), g_maj τ) ≤ (4 / small) * (1 + 4 * (P : ℝ) / small) ^ P * (1 + s) ^ P := by
        have hle1 : (∫ τ in (-s)..(-1), g_maj τ) ≤
            (1 + s) ^ P * ∫ τ in (-s)..(-1), Real.exp (-(small / 2 * (τ + s))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable (-s) (-1))
            ((by fun_prop : Continuous fun τ => (1 + s) ^ P * Real.exp (-(small / 2 * (τ + s)))).intervalIntegrable (-s) (-1))
            fun τ hτ => ?_
          unfold g_maj
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (half_pos hsmall).le))) h1sP
          have hd := depthPower_distance (base := -τ) (depth := s) (by linarith [hτ.2]) (by linarith)
          have hsq : 1 ≤ √(-τ) := Real.one_le_sqrt.mpr (by linarith [hτ.2])
          have hdiff : |s - -τ| = τ + s := by rw [abs_of_nonneg (by linarith [hτ.1])]; ring
          rw [hdiff] at hd
          have hsym : |depthPower (-τ) - depthPower s| = |depthPower s - depthPower (-τ)| := abs_sub_comm _ _
          rw [hsym]
          have hts : 0 ≤ τ + s := by linarith [hτ.1]
          nlinarith [hd, hsq, hts]
        have hsub_u : (∫ τ in (-s)..(-1), Real.exp (-(small / 2 * (τ + s)))) =
            ∫ u in (0 : ℝ)..(s - 1), Real.exp (-(small / 2 * u)) := by
          simpa [show -s + s = 0 by ring, show -1 + s = s - 1 by ring] using
            intervalIntegral.integral_comp_add_right (fun u : ℝ => Real.exp (-(small / 2 * u))) s (a := -s) (b := -1)
        have h0 := integral_pow_mul_exp_neg_le 0 (half_pos hsmall) le_rfl (show (0 : ℝ) ≤ s - 1 by linarith)
        simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_div, add_zero, mul_one, neg_zero, Real.exp_zero] at h0
        have hrew : 2 / (small / 2) = 4 / small := by field_simp; ring
        rw [hrew] at h0
        have h4p : (0 : ℝ) ≤ 4 * (P : ℝ) / small := by positivity
        have h1_le : 1 ≤ (1 + 4 * (P : ℝ) / small) ^ P := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + 4 * (P : ℝ) / small)
        calc (∫ τ in (-s)..(-1), g_maj τ)
            ≤ (1 + s) ^ P * (4 / small) := hle1.trans (by rw [hsub_u]; exact mul_le_mul_of_nonneg_left h0 h1sP)
          _ ≤ (4 / small) * (1 + 4 * (P : ℝ) / small) ^ P * (1 + s) ^ P := by
              have : 0 ≤ (4 / small) * (1 + s) ^ P := mul_nonneg (by positivity) h1sP
              nlinarith
      have hb2 : (∫ τ in (-1)..0, g_maj τ) ≤ 2 * (1 + s) ^ P := by
        have hpt (τ : ℝ) (_ : τ ∈ Icc (-1 : ℝ) 0) : g_maj τ ≤ (1 + s) ^ P := by
          unfold g_maj
          have : Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          nlinarith [h1sP]
        have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num) (hg_cont.intervalIntegrable (-1) 0)
          intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        linarith only [h, h1sP]
      unfold K_int; linarith only [hb1, hb2]
    have hint_le : (∫ τ in (-s)..v, Real.exp (∫ σ in τ..v, r σ) * |f τ|) ≤
        3 * Real.exp (4 * small) * (K_int * F₀ * (1 + s) ^ P) *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hge
        (hcont_l.intervalIntegrable_of_Icc hge)
        ((hg_cont.const_mul _).intervalIntegrable (-s) v) hmaj_pt
      rw [intervalIntegral.integral_const_mul] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hint_g (by positivity)).trans_eq (by ring))
    exact hfb.trans ((add_le_add hterm1 hint_le).trans_eq (by ring))
  · have hsub : Icc v (-s) ⊆ Icc (-cap) 0 := Icc_subset_Icc hv.1 hs_neg
    have hbb := backward_bound hle (hrc.mono hsub) (hfc.mono hsub) (fun t ht => hode t (hsub ht))
    have hker (τ : ℝ) (hτ : τ ∈ Icc v (-s)) :
        Inward.kernel r v τ ≤
          3 * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|)) := by
      have heq_k : Inward.kernel r v τ = Real.exp (∫ σ in (-(-τ))..(-(-v)), r σ) := by
        simp only [Inward.kernel, neg_neg, intervalIntegral.integral_symm v τ]
      rw [heq_k]
      exact var.propagation (-τ) ⟨by linarith [hτ.2, hs_mem.1], by linarith [hτ.1, hv.1]⟩
        (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (Or.inl ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    have hterm1 : Inward.kernel r v (-s) * |W (-s)| ≤
        3 * Real.exp (4 * small) * I₀ * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hp := hker (-s) ⟨hle, le_rfl⟩
      rw [neg_neg] at hp
      exact (mul_le_mul hp hinit (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcont_l : ContinuousOn (fun τ => Inward.kernel r v τ * |f τ|) (Icc v (-s)) :=
      (Inward.kernel_continuous hle (hrc.mono hsub)).mul (hfc.mono hsub).abs
    let g_maj : ℝ → ℝ := fun τ =>
      (1 + s) ^ P * (1 + (-τ - s)) ^ P * Real.exp (-(small / 2 * (-τ - s)))
    have hg_cont : Continuous g_maj := by unfold g_maj; fun_prop
    have hmaj_pt (τ : ℝ) (hτ : τ ∈ Icc v (-s)) :
        Inward.kernel r v τ * |f τ| ≤
          3 * Real.exp (4 * small) * F₀ * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) * g_maj τ := by
      have hp := hker τ hτ
      have hfb' := hfbd τ (hsub hτ)
      have hdist : -τ - s ≤ |depthPower (-τ) - depthPower s| := by
        have hd := depthPower_distance (base := s) (depth := -τ) (by linarith) (by linarith [hτ.2])
        have hsq : 1 ≤ √s := Real.one_le_sqrt.mpr hs1
        have hdiff : |-τ - s| = -τ - s := abs_of_nonneg (by linarith [hτ.2])
        rw [hdiff] at hd; nlinarith [hd, hsq, show (0 : ℝ) ≤ -τ - s by linarith [hτ.2]]
      have htau_le : 1 + |τ| ≤ (1 + s) * (1 + (-τ - s)) := by
        rw [abs_of_nonpos (hτ.2.trans hs_neg)]
        have : 0 ≤ s * (-τ - s) := mul_nonneg (by linarith) (by linarith [hτ.2])
        linarith
      have hpow_le : (1 + |τ|) ^ P ≤ (1 + s) ^ P * (1 + (-τ - s)) ^ P := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htau_le P
      have hexp_le : Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) ≤
          Real.exp (-(small / 2 * (-τ - s))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hdist (half_pos hsmall).le))
      have h1 : 0 ≤ s := by linarith
      have hpos : 0 ≤ 3 * Real.exp (4 * small) * F₀ * ((1 + s) ^ P * (1 + (-τ - s)) ^ P) := by
        have := pow_nonneg (show 0 ≤ 1 + (-τ - s) by linarith [hτ.2]) P
        positivity
      calc Inward.kernel r v τ * |f τ|
          ≤ (3 * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|))) *
              (F₀ * (1 + |τ|) ^ P * Real.exp (-(small * |depthPower (-τ) - depthPower s|))) :=
            mul_le_mul hp hfb' (abs_nonneg _) (by positivity)
        _ = 3 * Real.exp (4 * small) * F₀ * (1 + |τ|) ^ P *
              (Real.exp (-(small / 2 * |depthPower (-v) - depthPower (-τ)|)) *
                Real.exp (-(small * |depthPower (-τ) - depthPower s|))) := by ring
        _ ≤ 3 * Real.exp (4 * small) * F₀ * ((1 + s) ^ P * (1 + (-τ - s)) ^ P) *
              (Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) *
                Real.exp (-(small / 2 * (-τ - s)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              ((htri_exp τ).trans (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le))
              (by positivity) hpos
        _ = _ := by unfold g_maj; ring
    have hint_g : (∫ τ in v..(-s), g_maj τ) ≤ K_int * (1 + s) ^ P := by
      have hsub_eq : (∫ τ in v..(-s), g_maj τ) =
          (1 + s) ^ P * ∫ u in (0 : ℝ)..(-v - s), (1 + u) ^ P * Real.exp (-(small / 2 * u)) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => (1 + u) ^ P * Real.exp (-(small / 2 * u))) (-s) (a := v) (b := -s)
        have hrew : (fun τ : ℝ => g_maj τ) =
            fun τ : ℝ => (1 + s) ^ P * ((1 + (-s - τ)) ^ P * Real.exp (-(small / 2 * (-s - τ)))) := by
          funext τ; unfold g_maj; ring_nf
        rw [hrew, intervalIntegral.integral_const_mul, hcomp]
        simp only [sub_self, show -s - v = -v - s by ring]
      rw [hsub_eq]
      have h0 := hint_pos (-v - s) (by linarith)
      calc (1 + s) ^ P * ∫ u in (0 : ℝ)..(-v - s), (1 + u) ^ P * Real.exp (-(small / 2 * u))
          ≤ (1 + s) ^ P * ((4 / small) * (1 + 4 * (P : ℝ) / small) ^ P) :=
            mul_le_mul_of_nonneg_left h0 h1sP
        _ ≤ K_int * (1 + s) ^ P := by unfold K_int; linarith [h1sP]
    have hint_le : (∫ τ in v..(-s), Inward.kernel r v τ * |f τ|) ≤
        3 * Real.exp (4 * small) * (K_int * F₀ * (1 + s) ^ P) *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
        (hcont_l.intervalIntegrable_of_Icc hle)
        ((hg_cont.const_mul _).intervalIntegrable v (-s)) hmaj_pt
      rw [intervalIntegral.integral_const_mul] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hint_g (by positivity)).trans_eq (by ring))
    exact hbb.trans ((add_le_add hterm1 hint_le).trans_eq (by ring))

/-- `dirDeriv` along `k` copies of `(1, 0)` on `Plane` equals `iteratedDeriv k` along the first coordinate. -/
theorem dirDeriv_replicate_fst_eq_iteratedDeriv (f : Plane → ℝ) (k : ℕ) (s : ℝ)
    (hf : SmoothAt f (s, 0)) :
    dirDeriv (List.replicate k ((1 : ℝ), (0 : ℝ))) f (s, 0) =
      iteratedDeriv k (fun s' => f (s', 0)) s := by
  induction k generalizing s with
  | zero => simp [dirDeriv]
  | succ k ih =>
    have hsm := dirDeriv_smooth (vs := List.replicate k ((1 : ℝ), (0 : ℝ))) hf
    have heq : (fun s' : ℝ => dirDeriv (List.replicate k ((1 : ℝ), (0 : ℝ))) f (s', 0)) =ᶠ[𝓝 s]
        iteratedDeriv k (fun s' => f (s', 0)) := by
      have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (ht.eventually hf.eventually).mono fun s' hs' => ih s' hs'
    rw [List.replicate_succ, iteratedDeriv_succ, ← Filter.EventuallyEq.deriv_eq heq]
    have hlin : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))
    have hc := (hsm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin
    exact hc.deriv.symm

/-- Smoothness of `∂_x^j slope (inner delta a) τ x` for all `j : ℕ` where `speed > 0`. -/
private theorem regimeA_slope_partial_smooth {fast slow : ℝ → ℝ}
    {fold height lower upper delta a τ x : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hpos : 0 < speed slow fold (inner delta a) x) :
    SmoothAt (fun q : ℝ × ℝ => slope fast slow fold (inner delta a) q.1 q.2) (τ, x) ∧
    ∀ j : ℕ, ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => iteratedDeriv j (slope fast slow fold (inner delta a) q.1) q.2) (τ, x) := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < speed slow fold (inner delta a) q.2} := by
    have := control.smooth.continuous
    refine isOpen_lt continuous_const ?_; unfold speed inner; fun_prop
  have hcd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => slope fast slow fold (inner delta a) q.1 q.2)
      {q : ℝ × ℝ | 0 < speed slow fold (inner delta a) q.2} := by
    have hph := shape.phi_smooth
    have hsc := control.smooth
    exact ContDiffOn.fun_div (by unfold numerator inner; fun_prop) (by unfold speed inner; fun_prop)
      (fun q hq => (show 0 < speed slow fold (inner delta a) q.2 from hq).ne')
  have hsm : SmoothAt (fun q : ℝ × ℝ => slope fast slow fold (inner delta a) q.1 q.2) (τ, x) :=
    SmoothAt.of_contDiffOn hopen hcd hpos
  refine ⟨hsm, fun j => ?_⟩
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hsm.self
  | succ j ih =>
    have hps := partial_smooth (func := fun t : ℝ =>
      iteratedDeriv j (slope fast slow fold (inner delta a) t)) ih
    simpa only [iteratedDeriv_succ] using hps

/-- Variational ODEs for `W m τ := iteratedDeriv m (fun s' => u ((s', 0), τ)) s` (`m = 1, 2, 3`). -/
private theorem regimeA_deriv_ode {fast slow : ℝ → ℝ}
    {fold height lower upper delta a cap s τ : ℝ} {u : Plane × ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hu_eq : ∀ᶠ q : Plane in 𝓝 (s, 0), ∀ v ∈ Icc (-cap) 0,
      u (q, v) = X q.1 v ∧
      HasDerivAt (fun t => u (q, t)) (slope fast slow fold (inner delta a) v (u (q, v))) v)
    (hu_sm : ∀ v ∈ Icc (-cap) 0, SmoothAt u ((s, 0), v))
    (hτ : τ ∈ Icc (-cap) 0) (hpos : 0 < speed slow fold (inner delta a) (X s τ)) :
    let G : ℝ → ℝ → ℝ := slope fast slow fold (inner delta a)
    let W : ℕ → ℝ → ℝ := fun m t => iteratedDeriv m (fun s' => u ((s', 0), t)) s
    HasDerivAt (W 1) (deriv (G τ) (X s τ) * W 1 τ) τ ∧
    HasDerivAt (W 2) (deriv (G τ) (X s τ) * W 2 τ + iteratedDeriv 2 (G τ) (X s τ) * W 1 τ ^ 2) τ ∧
    HasDerivAt (W 3) (deriv (G τ) (X s τ) * W 3 τ +
      (3 * iteratedDeriv 2 (G τ) (X s τ) * W 1 τ * W 2 τ +
        iteratedDeriv 3 (G τ) (X s τ) * W 1 τ ^ 3)) τ := by
  intro G W
  have ⟨hG_sm, hG_j⟩ := regimeA_slope_partial_smooth shape control hpos (τ := τ)
  have hu_s : u ((s, 0), τ) = X s τ := (hu_eq.self_of_nhds τ hτ).1
  have hu_sm_p : SmoothAt (fun q : Plane => u (q, τ)) (s, 0) :=
    (hu_sm τ hτ).comp (f := fun q : Plane => (q, τ))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ (s, 0)))
  have hG_sm_x : ∀ᶠ x in 𝓝 (X s τ), ContDiffAt ℝ ∞ (G τ) x := by
    have ht : Tendsto (fun x : ℝ => (τ, x)) (𝓝 (X s τ)) (𝓝 (τ, X s τ)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually hG_sm.eventually).mono fun x hx =>
      hx.self.comp x (f := fun y : ℝ => (τ, y)) (contDiffAt_const.prodMk contDiffAt_id)
  have hG_sm_q : SmoothAt (fun q : Plane => G τ (u (q, τ))) (s, 0) := by
    have h1 : SmoothAt (fun x : ℝ => G τ x) (u ((s, 0), τ)) := by
      rw [hu_s]; exact hG_sm_x.mono fun _ hx => hx
    exact SmoothAt.comp (g := G τ) (f := fun q : Plane => u (q, τ)) h1 hu_sm_p
  have hW_d (m : ℕ) : HasDerivAt (W m) (iteratedDeriv m (fun s' => G τ (u ((s', 0), τ))) s) τ := by
    have hode_ev : ∀ᶠ q : Plane in 𝓝 (s, 0),
        HasDerivAt (fun t => u (q, t)) (G τ (u (q, τ))) τ :=
      hu_eq.mono fun q hq => (hq τ hτ).2
    have h1 := dirDeriv_hasDerivAt_time (vs := List.replicate m ((1 : ℝ), (0 : ℝ)))
      (rhs := fun qt => G qt.2 (u qt)) (hu_sm τ hτ) hode_ev
    rw [dirDeriv_replicate_fst_eq_iteratedDeriv (fun q => G τ (u (q, τ))) m s hG_sm_q] at h1
    have hpath_ev : (fun t => dirDeriv (List.replicate m ((1 : ℝ), (0 : ℝ)))
        (fun q => u (q, t)) (s, 0)) =ᶠ[𝓝 τ] W m :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hu_sm τ hτ).eventually).mono
        fun t ht => dirDeriv_replicate_fst_eq_iteratedDeriv (fun q => u (q, t)) m s
          (ht.comp (f := fun q : Plane => (q, t))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t _)))
    exact h1.congr_of_eventuallyEq hpath_ev.symm
  let g : ℝ → ℝ := G τ
  let φ : ℝ → ℝ := fun s' => u ((s', 0), τ)
  have hφ_sm : ∀ᶠ s' in 𝓝 s, ContDiffAt ℝ ∞ φ s' := by
    have ht : Tendsto (fun s' : ℝ => ((s', (0 : ℝ)), τ)) (𝓝 s) (𝓝 ((s, 0), τ)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    exact (ht.eventually (hu_sm τ hτ)).mono fun s' hs' =>
      hs'.comp s' (f := fun r : ℝ => ((r, (0 : ℝ)), τ))
        ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  have hφ_tend : Tendsto φ (𝓝 s) (𝓝 (X s τ)) :=
    hu_s ▸ hφ_sm.self_of_nhds.continuousAt.tendsto
  have h1_ev : ∀ᶠ s' in 𝓝 s, deriv (fun r => g (φ r)) s' = deriv g (φ s') * deriv φ s' := by
    filter_upwards [hφ_sm, hφ_tend.eventually hG_sm_x] with s' hs' hgs'
    exact ((hgs'.differentiableAt (by simp)).hasDerivAt.comp s'
      (hs'.differentiableAt (by simp)).hasDerivAt).deriv
  have hd_cd {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hg1_d : ∀ᶠ x in 𝓝 (X s τ), HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    filter_upwards [hG_sm_x] with x hx
    rw [show iteratedDeriv 2 g x = deriv (deriv g) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((hd_cd hx).differentiableAt (by simp)).hasDerivAt
  have hφ1_d : ∀ᶠ s' in 𝓝 s, HasDerivAt (deriv φ) (iteratedDeriv 2 φ s') s' := by
    filter_upwards [hφ_sm] with s' hs'
    rw [show iteratedDeriv 2 φ s' = deriv (deriv φ) s' by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((hd_cd hs').differentiableAt (by simp)).hasDerivAt
  have h2_ev : ∀ᶠ s' in 𝓝 s,
      iteratedDeriv 2 (fun r => g (φ r)) s' =
        deriv g (φ s') * iteratedDeriv 2 φ s' + iteratedDeriv 2 g (φ s') * deriv φ s' ^ 2 := by
    filter_upwards [h1_ev.eventually_nhds, hφ_sm, hφ1_d, hφ_tend.eventually hg1_d] with s' h1e hs' hφd hgd
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1e]
    have hcomp : HasDerivAt (fun r => deriv g (φ r)) (iteratedDeriv 2 g (φ s') * deriv φ s') s' :=
      hgd.comp s' (hs'.differentiableAt (by simp)).hasDerivAt
    exact (hcomp.mul hφd).deriv.trans (by ring)
  have hg2_cd : ContDiffAt ℝ ∞ (iteratedDeriv 2 g) (X s τ) :=
    (hG_j 2).comp (X s τ) (f := fun y : ℝ => (τ, y)) (contDiffAt_const.prodMk contDiffAt_id)
  have hg2_d : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g (X s τ)) (X s τ) := by
    have h : HasDerivAt (iteratedDeriv 2 g) (deriv (iteratedDeriv 2 g) (X s τ)) (X s τ) :=
      (hg2_cd.differentiableAt (by simp)).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hφ2_cd : ContDiffAt ℝ ∞ (iteratedDeriv 2 φ) s := by
    have h2 : ContDiffAt ℝ ∞ (deriv (deriv φ)) s := hd_cd (hd_cd hφ_sm.self_of_nhds)
    simpa only [show iteratedDeriv 2 φ = deriv (deriv φ) by funext r; rw [iteratedDeriv_succ, iteratedDeriv_one]] using h2
  have hφ2_d : HasDerivAt (iteratedDeriv 2 φ) (W 3 τ) s := by
    have : W 3 τ = deriv (iteratedDeriv 2 φ) s := by simp [W, φ, iteratedDeriv_succ]
    rw [this]; exact (hφ2_cd.differentiableAt (by simp)).hasDerivAt
  have hφs : φ s = X s τ := hu_s
  refine ⟨?_, ?_, ?_⟩
  · refine (hW_d 1).congr_deriv ?_
    change iteratedDeriv 1 (fun r => g (φ r)) s = _
    rw [iteratedDeriv_one, h1_ev.self_of_nhds, hφs,
      show deriv φ s = W 1 τ by simp [W, φ, iteratedDeriv_one]]
  · refine (hW_d 2).congr_deriv ?_
    change iteratedDeriv 2 (fun r => g (φ r)) s = _
    rw [h2_ev.self_of_nhds, hφs,
      show deriv φ s = W 1 τ by simp [W, φ, iteratedDeriv_one],
      show iteratedDeriv 2 φ s = W 2 τ from rfl]
  · refine (hW_d 3).congr_deriv ?_
    change iteratedDeriv 3 (fun r => g (φ r)) s = _
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h2_ev]
    have hφ_d0 : HasDerivAt φ (W 1 τ) s := by
      have : W 1 τ = deriv φ s := by simp [W, φ, iteratedDeriv_one]
      rw [this]; exact (hφ_sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hg1_at : HasDerivAt (deriv g) (iteratedDeriv 2 g (φ s)) (φ s) := by
      rw [hφs]; exact hg1_d.self_of_nhds
    have hg2_at : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g (φ s)) (φ s) := by
      rw [hφs]; exact hg2_d
    have ht1 := (hg1_at.comp s hφ_d0).mul hφ2_d
    have ht2 := (hg2_at.comp s hφ_d0).mul (hφ1_d.self_of_nhds.pow 2)
    have hsum : HasDerivAt (fun r => deriv g (φ r) * iteratedDeriv 2 φ r +
        iteratedDeriv 2 g (φ r) * deriv φ r ^ 2) _ s := ht1.add ht2
    refine hsum.deriv.trans ?_
    simp only [Nat.cast_ofNat, Function.comp_def, Pi.pow_apply, hφs,
      show deriv φ s = W 1 τ by simp [W, φ, iteratedDeriv_one],
      show iteratedDeriv 2 φ s = W 2 τ from rfl]
    dsimp only [g]; ring

/-- Initial bounds on `W 1 (-s), W 2 (-s), W 3 (-s)` from differentiating `u ((s', 0), -s') = 0`. -/
private theorem regimeA_init_bounds {fast slow : ℝ → ℝ}
    {fold height lower upper delta a cap s M_G : ℝ} {u : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta a cap)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs : s ∈ Ioo 1 cap) (hMG_nn : 0 ≤ M_G)
    (hsp0 : 1 / 2 ≤ a - slow fold)
    (hG2_0 : |iteratedDeriv 2 (slope fast slow fold (inner delta a) (-s)) 0| ≤ 10 * M_G * (1 + s))
    (hu_eq : ∀ᶠ q : Plane in 𝓝 (s, 0), ∀ v ∈ Icc (-cap) 0,
      u (q, v) = shot fast slow fold delta cap (q.1, a) v ∧
      HasDerivAt (fun t => u (q, t)) (slope fast slow fold (inner delta a) v (u (q, v))) v)
    (hu_sm : ∀ v ∈ Icc (-cap) 0, SmoothAt u ((s, 0), v)) :
    let B_s : ℝ := |deriv slow fold|
    let W : ℕ → ℝ → ℝ := fun m t => iteratedDeriv m (fun s' => u ((s', 0), t)) s
    |W 1 (-s)| ≤ 2 * (1 + s) ∧
    |W 2 (-s)| ≤ (2 + 8 * B_s) * (1 + s) ^ 2 ∧
    |W 3 (-s)| ≤ (16 * B_s + 4 * B_s * (2 + 8 * B_s) + 40 * M_G) * (1 + s) ^ 3 := by
  intro B_s W
  set G : ℝ → ℝ → ℝ := slope fast slow fold (inner delta a)
  have hsp0_pos : 0 < a - slow fold := by linarith
  set c0 : ℝ := 1 / (a - slow fold)
  set b0 : ℝ := delta * deriv slow fold / (a - slow fold) ^ 2
  have hc0_pos : 0 < c0 := div_pos zero_lt_one hsp0_pos
  have hc0_le : c0 ≤ 2 := by show 1 / (a - slow fold) ≤ 2; rw [div_le_iff₀ hsp0_pos]; linarith
  have hb0_le : |b0| ≤ 4 * B_s := by
    show |delta * deriv slow fold / (a - slow fold) ^ 2| ≤ 4 * |deriv slow fold|
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (sq_pos_of_pos hsp0_pos),
      div_le_iff₀ (sq_pos_of_pos hsp0_pos)]
    have hsq : 1 / 4 ≤ (a - slow fold) ^ 2 := by nlinarith
    have h1 : delta * |deriv slow fold| ≤ |deriv slow fold| := by nlinarith [abs_nonneg (deriv slow fold)]
    nlinarith [abs_nonneg (deriv slow fold)]
  have hG_zero_eq (τ : ℝ) : G τ 0 = c0 * τ := by
    simp [G, slope, numerator, speed, inner, c0]; ring
  have hGx_zero_eq (τ : ℝ) : deriv (G τ) 0 = b0 * τ := by
    have hphi_d : HasDerivAt (fun x => phi fast fold (delta * x)) (deriv (phi fast fold) 0 * delta) 0 := by
      have hd0 : HasDerivAt (phi fast fold) (deriv (phi fast fold) 0) (delta * 0) := by
        simpa only [mul_zero] using (shape.phi_smooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact hd0.comp 0 ((hasDerivAt_id' 0).const_mul delta) |>.congr_deriv (by ring)
    have hnum_d : HasDerivAt (fun x => numerator fast fold (inner delta a) τ x) 0 0 := by
      have hsq_d : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa [numerator, inner] using (hsq_d.mul hphi_d).const_add τ
    have hden_d : HasDerivAt (fun x => speed slow fold (inner delta a) x) (-(delta * deriv slow fold)) 0 := by
      have hd0 : DifferentiableAt ℝ slow (fold + delta * 0) :=
        (control.smooth.contDiffAt.differentiableAt (by simp))
      have hsd := hd0.hasDerivAt.comp 0 (((hasDerivAt_id' 0).const_mul delta).const_add fold)
      simpa [speed, inner, mul_comm] using hsd.const_sub a
    have hdiv := hnum_d.div hden_d (by simpa [speed, inner] using hsp0_pos.ne')
    refine hdiv.deriv.trans ?_
    simp [numerator, speed, inner, b0]; ring
  have hG_diff_0 (τ : ℝ) : DifferentiableAt ℝ (G τ) 0 := by
    have hsm := (regimeA_slope_partial_smooth shape control (delta := delta) (a := a) (τ := τ) (x := 0)
      (by simpa [speed, inner] using hsp0_pos)).1
    exact (hsm.self.comp 0 (f := fun x : ℝ => (τ, x)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hs_mem : -s ∈ Icc (-cap) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let U : ℝ × ℝ → ℝ := fun qt => u ((qt.1, (0 : ℝ)), qt.2)
  have hU_sm : SmoothAt U (s, -s) :=
    (hu_sm (-s) hs_mem).comp (f := fun qt : ℝ × ℝ => ((qt.1, (0 : ℝ)), qt.2))
      (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const 0 (s, -s))).prodMk
        (SmoothAt.of_contDiff contDiff_snd))
  let p1 : ℝ × ℝ → ℝ := fun qt => fderiv ℝ U qt (1, 0)
  let p2 : ℝ × ℝ → ℝ := fun qt => fderiv ℝ p1 qt (1, 0)
  let p3 : ℝ × ℝ → ℝ := fun qt => fderiv ℝ p2 qt (1, 0)
  have hp1_sm : SmoothAt p1 (s, -s) := hU_sm.fderiv_apply (1, 0)
  have hp2_sm : SmoothAt p2 (s, -s) := hp1_sm.fderiv_apply (1, 0)
  have hp_eq (q : ℝ × ℝ) (hq : SmoothAt U q) :
      p1 q = deriv (fun r => U (r, q.2)) q.1 ∧
      p2 q = iteratedDeriv 2 (fun r => U (r, q.2)) q.1 ∧
      p3 q = iteratedDeriv 3 (fun r => U (r, q.2)) q.1 := by
    have h1_ev (t : ℝ) (ht : SmoothAt U (t, q.2)) : p1 (t, q.2) = deriv (fun r => U (r, q.2)) t := by
      have hl : HasDerivAt (fun r : ℝ => (r, q.2)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.2)
      exact ((ht.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl).deriv.symm
    have h2_ev (t : ℝ) (ht : SmoothAt U (t, q.2)) : p2 (t, q.2) = iteratedDeriv 2 (fun r => U (r, q.2)) t := by
      have hl : HasDerivAt (fun r : ℝ => (r, q.2)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.2)
      have h1d := ((ht.fderiv_apply (1, 0)).self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
      have heq_r : (fun r => p1 (r, q.2)) =ᶠ[𝓝 t] deriv (fun r => U (r, q.2)) :=
        ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually ht.eventually).mono
          fun r hr => h1_ev r hr
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← Filter.EventuallyEq.deriv_eq heq_r]
      exact h1d.deriv.symm
    have h3 : p3 q = iteratedDeriv 3 (fun r => U (r, q.2)) q.1 := by
      have hl : HasDerivAt (fun r : ℝ => (r, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      have h2d := (((hq.fderiv_apply (1, 0)).fderiv_apply (1, 0)).self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 hl
      have heq_r : (fun r => p2 (r, q.2)) =ᶠ[𝓝 q.1] iteratedDeriv 2 (fun r => U (r, q.2)) :=
        ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hq.eventually).mono
          fun r hr => h2_ev r hr
      rw [iteratedDeriv_succ, ← Filter.EventuallyEq.deriv_eq heq_r]
      exact h2d.deriv.symm
    exact ⟨h1_ev q.1 hq, h2_ev q.1 hq, h3⟩
  have hdiag_sm : Tendsto (fun s' : ℝ => (s', -s')) (𝓝 s) (𝓝 (s, -s)) :=
    tendsto_id.prodMk_nhds tendsto_id.neg
  have hdiag_zero : ∀ᶠ s' in 𝓝 s, U (s', -s') = 0 := by
    have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hmem : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo 0 cap := isOpen_Ioo.mem_nhds ⟨zero_lt_one.trans hs.1, hs.2⟩
    filter_upwards [ht.eventually hu_eq, hmem] with s' hs' hms'
    have harc' := shot_spec shape control box (Ioo_subset_Icc_self hms')
    exact (hs' (-s') ⟨by linarith [hms'.2], by linarith [hms'.1]⟩).1.trans harc'.initial
  have hdiag_ode : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, -s),
      HasDerivAt (fun t => U (q.1, t)) (G q.2 (U q)) q.2 := by
    have hf : Tendsto (fun q : ℝ × ℝ => (q.1, (0 : ℝ))) (𝓝 (s, -s)) (𝓝 (s, 0)) :=
      continuousAt_fst.prodMk tendsto_const_nhds
    have hq2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, -s), q.2 ∈ Icc (-cap) 0 :=
      continuousAt_snd.eventually (Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1]))
    filter_upwards [hf.eventually hu_eq, hq2] with q hq hqm
    exact (hq q.2 hqm).2
  have hp1_diag : ∀ᶠ s' in 𝓝 s, p1 (s', -s') = -c0 * s' := by
    filter_upwards [hdiag_zero.eventually_nhds, hdiag_sm.eventually hU_sm.eventually,
      hdiag_sm.eventually hdiag_ode, hdiag_zero] with s' hdz hsu hode hz
    have hline : HasDerivAt (fun r : ℝ => (r, -r)) ((1 : ℝ), (-1 : ℝ)) s' :=
      (hasDerivAt_id' s').prodMk (hasDerivAt_id' s').neg
    have hc0 : HasDerivAt (fun r : ℝ => U (r, -r)) (fderiv ℝ U (s', -s') (1, -1)) s' :=
      (hsu.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, -r)) s' hline
    have h0 := hc0.unique ((hasDerivAt_const s' (0 : ℝ)).congr_of_eventuallyEq (hdz.mono fun _ h => h))
    have hsplit : ((1 : ℝ), (-1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_sub] at h0
    have htau : fderiv ℝ U (s', -s') (0, 1) = G (-s') (U (s', -s')) :=
      ((hsu.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (-s')
        ((hasDerivAt_const (-s') s').prodMk (hasDerivAt_id' (-s')))).unique hode
    have : p1 (s', -s') = fderiv ℝ U (s', -s') (0, 1) := by dsimp [p1]; linarith
    rw [this, htau, hz, hG_zero_eq (-s')]; ring
  have hp1_tau : ∀ᶠ s' in 𝓝 s, fderiv ℝ p1 (s', -s') (0, 1) = b0 * c0 * s' ^ 2 := by
    filter_upwards [hdiag_sm.eventually hU_sm.eventually,
      hdiag_sm.eventually hdiag_ode.eventually_nhds,
      hdiag_zero, hp1_diag] with s' hsu hode_nhds hz hp1v
    have hode_r : ∀ᶠ r in 𝓝 s', HasDerivAt (fun t => U (r, t)) (G (-s') (U (r, -s'))) (-s') :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hode_nhds
    have hdd := dirDeriv_hasDerivAt_time (u := U) (rhs := fun qt : ℝ × ℝ => G qt.2 (U qt))
      (p := s') (t := -s') (vs := [(1 : ℝ)]) hsu hode_r
    have hEq_t : (fun t => dirDeriv [(1 : ℝ)] (fun r => U (r, t)) s') =ᶠ[𝓝 (-s')]
        fun t => p1 (s', t) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually hsu.eventually]
        with t ht
      have hd1 : HasDerivAt (fun r => U (r, t)) (p1 (s', t)) s' :=
        (ht.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, t)) s'
          ((hasDerivAt_id' s').prodMk (hasDerivAt_const s' t))
      change fderiv ℝ (fun r => U (r, t)) s' 1 = p1 (s', t)
      rw [hd1.hasFDerivAt.fderiv]; simp
    have ht1 : HasDerivAt (fun t => p1 (s', t)) (fderiv ℝ p1 (s', -s') (0, 1)) (-s') :=
      ((hsu.fderiv_apply (1, 0)).self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (-s')
        ((hasDerivAt_const (-s') s').prodMk (hasDerivAt_id' (-s')))
    have hUr_d : HasDerivAt (fun r => U (r, -s')) (p1 (s', -s')) s' :=
      (hsu.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, -s')) s'
        ((hasDerivAt_id' s').prodMk (hasDerivAt_const s' (-s')))
    have hGr_d : HasDerivAt (fun r => G (-s') (U (r, -s'))) (deriv (G (-s')) 0 * p1 (s', -s')) s' := by
      have hg0 : HasDerivAt (G (-s')) (deriv (G (-s')) 0) (U (s', -s')) := by
        rw [hz]; exact (hG_diff_0 (-s')).hasDerivAt
      exact hg0.comp s' hUr_d
    have hrhs_eq : dirDeriv [(1 : ℝ)] (fun r => G (-s') (U (r, -s'))) s' =
        deriv (G (-s')) 0 * p1 (s', -s') := by
      change fderiv ℝ (fun r => G (-s') (U (r, -s'))) s' 1 = _
      rw [hGr_d.hasFDerivAt.fderiv]; simp
    rw [(ht1.congr_of_eventuallyEq hEq_t).unique hdd, hrhs_eq, hGx_zero_eq (-s'), hp1v]; ring
  have hp2_diag : ∀ᶠ s' in 𝓝 s, p2 (s', -s') = -c0 + b0 * c0 * s' ^ 2 := by
    filter_upwards [hp1_diag.eventually_nhds, hdiag_sm.eventually hp1_sm.eventually, hp1_tau]
      with s' h1e hs1 htau
    have hline : HasDerivAt (fun r : ℝ => (r, -r)) ((1 : ℝ), (-1 : ℝ)) s' :=
      (hasDerivAt_id' s').prodMk (hasDerivAt_id' s').neg
    have hlin_d : HasDerivAt (fun r : ℝ => -c0 * r) (-c0) s' := by
      simpa using (hasDerivAt_id' s').const_mul (-c0)
    have hc1 : HasDerivAt (fun r : ℝ => p1 (r, -r)) (fderiv ℝ p1 (s', -s') (1, -1)) s' :=
      (hs1.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, -r)) s' hline
    have heq := hc1.unique (hlin_d.congr_of_eventuallyEq (h1e.mono fun _ h => h))
    have hsplit : ((1 : ℝ), (-1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_sub] at heq
    dsimp [p2]; linarith
  have hW1_0 : W 1 (-s) = -c0 * s := by
    change iteratedDeriv 1 (fun r => U (r, -s)) s = _
    rw [iteratedDeriv_one, ← (hp_eq (s, -s) hU_sm).1]; exact hp1_diag.self_of_nhds
  have hW2_0 : W 2 (-s) = -c0 + b0 * c0 * s ^ 2 := by
    change iteratedDeriv 2 (fun r => U (r, -s)) s = _
    rw [← (hp_eq (s, -s) hU_sm).2.1]; exact hp2_diag.self_of_nhds
  have hW1_bd0 : |W 1 (-s)| ≤ 2 * (1 + s) := by
    rw [hW1_0, abs_mul, abs_neg, abs_of_pos hc0_pos, abs_of_pos (zero_lt_one.trans hs.1)]
    nlinarith [hc0_le, hs.1]
  have hW2_bd0 : |W 2 (-s)| ≤ (2 + 8 * B_s) * (1 + s) ^ 2 := by
    rw [hW2_0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos hc0_pos, abs_mul, abs_mul, abs_of_pos hc0_pos,
      abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hs.1))]
    have hbc : |b0| * c0 ≤ 8 * B_s := by nlinarith [hb0_le, hc0_le, hc0_pos, abs_nonneg b0, abs_nonneg (deriv slow fold)]
    have hs2 : s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith [hs.1]
    have hc_le2 : c0 ≤ 2 * (1 + s) ^ 2 := by nlinarith [hc0_le, hs.1]
    nlinarith [hbc, hs2, hc_le2, abs_nonneg (deriv slow fold)]
  have hW3_bd0 : |W 3 (-s)| ≤ (16 * B_s + 4 * B_s * (2 + 8 * B_s) + 40 * M_G) * (1 + s) ^ 3 := by
    have hXs : shot fast slow fold delta cap (s, a) (-s) = 0 :=
      (shot_spec shape control box (Ioo_subset_Icc_self ⟨zero_lt_one.trans hs.1, hs.2⟩)).initial
    have hsp_s : 0 < speed slow fold (inner delta a) (shot fast slow fold delta cap (s, a) (-s)) := by
      rw [hXs]; simpa [speed, inner] using hsp0_pos
    have hode2 := (regimeA_deriv_ode (X := fun s' t => shot fast slow fold delta cap (s', a) t)
      shape control hu_eq hu_sm hs_mem hsp_s).2.1
    rw [hXs] at hode2
    have hl : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) (-s) :=
      (hasDerivAt_const (-s) s).prodMk (hasDerivAt_id' (-s))
    have ht2 := (hp2_sm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (-s) hl
    have heq_t : (fun t => p2 (s, t)) =ᶠ[𝓝 (-s)] W 2 :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hU_sm.eventually).mono
        fun t ht => (hp_eq (s, t) ht).2.1
    have hp2_tau : fderiv ℝ p2 (s, -s) (0, 1) =
        deriv (G (-s)) 0 * W 2 (-s) + iteratedDeriv 2 (G (-s)) 0 * W 1 (-s) ^ 2 :=
      (ht2.congr_of_eventuallyEq heq_t.symm).unique hode2
    have hline : HasDerivAt (fun r : ℝ => (r, -r)) ((1 : ℝ), (-1 : ℝ)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_id' s).neg
    have hpoly_d : HasDerivAt (fun r : ℝ => -c0 + b0 * c0 * r ^ 2) (2 * b0 * c0 * s) s :=
      (((hasDerivAt_pow 2 s).const_mul (b0 * c0)).const_add (-c0)).congr_deriv (by ring)
    have hc2 : HasDerivAt (fun r : ℝ => p2 (r, -r)) (fderiv ℝ p2 (s, -s) (1, -1)) s :=
      (hp2_sm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, -r)) s hline
    have heq := hc2.unique (hpoly_d.congr_of_eventuallyEq (hp2_diag.mono fun _ h => h))
    have hsplit : ((1 : ℝ), (-1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_sub] at heq
    have hW3_eq : W 3 (-s) = 2 * b0 * c0 * s + deriv (G (-s)) 0 * W 2 (-s) +
        iteratedDeriv 2 (G (-s)) 0 * W 1 (-s) ^ 2 := by
      change iteratedDeriv 3 (fun r => U (r, -s)) s = _
      rw [← (hp_eq (s, -s) hU_sm).2.2]; dsimp [p3]; linarith
    rw [hW3_eq]
    have hBs_nn : 0 ≤ B_s := abs_nonneg _
    have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
    have hb1 : |2 * b0 * c0 * s| ≤ 16 * B_s * (1 + s) ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hc0_pos, abs_of_pos (zero_lt_one.trans hs.1)]
      have h1 : s ≤ (1 + s) ^ 3 :=
        (show s ≤ 1 + s by linarith).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + s by linarith [hs.1]) (by norm_num : 1 ≤ 3))
      have h2 : 2 * |b0| * c0 ≤ 16 * B_s := by nlinarith [hb0_le, hc0_le, hc0_pos, hBs_nn]
      exact mul_le_mul h2 h1 (zero_lt_one.trans hs.1).le (by positivity)
    have hb2 : |deriv (G (-s)) 0 * W 2 (-s)| ≤ 4 * B_s * (2 + 8 * B_s) * (1 + s) ^ 3 := by
      rw [hGx_zero_eq (-s), abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hs.1)]
      have h1 : |b0| * s ≤ 4 * B_s * (1 + s) := by nlinarith [hb0_le, hBs_nn, hs.1]
      calc |b0| * s * |W 2 (-s)|
          ≤ (4 * B_s * (1 + s)) * ((2 + 8 * B_s) * (1 + s) ^ 2) :=
            mul_le_mul h1 hW2_bd0 (abs_nonneg _) (mul_nonneg (by positivity) h1s_nn)
        _ = 4 * B_s * (2 + 8 * B_s) * (1 + s) ^ 3 := by ring
    have hb3 : |iteratedDeriv 2 (G (-s)) 0 * W 1 (-s) ^ 2| ≤ 40 * M_G * (1 + s) ^ 3 := by
      rw [abs_mul, abs_pow]
      have hW1s : |W 1 (-s)| ^ 2 ≤ 4 * (1 + s) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hW1_bd0 2
        linarith
      calc |iteratedDeriv 2 (G (-s)) 0| * |W 1 (-s)| ^ 2
          ≤ (10 * M_G * (1 + s)) * (4 * (1 + s) ^ 2) :=
            mul_le_mul hG2_0 hW1s (sq_nonneg _) (mul_nonneg (by positivity) h1s_nn)
        _ = 40 * M_G * (1 + s) ^ 3 := by ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  exact ⟨hW1_bd0, hW2_bd0, hW3_bd0⟩

/-- Uniform `s`-derivative bounds `|∂_s^k X(s, v)| ≤ C_A * (1 + s)^5 * exp(-(small/2)*|dP(-v) - dP(s)|)` (`k = 1, 2, 3`). -/
theorem regimeA_crossing_derivs {fast slow : ℝ → ℝ} {fold height lower upper rx small large : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hrx : 0 < rx) (hsmall : 0 < small)
    (hsp_lb : ∀ z a, |z| ≤ rx → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z)) :
    ∃ C_A > 0, ∃ N_A : ℕ, ∀ delta a cap s : ℝ,
      0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → delta * wall cap ≤ rx → s ∈ Ioo 1 cap →
      FoldBox fast slow fold delta a cap →
      VariationBounds fast slow fold delta a cap s small large (shot fast slow fold delta cap (s, a)) →
      ∀ v ∈ Icc (-cap) 0, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |iteratedDeriv k (fun s' => shot fast slow fold delta cap (s', a) v) s| ≤
          C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
  obtain ⟨M_G, hMG, hG_bd⟩ := regimeA_slope_deriv_bounds shape control hrx hsp_lb
  let B_s : ℝ := |deriv slow fold|
  let E4 : ℝ := 3 * Real.exp (4 * small)
  let K1 : ℝ := 2 + (4 / small) * (1 + 4 * (1 : ℝ) / small) ^ 1
  let C1 : ℝ := 2 * Real.exp (4 * small)
  let CI2 : ℝ := 2 + 8 * B_s
  let F2 : ℝ := 10 * M_G * C1 ^ 2
  let C2 : ℝ := E4 * (CI2 + K1 * F2)
  let CI3 : ℝ := 16 * B_s + 4 * B_s * (2 + 8 * B_s) + 40 * M_G
  let F3 : ℝ := 30 * M_G * C1 * C2 + 10 * M_G * C1 ^ 3
  let C3 : ℝ := E4 * (CI3 + K1 * F3)
  let C_A : ℝ := max (max C1 C2) (max C3 1)
  refine ⟨C_A, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), 5, ?_⟩
  intro delta a cap s hd hd1 ha hnarrow hs box var v hv k hk1 hk3
  set X : ℝ → ℝ → ℝ := fun s' τ => shot fast slow fold delta cap (s', a) τ
  set G : ℝ → ℝ → ℝ := slope fast slow fold (inner delta a)
  obtain ⟨u, hu_eq, hu_sm⟩ := regimeA_crossing_smooth shape control box ⟨zero_lt_one.trans hs.1, hs.2⟩
  let W : ℕ → ℝ → ℝ := fun m τ => iteratedDeriv m (fun s' => u ((s', 0), τ)) s
  have hu_at (τ : ℝ) (hτ : τ ∈ Icc (-cap) 0) (m : ℕ) :
      W m τ = iteratedDeriv m (fun s' => X s' τ) s := by
    have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact Filter.EventuallyEq.iteratedDeriv_eq m
      (Filter.Eventually.mono (ht.eventually hu_eq) fun s' hs' => (hs' τ hτ).1)
  have hW_cont (m : ℕ) : ContinuousOn (W m) (Icc (-cap) 0) := by
    intro τ hτ
    have hd_sm := dirDeriv_time_smooth (vs := List.replicate m ((1 : ℝ), (0 : ℝ))) (hu_sm τ hτ)
    have hc : ContinuousAt (fun t : ℝ => dirDeriv (List.replicate m ((1 : ℝ), (0 : ℝ)))
        (fun q => u (q, t)) (s, 0)) τ :=
      hd_sm.self.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact hc.continuousWithinAt.congr
      (fun t ht => (dirDeriv_replicate_fst_eq_iteratedDeriv (fun q => u (q, t)) m s
        ((hu_sm t ht).comp (f := fun q : Plane => (q, t))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t _)))).symm)
      (dirDeriv_replicate_fst_eq_iteratedDeriv (fun q => u (q, τ)) m s
        ((hu_sm τ hτ).comp (f := fun q : Plane => (q, τ))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ _)))).symm
  have hGj_cont (j : ℕ) : ContinuousOn (fun t => iteratedDeriv j (G t) (X s t)) (Icc (-cap) 0) := by
    intro t ht
    have hXc : ContinuousWithinAt (X s) (Icc (-cap) 0) t :=
      (var.arc.equation t ht).continuousAt.continuousWithinAt
    have hcd := (regimeA_slope_partial_smooth shape control (τ := t) (var.arc.regular box ht)).2 j
    have hpair : ContinuousWithinAt (fun x : ℝ => (x, X s x)) (Icc (-cap) 0) t :=
      (continuousWithinAt_id (s := Icc (-cap) 0)).prodMk hXc
    exact (hcd.continuousAt).comp_continuousWithinAt (f := fun x : ℝ => (x, X s x)) hpair
  have hG_at (τ : ℝ) (hτ : τ ∈ Icc (-cap) 0) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
      |iteratedDeriv j (G τ) (X s τ)| ≤ 10 * M_G * (1 + |τ|) := by
    have hab := var.arc.above (-τ) (depth_mem_of_level hτ)
    rw [neg_neg] at hab
    have hzx : |delta * X s τ| ≤ rx := by
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left (hab.trans (wall_mono (neg_le.mp hτ.1))) hd.le).trans hnarrow
    have hsq : X s τ ^ 2 ≤ 9 * (1 + |τ|) := by
      have h1 : X s τ ^ 2 ≤ wall (-τ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [wall_sq (neg_nonneg.mpr hτ.2)] at h1; rwa [abs_of_nonpos hτ.2]
    refine (hG_bd delta a τ (X s τ) hd hd1 ha hzx j hj1 hj3).trans ?_
    have : 1 + |τ| + X s τ ^ 2 ≤ 10 * (1 + |τ|) := by linarith
    have := mul_le_mul_of_nonneg_left this hMG.le; linarith
  have hG2_0 : |iteratedDeriv 2 (G (-s)) 0| ≤ 10 * M_G * (1 + s) := by
    refine (hG_bd delta a (-s) 0 hd hd1 ha (by simp [hrx.le]) 2 (by norm_num) (by norm_num)).trans ?_
    rw [abs_neg, abs_of_pos (zero_lt_one.trans hs.1)]
    have : 0 ≤ M_G * (1 + s) := mul_nonneg hMG.le (by linarith [hs.1]); linarith
  have hsp0 : 1 / 2 ≤ a - slow fold := by simpa using hsp_lb 0 a (by simp [hrx.le]) ha
  have hinit := regimeA_init_bounds shape control box hd hd1 hs hMG.le hsp0 hG2_0 hu_eq hu_sm
  have hW1_bd (τ : ℝ) (hτ : τ ∈ Icc (-cap) 0) :
      |W 1 τ| ≤ C1 * (1 + s) * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by
    rw [hu_at τ hτ 1, iteratedDeriv_one]
    have hpeak := (var.peak (-τ) (depth_mem_of_level hτ)).2
    have hpos := (var.peak (-τ) (depth_mem_of_level hτ)).1
    rw [neg_neg] at hpeak hpos
    have hsens : sensitivity fast slow fold delta a cap s τ = -deriv (fun label => X label τ) s := rfl
    rw [show deriv (fun label => X label τ) s = -sensitivity fast slow fold delta a cap s τ by
      rw [hsens, neg_neg], abs_neg, abs_of_pos hpos]
    calc sensitivity fast slow fold delta a cap s τ
        ≤ 2 * s * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := hpeak
      _ ≤ C1 * (1 + s) * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by
          unfold C1; nlinarith [Real.exp_pos (4 * small), Real.exp_pos (-(small / 2 * |depthPower (-τ) - depthPower s|))]
  have hW2_bd (τ : ℝ) (hτ : τ ∈ Icc (-cap) 0) :
      |W 2 τ| ≤ C2 * (1 + s) ^ 3 * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by
    let f2 : ℝ → ℝ := fun t => iteratedDeriv 2 (G t) (X s t) * W 1 t ^ 2
    have hode2 (t : ℝ) (ht : t ∈ Icc (-cap) 0) :
        HasDerivAt (W 2) (linearRate fast slow fold delta a (X s) t * W 2 t + f2 t) t :=
      (regimeA_deriv_ode shape control hu_eq hu_sm ht (var.arc.regular box ht)).2.1
    have hf2_bd (t : ℝ) (ht : t ∈ Icc (-cap) 0) :
        |f2 t| ≤ (F2 * (1 + s) ^ 2) * (1 + |t|) ^ 1 *
          Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
      dsimp [f2]; rw [abs_mul, abs_pow, pow_one]
      have h1sq := pow_le_pow_left₀ (abs_nonneg _) (hW1_bd t ht) 2
      have hexp2 : Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) ^ 2 =
          Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, mul_pow, hexp2] at h1sq
      refine (mul_le_mul (hG_at t ht 2 (by norm_num) (by norm_num)) h1sq (sq_nonneg _) (by positivity)).trans_eq ?_
      unfold F2; ring
    have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
    have hbd := regimeA_linear_ode_bound (P := 1) (I₀ := CI2 * (1 + s) ^ 2) (F₀ := F2 * (1 + s) ^ 2)
      shape control box var hs.1.le hsmall (by positivity) (by positivity)
      (hW_cont 2) ((hGj_cont 2).mul ((hW_cont 1).pow 2)) hode2 hinit.2.1 hf2_bd τ hτ
    have hle : CI2 * (1 + s) ^ 2 + K1 * (F2 * (1 + s) ^ 2) * (1 + s) ^ 1 ≤
        (CI2 + K1 * F2) * (1 + s) ^ 3 := by
      have : (1 + s) ^ 2 ≤ (1 + s) ^ 3 := by nlinarith [hs.1]
      nlinarith [show 0 ≤ CI2 by unfold CI2; positivity,
        show 0 ≤ K1 by unfold K1; positivity, show 0 ≤ F2 by unfold F2; positivity]
    refine hbd.trans ?_
    simp only [Nat.cast_one]
    calc 3 * Real.exp (4 * small) * (CI2 * (1 + s) ^ 2 +
            (2 + 4 / small * (1 + 4 * 1 / small) ^ 1) * (F2 * (1 + s) ^ 2) * (1 + s) ^ 1) *
            Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|))
        ≤ E4 * ((CI2 + K1 * F2) * (1 + s) ^ 3) *
            Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (Real.exp_pos _).le
      _ = C2 * (1 + s) ^ 3 * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by unfold C2; ring
  have hW3_bd (τ : ℝ) (hτ : τ ∈ Icc (-cap) 0) :
      |W 3 τ| ≤ C3 * (1 + s) ^ 5 * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by
    let f3 : ℝ → ℝ := fun t =>
      3 * iteratedDeriv 2 (G t) (X s t) * W 1 t * W 2 t +
      iteratedDeriv 3 (G t) (X s t) * W 1 t ^ 3
    have hode3 (t : ℝ) (ht : t ∈ Icc (-cap) 0) :
        HasDerivAt (W 3) (linearRate fast slow fold delta a (X s) t * W 3 t + f3 t) t :=
      (regimeA_deriv_ode shape control hu_eq hu_sm ht (var.arc.regular box ht)).2.2
    have hfc3 : ContinuousOn f3 (Icc (-cap) 0) :=
      (((continuousOn_const.mul (hGj_cont 2)).mul (hW_cont 1)).mul (hW_cont 2)).add
        ((hGj_cont 3).mul ((hW_cont 1).pow 3))
    have hf3_bd (t : ℝ) (ht : t ∈ Icc (-cap) 0) :
        |f3 t| ≤ (F3 * (1 + s) ^ 4) * (1 + |t|) ^ 1 *
          Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
      dsimp [f3]; rw [pow_one]
      have h1 := hW1_bd t ht; have h2 := hW2_bd t ht
      have hexp2 : Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) *
          Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) =
          Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) ^ 3 ≤
          Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [hsmall, abs_nonneg (depthPower (-t) - depthPower s)])
      have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
      have ht1 : |3 * iteratedDeriv 2 (G t) (X s t) * W 1 t * W 2 t| ≤
          30 * M_G * C1 * C2 * (1 + s) ^ 4 * (1 + |t|) *
            Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h01 := mul_le_mul_of_nonneg_left (hG_at t ht 2 (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 3)
        have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg (by unfold C1; positivity) h1s_nn) (Real.exp_pos _).le)
        calc 3 * |iteratedDeriv 2 (G t) (X s t)| * |W 1 t| * |W 2 t|
            = (3 * |iteratedDeriv 2 (G t) (X s t)|) * (|W 1 t| * |W 2 t|) := by ring
          _ ≤ (3 * (10 * M_G * (1 + |t|))) * _ := mul_le_mul h01 h12 (by positivity) (by positivity)
          _ = 30 * M_G * C1 * C2 * (1 + s) ^ 4 * (1 + |t|) *
                (Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) *
                  Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|))) := by ring
          _ = _ := by rw [hexp2]
      have ht2 : |iteratedDeriv 3 (G t) (X s t) * W 1 t ^ 3| ≤
          10 * M_G * C1 ^ 3 * (1 + s) ^ 4 * (1 + |t|) *
            Real.exp (-(small * |depthPower (-t) - depthPower s|)) := by
        rw [abs_mul, abs_pow]
        have h1c := pow_le_pow_left₀ (abs_nonneg _) h1 3
        rw [mul_pow, mul_pow] at h1c
        have h14 : (1 + s) ^ 3 ≤ (1 + s) ^ 4 :=
          pow_le_pow_right₀ (by linarith [hs.1]) (by norm_num)
        have hC1_nn : 0 ≤ C1 := by unfold C1; positivity
        calc |iteratedDeriv 3 (G t) (X s t)| * |W 1 t| ^ 3
            ≤ (10 * M_G * (1 + |t|)) *
                (C1 ^ 3 * (1 + s) ^ 3 * Real.exp (-(small / 2 * |depthPower (-t) - depthPower s|)) ^ 3) :=
              mul_le_mul (hG_at t ht 3 (by norm_num) (by norm_num)) h1c (by positivity) (by positivity)
          _ ≤ (10 * M_G * (1 + |t|)) *
                (C1 ^ 3 * (1 + s) ^ 4 * Real.exp (-(small * |depthPower (-t) - depthPower s|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h14 (pow_nonneg hC1_nn 3))
                hexp3 (by positivity) (mul_nonneg (pow_nonneg hC1_nn 3) (pow_nonneg h1s_nn 4))) (by positivity)
          _ = _ := by ring
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by unfold F3; ring))
    have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
    have hbd := regimeA_linear_ode_bound (P := 1) (I₀ := CI3 * (1 + s) ^ 3) (F₀ := F3 * (1 + s) ^ 4)
      shape control box var hs.1.le hsmall (mul_nonneg (by unfold CI3; positivity) (pow_nonneg h1s_nn 3))
      (mul_nonneg (by unfold F3; positivity) (pow_nonneg h1s_nn 4))
      (hW_cont 3) hfc3 hode3 hinit.2.2 hf3_bd τ hτ
    have hle : CI3 * (1 + s) ^ 3 + K1 * (F3 * (1 + s) ^ 4) * (1 + s) ^ 1 ≤
        (CI3 + K1 * F3) * (1 + s) ^ 5 := by
      have : (1 + s) ^ 3 ≤ (1 + s) ^ 5 := pow_le_pow_right₀ (by linarith [hs.1]) (by norm_num)
      nlinarith [show 0 ≤ CI3 by unfold CI3; positivity,
        show 0 ≤ K1 by unfold K1; positivity, show 0 ≤ F3 by unfold F3; positivity]
    refine hbd.trans ?_
    simp only [Nat.cast_one]
    calc 3 * Real.exp (4 * small) * (CI3 * (1 + s) ^ 3 +
            (2 + 4 / small * (1 + 4 * 1 / small) ^ 1) * (F3 * (1 + s) ^ 4) * (1 + s) ^ 1) *
            Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|))
        ≤ E4 * ((CI3 + K1 * F3) * (1 + s) ^ 5) *
            Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (Real.exp_pos _).le
      _ = C3 * (1 + s) ^ 5 * Real.exp (-(small / 2 * |depthPower (-τ) - depthPower s|)) := by unfold C3; ring
  have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
  have hCA_nn : 0 ≤ C_A := (zero_le_one).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [← hu_at v hv k]
  interval_cases k
  · refine (hW1_bd v hv).trans ?_
    have hP1 : 1 + s ≤ (1 + s) ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + s by linarith [hs.1]) (by norm_num : 1 ≤ 5)
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      hP1 h1s_nn hCA_nn) (Real.exp_pos _).le
  · refine (hW2_bd v hv).trans ?_
    have hP3 : (1 + s) ^ 3 ≤ (1 + s) ^ 5 :=
      pow_le_pow_right₀ (show 1 ≤ 1 + s by linarith [hs.1]) (by norm_num : 3 ≤ 5)
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      hP3 (pow_nonneg h1s_nn 3) hCA_nn) (Real.exp_pos _).le
  · refine (hW3_bd v hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg h1s_nn 5)) (Real.exp_pos _).le

/-- Finite-order Leibniz rule up to 2nd derivative for `F s' = ∫ v in c₀..(α * s'), f (s', v)`. -/
theorem deriv_intervalIntegral_linear_upper_cd {f : ℝ × ℝ → ℝ} {c₀ α s : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : ∀ v ∈ uIcc c₀ (α * s), ContDiffAt ℝ (n : WithTop ℕ∞) f (s, v)) :
    let F : ℝ → ℝ := fun s' => ∫ v in c₀..(α * s'), f (s', v)
    ContDiffAt ℝ (n : WithTop ℕ∞) F s ∧
    deriv F s = (∫ v in c₀..(α * s), deriv (fun x => f (x, v)) s) + α * f (s, α * s) ∧
    iteratedDeriv 2 F s =
      (∫ v in c₀..(α * s), iteratedDeriv 2 (fun x => f (x, v)) s) +
        2 * α * deriv (fun x => f (x, α * s)) s +
        α ^ 2 * deriv (fun v => f (s, v)) (α * s) := by
  intro F
  have hopen_f : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ (n : WithTop ℕ∞) f p} :=
    isOpen_iff_mem_nhds.mpr fun _ h => h.eventually (by simp)
  obtain ⟨r1, hr1, htube1⟩ := tube_ball hopen_f hf
  obtain ⟨r2, hr2, hball2⟩ := Metric.isOpen_iff.mp hopen_f (s, α * s) (hf (α * s) right_mem_uIcc)
  let r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hprod_cd {x v : ℝ} (hx : x ∈ ball s r) (hv : v ∈ uIcc c₀ (α * s) ∨ v ∈ ball (α * s) r) :
      ContDiffAt ℝ (n : WithTop ℕ∞) f (x, v) := by
    rcases hv with h1 | h2
    · exact htube1 x (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))) v h1
    · exact hball2 (mem_ball.mpr (by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _))
          (lt_of_lt_of_le (mem_ball.mp h2) (min_le_right _ _))))
  have hsub_cd {x y : ℝ} (hx : x ∈ ball s r) (hy : y ∈ ball (α * s) r) :
      ∀ v ∈ uIcc c₀ y, ContDiffAt ℝ (n : WithTop ℕ∞) f (x, v) := by
    intro v hv
    refine hprod_cd hx ?_
    rcases uIcc_subset_uIcc_union_uIcc (a := c₀) (b := α * s) (c := y) hv with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      rw [mem_ball, Real.dist_eq] at hy ⊢
      rcases le_or_gt (α * s) y with hle | hgt
      · rw [uIcc_of_le hle] at h2; rw [abs_of_nonneg (by linarith [h2.1])]; linarith [h2.2, (abs_lt.mp hy).2]
      · rw [uIcc_of_ge hgt.le] at h2; rw [abs_of_nonpos (by linarith [h2.2])]; linarith [h2.1, (abs_lt.mp hy).1]
  have hf1_cd {m : ℕ} {x v : ℝ} (hm : m + 1 ≤ n) (h : ContDiffAt ℝ (n : WithTop ℕ∞) f (x, v)) :
      ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : ℝ × ℝ => deriv (fun t => f (t, p.2)) p.1) (x, v) := by
    have h' : ContDiffAt ℝ ((m : WithTop ℕ∞) + 1) f (x, v) :=
      h.of_le (by exact_mod_cast (by omega : m + 1 ≤ n))
    have heq : (fun p : ℝ × ℝ => deriv (fun t => f (t, p.2)) p.1) =ᶠ[𝓝 (x, v)]
        fun p : ℝ × ℝ => fderiv ℝ f p (1, 0) :=
      (h'.eventually (by simp)).mono fun p hp =>
        ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    exact ((h'.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq heq
  -- Helper: `H(x, y) = ∫ v in c₀..y, g(x, v)` is `ContDiffAt ℝ m` at `(s, α * s)`
  have hint_cd {m : ℕ} {g : ℝ × ℝ → ℝ}
      (hg : ∀ {x v : ℝ}, x ∈ ball s r → (v ∈ uIcc c₀ (α * s) ∨ v ∈ ball (α * s) r) →
        ContDiffAt ℝ (m : WithTop ℕ∞) g (x, v)) :
      ContDiffAt ℝ (m : WithTop ℕ∞) (fun xy : ℝ × ℝ => ∫ v in c₀..xy.2, g (xy.1, v)) (s, α * s) := by
    have h1_on : ContDiffOn ℝ (m : WithTop ℕ∞) (fun x : ℝ => ∫ v in c₀..(α * s), g (x, v)) (ball s r) := by
      have hcd : ContDiffOn ℝ (m : WithTop ℕ∞) (Function.uncurry fun x v => g (x, v)) (ball s r ×ˢ uIcc c₀ (α * s)) :=
        fun p hp => (hg hp.1 (Or.inl hp.2)).contDiffWithinAt
      exact hcd.parametric_intervalIntegral isOpen_ball
    have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun xy : ℝ × ℝ => ∫ v in c₀..(α * s), g (xy.1, v)) (s, α * s) :=
      (h1_on.contDiffAt (ball_mem_nhds s hr)).comp (s, α * s) contDiffAt_fst
    let U : Set (ℝ × ℝ) := ball s r ×ˢ ball (α * s) r
    have hU : IsOpen U := isOpen_ball.prod isOpen_ball
    have h2_on : ContDiffOn ℝ (m : WithTop ℕ∞)
        (Function.uncurry fun (xy : ℝ × ℝ) u => g (xy.1, α * s + u * (xy.2 - α * s))) (U ×ˢ uIcc (0 : ℝ) 1) := by
      intro ⟨⟨x, y⟩, u⟩ ⟨⟨hx, hy⟩, hu⟩
      have harg : ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun p : (ℝ × ℝ) × ℝ => (p.1.1, α * s + p.2 * (p.1.2 - α * s))) ((x, y), u) := by fun_prop
      have hvb : α * s + u * (y - α * s) ∈ ball (α * s) r := by
        rw [mem_ball, Real.dist_eq] at hy ⊢
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu.2) hy
      exact ((hg hx (Or.inr hvb)).comp ((x, y), u) harg).contDiffWithinAt
    have h2 : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun xy : ℝ × ℝ => (xy.2 - α * s) * ∫ u in (0 : ℝ)..1, g (xy.1, α * s + u * (xy.2 - α * s))) (s, α * s) :=
      (contDiffAt_snd.sub contDiffAt_const).mul
        ((h2_on.parametric_intervalIntegral hU).contDiffAt (hU.mem_nhds ⟨mem_ball_self hr, mem_ball_self hr⟩))
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds ⟨mem_ball_self hr, mem_ball_self hr⟩] with ⟨x, y⟩ ⟨hx, hy⟩
    have hci : ContinuousOn (fun v => g (x, v)) (uIcc c₀ (α * s)) :=
      fun v hv => (hg hx (Or.inl hv)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
    have hci2 : ContinuousOn (fun v => g (x, v)) (uIcc (α * s) y) := by
      intro v hv
      have hvb : v ∈ ball (α * s) r := by
        rw [mem_ball, Real.dist_eq] at hy ⊢
        rcases le_or_gt (α * s) y with hle | hgt
        · rw [uIcc_of_le hle] at hv; rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, (abs_lt.mp hy).2]
        · rw [uIcc_of_ge hgt.le] at hv; rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.1, (abs_lt.mp hy).1]
      exact (hg hx (Or.inr hvb)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) hci.intervalIntegrable hci2.intervalIntegrable
    have hsub : (y - α * s) * ∫ u in (0 : ℝ)..1, g (x, α * s + u * (y - α * s)) =
        ∫ v in (α * s)..y, g (x, v) := by
      by_cases hye : y = α * s
      · simp [hye]
      · have hcomp := intervalIntegral.integral_comp_mul_right (fun w => g (x, α * s + w)) (sub_ne_zero.mpr hye) (a := (0 : ℝ)) (b := 1)
        have hcomp' : (∫ u in (0 : ℝ)..1, g (x, α * s + u * (y - α * s))) =
            (y - α * s)⁻¹ * ∫ w in (0 : ℝ)..(y - α * s), g (x, α * s + w) := by
          simpa only [zero_mul, one_mul, smul_eq_mul] using hcomp
        rw [hcomp']
        have hadd_i := intervalIntegral.integral_comp_add_left (fun v => g (x, v)) (α * s) (a := (0 : ℝ)) (b := y - α * s)
        simp only [add_zero, add_sub_cancel] at hadd_i
        rw [hadd_i, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hye), one_mul]
    rw [hsub]; exact hadd.symm
  -- Helper: first derivative of `s' ↦ ∫ v in c₀..(α * s'), g (s', v)` for any `C^1` family `g`
  have hleib1 {g : ℝ × ℝ → ℝ}
      (hg : ∀ {x v : ℝ}, x ∈ ball s r → (v ∈ uIcc c₀ (α * s) ∨ v ∈ ball (α * s) r) →
        ContDiffAt ℝ 1 g (x, v))
      {x : ℝ} (hx : x ∈ ball s r) (hy : α * x ∈ ball (α * s) r) :
      HasDerivAt (fun s' => ∫ v in c₀..(α * s'), g (s', v))
        ((∫ v in c₀..(α * x), deriv (fun t => g (t, v)) x) + α * g (x, α * x)) x := by
    have hsub_g : ∀ v ∈ uIcc c₀ (α * x), ContDiffAt ℝ 1 g (x, v) := by
      intro v hv; refine hg hx ?_
      rcases uIcc_subset_uIcc_union_uIcc (a := c₀) (b := α * s) (c := α * x) hv with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ?_
        rw [mem_ball, Real.dist_eq] at hy ⊢
        rcases le_or_gt (α * s) (α * x) with hle | hgt
        · rw [uIcc_of_le hle] at h2; rw [abs_of_nonneg (by linarith [h2.1])]; linarith [h2.2, (abs_lt.mp hy).2]
        · rw [uIcc_of_ge hgt.le] at h2; rw [abs_of_nonpos (by linarith [h2.2])]; linarith [h2.1, (abs_lt.mp hy).1]
    have hHg : ContDiffAt ℝ 1 (fun xy : ℝ × ℝ => ∫ v in c₀..xy.2, g (xy.1, v)) (x, α * x) := by
      have hopen1 : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 1 g p} :=
        isOpen_iff_mem_nhds.mpr fun _ h => h.eventually (by simp)
      obtain ⟨q1, hq1, hqt1⟩ := tube_ball hopen1 hsub_g
      obtain ⟨q2, hq2, hqb2⟩ := Metric.isOpen_iff.mp hopen1 (x, α * x) (hg hx (Or.inr hy))
      let q := min q1 q2; have hq : 0 < q := lt_min hq1 hq2
      have h1_cd_on : ContDiffOn ℝ 1 (Function.uncurry fun x' v => g (x', v)) (ball x q ×ˢ uIcc c₀ (α * x)) :=
        fun p hp => (hqt1 p.1 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) (min_le_left _ _))) p.2 hp.2).contDiffWithinAt
      have h1_on : ContDiffOn ℝ 1 (fun x' : ℝ => ∫ v in c₀..(α * x), g (x', v)) (ball x q) :=
        h1_cd_on.parametric_intervalIntegral isOpen_ball
      have h1 : ContDiffAt ℝ 1 (fun xy : ℝ × ℝ => ∫ v in c₀..(α * x), g (xy.1, v)) (x, α * x) :=
        (h1_on.contDiffAt (ball_mem_nhds x hq)).comp (x, α * x) contDiffAt_fst
      let U : Set (ℝ × ℝ) := ball x q ×ˢ ball (α * x) q
      have h2_on : ContDiffOn ℝ 1
          (Function.uncurry fun (xy : ℝ × ℝ) u => g (xy.1, α * x + u * (xy.2 - α * x))) (U ×ˢ uIcc (0 : ℝ) 1) := by
        intro ⟨⟨x', y'⟩, u⟩ ⟨⟨hx', hy'⟩, hu⟩
        have hvb : α * x + u * (y' - α * x) ∈ ball (α * x) q := by
          rw [mem_ball, Real.dist_eq] at hy' ⊢
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu.2) hy'
        have hpt : (x', α * x + u * (y' - α * x)) ∈ ball (x, α * x) q2 := by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt (lt_of_lt_of_le (mem_ball.mp hx') (min_le_right _ _))
            (lt_of_lt_of_le (mem_ball.mp hvb) (min_le_right _ _))
        exact ((hqb2 hpt).comp ((x', y'), u) (by fun_prop)).contDiffWithinAt
      have h2 : ContDiffAt ℝ 1
          (fun xy : ℝ × ℝ => (xy.2 - α * x) * ∫ u in (0 : ℝ)..1, g (xy.1, α * x + u * (xy.2 - α * x))) (x, α * x) :=
        (contDiffAt_snd.sub contDiffAt_const).mul
          ((h2_on.parametric_intervalIntegral (isOpen_ball.prod isOpen_ball)).contDiffAt
            ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hq, mem_ball_self hq⟩))
      refine (h1.add h2).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hq, mem_ball_self hq⟩] with ⟨x', y'⟩ ⟨hx', hy'⟩
      have hci : ContinuousOn (fun v => g (x', v)) (uIcc c₀ (α * x)) :=
        fun v hv => (hqt1 x' (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx') (min_le_left _ _))) v hv).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk continuousWithinAt_id)
      have hci2 : ContinuousOn (fun v => g (x', v)) (uIcc (α * x) y') := by
        intro v hv
        have hvb : v ∈ ball (α * x) q := by
          rw [mem_ball, Real.dist_eq] at hy' ⊢
          rcases le_or_gt (α * x) y' with hle | hgt
          · rw [uIcc_of_le hle] at hv; rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, (abs_lt.mp hy').2]
          · rw [uIcc_of_ge hgt.le] at hv; rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.1, (abs_lt.mp hy').1]
        have hpt : (x', v) ∈ ball (x, α * x) q2 := by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt (lt_of_lt_of_le (mem_ball.mp hx') (min_le_right _ _))
            (lt_of_lt_of_le (mem_ball.mp hvb) (min_le_right _ _))
        exact (ContDiffAt.continuousAt (show ContDiffAt ℝ 1 g (x', v) from hqb2 hpt)).comp_continuousWithinAt
          (f := fun v' : ℝ => (x', v')) (continuousWithinAt_const.prodMk continuousWithinAt_id)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) hci.intervalIntegrable hci2.intervalIntegrable
      have hsub : (y' - α * x) * ∫ u in (0 : ℝ)..1, g (x', α * x + u * (y' - α * x)) =
          ∫ v in (α * x)..y', g (x', v) := by
        by_cases hye : y' = α * x
        · simp [hye]
        · have hcomp := intervalIntegral.integral_comp_mul_right (fun w => g (x', α * x + w)) (sub_ne_zero.mpr hye) (a := (0 : ℝ)) (b := 1)
          have hcomp' : (∫ u in (0 : ℝ)..1, g (x', α * x + u * (y' - α * x))) =
              (y' - α * x)⁻¹ * ∫ w in (0 : ℝ)..(y' - α * x), g (x', α * x + w) := by
            simpa only [zero_mul, one_mul, smul_eq_mul] using hcomp
          rw [hcomp']
          have hadd_i := intervalIntegral.integral_comp_add_left (fun v => g (x', v)) (α * x) (a := (0 : ℝ)) (b := y' - α * x)
          simp only [add_zero, add_sub_cancel] at hadd_i
          rw [hadd_i, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hye), one_mul]
      rw [hsub]; exact hadd.symm
    have hpx : fderiv ℝ (fun xy : ℝ × ℝ => ∫ v in c₀..xy.2, g (xy.1, v)) (x, α * x) (1, 0) =
        ∫ v in c₀..(α * x), deriv (fun t => g (t, v)) x := by
      have hopen1 : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 1 g p} :=
        isOpen_iff_mem_nhds.mpr fun _ h => h.eventually (by simp)
      obtain ⟨q1, hq1, hqt1⟩ := tube_ball hopen1 hsub_g
      have hcd_on : ContDiffOn ℝ 1 (Function.uncurry fun x' v => g (x', v)) (ball x q1 ×ˢ uIcc c₀ (α * x)) :=
        fun p hp => (hqt1 p.1 hp.1 p.2 hp.2).contDiffWithinAt
      have hstep : HasFDerivAt (fun x' => ∫ v in c₀..(α * x), g (x', v))
          (∫ v in c₀..(α * x), fderiv ℝ (fun x' => g (x', v)) x) x :=
        intervalIntegral.hasFDerivAt_integral_of_contDiffOn (ball_mem_nhds x hq1) hcd_on
      have hcont_d : ContinuousOn (fun v => fderiv ℝ (fun x' => g (x', v)) x) (uIcc c₀ (α * x)) := by
        intro v hv
        have hg1 := (hsub_g v hv).fderiv_right (m := 0) (by simp)
        have h1 : ContinuousAt (fun t => fderiv ℝ g (x, t) (1, 0)) v :=
          (hg1.clm_apply contDiffAt_const).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
        have hsmul : ContinuousAt (fun t => fderiv ℝ g (x, t) (1, 0) • ContinuousLinearMap.id ℝ ℝ) v :=
          h1.smul continuousAt_const
        have heq_w (w : ℝ) (hw : w ∈ uIcc c₀ (α * x)) :
            fderiv ℝ (fun x' => g (x', w)) x = fderiv ℝ g (x, w) (1, 0) • ContinuousLinearMap.id ℝ ℝ := by
          have hd := ((hsub_g w hw).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
            (f := fun x' : ℝ => (x', w)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x w))
          refine ContinuousLinearMap.ext_ring ?_
          change fderiv ℝ (g ∘ fun x' : ℝ => (x', w)) x 1 = _
          rw [hd.hasFDerivAt.fderiv]; simp
        exact hsmul.continuousWithinAt.congr (fun w hw => heq_w w hw) (heq_w v hv)
      have hhd := hstep.hasDerivAt
      rw [ContinuousLinearMap.intervalIntegral_apply hcont_d.intervalIntegrable (1 : ℝ)] at hhd
      have hdx : HasDerivAt (fun x' => ∫ v in c₀..(α * x), g (x', v))
          (∫ v in c₀..(α * x), deriv (fun t => g (t, v)) x) x :=
        hhd.congr_deriv (intervalIntegral.integral_congr fun v _ => rfl)
      exact ((hHg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun x' : ℝ => (x', α * x)) x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (α * x)))).unique hdx
    have hpy : fderiv ℝ (fun xy : ℝ × ℝ => ∫ v in c₀..xy.2, g (xy.1, v)) (x, α * x) (0, 1) = g (x, α * x) := by
      have hcont : ContinuousOn (fun v => g (x, v)) (uIcc c₀ (α * x)) :=
        fun v hv => (hsub_g v hv).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk continuousWithinAt_id)
      have hc2 : ContinuousOn (fun v => g (x, v)) (ball (α * s) r) :=
        fun v hv => (hg hx (Or.inr hv)).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk continuousWithinAt_id)
      have hftc := intervalIntegral.integral_hasDerivAt_right
        hcont.intervalIntegrable
        (hc2.stronglyMeasurableAtFilter Metric.isOpen_ball (α * x) hy)
        ((hg hx (Or.inr hy)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
      exact ((hHg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun y' : ℝ => (x, y')) (α * x)
        ((hasDerivAt_const (α * x) x).prodMk (hasDerivAt_id' (α * x)))).unique hftc
    have hline : HasDerivAt (fun t : ℝ => (t, α * t)) ((1 : ℝ), α) x :=
      (hasDerivAt_id' x).prodMk (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul α)
    have hcomp := (hHg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, α * t)) x hline
    have hsplit : ((1 : ℝ), α) = ((1 : ℝ), (0 : ℝ)) + α • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hpx, hpy] at hcomp
    exact hcomp
  have hF_cd : ContDiffAt ℝ (n : WithTop ℕ∞) F s :=
    (hint_cd (m := n) hprod_cd).comp s (contDiffAt_id.prodMk (contDiffAt_const.mul contDiffAt_id))
  have hF1_ev : ∀ᶠ s' in 𝓝 s,
      deriv F s' = (∫ v in c₀..(α * s'), deriv (fun x => f (x, v)) s') + α * f (s', α * s') := by
    have hnb : ∀ᶠ s' in 𝓝 s, s' ∈ ball s r ∧ α * s' ∈ ball (α * s) r :=
      Filter.Eventually.and (ball_mem_nhds s hr)
        ((continuous_const.mul continuous_id).continuousAt.eventually (ball_mem_nhds (α * s) hr))
    filter_upwards [hnb] with s' ⟨hx, hy⟩
    exact (hleib1 (g := f) (fun h1 h2 => (hprod_cd h1 h2).of_le (by exact_mod_cast (by omega : 1 ≤ n))) hx hy).deriv
  refine ⟨hF_cd, hF1_ev.self_of_nhds, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hF1_ev]
  have hf1_int_d : HasDerivAt (fun s' => ∫ v in c₀..(α * s'), deriv (fun x => f (x, v)) s')
      ((∫ v in c₀..(α * s), iteratedDeriv 2 (fun x => f (x, v)) s) + α * deriv (fun x => f (x, α * s)) s) s := by
    have h := hleib1 (g := fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1)
      (fun h1 h2 => hf1_cd (m := 1) (by omega) (hprod_cd h1 h2))
      (mem_ball_self hr) (mem_ball_self hr)
    refine h.congr_deriv ?_
    congr 1; refine intervalIntegral.integral_congr fun v _ => ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf_end_d : HasDerivAt (fun s' => α * f (s', α * s'))
      (α * (deriv (fun x => f (x, α * s)) s + α * deriv (fun v => f (s, v)) (α * s))) s := by
    have hfa := hf (α * s) right_mem_uIcc
    have hline : HasDerivAt (fun t : ℝ => (t, α * t)) ((1 : ℝ), α) s :=
      (hasDerivAt_id' s).prodMk (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul α)
    have hcomp := (hfa.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t, α * t)) s hline
    have hpx : fderiv ℝ f (s, α * s) (1, 0) = deriv (fun x => f (x, α * s)) s :=
      ((hfa.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt.comp_hasDerivAt
        (f := fun x : ℝ => (x, α * s)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (α * s)))).deriv.symm
    have hpy : fderiv ℝ f (s, α * s) (0, 1) = deriv (fun v => f (s, v)) (α * s) :=
      ((hfa.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt.comp_hasDerivAt
        (f := fun y : ℝ => (s, y)) (α * s) ((hasDerivAt_const (α * s) s).prodMk (hasDerivAt_id' (α * s)))).deriv.symm
    have hsplit : ((1 : ℝ), α) = ((1 : ℝ), (0 : ℝ)) + α • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hpx, hpy] at hcomp
    exact hcomp.const_mul α
  exact (hf1_int_d.add hf_end_d).deriv.trans (by ring)

/-- Bound on `|Φ x|`, `‖fderiv Φ x‖`, and `‖fderiv (fderiv Φ) x‖` from `PolyC 2 Φ`. -/
private theorem polyC2_fderiv_bounds {Φ : Plane × Plane → ℝ} (hPhi : PolyC 2 Φ) :
    ∃ C_p ≥ 0, ∃ M_p : ℕ, ∀ x : Plane × Plane,
      |Φ x| ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ Φ x‖ ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C_p * (1 + ‖x‖) ^ M_p := by
  obtain ⟨C, hC, M, hbd⟩ := hPhi.2
  refine ⟨C, hC, M, fun x => ⟨?_, ?_, ?_⟩⟩
  · have h := hbd x 0 (by omega)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  · have h := hbd x 1 (by omega)
    simpa only [norm_iteratedFDeriv_one] using h
  · have h := hbd x 2 (by omega)
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
    exact h

/-- Helper: 1D `deriv` and `iteratedDeriv 2` bounds for `t ↦ Φ (γ t)`. -/
private theorem polyC2_comp_deriv_bounds {Φ : Plane × Plane → ℝ} {γ : ℝ → Plane × Plane} {t B G : ℝ}
    {C_p : ℝ} {M_p : ℕ}
    (hPhi : ContDiff ℝ 2 Φ) (hγ : ContDiffAt ℝ 2 γ t)
    (hCp : 0 ≤ C_p) (hB : 0 ≤ B) (hG : 1 ≤ G)
    (hΦb : ∀ x : Plane × Plane,
      |Φ x| ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ Φ x‖ ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C_p * (1 + ‖x‖) ^ M_p)
    (hγ0 : ‖γ t‖ ≤ B) (hγ1 : ‖deriv γ t‖ ≤ G) (hγ2 : ‖iteratedDeriv 2 γ t‖ ≤ G) :
    |Φ (γ t)| ≤ C_p * (1 + B) ^ M_p ∧
    |deriv (fun r => Φ (γ r)) t| ≤ C_p * (1 + B) ^ M_p * G ∧
    |iteratedDeriv 2 (fun r => Φ (γ r)) t| ≤ 2 * C_p * (1 + B) ^ M_p * G ^ 2 := by
  have hP : C_p * (1 + ‖γ t‖) ^ M_p ≤ C_p * (1 + B) ^ M_p :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M_p) hCp
  have hb0 : |Φ (γ t)| ≤ C_p * (1 + B) ^ M_p := (hΦb (γ t)).1.trans hP
  have h1_ev : ∀ᶠ r in 𝓝 t, deriv (fun u => Φ (γ u)) r = fderiv ℝ Φ (γ r) (deriv γ r) :=
    (hγ.eventually (by simp)).mono fun r hr =>
      ((hPhi.differentiable (by norm_num) (γ r)).hasFDerivAt.comp_hasDerivAt r
        (hr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hb1 : |deriv (fun r => Φ (γ r)) t| ≤ C_p * (1 + B) ^ M_p * G := by
    rw [h1_ev.self_of_nhds]
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ (γ t)) (deriv γ t)).trans
      (mul_le_mul ((hΦb (γ t)).2.1.trans hP) hγ1 (norm_nonneg _) (by positivity))
  have hb2 : |iteratedDeriv 2 (fun r => Φ (γ r)) t| ≤ 2 * C_p * (1 + B) ^ M_p * G ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1_ev]
    have hfd_d : HasDerivAt (fun r => fderiv ℝ Φ (γ r)) (fderiv ℝ (fderiv ℝ Φ) (γ t) (deriv γ t)) t :=
      (((hPhi.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiableAt (by norm_num)).hasDerivAt)
    have hγ1_cd : ContDiffAt ℝ 1 (deriv γ) t :=
      ((hγ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ))))
    have hγ1_d : HasDerivAt (deriv γ) (iteratedDeriv 2 γ t) t := by
      have h : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
        (hγ1_cd.differentiableAt one_ne_zero).hasDerivAt
      rwa [show deriv (deriv γ) t = iteratedDeriv 2 γ t by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hd := hfd_d.clm_apply hγ1_d
    rw [hd.deriv]
    refine (abs_add_le _ _).trans ?_
    have ht1 : |fderiv ℝ Φ (γ t) (iteratedDeriv 2 γ t)| ≤ C_p * (1 + B) ^ M_p * G ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hΦb (γ t)).2.1.trans hP) (hγ2.trans (by nlinarith [hG])) (norm_nonneg _) (by positivity))
    have ht2 : |(fderiv ℝ (fderiv ℝ Φ) (γ t) (deriv γ t)) (deriv γ t)| ≤ C_p * (1 + B) ^ M_p * G ^ 2 := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) (γ t) (deriv γ t)‖ * ‖deriv γ t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) (γ t)‖ * ‖deriv γ t‖) * ‖deriv γ t‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ Φ) (γ t)‖ * ‖deriv γ t‖ ^ 2 := by ring
        _ ≤ (C_p * (1 + B) ^ M_p) * G ^ 2 :=
            mul_le_mul ((hΦb (γ t)).2.2.trans hP) (pow_le_pow_left₀ (norm_nonneg _) hγ1 2) (sq_nonneg _) (by positivity)
    linarith
  exact ⟨hb0, hb1, hb2⟩

/-- Elementary `j ≤ 2` derivative bounds on `1 / (2 * √(2 * s))`, `√s`, and `(√s)⁻¹` for `1 < s`. -/
private theorem sqrt_deriv_bounds {s : ℝ} (hs1 : 1 < s) :
    (∀ j ≤ 2, |iteratedDeriv j (fun s' => 1 / (2 * √(2 * s'))) s| ≤ 2) ∧
    (∀ j ≤ 2, |iteratedDeriv j (fun s' => (√s')⁻¹) s| ≤ 1) ∧
    |iteratedDeriv 2 (fun s' => √s') s| ≤ 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_s : 1 ≤ √s := Real.one_le_sqrt.mpr hs1.le
  have hsq_ge1 : 1 ≤ √(2 * s) := Real.one_le_sqrt.mpr (by linarith)
  have hinv_2 : ∀ j ≤ 2, |iteratedDeriv j (fun s' => 1 / (2 * √(2 * s'))) s| ≤ 2 := by
    have h1 : ∀ s' > 0, HasDerivAt (fun t => 1 / (2 * √(2 * t))) (-(1 / (2 * (2 * s') * √(2 * s')))) s' := by
      intro s' hs'
      have hsq' : HasDerivAt (fun t => √(2 * t)) (1 / √(2 * s')) s' :=
        ((Real.hasDerivAt_sqrt (by linarith : (2 * s') ≠ 0)).comp s'
          (by simpa only [mul_one] using (hasDerivAt_id' s').const_mul 2)).congr_deriv (by field_simp)
      have h2s : HasDerivAt (fun t => 2 * √(2 * t)) (2 / √(2 * s')) s' :=
        (hsq'.const_mul 2).congr_deriv (by ring)
      refine ((h2s.inv (by positivity)).congr_of_eventuallyEq (.of_forall fun _ => by simp [one_div])).congr_deriv ?_
      have hsq2 : √(2 * s') ^ 2 = 2 * s' := Real.sq_sqrt (by linarith)
      field_simp; rw [hsq2]
    have h2_val : HasDerivAt (fun s' => -(1 / (2 * (2 * s') * √(2 * s'))))
        (3 / (2 * (2 * s) ^ 2 * √(2 * s))) s := by
      have hp : HasDerivAt (fun s' => (2 * s') * √(2 * s')) (3 * √(2 * s)) s := by
        have hlin : HasDerivAt (fun s' => 2 * s') 2 s := by simpa using (hasDerivAt_id' s).const_mul 2
        have hsq' : HasDerivAt (fun s' => √(2 * s')) (1 / √(2 * s)) s :=
          ((Real.hasDerivAt_sqrt (by linarith : (2 * s) ≠ 0)).comp s
            (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul 2)).congr_deriv (by field_simp)
        refine (hlin.mul hsq').congr_deriv ?_
        have hsq2 : √(2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
        field_simp; rw [hsq2]; ring
      refine (((hp.const_mul 2).inv (by positivity)).neg.congr_of_eventuallyEq
        (.of_forall fun x => by change -(1 / (2 * (2 * x) * √(2 * x))) = -(2 * (2 * x * √(2 * x)))⁻¹; ring_nf)).congr_deriv ?_
      field_simp
    intro j hj
    match j with
    | 0 =>
      rw [iteratedDeriv_zero, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith) |>.trans (by norm_num)
    | 1 =>
      rw [iteratedDeriv_one, (h1 s hs0).deriv, abs_neg, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith) |>.trans (by norm_num)
    | 2 =>
      have heq : deriv (fun s' => 1 / (2 * √(2 * s'))) =ᶠ[𝓝 s] fun s' => -(1 / (2 * (2 * s') * √(2 * s'))) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs0) fun s' hs' => (h1 s' hs').deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq heq, h2_val.deriv,
        abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (2 * s) ^ 2 := by nlinarith
      nlinarith
  have hinv_s : ∀ j ≤ 2, |iteratedDeriv j (fun s' => (√s')⁻¹) s| ≤ 1 := by
    have hd : ∀ s' > 0, HasDerivAt (fun t => (√t)⁻¹) (-(1 / (2 * s' * √s'))) s' := by
      intro s' hs'
      refine ((Real.hasDerivAt_sqrt hs'.ne').inv (Real.sqrt_pos_of_pos hs').ne').congr_deriv ?_
      have hsq2 : √s' ^ 2 = s' := Real.sq_sqrt hs'.le
      field_simp; rw [hsq2]
    intro j hj
    match j with
    | 0 => rw [iteratedDeriv_zero, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hsq_s
    | 1 =>
      rw [iteratedDeriv_one, (hd s hs0).deriv, abs_neg, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    | 2 =>
      have heq : deriv (fun t => (√t)⁻¹) =ᶠ[𝓝 s] fun s' => -(1 / (2 * s' * √s')) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs0) fun s' hs' => (hd s' hs').deriv
      have hp : HasDerivAt (fun s' => 2 * s' * √s') (3 * √s) s :=
        (((hasDerivAt_id' s).const_mul 2).mul (Real.hasDerivAt_sqrt hs0.ne')).congr_deriv (by
          have hsq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le; field_simp; linarith)
      have hd2 : HasDerivAt (fun s' => -(1 / (2 * s' * √s'))) (3 / (4 * s ^ 2 * √s)) s := by
        refine ((hp.inv (by positivity)).neg.congr_of_eventuallyEq (.of_forall fun _ => by simp [one_div])).congr_deriv ?_
        field_simp; norm_num
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq heq, hd2.deriv,
        abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hsq2 : |iteratedDeriv 2 (fun s' => √s') s| ≤ 1 := by
    have heq : deriv (fun t => √t) =ᶠ[𝓝 s] fun s' => (1 / 2 : ℝ) * (√s')⁻¹ :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs0) fun s' hs' => by
        rw [(Real.hasDerivAt_sqrt hs'.ne').deriv]; ring
    have hd2 : HasDerivAt (fun s' => (1 / 2 : ℝ) * (√s')⁻¹) (-(1 / (4 * s * √s))) s := by
      refine (((Real.hasDerivAt_sqrt hs0.ne').inv (Real.sqrt_pos_of_pos hs0).ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hsq2' : √s ^ 2 = s := Real.sq_sqrt hs0.le
      field_simp; rw [hsq2']; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq heq, hd2.deriv,
      abs_neg, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  exact ⟨hinv_2, hinv_s, hsq2⟩

/-- Pointwise `v`-derivative bound on the Regime A integrand `ψ` (opaque constants). -/
private theorem tail_integrand_v_bound {fast slow : ℝ → ℝ}
    {fold height lower upper rx small large delta a cap s C_A M_G C_p B_arg C_G C_f C_I : ℝ}
    {N_A M_p N_tot M_tot : ℕ} {Φ : Plane × Plane → ℝ} {u : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hrx : 0 < rx) (_hsmall : 0 < small) (hCA : 0 < C_A) (hMG : 1 ≤ M_G) (hCp : 0 ≤ C_p)
    (hB_def : B_arg = max (3 + rx) 1)
    (hCG_def : C_G = max (3 + 3 * C_A + 10 * M_G + rx) 1)
    (hCf_def : C_f = 2 * C_p * (1 + B_arg) ^ M_p * C_G ^ 2)
    (hCI_def : C_I = 36 * C_f * (1 + 10 * M_G) * C_A + 1)
    (hN_def : N_tot = 3 * N_A + 2)
    (hM_def : M_tot = M_p + 4)
    (hPhi : ContDiff ℝ 2 Φ)
    (hPhi_bd : ∀ x : Plane × Plane,
      |Φ x| ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ Φ x‖ ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C_p * (1 + ‖x‖) ^ M_p)
    (hsp_lb : ∀ z a, |z| ≤ rx → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z))
    (hG_bd : ∀ delta a v x, 0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → |delta * x| ≤ rx →
      ∀ j, 1 ≤ j → j ≤ 3 → |iteratedDeriv j (slope fast slow fold (inner delta a) v) x| ≤ M_G * (1 + |v| + x ^ 2))
    (hphi_bd : ∀ z, |z| ≤ rx → 2 * (1 + 9 * |phi fast fold z|) ≤ M_G)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (ha : |a| ≤ 1 / 4) (hs1 : 1 < s)
    (box : FoldBox fast slow fold delta a cap)
    (var : VariationBounds fast slow fold delta a cap s small large (shot fast slow fold delta cap (s, a)))
    (hu_eq : ∀ᶠ q : Plane in 𝓝 (s, 0), ∀ v ∈ Icc (-cap) 0,
      u (q, v) = shot fast slow fold delta cap (q.1, a) v ∧
      HasDerivAt (fun τ => u (q, τ)) (slope fast slow fold (inner delta a) v (u (q, v))) v)
    (hu_sm : ∀ v ∈ Icc (-cap) 0, SmoothAt u ((s, 0), v))
    {v : ℝ} (hv : v ∈ Icc (-cap) 0)
    (hX_eq_s : u ((s, 0), v) = shot fast slow fold delta cap (s, a) v)
    (hXsq : u ((s, 0), v) ^ 2 ≤ 9 * (1 + |v|))
    (hzx : |delta * u ((s, 0), v)| ≤ rx)
    (hW0 : |-deriv (fun r => u ((r, 0), v)) s| ≤
      C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)))
    (hγ_cd : ContDiffAt ℝ 2 (fun sv : ℝ × ℝ =>
      ((delta * √sv.1, u ((sv.1, 0), sv.2) / √sv.1), (1 + sv.2 / sv.1, a))) (s, v))
    (hγ_norm : ‖((delta * √s, u ((s, 0), v) / √s), (1 + v / s, a))‖ ≤ B_arg * (1 + |v|)) :
    |deriv (fun v' =>
      (1 / (2 * √(2 * s))) *
        Φ ((delta * √s, u ((s, 0), v') / √s), (1 + v' / s, a)) *
        (-deriv (fun r => u ((r, 0), v')) s)) v| ≤
      C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_s : 1 ≤ √s := Real.one_le_sqrt.mpr hs1.le
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have h1s_nn : 0 ≤ 1 + s := by linarith only [hs0]
  have h1s1 : 1 ≤ 1 + s := by linarith only [hs0]
  have h1v1 : 1 ≤ 1 + |v| := by linarith only [abs_nonneg v]
  have h1B : 1 ≤ B_arg := by rw [hB_def]; exact le_max_right _ _
  have h1G : 1 ≤ C_G := by rw [hCG_def]; exact le_max_right _ _
  have hCG_lb : 3 + 3 * C_A + 10 * M_G + rx ≤ C_G := by rw [hCG_def]; exact le_max_left _ _
  have hCf_nn : 0 ≤ C_f := by rw [hCf_def]; positivity
  have hCI_nn : 0 ≤ C_I := by rw [hCI_def]; positivity
  let X : ℝ → ℝ → ℝ := fun s' w => u ((s', 0), w)
  let γ : ℝ × ℝ → Plane × Plane := fun sv =>
    ((delta * √sv.1, X sv.1 sv.2 / √sv.1), (1 + sv.2 / sv.1, a))
  have hsp_v : 1 / 2 ≤ a - slow (fold + delta * X s v) := hsp_lb (delta * X s v) a hzx ha
  have hXv_d : HasDerivAt (fun v' => X s v') (slope fast slow fold (inner delta a) v (X s v)) v :=
    (hu_eq.self_of_nhds v hv).2
  have hXv_abs : |deriv (fun v' => X s v') v| ≤ 10 * M_G * (1 + |v|) := by
    rw [hXv_d.deriv]
    have heq_s : slope fast slow fold (inner delta a) v (X s v) =
        (v + X s v ^ 2 * phi fast fold (delta * X s v)) / (a - slow (fold + delta * X s v)) := by
      simp [slope, numerator, speed, inner]
    rw [heq_s, abs_div, abs_of_pos (by linarith only [hsp_v] : 0 < a - slow (fold + delta * X s v))]
    refine (div_le_iff₀ (by linarith only [hsp_v])).mpr ?_
    have hnum : |v + X s v ^ 2 * phi fast fold (delta * X s v)| ≤ (1 + 9 * |phi fast fold (delta * X s v)|) * (1 + |v|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (X s v))]
      have hm := mul_le_mul_of_nonneg_right hXsq (abs_nonneg (phi fast fold (delta * X s v)))
      linarith only [hm, abs_nonneg v]
    have hm := mul_le_mul_of_nonneg_right (hphi_bd (delta * X s v) hzx) (by linarith only [h1v1] : 0 ≤ 1 + |v|)
    have hsp_m := mul_le_mul_of_nonneg_left hsp_v (show 0 ≤ 10 * M_G * (1 + |v|) by positivity)
    have hMGv : 0 ≤ M_G * (1 + |v|) := mul_nonneg (by linarith only [hMG]) (by linarith only [h1v1])
    linarith only [hnum, hm, hsp_m, hMGv]
  have hWv_d : HasDerivAt (fun v' => -deriv (fun r => X r v') s)
      (deriv (slope fast slow fold (inner delta a) v) (X s v) * (-deriv (fun r => X r v) s)) v := by
    have h1 := (regimeA_deriv_ode (X := fun s' t => shot fast slow fold delta cap (s', a) t)
      shape control hu_eq hu_sm hv (var.arc.regular box hv)).1
    have heq1 : (fun v' => -deriv (fun r => X r v') s) = fun v' => -(iteratedDeriv 1 (fun r => u ((r, 0), v')) s) := by
      funext v'; simp [X, iteratedDeriv_one]
    rw [heq1]; exact h1.neg.congr_deriv (by
      dsimp only [X]
      rw [show shot fast slow fold delta cap (s, a) v = u ((s, 0), v) from hX_eq_s.symm, iteratedDeriv_one]
      ring)
  have hGx_abs : |deriv (slope fast slow fold (inner delta a) v) (X s v)| ≤ 10 * M_G * (1 + |v|) := by
    have hgb := hG_bd delta a v (X s v) hd hd1 ha hzx 1 (by norm_num) (by norm_num)
    rw [iteratedDeriv_one] at hgb
    have h10 : 1 + |v| + X s v ^ 2 ≤ 10 * (1 + |v|) := by linarith only [hXsq]
    have hm := mul_le_mul_of_nonneg_left h10 (by linarith only [hMG] : 0 ≤ M_G)
    linarith only [hgb, hm]
  have hWv_abs : |deriv (fun v' => -deriv (fun r => X r v') s) v| ≤
      10 * M_G * C_A * (1 + s) ^ N_A * (1 + |v|) *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
    rw [hWv_d.deriv, abs_mul]
    exact (mul_le_mul hGx_abs hW0 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hγ_v_cd : ContDiffAt ℝ 2 (fun v' => γ (s, v')) v := hγ_cd.comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hγ_v1 : ‖deriv (fun v' => γ (s, v')) v‖ ≤ C_G * (1 + |v|) := by
    have hd2 : HasDerivAt (fun v' => X s v' / √s) (deriv (fun v' => X s v') v / √s) v :=
      (hXv_d.congr_deriv hXv_d.deriv.symm).div_const √s
    have hd3 : HasDerivAt (fun v' => 1 + v' / s) (1 / s) v :=
      ((hasDerivAt_id' v).div_const s).const_add 1 |>.congr_deriv (by ring)
    rw [(((hasDerivAt_const v (delta * √s)).prodMk hd2).prodMk (hd3.prodMk (hasDerivAt_const v a))).deriv,
      Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_zero]
    have h2 : |deriv (fun v' => X s v') v / √s| ≤ 10 * M_G * (1 + |v|) := by
      rw [abs_div, abs_of_pos hsq_pos]; exact (div_le_self (abs_nonneg _) hsq_s).trans hXv_abs
    have h3 : |1 / s| ≤ 1 + |v| := by
      rw [abs_of_pos (by positivity)]; exact (div_le_one hs0).mpr hs1.le |>.trans (by linarith only [abs_nonneg v])
    have hCG1 : 10 * M_G ≤ C_G := by linarith only [hCG_lb, hCA, hrx]
    exact max_le
      (max_le (by positivity) (h2.trans (mul_le_mul_of_nonneg_right hCG1 (by positivity))))
      (max_le (h3.trans (le_mul_of_one_le_left (by linarith only [h1v1]) h1G)) (by positivity))
  have hB_pow : (1 + B_arg * (1 + |v|)) ^ M_p ≤ (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith only [h1v1]) M_p
  have hP : C_p * (1 + ‖γ (s, v)‖) ^ M_p ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hγ_norm]) M_p) hCp).trans
      ((mul_le_mul_of_nonneg_left hB_pow hCp).trans_eq (by ring))
  have hΦ_v_d : |deriv (fun v' => Φ (γ (s, v'))) v| ≤ C_f * (1 + |v|) ^ (M_p + 2) := by
    have hev : deriv (fun v' => Φ (γ (s, v'))) v = fderiv ℝ Φ (γ (s, v)) (deriv (fun v' => γ (s, v')) v) :=
      ((hPhi.differentiable (by norm_num) (γ (s, v))).hasFDerivAt.comp_hasDerivAt v
        (hγ_v_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
    rw [hev]
    calc _ ≤ ‖fderiv ℝ Φ (γ (s, v))‖ * ‖deriv (fun v' => γ (s, v')) v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p) * (C_G * (1 + |v|)) :=
          mul_le_mul ((hPhi_bd (γ (s, v))).2.1.trans hP) hγ_v1 (norm_nonneg _) (by positivity)
      _ ≤ C_f * (1 + |v|) ^ (M_p + 2) := by
          rw [hCf_def, pow_add]
          have h1_le : 1 ≤ C_G * (1 + |v|) := one_le_mul_of_one_le_of_one_le h1G h1v1
          have hsq : C_G * (1 + |v|) ≤ 2 * (C_G ^ 2 * (1 + |v|) ^ 2) := by
            have hle : C_G * (1 + |v|) ≤ (C_G * (1 + |v|)) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right (by linarith only [h1_le]) h1_le
            linarith only [hle, show 0 ≤ C_G ^ 2 * (1 + |v|) ^ 2 by positivity]
          have hnn : 0 ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := by positivity
          have hm := mul_le_mul_of_nonneg_left hsq hnn
          linarith only [hm]
  have hΦ0 : |Φ (γ (s, v))| ≤ C_f * (1 + |v|) ^ (M_p + 2) := by
    have h1_le : 1 ≤ C_G * (1 + |v|) := one_le_mul_of_one_le_of_one_le h1G h1v1
    have h1 : 1 ≤ 2 * C_G ^ 2 * (1 + |v|) ^ 2 := by
      have hsq : 1 ^ 2 ≤ (C_G * (1 + |v|)) ^ 2 := pow_le_pow_left₀ zero_le_one h1_le 2
      linarith only [hsq, show 0 ≤ C_G ^ 2 * (1 + |v|) ^ 2 by positivity]
    calc _ ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := (hPhi_bd (γ (s, v))).1.trans hP
      _ ≤ C_f * (1 + |v|) ^ (M_p + 2) := by
          rw [hCf_def, pow_add]
          have hnn : 0 ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := by positivity
          have hm := mul_le_mul_of_nonneg_left h1 hnn
          linarith only [hm]
  have hprod_d : HasDerivAt (fun v' => Φ (γ (s, v')) * (-deriv (fun r => X r v') s))
      (deriv (fun v' => Φ (γ (s, v'))) v * (-deriv (fun r => X r v) s) +
        Φ (γ (s, v)) * deriv (fun v' => -deriv (fun r => X r v') s) v) v :=
    (((hPhi.differentiable (by norm_num) (γ (s, v))).comp v
      (hγ_v_cd.differentiableAt (by norm_num))).hasDerivAt.mul hWv_d).congr_deriv (by rw [hWv_d.deriv]; rfl)
  have hψv_eq : deriv (fun v' => (1 / (2 * √(2 * s))) * Φ (γ (s, v')) * (-deriv (fun r => X r v') s)) v =
      (1 / (2 * √(2 * s))) *
      (deriv (fun v' => Φ (γ (s, v'))) v * (-deriv (fun r => X r v) s) +
        Φ (γ (s, v)) * deriv (fun v' => -deriv (fun r => X r v') s) v) :=
    ((hprod_d.const_mul (1 / (2 * √(2 * s)))).congr_of_eventuallyEq
      (.of_forall fun y => by dsimp only [γ]; ring)).deriv
  rw [hψv_eq, abs_mul, abs_of_pos (by positivity)]
  have hinv0 : 1 / (2 * √(2 * s)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 * s by linarith only [hs1])])
  have h1vp : (1 + |v|) ^ (M_p + 2) ≤ (1 + |v|) ^ M_tot := pow_le_pow_right₀ h1v1 (by rw [hM_def]; omega)
  have h1vp2 : (1 + |v|) ^ (M_p + 2) * (1 + |v|) ≤ (1 + |v|) ^ M_tot := by
    rw [← pow_succ]; exact pow_le_pow_right₀ h1v1 (by rw [hM_def]; omega)
  have h1pow' : (1 + s) ^ N_A ≤ (1 + s) ^ N_tot := pow_le_pow_right₀ h1s1 (by rw [hN_def]; omega)
  have hsum_c : C_f * (1 + 10 * M_G) * C_A ≤ C_I := by
    rw [hCI_def]; linarith only [show 0 ≤ C_f * (1 + 10 * M_G) * C_A by positivity]
  have hsum_v : |deriv (fun v' => Φ (γ (s, v'))) v * (-deriv (fun r => X r v) s) +
      Φ (γ (s, v)) * deriv (fun v' => -deriv (fun r => X r v') s) v| ≤
      C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hb1 : |deriv (fun v' => Φ (γ (s, v'))) v| * |-deriv (fun r => X r v) s| ≤
        C_f * C_A * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hm := mul_le_mul hΦ_v_d hW0 (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h1vp
        (show 0 ≤ C_f * C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) by positivity)
      linarith only [hm, hm2]
    have hb2 : |Φ (γ (s, v))| * |deriv (fun v' => -deriv (fun r => X r v') s) v| ≤
        C_f * (10 * M_G) * C_A * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      have hm := mul_le_mul hΦ0 hWv_abs (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h1vp2
        (show 0 ≤ C_f * (10 * M_G) * C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) by positivity)
      linarith only [hm, hm2]
    have hfac : C_f * C_A * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) +
        C_f * (10 * M_G) * C_A * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) =
        (C_f * (1 + 10 * M_G) * C_A) * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
      simp only [← add_mul]; congr 3; rw [mul_add, mul_one]
    calc _ ≤ (C_f * (1 + 10 * M_G) * C_A) * (1 + s) ^ N_A * (1 + |v|) ^ M_tot *
            Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) :=
          (add_le_add hb1 hb2).trans_eq hfac
      _ ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
            Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hsum_c h1pow' (pow_nonneg h1s_nn N_A) hCI_nn) (pow_nonneg (by linarith only [h1v1]) M_tot))
            (Real.exp_pos _).le
  exact (mul_le_mul hinv0 hsum_v (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Pointwise `s`- and `v`-derivative bounds on the Regime A integrand `ψ` (opaque constants). -/
private theorem tail_integrand_pointwise_bounds_aux {fast slow : ℝ → ℝ}
    {fold height lower upper rx small large delta a cap s C_A M_G C_p B_arg C_G C_f C_I : ℝ}
    {N_A M_p N_tot M_tot : ℕ} {Φ : Plane × Plane → ℝ} {u : Plane × ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hrx : 0 < rx) (hsmall : 0 < small) (hCA : 0 < C_A) (hMG : 1 ≤ M_G) (hCp : 0 ≤ C_p)
    (hB_def : B_arg = max (3 + rx) 1)
    (hCG_def : C_G = max (3 + 3 * C_A + 10 * M_G + rx) 1)
    (hCf_def : C_f = 2 * C_p * (1 + B_arg) ^ M_p * C_G ^ 2)
    (hCI_def : C_I = 36 * C_f * (1 + 10 * M_G) * C_A + 1)
    (hN_def : N_tot = 3 * N_A + 2)
    (hM_def : M_tot = M_p + 4)
    (hPhi : ContDiff ℝ 2 Φ)
    (hPhi_bd : ∀ x : Plane × Plane,
      |Φ x| ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ Φ x‖ ≤ C_p * (1 + ‖x‖) ^ M_p ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C_p * (1 + ‖x‖) ^ M_p)
    (hsp_lb : ∀ z a, |z| ≤ rx → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z))
    (hG_bd : ∀ delta a v x, 0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → |delta * x| ≤ rx →
      ∀ j, 1 ≤ j → j ≤ 3 → |iteratedDeriv j (slope fast slow fold (inner delta a) v) x| ≤ M_G * (1 + |v| + x ^ 2))
    (hphi_bd : ∀ z, |z| ≤ rx → 2 * (1 + 9 * |phi fast fold z|) ≤ M_G)
    (hA_bd : ∀ v ∈ Icc (-cap) 0, ∀ j, 1 ≤ j → j ≤ 3 →
      |iteratedDeriv j (fun s' => shot fast slow fold delta cap (s', a) v) s| ≤
        C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)))
    (hd : 0 < delta) (hd1 : delta ≤ 1) (ha : |a| ≤ 1 / 4) (hnarrow : delta * wall cap ≤ rx)
    (hs1 : 1 < s) (hscap : 4 * s < cap)
    (box : FoldBox fast slow fold delta a cap)
    (var : VariationBounds fast slow fold delta a cap s small large (shot fast slow fold delta cap (s, a)))
    (hu_eq : ∀ᶠ q : Plane in 𝓝 (s, 0), ∀ v ∈ Icc (-cap) 0,
      u (q, v) = shot fast slow fold delta cap (q.1, a) v ∧
      HasDerivAt (fun τ => u (q, τ)) (slope fast slow fold (inner delta a) v (u (q, v))) v)
    (hu_sm : ∀ v ∈ Icc (-cap) 0, SmoothAt u ((s, 0), v))
    {v : ℝ} (hv : v ∈ Icc (-cap) 0) :
    let ψ : ℝ × ℝ → ℝ := fun sv =>
      (1 / (2 * √(2 * sv.1))) *
        Φ ((delta * √sv.1, u ((sv.1, 0), sv.2) / √sv.1), (1 + sv.2 / sv.1, a)) *
        (-deriv (fun r => u ((r, 0), sv.2)) sv.1)
    |ψ (s, v)| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
    |deriv (fun s' => ψ (s', v)) s| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
    |iteratedDeriv 2 (fun s' => ψ (s', v)) s| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
    |deriv (fun v' => ψ (s, v')) v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
  intro ψ
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_s : 1 ≤ √s := Real.one_le_sqrt.mpr hs1.le
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have h1s_nn : 0 ≤ 1 + s := by linarith only [hs0]
  have h1s1 : 1 ≤ 1 + s := by linarith only [hs0]
  have h1v1 : 1 ≤ 1 + |v| := by linarith only [abs_nonneg v]
  have h1B : 1 ≤ B_arg := by rw [hB_def]; exact le_max_right _ _
  have hBa : 3 + rx ≤ B_arg := by rw [hB_def]; exact le_max_left _ _
  have h1G : 1 ≤ C_G := by rw [hCG_def]; exact le_max_right _ _
  have hCG_lb : 3 + 3 * C_A + 10 * M_G + rx ≤ C_G := by rw [hCG_def]; exact le_max_left _ _
  have hCf_nn : 0 ≤ C_f := by rw [hCf_def]; positivity
  have hCI_nn : 0 ≤ C_I := by rw [hCI_def]; positivity
  have h1pow : 1 ≤ (1 + s) ^ N_A := one_le_pow₀ h1s1
  have hG_p : 1 ≤ C_G * (1 + s) ^ N_A := one_le_mul_of_one_le_of_one_le h1G h1pow
  have h1_le_Gpv : 1 ≤ C_G * (1 + s) ^ N_A * (1 + |v|) := one_le_mul_of_one_le_of_one_le hG_p h1v1
  obtain ⟨hinv_2, hinv_s, hsq2_b⟩ := sqrt_deriv_bounds hs1
  let X : ℝ → ℝ → ℝ := fun s' w => u ((s', 0), w)
  let γ : ℝ × ℝ → Plane × Plane := fun sv =>
    ((delta * √sv.1, X sv.1 sv.2 / √sv.1), (1 + sv.2 / sv.1, a))
  have hX_sm : SmoothAt (fun sv : ℝ × ℝ => X sv.1 sv.2) (s, v) :=
    (hu_sm v hv).comp (f := fun sv : ℝ × ℝ => ((sv.1, (0 : ℝ)), sv.2))
      (SmoothAt.of_contDiff (by fun_prop))
  have hW_sm : SmoothAt (fun sv : ℝ × ℝ => -deriv (fun r => X r sv.2) sv.1) (s, v) := by
    have heq : (fun sv : ℝ × ℝ => deriv (fun r => X r sv.2) sv.1) =ᶠ[𝓝 (s, v)]
        fun sv : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) sv (1, 0) :=
      hX_sm.eventually.mono fun p hp =>
        ((hp.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, p.2)) p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    exact ((SmoothAt.const 0 _).sub ((hX_sm.fderiv_apply (1, 0)).congr heq.symm)).congr (.of_forall fun _ => by simp)
  have hγ_cd : ContDiffAt ℝ 2 γ (s, v) := by
    have hsqc : ContDiffAt ℝ 2 (fun sv : ℝ × ℝ => √sv.1) (s, v) := contDiffAt_fst.sqrt hs0.ne'
    exact ((contDiffAt_const.mul hsqc).prodMk ((hX_sm.self.of_le (by simp)).div hsqc hsq_pos.ne')).prodMk
      ((contDiffAt_const.add (contDiffAt_snd.div contDiffAt_fst hs0.ne')).prodMk contDiffAt_const)
  have hX_eq_s : X s v = shot fast slow fold delta cap (s, a) v := (hu_eq.self_of_nhds v hv).1
  have hXsq : X s v ^ 2 ≤ 9 * (1 + |v|) := by
    have hab := var.arc.above (-v) (depth_mem_of_level hv); rw [neg_neg] at hab
    have h1 : X s v ^ 2 ≤ wall (-v) ^ 2 := by
      rw [hX_eq_s]; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [wall_sq (neg_nonneg.mpr hv.2)] at h1; rwa [abs_of_nonpos hv.2]
  have hX_val : |X s v| ≤ 3 * (1 + |v|) := by
    have h1 : |X s v| ^ 2 ≤ (3 * (1 + |v|)) ^ 2 := by rw [sq_abs]; nlinarith [hXsq, abs_nonneg v]
    exact le_of_sq_le_sq h1 (by positivity)
  have hzx : |delta * X s v| ≤ rx := by
    have hab := var.arc.above (-v) (depth_mem_of_level hv); rw [neg_neg] at hab
    rw [hX_eq_s, abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hab.trans (wall_mono (neg_le.mp hv.1))) hd.le).trans hnarrow
  have hX_sd (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
      |iteratedDeriv j (fun s' => X s' v) s| ≤
        C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
    have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    rw [Filter.EventuallyEq.iteratedDeriv_eq j (ht.eventually hu_eq |>.mono fun s' hs' => (hs' v hv).1)]
    exact hA_bd v hv j hj1 hj3
  have hW_sd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s' => -deriv (fun r => X r v) s') s| ≤
        C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
    have : (fun s' => -deriv (fun r => X r v) s') = -(deriv (fun r => X r v)) := rfl
    rw [this, iteratedDeriv_neg, ← iteratedDeriv_succ', abs_neg]
    exact hX_sd (j + 1) (by omega) (by omega)
  have he1 : Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hγ_norm : ‖γ (s, v)‖ ≤ B_arg * (1 + |v|) := by
    have h1 : |delta * √s| ≤ rx := by
      rw [abs_mul, abs_of_pos hd, abs_of_pos hsq_pos]
      have hws : √s ≤ wall cap := by
        unfold wall
        have hsq_le := Real.sqrt_le_sqrt (show s ≤ 1 + cap by linarith only [hscap, hs0])
        linarith only [hsq_le, Real.sqrt_nonneg (1 + cap)]
      exact (mul_le_mul_of_nonneg_left hws hd.le).trans hnarrow
    have h2 : |X s v / √s| ≤ 3 * (1 + |v|) := by
      rw [abs_div, abs_of_pos hsq_pos]; exact (div_le_self (abs_nonneg _) hsq_s).trans hX_val
    have h3 : |1 + v / s| ≤ 1 + |v| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_div, abs_of_pos hs0]; linarith only [div_le_self (abs_nonneg v) hs1.le]
    have h4 : |a| ≤ 1 + |v| := by linarith only [ha, abs_nonneg v]
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    have h3B : 3 * (1 + |v|) ≤ B_arg * (1 + |v|) :=
      mul_le_mul_of_nonneg_right (by linarith only [hBa, hrx]) (by linarith only [h1v1])
    have hrxB : rx ≤ B_arg * (1 + |v|) :=
      (by linarith only [hBa] : rx ≤ B_arg).trans (le_mul_of_one_le_right (by linarith only [h1B]) h1v1)
    have h1Bv : 1 + |v| ≤ B_arg * (1 + |v|) := le_mul_of_one_le_left (by linarith only [h1v1]) h1B
    exact max_le (max_le (h1.trans hrxB) (h2.trans h3B)) (max_le (h3.trans h1Bv) (h4.trans h1Bv))
  have hγ_s_cd : ContDiffAt ℝ 2 (fun s' => γ (s', v)) s :=
    hγ_cd.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hγ_s1 : ‖deriv (fun s' => γ (s', v)) s‖ ≤ C_G * (1 + s) ^ N_A * (1 + |v|) := by
    have hds1 : HasDerivAt (fun s' => delta * √s') (delta / (2 * √s)) s :=
      ((Real.hasDerivAt_sqrt hs0.ne').const_mul delta).congr_deriv (by ring)
    have hds2 : HasDerivAt (fun s' => X s' v / √s')
        ((deriv (fun s' => X s' v) s * √s - X s v / (2 * √s)) / s) s := by
      have hx' : HasDerivAt (fun s' => X s' v) (deriv (fun s' => X s' v) s) s := by
        simpa only [Function.comp_def, id_eq] using
          ((hX_sm.self.comp s (contDiffAt_id.prodMk contDiffAt_const) |>.differentiableAt (by simp))).hasDerivAt
      exact (hx'.div (Real.hasDerivAt_sqrt hs0.ne') hsq_pos.ne').congr_deriv (by
        have hsq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
        field_simp; rw [hsq2]; ring)
    have hds3 : HasDerivAt (fun s' => 1 + v / s') (-(v / s ^ 2)) s :=
      (((hasDerivAt_inv hs0.ne').const_mul v).const_add 1).congr_deriv (by ring)
    have hdγ := ((hds1.prodMk hds2).prodMk (hds3.prodMk (hasDerivAt_const s a))).deriv
    rw [hdγ, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_zero]
    have hW0 : |deriv (fun s' => X s' v) s| ≤ C_A * (1 + s) ^ N_A := by
      have hW0_e := hX_sd 1 (by norm_num) (by norm_num); rw [iteratedDeriv_one] at hW0_e
      have hnn : 0 ≤ C_A * (1 + s) ^ N_A := mul_nonneg hCA.le (pow_nonneg h1s_nn N_A)
      exact hW0_e.trans (mul_le_of_le_one_right hnn he1)
    have ha1 : |delta / (2 * √s)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).mpr (by linarith only [hd1, hsq_s])
    have ha2 : |(deriv (fun s' => X s' v) s * √s - X s v / (2 * √s)) / s| ≤
        (C_A + 2) * (1 + s) ^ N_A * (1 + |v|) := by
      rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hsq_pos, abs_div, abs_of_pos (show 0 < 2 * √s by positivity)]
      have hsq_le_s : √s ≤ s := by
        have hsq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
        have hmul := mul_le_mul_of_nonneg_left hsq_s hsq_pos.le
        linarith only [hsq2, hmul]
      have ht1 : |deriv (fun s' => X s' v) s| * √s ≤ C_A * (1 + s) ^ N_A * s :=
        mul_le_mul hW0 hsq_le_s hsq_pos.le (mul_nonneg hCA.le (pow_nonneg h1s_nn N_A))
      have ht2 : |X s v| / (2 * √s) ≤ 2 * (1 + |v|) * s := by
        have hd_le : |X s v| / (2 * √s) ≤ 3 * (1 + |v|) / 2 :=
          (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith only [hsq_s] : (2 : ℝ) ≤ 2 * √s)).trans
            (by linarith only [hX_val])
        have hstep : 3 * (1 + |v|) / 2 ≤ 2 * (1 + |v|) := by linarith only [h1v1]
        have hstep2 : 2 * (1 + |v|) ≤ 2 * (1 + |v|) * s :=
          le_mul_of_one_le_right (by linarith only [h1v1]) hs1.le
        linarith only [hd_le, hstep, hstep2]
      have hCA_p : 0 ≤ C_A * (1 + s) ^ N_A := mul_nonneg hCA.le (pow_nonneg h1s_nn N_A)
      have ht1' : |deriv (fun s' => X s' v) s| * √s ≤ C_A * (1 + s) ^ N_A * (1 + |v|) * s :=
        ht1.trans (by
          have hmul := mul_le_mul_of_nonneg_left h1v1 (mul_nonneg hCA_p hs0.le)
          linarith only [hmul])
      have ht2' : |X s v| / (2 * √s) ≤ 2 * (1 + s) ^ N_A * (1 + |v|) * s :=
        ht2.trans (by
          have hmul := mul_le_mul_of_nonneg_left h1pow (show 0 ≤ 2 * (1 + |v|) * s by positivity)
          linarith only [hmul])
      exact (add_le_add ht1' ht2').trans_eq (by ring)
    have ha3 : |-(v / s ^ 2)| ≤ 1 + |v| := by
      rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hs0)]
      have hsq1 : 1 ≤ s ^ 2 := by nlinarith only [hs1]
      linarith only [div_le_self (abs_nonneg v) hsq1]
    have hCG : C_A + 2 ≤ C_G := by linarith only [hCG_lb, hrx, hMG, hCA]
    exact max_le
      (max_le (ha1.trans h1_le_Gpv)
        (ha2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCG (pow_nonneg h1s_nn N_A)) (by linarith only [h1v1]))))
      (max_le (ha3.trans (by
          have hmul := mul_le_mul_of_nonneg_right hG_p (show 0 ≤ 1 + |v| by linarith only [h1v1])
          linarith only [hmul])) (by linarith only [h1_le_Gpv]))
  have hγ_s2 : ‖iteratedDeriv 2 (fun s' => γ (s', v)) s‖ ≤ C_G * (1 + s) ^ N_A * (1 + |v|) := by
    have h1 : |iteratedDeriv 2 (fun s' => delta * √s') s| ≤ 1 := by
      have hsq_cd : ContDiffAt ℝ 2 (fun s' : ℝ => √s') s := contDiffAt_id.sqrt hs0.ne'
      rw [iteratedDeriv_const_mul delta hsq_cd, abs_mul, abs_of_pos hd]
      exact (mul_le_mul hd1 hsq2_b (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h2 : |iteratedDeriv 2 (fun s' => X s' v / √s') s| ≤ (3 * C_A + 3) * (1 + s) ^ N_A * (1 + |v|) := by
      have hx_cd : ContDiffAt ℝ 2 (fun s' => X s' v) s := (hX_sm.self.comp s (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
      have hinv_cd : ContDiffAt ℝ 2 (fun s' => (√s')⁻¹) s := (contDiffAt_id.sqrt hs0.ne').inv hsq_pos.ne'
      have hfn_eq : (fun s' => X s' v / √s') = (fun s' => X s' v) * (fun s' => (√s')⁻¹) := by funext s'; exact div_eq_mul_inv _ _
      rw [hfn_eq, iteratedDeriv_mul (n := 2) hx_cd hinv_cd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hi0 : |(√s)⁻¹| ≤ 1 := by simpa only [iteratedDeriv_zero] using hinv_s 0 (by omega)
      have hi1 : |deriv (fun s' => (√s')⁻¹) s| ≤ 1 := by simpa only [iteratedDeriv_one] using hinv_s 1 (by omega)
      have hi2 : |iteratedDeriv 2 (fun s' => (√s')⁻¹) s| ≤ 1 := hinv_s 2 (by omega)
      have hCA_p_nn : 0 ≤ C_A * (1 + s) ^ N_A := mul_nonneg hCA.le (pow_nonneg h1s_nn N_A)
      have hW1 : |iteratedDeriv 1 (fun s' => X s' v) s| ≤ C_A * (1 + s) ^ N_A :=
        (hX_sd 1 (by norm_num) (by norm_num)).trans (mul_le_of_le_one_right hCA_p_nn he1)
      have hW2 : |iteratedDeriv 2 (fun s' => X s' v) s| ≤ C_A * (1 + s) ^ N_A :=
        (hX_sd 2 (by norm_num) (by norm_num)).trans (mul_le_of_le_one_right hCA_p_nn he1)
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
        Nat.sub_zero, Nat.sub_self, one_mul, iteratedDeriv_zero, iteratedDeriv_one]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb0' : |X s v| * |iteratedDeriv 2 (fun s' => (√s')⁻¹) s| ≤ 3 * (1 + s) ^ N_A * (1 + |v|) := by
        have hstep1 := mul_le_mul hX_val hi2 (abs_nonneg _) (by positivity)
        have hstep2 := le_mul_of_one_le_right (show 0 ≤ 3 * (1 + |v|) by positivity) h1pow
        linarith only [hstep1, hstep2]
      have hb1' : 2 * |deriv (fun s' => X s' v) s| * |deriv (fun s' => (√s')⁻¹) s| ≤ 2 * C_A * (1 + s) ^ N_A * (1 + |v|) := by
        rw [← iteratedDeriv_one]
        have hstep1 := mul_le_mul hW1 hi1 (abs_nonneg _) hCA_p_nn
        have hstep2 := le_mul_of_one_le_right hCA_p_nn h1v1
        linarith only [hstep1, hstep2]
      have hb2' : |iteratedDeriv 2 (fun s' => X s' v) s| * |(√s)⁻¹| ≤ C_A * (1 + s) ^ N_A * (1 + |v|) := by
        have hstep1 := mul_le_mul hW2 hi0 (abs_nonneg _) hCA_p_nn
        have hstep2 := le_mul_of_one_le_right hCA_p_nn h1v1
        linarith only [hstep1, hstep2]
      rw [show (2 : ℕ) - 1 = 1 from rfl, iteratedDeriv_one]
      linarith only [hb0', hb1', hb2']
    have h3 : |iteratedDeriv 2 (fun s' => 1 + v / s') s| ≤ 2 * (1 + |v|) := by
      have hd_w : ∀ s' > 0, HasDerivAt (fun t => 1 + v / t) (-(v / s' ^ 2)) s' :=
        fun s' hs' => (((hasDerivAt_inv hs'.ne').const_mul v).const_add 1).congr_deriv (by ring)
      have heq : deriv (fun t => 1 + v / t) =ᶠ[𝓝 s] fun s' => -(v / s' ^ 2) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs0) fun s' hs' => (hd_w s' hs').deriv
      have hd2 : HasDerivAt (fun s' => -(v / s' ^ 2)) (2 * v / s ^ 3) s :=
        ((((hasDerivAt_pow 2 s).inv (sq_pos_of_pos hs0).ne').const_mul v).neg.congr_of_eventuallyEq
          (.of_forall fun _ => by simp [div_eq_mul_inv])).congr_deriv (by field_simp; ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq heq, hd2.deriv,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hs0 3)]
      have h1s3 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1.le
      linarith only [div_le_self (show 0 ≤ 2 * |v| by positivity) h1s3]
    have hcomp_d {E1 E2 : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
        [NormedAddCommGroup E2] [NormedSpace ℝ E2]
        {f1 : ℝ → E1} {f2 : ℝ → E2} (hf1 : ContDiffAt ℝ 2 f1 s) (hf2 : ContDiffAt ℝ 2 f2 s) :
        iteratedDeriv 2 (fun s' => (f1 s', f2 s')) s = (iteratedDeriv 2 f1 s, iteratedDeriv 2 f2 s) := by
      have heq1 : deriv (fun s' => (f1 s', f2 s')) =ᶠ[𝓝 s] fun s' => (deriv f1 s', deriv f2 s') := by
        filter_upwards [hf1.eventually (by simp), hf2.eventually (by simp)] with r hr1 hr2
        exact ((hr1.differentiableAt (by norm_num)).hasDerivAt.prodMk (hr2.differentiableAt (by norm_num)).hasDerivAt).deriv
      have hf1d : DifferentiableAt ℝ (deriv f1) s :=
        ((hf1.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
      have hf2d : DifferentiableAt ℝ (deriv f2) s :=
        ((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq heq1, (hf1d.hasDerivAt.prodMk hf2d.hasDerivAt).deriv]
      have h1e : deriv (deriv f1) s = iteratedDeriv 2 f1 s := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h2e : deriv (deriv f2) s = iteratedDeriv 2 f2 s := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp only [h1e, h2e]
    have hs_c : ContDiffAt ℝ 2 (fun s' => delta * √s') s := contDiffAt_const.mul (contDiffAt_id.sqrt hs0.ne')
    have hx_c : ContDiffAt ℝ 2 (fun s' => X s' v / √s') s :=
      ((hX_sm.self.comp s (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)).div (contDiffAt_id.sqrt hs0.ne') hsq_pos.ne'
    have hw_c : ContDiffAt ℝ 2 (fun s' => 1 + v / s') s := contDiffAt_const.add (contDiffAt_const.div contDiffAt_id hs0.ne')
    rw [show (fun s' => γ (s', v)) = fun s' => ((delta * √s', X s' v / √s'), (1 + v / s', a)) from rfl,
      hcomp_d (f1 := fun s' => (delta * √s', X s' v / √s')) (f2 := fun s' => (1 + v / s', a)) (hs_c.prodMk hx_c) (hw_c.prodMk contDiffAt_const),
      hcomp_d hs_c hx_c, hcomp_d hw_c (contDiffAt_const (c := a))]
    simp only [iteratedDeriv_const, Nat.reduceEqDiff, ite_false, Prod.norm_def, Real.norm_eq_abs, abs_zero]
    have hCG : 3 * C_A + 3 ≤ C_G := by linarith only [hCG_lb, hrx, hMG]
    have h2G : 2 ≤ C_G := by linarith only [hCG_lb, hrx, hMG, hCA]
    have h2_le_Gpv : 2 * (1 + |v|) ≤ C_G * (1 + s) ^ N_A * (1 + |v|) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [h2G]) h1pow |>.trans' h2G) (by linarith only [h1v1])
    exact max_le
      (max_le (h1.trans h1_le_Gpv)
        (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCG (pow_nonneg h1s_nn N_A)) (by linarith only [h1v1]))))
      (max_le (h3.trans h2_le_Gpv) (by linarith only [h1_le_Gpv]))
  -- Bound `Φ(γ(s, v))` and its first two `s`-derivatives
  have hΦ_s := polyC2_comp_deriv_bounds (t := s) (B := B_arg * (1 + |v|)) (G := C_G * (1 + s) ^ N_A * (1 + |v|))
    hPhi hγ_s_cd hCp (by positivity) h1_le_Gpv hPhi_bd (hγ_norm) hγ_s1 hγ_s2
  have hB_pow : (1 + B_arg * (1 + |v|)) ^ M_p ≤ (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith only [h1v1]) M_p
  have hΦ_s_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s' => Φ (γ (s', v))) s| ≤ C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := by
    have hG2_eq : (C_G * (1 + s) ^ N_A * (1 + |v|)) ^ 2 = C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm N_A 2]
    have hbase_le : C_p * (1 + B_arg * (1 + |v|)) ^ M_p ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p :=
      (mul_le_mul_of_nonneg_left hB_pow hCp).trans_eq (by ring)
    have hbp_nn : 0 ≤ C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p := by positivity
    have hCf_eq : C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) =
        2 * (C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p * (C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2)) := by
      rw [hCf_def, pow_add]; ring
    have hG2_nn : 0 ≤ C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2 := by positivity
    have hstep2 : C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p * (C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2) ≤
        C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := by
      rw [hCf_eq]; linarith only [mul_nonneg hbp_nn hG2_nn]
    match j with
    | 0 =>
      rw [iteratedDeriv_zero]
      have h1 : 1 ≤ C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2 := by
        have hsq1 : 1 ^ 2 ≤ (C_G * (1 + s) ^ N_A * (1 + |v|)) ^ 2 := pow_le_pow_left₀ zero_le_one h1_le_Gpv 2
        rw [one_pow, hG2_eq] at hsq1; exact hsq1
      have hstep1 := mul_le_mul_of_nonneg_left h1 hbp_nn
      exact hΦ_s.1.trans (hbase_le.trans ((by linarith only [hstep1] : _ ≤ _).trans hstep2))
    | 1 =>
      rw [iteratedDeriv_one]
      have hG12 : C_G * (1 + s) ^ N_A * (1 + |v|) ≤ C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2 := by
        rw [← hG2_eq, sq]; exact le_mul_of_one_le_right (by linarith only [h1_le_Gpv]) h1_le_Gpv
      calc |deriv (fun s' => Φ (γ (s', v))) s|
          ≤ (C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p) * (C_G * (1 + s) ^ N_A * (1 + |v|)) :=
            hΦ_s.2.1.trans (mul_le_mul_of_nonneg_right hbase_le (by positivity))
        _ ≤ (C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p) * (C_G ^ 2 * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ 2) :=
            mul_le_mul_of_nonneg_left hG12 hbp_nn
        _ ≤ C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := hstep2
    | 2 =>
      have hmul := mul_le_mul_of_nonneg_right hbase_le (sq_nonneg (C_G * (1 + s) ^ N_A * (1 + |v|)))
      calc |iteratedDeriv 2 (fun s' => Φ (γ (s', v))) s|
          ≤ 2 * (C_p * (1 + B_arg) ^ M_p * (1 + |v|) ^ M_p) * (C_G * (1 + s) ^ N_A * (1 + |v|)) ^ 2 :=
            hΦ_s.2.2.trans (by linarith only [hmul])
        _ = C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := by rw [hG2_eq, hCf_eq]; ring
  have h2s_ne : 2 * s ≠ 0 := by linarith only [hs0]
  have hden_ne : 2 * √(2 * s) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos_of_pos (by linarith only [hs0])).ne'
  have hP_cd : ContDiffAt ℝ 2 (fun s' => (1 / (2 * √(2 * s'))) * Φ (γ (s', v))) s :=
    (contDiffAt_const.div (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).sqrt h2s_ne))
      hden_ne).mul (hPhi.contDiffAt.comp s hγ_s_cd)
  have hW_cd : ContDiffAt ℝ 2 (fun s' => -deriv (fun r => X r v) s') s :=
    (hW_sm.self.comp s (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have hP_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s' => (1 / (2 * √(2 * s'))) * Φ (γ (s', v))) s| ≤
        8 * C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := by
    have hi_cd : ContDiffAt ℝ 2 (fun s' => 1 / (2 * √(2 * s'))) s :=
      contDiffAt_const.div (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).sqrt h2s_ne)) hden_ne
    have hφ_cd : ContDiffAt ℝ 2 (fun s' => Φ (γ (s', v))) s := hPhi.contDiffAt.comp s hγ_s_cd
    have hmul_p : (fun s' => (1 / (2 * √(2 * s'))) * Φ (γ (s', v))) =
        (fun s' => 1 / (2 * √(2 * s'))) * (fun s' => Φ (γ (s', v))) := rfl
    rw [hmul_p, iteratedDeriv_mul (n := j) (hi_cd.of_le (by exact_mod_cast hj)) (hφ_cd.of_le (by exact_mod_cast hj))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i (fun s' => 1 / (2 * √(2 * s'))) s *
        iteratedDeriv (j - i) (fun s' => Φ (γ (s', v))) s| ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (2 * (C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (j.choose i : ℝ) from Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hinv_2 i (hi_le.trans hj))
        (hΦ_s_bd (j - i) ((Nat.sub_le j i).trans hj)) (abs_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
    refine hsum.trans ?_
    have hch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
    rw [hch]
    have hnn : 0 ≤ C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_right h2j (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnn)
    linarith only [hstep]
  have hψ_s_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun s' => ψ (s', v)) s| ≤
        C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by
    have hmul_eq : (fun s' => ψ (s', v)) =
        (fun s' => (1 / (2 * √(2 * s'))) * Φ (γ (s', v))) * (fun s' => -deriv (fun r => X r v) s') := rfl
    rw [hmul_eq, iteratedDeriv_mul (n := j) (hP_cd.of_le (by exact_mod_cast hj)) (hW_cd.of_le (by exact_mod_cast hj))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range (j + 1),
        |(j.choose i : ℝ) * iteratedDeriv i (fun s' => (1 / (2 * √(2 * s'))) * Φ (γ (s', v))) s *
          iteratedDeriv (j - i) (fun s' => -deriv (fun r => X r v) s') s| ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
          ((8 * C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2)) *
            (C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (j.choose i : ℝ) from Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hP_bd i (hi_le.trans hj))
        (hW_sd (j - i) ((Nat.sub_le j i).trans hj)) (abs_nonneg _)
        (by positivity)) (Nat.cast_nonneg _)
    refine hsum.trans ?_
    have hch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
    rw [hch]
    have hpow_s : (1 + s) ^ (2 * N_A) * (1 + s) ^ N_A ≤ (1 + s) ^ N_tot := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1s1 (by rw [hN_def]; omega)
    have hpow_v : (1 + |v|) ^ (M_p + 2) ≤ (1 + |v|) ^ M_tot := pow_le_pow_right₀ h1v1 (by rw [hM_def]; omega)
    have hcoef : 32 * C_f * C_A ≤ C_I := by
      rw [hCI_def]
      have h1 : 0 ≤ C_f * C_A := mul_nonneg hCf_nn hCA.le
      have h2 : 0 ≤ 360 * (C_f * C_A) * M_G := by positivity
      linarith only [h1, h2]
    have hnn : 0 ≤ C_f * C_A * (1 + s) ^ (2 * N_A) * (1 + s) ^ N_A * (1 + |v|) ^ (M_p + 2) *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by positivity
    have h2_step := mul_le_mul_of_nonneg_right h2j (show 0 ≤ 8 * (C_f * C_A * (1 + s) ^ (2 * N_A) * (1 + s) ^ N_A * (1 + |v|) ^ (M_p + 2) *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) by linarith only [hnn])
    calc (2 : ℝ) ^ j * ((8 * C_f * (1 + s) ^ (2 * N_A) * (1 + |v|) ^ (M_p + 2)) *
            (C_A * (1 + s) ^ N_A * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))))
        ≤ 32 * C_f * C_A * ((1 + s) ^ (2 * N_A) * (1 + s) ^ N_A) * (1 + |v|) ^ (M_p + 2) *
            Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) := by linarith only [h2_step]
      _ ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
            Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hcoef hpow_s (by positivity) hCI_nn) hpow_v (by positivity) (by positivity))
            (Real.exp_pos _).le
  have hW0_v := hW_sd 0 (by omega); simp only [iteratedDeriv_zero] at hW0_v
  have hψ_v_bd : |deriv (fun v' => ψ (s, v')) v| ≤
      C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) :=
    tail_integrand_v_bound shape control hrx hsmall hCA hMG hCp hB_def hCG_def hCf_def hCI_def hN_def hM_def
      hPhi hPhi_bd hsp_lb hG_bd hphi_bd hd hd1 ha hs1 box var hu_eq hu_sm hv hX_eq_s hXsq hzx hW0_v hγ_cd hγ_norm
  exact ⟨by simpa only [iteratedDeriv_zero] using hψ_s_bd 0 (by omega),
    by simpa only [iteratedDeriv_one] using hψ_s_bd 1 (by omega),
    hψ_s_bd 2 (by omega), hψ_v_bd⟩

/-- Opaque-parameter assembly of left/right tail `iteratedDeriv` bounds into `logOp^[k]`. -/
private theorem tail_derivs_to_logOp {T_left T_right : ℝ → ℝ}
    {C_I K_int P_abs C_tail small s : ℝ} {N_tot M_tot N_abs : ℕ}
    (hs1 : 1 < s) (hCI_nn : 0 ≤ C_I) (hK_nn : 0 ≤ K_int) (hP_nn : 0 ≤ P_abs)
    (hN_abs : N_tot + M_tot + 3 ≤ N_abs)
    (hC_tail : 128 * C_I * (K_int + 16) * (2 ^ M_tot : ℝ) * P_abs ≤ C_tail)
    (hTL_cd : ContDiffAt ℝ 2 T_left s) (hTR_cd : ContDiffAt ℝ 2 T_right s)
    (habs_exp : (1 + s) ^ N_abs * Real.exp (-(small / 8 * depthPower s)) ≤
      P_abs * Real.exp (-(small / 16 * depthPower s)))
    (hTL_j : ∀ j ≤ 2, |iteratedDeriv j T_left s| ≤
      C_I * (K_int + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot) *
        Real.exp (-(small / 8 * depthPower s)))
    (hTR_j : ∀ j ≤ 2, |iteratedDeriv j T_right s| ≤
      C_I * (1 + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot + 1) *
        Real.exp (-(small / 8 * depthPower s))) :
    ContDiffAt ℝ 2 T_left s ∧ ContDiffAt ℝ 2 T_right s ∧
    ∀ k ≤ 2, |logOp^[k] T_left s| + |logOp^[k] T_right s| ≤
      C_tail * Real.exp (-(small / 16 * depthPower s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have h1s_nn : 0 ≤ 1 + s := by linarith only [hs0]
  have h1s1 : 1 ≤ 1 + s := by linarith only [hs0]
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M_tot := one_le_pow₀ (by norm_num)
  refine ⟨hTL_cd, hTR_cd, fun k hk => ?_⟩
  have hlogL := logOp_bound_of_iteratedDeriv_nat
    (M := C_I * (K_int + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)))
    hTL_cd hs1.le
    (mul_nonneg (mul_nonneg (mul_nonneg hCI_nn (by positivity)) (pow_nonneg h1s_nn _)) (Real.exp_pos _).le)
    hTL_j hk
  have hlogR := logOp_bound_of_iteratedDeriv_nat
    (M := C_I * (1 + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)))
    hTR_cd hs1.le
    (mul_nonneg (mul_nonneg (mul_nonneg hCI_nn (by positivity)) (pow_nonneg h1s_nn _)) (Real.exp_pos _).le)
    hTR_j hk
  have hsum : |logOp^[k] T_left s| + |logOp^[k] T_right s| ≤
      2 * C_I * (K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)) *
        (s ^ 2 * (1 + s) ^ (N_tot + M_tot + 1)) * Real.exp (-(small / 8 * depthPower s)) := by
    have h1 : (1 + s) ^ (N_tot + M_tot) ≤ (1 + s) ^ (N_tot + M_tot + 1) :=
      pow_le_pow_right₀ h1s1 (by omega)
    have hstep1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg s))
      (mul_nonneg hCI_nn (by positivity : 0 ≤ K_int + 16 * (2 ^ M_tot : ℝ))))
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (-(small / 8 * depthPower s))).le
    linarith only [hlogL, hlogR, hstep2]
  have hs2p : s ^ 2 * (1 + s) ^ (N_tot + M_tot + 1) ≤ (1 + s) ^ N_abs := by
    have hsq : s ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ hs0.le (by linarith only []) 2
    calc s ^ 2 * (1 + s) ^ (N_tot + M_tot + 1)
        ≤ (1 + s) ^ 2 * (1 + s) ^ (N_tot + M_tot + 1) := mul_le_mul_of_nonneg_right hsq (pow_nonneg h1s_nn _)
      _ = (1 + s) ^ (N_tot + M_tot + 3) := by rw [← pow_add]; ring_nf
      _ ≤ (1 + s) ^ N_abs := pow_le_pow_right₀ h1s1 hN_abs
  have habs_s := (mul_le_mul_of_nonneg_right hs2p (Real.exp_pos _).le).trans habs_exp
  have hK_le : K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ) ≤ 64 * (K_int + 16) * (2 ^ M_tot : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h2M (add_nonneg hK_nn (by norm_num : (0 : ℝ) ≤ 1))
    have h2 : 0 ≤ 31 * K_int * (2 : ℝ) ^ M_tot := by positivity
    linarith only [h1, h2, h2M]
  calc |logOp^[k] T_left s| + |logOp^[k] T_right s|
      ≤ 2 * C_I * (K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)) *
          (s ^ 2 * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s))) := by
        simpa only [mul_assoc] using hsum
    _ ≤ 2 * C_I * (K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)) *
          (P_abs * Real.exp (-(small / 16 * depthPower s))) :=
        mul_le_mul_of_nonneg_left habs_s
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCI_nn)
            (by positivity : 0 ≤ K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)))
    _ ≤ C_tail * Real.exp (-(small / 16 * depthPower s)) := by
        have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by linarith only [hCI_nn] : 0 ≤ 2 * C_I)) hP_nn
        have hcoeff : 2 * C_I * (K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)) * P_abs ≤ C_tail := by
          have : 2 * C_I * (64 * (K_int + 16) * (2 ^ M_tot : ℝ)) * P_abs = 128 * C_I * (K_int + 16) * (2 ^ M_tot : ℝ) * P_abs := by ring
          linarith only [hle, hC_tail, this]
        have he_nn : 0 ≤ Real.exp (-(small / 16 * depthPower s)) := (Real.exp_pos _).le
        exact (by ring_nf : _ = (2 * C_I * (K_int + 16 * (2 ^ M_tot : ℝ) + 1 + 16 * (2 ^ M_tot : ℝ)) * P_abs) *
          Real.exp (-(small / 16 * depthPower s))).le.trans (mul_le_mul_of_nonneg_right hcoeff he_nn)

/-- Opaque-parameter left-tail integral bound on `[-cap, -3s/2]`. -/
private theorem tail_left_int_bound {g : ℝ → ℝ} {C_I small cap s : ℝ} {N_tot M_tot : ℕ}
    (hCI : 0 ≤ C_I) (hsmall : 0 < small) (hs1 : 1 < s) (hscap : 4 * s < cap)
    (hgc : ContinuousOn g (Icc (-cap) (-3 / 2 * s)))
    (hgb : ∀ v ∈ Icc (-cap) (-3 / 2 * s),
      |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) :
    |∫ v in (-cap)..(-3 / 2 * s), g v| ≤
      C_I * ((8 / small) * (1 + 8 * (M_tot : ℝ) / small) ^ M_tot) *
        (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_s : 1 ≤ √s := Real.one_le_sqrt.mpr hs1.le
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have h1s_nn : 0 ≤ 1 + s := by linarith
  have hord : -cap ≤ -3 / 2 * s := by linarith
  refine (intervalIntegral.abs_integral_le_integral_abs hord).trans ?_
  let K_int : ℝ := (8 / small) * (1 + 8 * (M_tot : ℝ) / small) ^ M_tot
  let maj : ℝ → ℝ := fun v =>
    C_I * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) *
      ((1 + (-v - s)) ^ M_tot * Real.exp (-(small / 4 * (-v - s))))
  have hpt (v : ℝ) (hv : v ∈ Icc (-cap) (-3 / 2 * s)) : |g v| ≤ maj v := by
    have hd1 : (1 / 2) * depthPower s ≤ |depthPower (-v) - depthPower s| := by
      have hv_ge : (3 / 2) * s ≤ -v := by linarith [hv.2]
      have hd_ge : (3 / 2) * depthPower s ≤ depthPower (-v) := by
        unfold depthPower
        have hsq_v : √s ≤ √(-v) := Real.sqrt_le_sqrt (by linarith only [hv_ge, hs0])
        calc (3 / 2) * (s * √s) = ((3 / 2) * s) * √s := by ring
          _ ≤ (-v) * √(-v) := mul_le_mul hv_ge hsq_v hsq_pos.le (by linarith only [hs0, hv_ge])
      rw [abs_of_nonneg (by linarith only [hd_ge, show 0 ≤ depthPower s by unfold depthPower; positivity])]
      linarith only [hd_ge]
    have hd2 : -v - s ≤ |depthPower (-v) - depthPower s| := by
      have hdd := depthPower_distance (base := s) (depth := -v) hs0.le (by linarith [hv.2])
      rw [abs_of_nonneg (by linarith [hv.2])] at hdd
      nlinarith only [hdd, hsq_s, show (0 : ℝ) ≤ -v - s by linarith [hv.2]]
    have hexp : Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
        Real.exp (-(small / 8 * depthPower s)) * Real.exp (-(small / 4 * (-v - s))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hd1, hd2, hsmall])
    have hv_le : 1 + |v| ≤ (1 + s) * (1 + (-v - s)) := by
      rw [abs_of_nonpos (by linarith [hv.2])]
      have : 0 ≤ s * (-v - s) := mul_nonneg hs0.le (by linarith [hv.2])
      linarith only [this]
    have hpow : (1 + |v|) ^ M_tot ≤ (1 + s) ^ M_tot * (1 + (-v - s)) ^ M_tot := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hv_le M_tot
    refine (hgb v hv).trans ?_
    have hnn1 : 0 ≤ C_I * (1 + s) ^ N_tot := mul_nonneg hCI (pow_nonneg h1s_nn N_tot)
    have hnn2 : 0 ≤ (1 + s) ^ M_tot * (1 + (-v - s)) ^ M_tot :=
      mul_nonneg (pow_nonneg h1s_nn M_tot) (pow_nonneg (by linarith [hv.2]) M_tot)
    calc C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))
        ≤ C_I * (1 + s) ^ N_tot * ((1 + s) ^ M_tot * (1 + (-v - s)) ^ M_tot) *
            (Real.exp (-(small / 8 * depthPower s)) * Real.exp (-(small / 4 * (-v - s)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hnn1) hexp (Real.exp_pos _).le (mul_nonneg hnn1 hnn2)
      _ = maj v := by unfold maj; rw [pow_add]; ring
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hord
    (hgc.abs.intervalIntegrable_of_Icc hord)
    ((by unfold maj; fun_prop : Continuous maj).intervalIntegrable (-cap) (-3 / 2 * s)) hpt
  refine hm.trans ?_
  have hsub_u : (∫ v in (-cap)..(-3 / 2 * s), (1 + (-v - s)) ^ M_tot * Real.exp (-(small / 4 * (-v - s)))) =
      ∫ u in (s / 2)..(cap - s), (1 + u) ^ M_tot * Real.exp (-(small / 4 * u)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (1 + u) ^ M_tot * Real.exp (-(small / 4 * u))) (-s) (a := -cap) (b := -3 / 2 * s)
    have hrew : (fun v : ℝ => (1 + (-v - s)) ^ M_tot * Real.exp (-(small / 4 * (-v - s)))) =
        fun v : ℝ => (1 + (-s - v)) ^ M_tot * Real.exp (-(small / 4 * (-s - v))) := by funext v; ring_nf
    rw [hrew, hcomp]; congr 1 <;> ring
  change (∫ v in (-cap)..(-3 / 2 * s),
      C_I * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) *
        ((1 + (-v - s)) ^ M_tot * Real.exp (-(small / 4 * (-v - s))))) ≤ _
  rw [intervalIntegral.integral_const_mul, hsub_u]
  have hi := integral_pow_mul_exp_neg_le M_tot (by positivity : 0 < small / 4) (by linarith : (0 : ℝ) ≤ s / 2)
    (by linarith : s / 2 ≤ cap - s)
  have hrew1 : 2 / (small / 4) = 8 / small := by field_simp; ring
  have hrew2 : 2 * (M_tot : ℝ) / (small / 4) = 8 * (M_tot : ℝ) / small := by field_simp; ring
  rw [hrew1, hrew2] at hi
  have he1 : Real.exp (-(small / 4 / 2 * (s / 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hi' : (∫ u in (s / 2)..(cap - s), (1 + u) ^ M_tot * Real.exp (-(small / 4 * u))) ≤ K_int :=
    hi.trans (mul_le_of_le_one_right (by positivity) he1)
  have hpre : 0 ≤ C_I * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) :=
    mul_nonneg (mul_nonneg hCI (pow_nonneg h1s_nn _)) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hi' hpre).trans_eq (by ring)

/-- Opaque-parameter right-tail integral bound on `[-s/2, 0]`. -/
private theorem tail_right_int_bound {g : ℝ → ℝ} {C_I small s : ℝ} {N_tot M_tot : ℕ}
    (hCI : 0 ≤ C_I) (hsmall : 0 < small) (hs1 : 1 < s)
    (hgc : ContinuousOn g (Icc (-1 / 2 * s) 0))
    (hgb : ∀ v ∈ Icc (-1 / 2 * s) 0,
      |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) :
    |∫ v in (-1 / 2 * s)..0, g v| ≤
      C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have h1s_nn : 0 ≤ 1 + s := by linarith
  have hord : -1 / 2 * s ≤ 0 := by linarith
  refine (intervalIntegral.abs_integral_le_integral_abs hord).trans ?_
  let B : ℝ := C_I * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s))
  have hpt (v : ℝ) (hv : v ∈ Icc (-1 / 2 * s) 0) : |g v| ≤ B := by
    have hd1 : (1 / 2) * depthPower s ≤ |depthPower (-v) - depthPower s| := by
      have hv_le : -v ≤ (1 / 2) * s := by linarith [hv.1]
      have hd_le : depthPower (-v) ≤ (1 / 2) * depthPower s := by
        unfold depthPower
        have hsq_v : √(-v) ≤ √s := Real.sqrt_le_sqrt (by linarith only [hv_le, hs0])
        calc (-v) * √(-v) ≤ ((1 / 2) * s) * √s :=
            mul_le_mul hv_le hsq_v (Real.sqrt_nonneg _) (by linarith only [hs0])
          _ = (1 / 2) * (s * √s) := by ring
      rw [abs_of_nonpos (by linarith only [hd_le, show 0 ≤ depthPower s by unfold depthPower; positivity])]
      linarith only [hd_le]
    have hexp : Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
        Real.exp (-(small / 8 * depthPower s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdp_nn : 0 ≤ small * depthPower s := by unfold depthPower; positivity
      have hm := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ small / 2 by linarith only [hsmall])
      linarith only [hm, hdp_nn]
    have hv_le : 1 + |v| ≤ 1 + s := by rw [abs_of_nonpos hv.2]; linarith [hv.1]
    have hpow : (1 + |v|) ^ M_tot ≤ (1 + s) ^ M_tot := pow_le_pow_left₀ (by positivity) hv_le M_tot
    refine (hgb v hv).trans ?_
    have hnn : 0 ≤ C_I * (1 + s) ^ N_tot := mul_nonneg hCI (pow_nonneg h1s_nn N_tot)
    calc C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))
        ≤ C_I * (1 + s) ^ N_tot * (1 + s) ^ M_tot * Real.exp (-(small / 8 * depthPower s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hnn) hexp (Real.exp_pos _).le (mul_nonneg hnn (pow_nonneg h1s_nn M_tot))
      _ = B := by unfold B; rw [pow_add]; ring
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hord
    (hgc.abs.intervalIntegrable_of_Icc hord) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  refine hm.trans ?_
  have hlen : 0 - (-1 / 2 * s) ≤ 1 + s := by linarith
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hCI (pow_nonneg h1s_nn _)) (Real.exp_pos _).le
  calc (0 - -1 / 2 * s) * B ≤ (1 + s) * B := mul_le_mul_of_nonneg_right hlen hB_nn
    _ = C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
        unfold B; rw [pow_succ]; ring

/-- Opaque-parameter boundary-point bound at `v = -3s/2` and `v = -s/2`. -/
private theorem tail_bdy_bound {C_I small s v : ℝ} {N_tot M_tot : ℕ}
    (hCI : 0 ≤ C_I) (hsmall : 0 < small) (hs1 : 1 < s)
    (hv : v = -3 / 2 * s ∨ v = -1 / 2 * s) :
    C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
      Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
    C_I * (2 : ℝ) ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have h1s_nn : 0 ≤ 1 + s := by linarith
  have hd1 : (1 / 2) * depthPower s ≤ |depthPower (-v) - depthPower s| := by
    rcases hv with rfl | rfl
    · have hsq_v : √s ≤ √(-(-3 / 2 * s)) := Real.sqrt_le_sqrt (by linarith only [hs0])
      have hd_ge : (3 / 2) * depthPower s ≤ depthPower (-(-3 / 2 * s)) := by
        unfold depthPower
        calc (3 / 2) * (s * √s) = ((3 / 2) * s) * √s := by ring
          _ ≤ (-(-3 / 2 * s)) * √(-(-3 / 2 * s)) :=
            mul_le_mul (by linarith only [hs0]) hsq_v hsq_pos.le (by linarith only [hs0])
      rw [abs_of_nonneg (by linarith only [hd_ge, show 0 ≤ depthPower s by unfold depthPower; positivity])]
      linarith only [hd_ge]
    · have hsq_v : √(-(-1 / 2 * s)) ≤ √s := Real.sqrt_le_sqrt (by linarith only [hs0])
      have hd_le : depthPower (-(-1 / 2 * s)) ≤ (1 / 2) * depthPower s := by
        unfold depthPower
        calc (-(-1 / 2 * s)) * √(-(-1 / 2 * s)) ≤ ((1 / 2) * s) * √s :=
            mul_le_mul (by linarith only [hs0]) hsq_v (Real.sqrt_nonneg _) (by linarith only [hs0])
          _ = (1 / 2) * (s * √s) := by ring
      rw [abs_of_nonpos (by linarith only [hd_le, show 0 ≤ depthPower s by unfold depthPower; positivity])]
      linarith only [hd_le]
  have hv_le : 1 + |v| ≤ 2 * (1 + s) := by
    rcases hv with rfl | rfl <;> (rw [abs_of_nonpos (by linarith)]; linarith)
  have hpow : (1 + |v|) ^ M_tot ≤ (2 : ℝ) ^ M_tot * (1 + s) ^ M_tot := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hv_le M_tot
  have hexp : Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
      Real.exp (-(small / 8 * depthPower s)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdp_nn : 0 ≤ small * depthPower s := by unfold depthPower; positivity
    have hm := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ small / 2 by linarith only [hsmall])
    linarith only [hm, hdp_nn]
  have hnn : 0 ≤ C_I * (1 + s) ^ N_tot := mul_nonneg hCI (pow_nonneg h1s_nn N_tot)
  have hr : 0 ≤ C_I * (1 + s) ^ N_tot * ((2 : ℝ) ^ M_tot * (1 + s) ^ M_tot) :=
    mul_nonneg hnn (mul_nonneg (pow_nonneg (by norm_num) M_tot) (pow_nonneg h1s_nn M_tot))
  calc C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))
      ≤ C_I * (1 + s) ^ N_tot * ((2 : ℝ) ^ M_tot * (1 + s) ^ M_tot) * Real.exp (-(small / 8 * depthPower s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hnn) hexp (Real.exp_pos _).le hr
    _ = C_I * (2 : ℝ) ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
        rw [pow_add]; ring

/-- Opaque-parameter assembly of `|iteratedDeriv j T_right s|` from `hR`, `hb_sym`, `hψ_bd`, `hbdy_pt`. -/
private theorem tail_right_deriv_bound {ψ : ℝ × ℝ → ℝ} {T_right : ℝ → ℝ}
    {C_I small cap s : ℝ} {N_tot M_tot : ℕ}
    (hCI_nn : 0 ≤ C_I) (hs1 : 1 < s) (hscap : 4 * s < cap)
    (hT_right_ev : T_right =ᶠ[𝓝 s] fun s' => -(∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)))
    (hR_d1 : deriv (fun s' => ∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)) s =
      (∫ v in (0 : ℝ)..(-1 / 2 * s), deriv (fun x => ψ (x, v)) s) + (-1 / 2) * ψ (s, -1 / 2 * s))
    (hR_d2 : iteratedDeriv 2 (fun s' => ∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)) s =
      (∫ v in (0 : ℝ)..(-1 / 2 * s), iteratedDeriv 2 (fun x => ψ (x, v)) s) +
        2 * (-1 / 2) * deriv (fun x => ψ (x, -1 / 2 * s)) s +
        (-1 / 2) ^ 2 * deriv (fun v => ψ (s, v)) (-1 / 2 * s))
    (hψ_cont_s : ∀ j ≤ 2, ContinuousOn (fun v => iteratedDeriv j (fun s' => ψ (s', v)) s) (Icc (-cap) 0))
    (hψ_bd : ∀ v ∈ Icc (-cap) 0,
      |ψ (s, v)| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
      |deriv (fun s' => ψ (s', v)) s| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
      |iteratedDeriv 2 (fun s' => ψ (s', v)) s| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ∧
      |deriv (fun v' => ψ (s, v')) v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)))
    (hright_int_bd : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (-1 / 2 * s) 0) →
      (∀ v ∈ Icc (-1 / 2 * s) 0,
        |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) →
      |∫ v in (-1 / 2 * s)..0, g v| ≤ C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)))
    (hbdy_pt : ∀ v, v = -3 / 2 * s ∨ v = -1 / 2 * s →
      C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
      C_I * (2 : ℝ) ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s))) :
    ∀ j ≤ 2, |iteratedDeriv j T_right s| ≤
      C_I * (1 + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot + 1) *
        Real.exp (-(small / 8 * depthPower s)) := by
  intro j hj
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have h1s_nn : 0 ≤ 1 + s := by linarith only [hs0]
  have h1s1 : 1 ≤ 1 + s := by linarith only [hs0]
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hT_right_ev]
  have hneg_eq : (fun s' => -∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)) =
      -(fun s' => ∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)) := rfl
  rw [hneg_eq, iteratedDeriv_neg, abs_neg]
  have hsub : Icc (-1 / 2 * s) 0 ⊆ Icc (-cap) 0 := Icc_subset_Icc_left (by linarith only [hscap, hs0])
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M_tot := one_le_pow₀ (by norm_num)
  have hPN_le : (1 + s) ^ (N_tot + M_tot) ≤ (1 + s) ^ (N_tot + M_tot + 1) :=
    pow_le_pow_right₀ h1s1 (by omega)
  have hPN_nn : 0 ≤ (1 + s) ^ (N_tot + M_tot + 1) := pow_nonneg h1s_nn _
  have hCI2M : 0 ≤ C_I * (2 : ℝ) ^ M_tot := mul_nonneg hCI_nn (pow_nonneg (by norm_num) M_tot)
  have hmem_b : -1 / 2 * s ∈ Icc (-cap) 0 := ⟨by linarith only [hscap, hs0], by linarith only [hs0]⟩
  have hstep_b : C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) ≤
      C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPN_le hCI2M) (Real.exp_pos _).le
  have hnn_b : 0 ≤ C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) :=
    mul_nonneg (mul_nonneg hCI2M hPN_nn) (Real.exp_pos _).le
  have hb_sym (g : ℝ → ℝ) (hgc : ContinuousOn g (Icc (-1 / 2 * s) 0))
      (hgb : ∀ v ∈ Icc (-1 / 2 * s) 0,
        |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot * Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) :
      |∫ v in (0 : ℝ)..(-1 / 2 * s), g v| ≤
        C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
    rw [intervalIntegral.integral_symm (-1 / 2 * s) 0, abs_neg]
    exact hright_int_bd hgc hgb
  match j with
  | 0 =>
    rw [iteratedDeriv_zero]
    have hi := hb_sym _ ((hψ_cont_s 0 (by omega)).mono hsub)
      (fun v hv => by simpa only [iteratedDeriv_zero] using (hψ_bd v (hsub hv)).1)
    have hcoef : C_I ≤ C_I * (1 + 16 * (2 ^ M_tot : ℝ)) := by linarith only [hCI2M]
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hPN_nn) (Real.exp_pos _).le)
  | 1 =>
    rw [iteratedDeriv_one, hR_d1]
    refine (abs_add_le _ _).trans ?_
    have hi : |∫ v in (0 : ℝ)..(-1 / 2 * s), deriv (fun x => ψ (x, v)) s| ≤
        C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
      simpa only [iteratedDeriv_one] using hb_sym _ ((hψ_cont_s 1 (by omega)).mono hsub)
        (fun v hv => by simpa only [iteratedDeriv_one] using (hψ_bd v (hsub hv)).2.1)
    have hb : |(-1 / 2 : ℝ) * ψ (s, -1 / 2 * s)| ≤
        2 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
      rw [abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith only [(hψ_bd (-1 / 2 * s) hmem_b).1.trans (hbdy_pt (-1 / 2 * s) (Or.inr rfl)), hstep_b, hnn_b]
    have hcoef : C_I + 2 * C_I * 2 ^ M_tot ≤ C_I * (1 + 16 * (2 ^ M_tot : ℝ)) := by linarith only [hCI2M]
    have hstep := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hPN_nn (Real.exp_pos (-(small / 8 * depthPower s))).le)
    linarith only [hi, hb, hstep]
  | 2 =>
    rw [hR_d2]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hi := hb_sym _ ((hψ_cont_s 2 (by omega)).mono hsub) (fun v hv => (hψ_bd v (hsub hv)).2.2.1)
    have hb1 : |2 * (-1 / 2 : ℝ) * deriv (fun x => ψ (x, -1 / 2 * s)) s| ≤
        2 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
      rw [show 2 * (-1 / 2 : ℝ) = -1 by norm_num, abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul]
      linarith only [(hψ_bd (-1 / 2 * s) hmem_b).2.1.trans (hbdy_pt (-1 / 2 * s) (Or.inr rfl)), hstep_b, hnn_b]
    have hb2 : |(-1 / 2 : ℝ) ^ 2 * deriv (fun v => ψ (s, v)) (-1 / 2 * s)| ≤
        2 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) := by
      rw [show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith only [(hψ_bd (-1 / 2 * s) hmem_b).2.2.2.trans (hbdy_pt (-1 / 2 * s) (Or.inr rfl)), hstep_b, hnn_b]
    have hcoef : C_I + 2 * C_I * 2 ^ M_tot + 2 * C_I * 2 ^ M_tot ≤ C_I * (1 + 16 * (2 ^ M_tot : ℝ)) := by
      linarith only [hCI2M]
    have hstep := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hPN_nn (Real.exp_pos (-(small / 8 * depthPower s))).le)
    linarith only [hi, hb1, hb2, hstep]

/-- Uniform exponential decay of the two tail integrals `∫_{-cap}^{-3s/2}` and `∫_{-s/2}^{0}` under `logOp^[k]` (`k ≤ 2`). -/
theorem tail_integral_logOp_bound {fast slow : ℝ → ℝ} {fold height lower upper rx small large : ℝ}
    {Φ : Plane × Plane → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hrx : 0 < rx) (hsmall : 0 < small)
    (hsp_lb : ∀ z a, |z| ≤ rx → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z))
    (hPhi : PolyC 2 Φ) :
    ∃ C_tail > 0, ∀ delta a cap s : ℝ,
      0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → delta * wall cap ≤ rx → s ∈ Ioo 1 (cap / 4) →
      FoldBox fast slow fold delta a cap →
      VariationBounds fast slow fold delta a cap s small large (shot fast slow fold delta cap (s, a)) →
      let I_v : ℝ → ℝ → ℝ := fun s' v =>
        (1 / (2 * √(2 * s'))) *
          Φ ((delta * √s', shot fast slow fold delta cap (s', a) v / √s'), (1 + v / s', a)) *
          sensitivity fast slow fold delta a cap s' v
      let T_left : ℝ → ℝ := fun s' => ∫ v in (-cap)..(-3 * s' / 2), I_v s' v
      let T_right : ℝ → ℝ := fun s' => ∫ v in (-s' / 2)..0, I_v s' v
      ContDiffAt ℝ 2 T_left s ∧ ContDiffAt ℝ 2 T_right s ∧
      ∀ k ≤ 2, |logOp^[k] T_left s| + |logOp^[k] T_right s| ≤
        C_tail * Real.exp (-(small / 16 * depthPower s)) := by
  obtain ⟨C_A, hCA, N_A, hA_bd⟩ := regimeA_crossing_derivs shape control hrx hsmall hsp_lb
  obtain ⟨M_G0, hMG0, hG_bd⟩ := regimeA_slope_deriv_bounds shape control hrx hsp_lb
  obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc (a := -rx) (b := rx)).exists_bound_of_continuousOn
    shape.phi_smooth.continuous.continuousOn
  let M_G : ℝ := max (max M_G0 (2 * (1 + 9 * max Bφ 0))) 1
  have hMG : 1 ≤ M_G := le_max_right _ _
  have hphi_bd : ∀ z, |z| ≤ rx → 2 * (1 + 9 * |phi fast fold z|) ≤ M_G := by
    intro z hz
    have hb : |phi fast fold z| ≤ max Bφ 0 :=
      (show |phi fast fold z| ≤ Bφ by simpa [Real.norm_eq_abs] using hBφ z (abs_le.mp hz)).trans (le_max_left _ _)
    exact (by linarith only [hb] : 2 * (1 + 9 * |phi fast fold z|) ≤ 2 * (1 + 9 * max Bφ 0)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hG_bd' : ∀ delta a v x, 0 < delta → delta ≤ 1 → |a| ≤ 1 / 4 → |delta * x| ≤ rx →
      ∀ j, 1 ≤ j → j ≤ 3 → |iteratedDeriv j (slope fast slow fold (inner delta a) v) x| ≤ M_G * (1 + |v| + x ^ 2) := by
    intro delta a v x hd hd1 ha hz j hj1 hj3
    exact (hG_bd delta a v x hd hd1 ha hz j hj1 hj3).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  obtain ⟨C_p, hCp, M_p, hPhi_bd⟩ := polyC2_fderiv_bounds hPhi
  let B_arg : ℝ := max (3 + rx) 1
  let C_G : ℝ := max (3 + 3 * C_A + 10 * M_G + rx) 1
  let C_f : ℝ := 2 * C_p * (1 + B_arg) ^ M_p * C_G ^ 2
  let C_I : ℝ := 36 * C_f * (1 + 10 * M_G) * C_A + 1
  let N_tot : ℕ := 3 * N_A + 2
  let M_tot : ℕ := M_p + 4
  let K_int : ℝ := (8 / small) * (1 + 8 * (M_tot : ℝ) / small) ^ M_tot
  let N_abs : ℕ := N_tot + M_tot + 4
  let P_abs : ℝ := (1 + 16 * (N_abs : ℝ) / small) ^ N_abs
  let C_tail : ℝ := max (128 * C_I * (K_int + 16) * (2 ^ M_tot : ℝ) * P_abs) 1
  refine ⟨C_tail, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro delta a cap s hd hd1 ha hnarrow hs box var I_v T_left T_right
  have hs1 : 1 < s := hs.1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq_s : 1 ≤ √s := Real.one_le_sqrt.mpr hs1.le
  have hsq_pos : 0 < √s := Real.sqrt_pos_of_pos hs0
  have hscap : 4 * s < cap := by linarith only [hs.2]
  have hs_oo : s ∈ Ioo 0 cap := ⟨hs0, by linarith only [hscap, hs0]⟩
  have h1s_nn : 0 ≤ 1 + s := by linarith only [hs0]
  have h1s1 : 1 ≤ 1 + s := by linarith only [hs0]
  obtain ⟨u, hu_eq, hu_sm⟩ := regimeA_crossing_smooth shape control box hs_oo
  let X : ℝ → ℝ → ℝ := fun s' v => u ((s', 0), v)
  let ψ : ℝ × ℝ → ℝ := fun sv =>
    (1 / (2 * √(2 * sv.1))) *
      Φ ((delta * √sv.1, X sv.1 sv.2 / √sv.1), (1 + sv.2 / sv.1, a)) *
      (-deriv (fun r => X r sv.2) sv.1)
  have hX_sm (v : ℝ) (hv : v ∈ Icc (-cap) 0) : SmoothAt (fun sv : ℝ × ℝ => X sv.1 sv.2) (s, v) :=
    (hu_sm v hv).comp (f := fun sv : ℝ × ℝ => ((sv.1, (0 : ℝ)), sv.2)) (SmoothAt.of_contDiff (by fun_prop))
  have hW_sm (v : ℝ) (hv : v ∈ Icc (-cap) 0) : SmoothAt (fun sv : ℝ × ℝ => -deriv (fun r => X r sv.2) sv.1) (s, v) := by
    have hsm := hX_sm v hv
    have heq : (fun sv : ℝ × ℝ => deriv (fun r => X r sv.2) sv.1) =ᶠ[𝓝 (s, v)]
        fun sv : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) sv (1, 0) :=
      hsm.eventually.mono fun p hp =>
        ((hp.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, p.2)) p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    exact ((SmoothAt.const 0 _).sub ((hsm.fderiv_apply (1, 0)).congr heq.symm)).congr (.of_forall fun _ => by simp)
  have hψ_cd (v : ℝ) (hv : v ∈ Icc (-cap) 0) : ContDiffAt ℝ 2 ψ (s, v) := by
    have hinv_cd : ContDiffAt ℝ 2 (fun sv : ℝ × ℝ => 1 / (2 * √(2 * sv.1))) (s, v) :=
      contDiffAt_const.div (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).sqrt (by linarith only [hs0]))) (by positivity)
    have hsqc : ContDiffAt ℝ 2 (fun sv : ℝ × ℝ => √sv.1) (s, v) := contDiffAt_fst.sqrt hs0.ne'
    have hγc : ContDiffAt ℝ 2 (fun sv : ℝ × ℝ => ((delta * √sv.1, X sv.1 sv.2 / √sv.1), (1 + sv.2 / sv.1, a))) (s, v) :=
      ((contDiffAt_const.mul hsqc).prodMk (((hX_sm v hv).self.of_le (by simp)).div hsqc hsq_pos.ne')).prodMk
        ((contDiffAt_const.add (contDiffAt_snd.div contDiffAt_fst hs0.ne')).prodMk contDiffAt_const)
    exact (hinv_cd.mul (hPhi.1.contDiffAt.comp (s, v) hγc)).mul ((hW_sm v hv).self.of_le (by simp))
  have hψ_bd (v : ℝ) (hv : v ∈ Icc (-cap) 0) :=
    tail_integrand_pointwise_bounds_aux shape control hrx hsmall hCA hMG hCp rfl rfl rfl rfl rfl rfl
      hPhi.1 hPhi_bd hsp_lb hG_bd' hphi_bd
      (fun w hw j hj1 hj3 => hA_bd delta a cap s hd hd1 ha hnarrow ⟨hs1, by linarith only [hscap, hs0]⟩ box var w hw j hj1 hj3)
      hd hd1 ha hnarrow hs1 hscap box var hu_eq hu_sm hv
  have hT_left_ev : T_left =ᶠ[𝓝 s] fun s' => ∫ v in (-cap)..(-3 / 2 * s'), ψ (s', v) := by
    have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hnb : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo 1 (cap / 4) := isOpen_Ioo.mem_nhds hs
    filter_upwards [(ht.eventually hu_eq).eventually_nhds, ht.eventually hu_eq, hnb] with s' hs'_nb hs' hm'
    dsimp only [T_left]
    rw [show -3 * s' / 2 = -3 / 2 * s' by ring]
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hvm : v ∈ Icc (-cap) 0 := by
      rw [uIcc_of_le (by linarith [hm'.1, hm'.2] : -cap ≤ -3 / 2 * s')] at hv
      exact ⟨hv.1, by linarith [hv.2, hm'.1]⟩
    have hX_eq : X s' v = shot fast slow fold delta cap (s', a) v := (hs' v hvm).1
    have hW_eq : deriv (fun r => X r v) s' = deriv (fun r => shot fast slow fold delta cap (r, a) v) s' :=
      Filter.EventuallyEq.deriv_eq (hs'_nb.mono fun r hr => (hr v hvm).1)
    dsimp [ψ, I_v, sensitivity]; rw [hX_eq, hW_eq]
  have hT_right_ev : T_right =ᶠ[𝓝 s] fun s' => -(∫ v in (0 : ℝ)..(-1 / 2 * s'), ψ (s', v)) := by
    have ht : Tendsto (fun s' : ℝ => (s', (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hnb : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo 1 (cap / 4) := isOpen_Ioo.mem_nhds hs
    filter_upwards [(ht.eventually hu_eq).eventually_nhds, ht.eventually hu_eq, hnb] with s' hs'_nb hs' hm'
    dsimp only [T_right]
    rw [show -s' / 2 = -1 / 2 * s' by ring, intervalIntegral.integral_symm 0 (-1 / 2 * s')]
    congr 1; refine intervalIntegral.integral_congr fun v hv => ?_
    have hvm : v ∈ Icc (-cap) 0 := by
      rw [uIcc_of_ge (by linarith [hm'.1] : -1 / 2 * s' ≤ 0)] at hv
      exact ⟨by linarith [hv.1, hm'.1, hm'.2], hv.2⟩
    have hX_eq : X s' v = shot fast slow fold delta cap (s', a) v := (hs' v hvm).1
    have hW_eq : deriv (fun r => X r v) s' = deriv (fun r => shot fast slow fold delta cap (r, a) v) s' :=
      Filter.EventuallyEq.deriv_eq (hs'_nb.mono fun r hr => (hr v hvm).1)
    dsimp [ψ, I_v, sensitivity]; rw [hX_eq, hW_eq]
  have hL := deriv_intervalIntegral_linear_upper_cd (f := ψ) (c₀ := -cap) (α := -3 / 2) (s := s) (n := 2) le_rfl
    (fun v hv => hψ_cd v (by rw [uIcc_of_le (by linarith only [hscap, hs0] : -cap ≤ -3 / 2 * s)] at hv; exact ⟨hv.1, by linarith only [hv.2, hs0]⟩))
  have hR := deriv_intervalIntegral_linear_upper_cd (f := ψ) (c₀ := 0) (α := -1 / 2) (s := s) (n := 2) le_rfl
    (fun v hv => hψ_cd v (by rw [uIcc_of_ge (by linarith only [hs0] : -1 / 2 * s ≤ 0)] at hv; exact ⟨by linarith only [hv.1, hscap, hs0], hv.2⟩))
  have hTL_cd : ContDiffAt ℝ 2 T_left s := hL.1.congr_of_eventuallyEq hT_left_ev
  have hTR_cd : ContDiffAt ℝ 2 T_right s := hR.1.neg.congr_of_eventuallyEq hT_right_ev
  have hdp_ge_s : s ≤ depthPower s := by unfold depthPower; nlinarith only [hsq_s, hs0]
  have hCI_nn : 0 ≤ C_I := by unfold C_I; positivity
  have habs_exp : (1 + s) ^ N_abs * Real.exp (-(small / 8 * depthPower s)) ≤
      P_abs * Real.exp (-(small / 16 * depthPower s)) := by
    have h1 : (1 + s) ^ N_abs ≤ (1 + depthPower s) ^ N_abs :=
      pow_le_pow_left₀ h1s_nn (by linarith only [hdp_ge_s]) N_abs
    have hsplit : Real.exp (-(small / 8 * depthPower s)) =
        Real.exp (-(small / 16 * depthPower s)) * Real.exp (-(small / 16 * depthPower s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpm := pow_mul_exp_neg_le N_abs (by positivity : 0 < small / 16)
      (by unfold depthPower; positivity : 0 ≤ depthPower s)
    have hrew : (N_abs : ℝ) / (small / 16) = 16 * (N_abs : ℝ) / small := by field_simp
    rw [hsplit, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (by rwa [hrew] at hpm) (Real.exp_pos _).le)
  have hleft_int_bd {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc (-cap) (-3 / 2 * s)))
      (hgb : ∀ v ∈ Icc (-cap) (-3 / 2 * s),
        |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) :
      |∫ v in (-cap)..(-3 / 2 * s), g v| ≤
        C_I * K_int * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) :=
    tail_left_int_bound hCI_nn hsmall hs1 hscap hgc hgb
  have hright_int_bd {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc (-1 / 2 * s) 0))
      (hgb : ∀ v ∈ Icc (-1 / 2 * s) 0,
        |g v| ≤ C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
          Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|))) :
      |∫ v in (-1 / 2 * s)..0, g v| ≤
        C_I * (1 + s) ^ (N_tot + M_tot + 1) * Real.exp (-(small / 8 * depthPower s)) :=
    tail_right_int_bound hCI_nn hsmall hs1 hgc hgb
  have hbdy_pt (v : ℝ) (hv : v = -3 / 2 * s ∨ v = -1 / 2 * s) :
      C_I * (1 + s) ^ N_tot * (1 + |v|) ^ M_tot *
        Real.exp (-(small / 2 * |depthPower (-v) - depthPower s|)) ≤
      C_I * (2 : ℝ) ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) :=
    tail_bdy_bound hCI_nn hsmall hs1 hv
  -- Helper: `deriv` and `iteratedDeriv 2` of `ψ (·, v)` are continuous in `v` on `[-cap, 0]`
  have hψ_cont_s (j : ℕ) (hj : j ≤ 2) :
      ContinuousOn (fun v => iteratedDeriv j (fun s' => ψ (s', v)) s) (Icc (-cap) 0) := by
    intro v hv
    have hcd := hψ_cd v hv
    match j with
    | 0 =>
      simp_rw [iteratedDeriv_zero]
      exact (hcd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    | 1 =>
      have heq : ∀ w ∈ Icc (-cap) 0,
          iteratedDeriv 1 (fun s' => ψ (s', w)) s = fderiv ℝ ψ (s, w) (1, 0) := by
        intro w hw; rw [iteratedDeriv_one]
        exact (((hψ_cd w hw).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
          (f := fun x : ℝ => (x, w)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s w))).deriv
      have hc : ContinuousAt (fun w : ℝ => fderiv ℝ ψ (s, w) (1, 0)) v :=
        ((hcd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
      exact hc.continuousWithinAt.congr heq (heq v hv)
    | 2 =>
      have heq : ∀ w ∈ Icc (-cap) 0,
          iteratedDeriv 2 (fun s' => ψ (s', w)) s = (fderiv ℝ (fderiv ℝ ψ) (s, w) (1, 0)) (1, 0) := by
        intro w hw
        have h1_ev : deriv (fun s' => ψ (s', w)) =ᶠ[𝓝 s] fun s' => fderiv ℝ ψ (s', w) (1, 0) := by
          have ht : Tendsto (fun s' : ℝ => (s', w)) (𝓝 s) (𝓝 (s, w)) :=
            tendsto_id.prodMk_nhds tendsto_const_nhds
          exact (ht.eventually ((hψ_cd w hw).eventually (by simp))).mono fun s' hs' =>
            ((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
              (f := fun x : ℝ => (x, w)) s' ((hasDerivAt_id' s').prodMk (hasDerivAt_const s' w))).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1_ev]
        have hfd := ((hψ_cd w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hd : HasDerivAt (fun x : ℝ => fderiv ℝ ψ (x, w) (1, 0))
            ((fderiv ℝ (fderiv ℝ ψ) (s, w) (1, 0)) (1, 0)) s := by
          have hd' := (hfd.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, w)) s
            ((hasDerivAt_id' s).prodMk (hasDerivAt_const s w))).clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))
          simpa only [Function.comp_def, map_zero, add_zero] using hd'
        exact hd.deriv
      have hc : ContinuousAt (fun w : ℝ => (fderiv ℝ (fderiv ℝ ψ) (s, w) (1, 0)) (1, 0)) v :=
        (((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num) |>.clm_apply
          contDiffAt_const).clm_apply contDiffAt_const).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
      exact hc.continuousWithinAt.congr heq (heq v hv)
  -- Bound `|iteratedDeriv j T_left s|` and `|iteratedDeriv j T_right s|` for `j ≤ 2`
  have h1s_2 : 1 ≤ 1 + s := h1s1
  have hpow_abs (m : ℕ) (hm : m ≤ N_tot + M_tot + 2) :
      (1 + s) ^ m * Real.exp (-(small / 8 * depthPower s)) ≤
        P_abs * Real.exp (-(small / 16 * depthPower s)) := by
    have h1 : (1 + s) ^ m ≤ (1 + s) ^ N_abs := pow_le_pow_right₀ h1s1 (by unfold N_abs; omega)
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans habs_exp
  have hTL_j (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j T_left s| ≤
        C_I * (K_int + 16 * (2 ^ M_tot : ℝ)) * (1 + s) ^ (N_tot + M_tot) *
          Real.exp (-(small / 8 * depthPower s)) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq j hT_left_ev]
    have hsub : Icc (-cap) (-3 / 2 * s) ⊆ Icc (-cap) 0 := Icc_subset_Icc_right (by linarith)
    have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M_tot := one_le_pow₀ (by norm_num)
    have hCI_nn : 0 ≤ C_I := by unfold C_I; positivity
    have hPN_nn : 0 ≤ (1 + s) ^ (N_tot + M_tot) := pow_nonneg h1s_nn _
    have hK_nn : 0 ≤ K_int := by unfold K_int; positivity
    have hmem_b : -3 / 2 * s ∈ Icc (-cap) 0 := ⟨by linarith, by linarith⟩
    match j with
    | 0 =>
      rw [iteratedDeriv_zero]
      refine (hleft_int_bd ((hψ_cont_s 0 (by omega)).mono hsub)
        (fun v hv => by simpa only [iteratedDeriv_zero] using (hψ_bd v (hsub hv)).1)).trans ?_
      have := mul_nonneg (mul_nonneg hCI_nn hPN_nn) (Real.exp_pos (-(small / 8 * depthPower s))).le
      nlinarith [h2M]
    | 1 =>
      rw [iteratedDeriv_one, hL.2.1]
      refine (abs_add_le _ _).trans ?_
      have hi := hleft_int_bd ((hψ_cont_s 1 (by omega)).mono hsub)
        (fun v hv => by simpa only [iteratedDeriv_one] using (hψ_bd v (hsub hv)).2.1)
      have hb : |(-3 / 2 : ℝ) * ψ (s, -3 / 2 * s)| ≤
          2 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
        rw [abs_mul, show |(-3 / 2 : ℝ)| = 3 / 2 by norm_num]
        have hpt := (hψ_bd (-3 / 2 * s) hmem_b).1.trans (hbdy_pt (-3 / 2 * s) (Or.inl rfl))
        have hnn : 0 ≤ C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by positivity
        linarith only [hpt, hnn]
      have hnn : 0 ≤ C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by positivity
      have hi' : |∫ v in (-cap)..(-3 / 2 * s), deriv (fun x => ψ (x, v)) s| ≤
          C_I * K_int * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
        simpa only [iteratedDeriv_one] using hi
      have hcoef : C_I * K_int + 2 * C_I * 2 ^ M_tot ≤ C_I * (K_int + 16 * (2 ^ M_tot : ℝ)) := by
        have := mul_nonneg hCI_nn (show 0 ≤ (2 : ℝ) ^ M_tot by positivity)
        linarith only [this]
      have hstep := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hPN_nn (Real.exp_pos (-(small / 8 * depthPower s))).le)
      linarith only [hi', hb, hstep]
    | 2 =>
      rw [hL.2.2]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      have hi := hleft_int_bd ((hψ_cont_s 2 (by omega)).mono hsub)
        (fun v hv => (hψ_bd v (hsub hv)).2.2.1)
      have hb1 : |2 * (-3 / 2 : ℝ) * deriv (fun x => ψ (x, -3 / 2 * s)) s| ≤
          3 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
        rw [show 2 * (-3 / 2 : ℝ) = -3 by norm_num, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
        have := (hψ_bd (-3 / 2 * s) hmem_b).2.1.trans (hbdy_pt (-3 / 2 * s) (Or.inl rfl))
        linarith
      have hb2 : |(-3 / 2 : ℝ) ^ 2 * deriv (fun v => ψ (s, v)) (-3 / 2 * s)| ≤
          3 * C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by
        rw [show (-3 / 2 : ℝ) ^ 2 = 9 / 4 by norm_num, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
        have := (hψ_bd (-3 / 2 * s) hmem_b).2.2.2.trans (hbdy_pt (-3 / 2 * s) (Or.inl rfl))
        have hnn : 0 ≤ C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by positivity
        linarith
      have hnn : 0 ≤ C_I * 2 ^ M_tot * (1 + s) ^ (N_tot + M_tot) * Real.exp (-(small / 8 * depthPower s)) := by positivity
      linarith
  have hCI_nn : 0 ≤ C_I := by unfold C_I; positivity
  have hK_nn : 0 ≤ K_int := by unfold K_int; positivity
  have hP_nn : 0 ≤ P_abs := by unfold P_abs; positivity
  have hTR_j := tail_right_deriv_bound hCI_nn hs1 hscap hT_right_ev hR.2.1 hR.2.2 hψ_cont_s hψ_bd hright_int_bd hbdy_pt
  exact tail_derivs_to_logOp hs1 hCI_nn hK_nn hP_nn (by unfold N_abs; omega)
    (by unfold C_tail; exact le_max_left _ _) hTL_cd hTR_cd habs_exp hTL_j hTR_j

/-! ### Part 3: Regime B — Uniform scaled crossing (`ScaledBox`, `Y_ind`, `K_ind`) -/

/-- Smooth odd bump clamp with uniform bounds on `iteratedDeriv j clW` for all `j ≤ 5`. -/
theorem smooth_clamp_window_derivs :
    ∃ (clW : ℝ → ℝ) (M_cl : ℝ), 1 ≤ M_cl ∧ ContDiff ℝ ∞ clW ∧
      (∀ u, clW (-u) = -clW u) ∧ (∀ u, |u| ≤ 1 / 2 → clW u = u) ∧
      (∀ u, |clW u| ≤ 5 / 9) ∧ (∀ j ≤ 5, ∀ u, |iteratedDeriv j clW u| ≤ M_cl) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 5 / 9, by norm_num, by norm_num⟩
  let clW : ℝ → ℝ := fun u => ((b u + b (-u)) / 2) * u
  have hsm : ContDiff ℝ ∞ clW :=
    (((b.contDiff.add (b.contDiff.comp contDiff_neg)).div_const 2).mul contDiff_id)
  have hodd : ∀ u, clW (-u) = -clW u := fun u => by dsimp only [clW]; rw [neg_neg]; ring
  have hid : ∀ u, |u| ≤ 1 / 2 → clW u = u := fun u hu => by
    have hm1 : u ∈ closedBall (0 : ℝ) b.rIn := by simpa [b, Real.dist_eq] using hu
    have hm2 : -u ∈ closedBall (0 : ℝ) b.rIn := by simpa [b, Real.dist_eq, abs_neg] using hu
    simp [clW, b.one_of_mem_closedBall hm1, b.one_of_mem_closedBall hm2]
  have hbd0 : ∀ u, |clW u| ≤ 5 / 9 := fun u => by
    by_cases ho : b.rOut ≤ |u|
    · have h1 : b.rOut ≤ dist u 0 := by simpa [Real.dist_eq] using ho
      have h2 : b.rOut ≤ dist (-u) 0 := by simpa [Real.dist_eq, abs_neg] using ho
      simp only [clW, b.zero_of_le_dist h1, b.zero_of_le_dist h2]; norm_num
    · have hlt : |u| < 5 / 9 := lt_of_not_ge ho
      have hnn : 0 ≤ (b u + b (-u)) / 2 := by linarith [b.nonneg' u, b.nonneg' (-u)]
      have hle1 : (b u + b (-u)) / 2 ≤ 1 := by linarith [b.le_one (x := u), b.le_one (x := -u)]
      rw [show clW u = ((b u + b (-u)) / 2) * u from rfl, abs_mul, abs_of_nonneg hnn]
      exact (mul_le_of_le_one_left (abs_nonneg u) hle1).trans hlt.le
  have hvan : ∀ (j : ℕ) (u : ℝ), 1 < |u| → iteratedDeriv j clW u = 0 := by
    intro j u hu
    have hev : clW =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) := by
      have hopen : IsOpen {x : ℝ | (5 / 9 : ℝ) < |x|} := isOpen_lt continuous_const continuous_abs
      refine Filter.Eventually.mono (hopen.mem_nhds (show (5 / 9 : ℝ) < |u| by linarith only [hu])) fun x hx => ?_
      have h1 : b.rOut ≤ dist x 0 := by simpa [b, Real.dist_eq] using hx.le
      have h2 : b.rOut ≤ dist (-x) 0 := by simpa [b, Real.dist_eq, abs_neg] using hx.le
      simp [clW, b.zero_of_le_dist h1, b.zero_of_le_dist h2]
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const]; split_ifs <;> rfl
  have hbd_j (j : ℕ) : ∃ B ≥ 0, ∀ u : ℝ, |iteratedDeriv j clW u| ≤ B := by
    have hcont : Continuous (iteratedDeriv j clW) :=
      (hsm.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)).continuous_iteratedDeriv j le_rfl
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : |u| ≤ 1
    · exact (show |iteratedDeriv j clW u| ≤ B by simpa [Real.norm_eq_abs] using hB u (abs_le.mp hu)).trans
        (le_max_left _ _)
    · rw [hvan j u (lt_of_not_ge hu), abs_zero]; exact le_max_right _ _
  choose B hB_nn hB_bd using hbd_j
  let M_cl : ℝ := max 1 (max (B 0) (max (B 1) (max (B 2) (max (B 3) (max (B 4) (B 5))))))
  refine ⟨clW, M_cl, le_max_left _ _, hsm, hodd, hid, hbd0, fun j hj u => (hB_bd j u).trans ?_⟩
  have hle : B j ≤ max (B 0) (max (B 1) (max (B 2) (max (B 3) (max (B 4) (B 5))))) := by
    interval_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  exact hle.trans (le_max_right _ _)

/-- Uniform Regime B box around the fold `(z = 0, a = 0)` with clamped smooth odd cutoff. -/
structure ScaledBox (fast slow : ℝ → ℝ) (fold height lower upper coeff : ℝ) (order : ℕ)
    (s : FoldSplit fast slow fold height order coeff) where
  r_0 : ℝ
  a_0 : ℝ
  clW : ℝ → ℝ
  M_cl : ℝ
  r_0_pos : 0 < r_0
  a_0_pos : 0 < a_0
  hM_cl : 1 ≤ M_cl
  clW_smooth : ContDiff ℝ ∞ clW
  clW_odd : ∀ u, clW (-u) = -clW u
  clW_id : ∀ u, |u| ≤ 1 / 2 → clW u = u
  clW_bound : ∀ u, |clW u| ≤ 5 / 9
  clW_deriv_bound : ∀ j ≤ 5, ∀ u, |iteratedDeriv j clW u| ≤ M_cl
  a_0_le : a_0 ≤ min (1 / 8) s.aMax
  r_0_le : 6 * r_0 ≤ min s.rx (s.rz / 2)
  r_0_sq_le : r_0 ^ 2 ≤ s.dMax / 4
  phi_band : ∀ z, |z| ≤ 6 * r_0 → phi fast fold z ∈ Icc (9 / 20) (11 / 20)
  speed_band : ∀ z a, |z| ≤ 6 * r_0 → |a| ≤ 2 * a_0 → a - slow (fold + z) ∈ Icc (7 / 8) (9 / 8)
  phi_deriv_small : ∀ z, |z| ≤ 6 * r_0 → M_cl * r_0 * |deriv (phi fast fold) z| ≤ 1 / 100
  slow_deriv_small : ∀ z, |z| ≤ 6 * r_0 → M_cl * r_0 * |deriv slow (fold + z)| ≤ 1 / 100

/-- Existence of a uniform `ScaledBox` near a normalized fold. -/
theorem exists_scaledBox {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (s : FoldSplit fast slow fold height order coeff) :
    Nonempty (ScaledBox fast slow fold height lower upper coeff order s) := by
  obtain ⟨clW, M_cl, hM_cl, hsm, hodd, hid, hbd0, hbdj⟩ := smooth_clamp_window_derivs
  have hphi0 : phi fast fold 0 = 1 / 2 := shape.phi_zero units
  have hslow0 : -slow fold = 1 := units.2
  have hφ_nhds : ∀ᶠ z in 𝓝 (0 : ℝ), phi fast fold z ∈ Icc (9 / 20) (11 / 20) :=
    (shape.phi_smooth.continuous.tendsto 0).eventually
      (by rw [hphi0]; exact Icc_mem_nhds (by norm_num) (by norm_num))
  have hs_nhds : ∀ᶠ z in 𝓝 (0 : ℝ), -slow (fold + z) ∈ Icc (15 / 16) (17 / 16) := by
    have hc : Continuous (fun z : ℝ => -slow (fold + z)) :=
      (control.smooth.continuous.comp (continuous_const.add continuous_id)).neg
    exact (hc.tendsto 0).eventually
      (by simp only [add_zero, hslow0]; exact Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨rφ, hrφ, hrφ_m⟩ := Metric.eventually_nhds_iff.mp hφ_nhds
  obtain ⟨rs, hrs, hrs_m⟩ := Metric.eventually_nhds_iff.mp hs_nhds
  have hφd_c : Continuous (deriv (phi fast fold)) := (contDiff_infty_iff_deriv.mp shape.phi_smooth).2.continuous
  have hsd_c : Continuous (fun z : ℝ => deriv slow (fold + z)) :=
    (contDiff_infty_iff_deriv.mp control.smooth).2.continuous.comp (continuous_const.add continuous_id)
  obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc (a := -s.rx) (b := s.rx)).exists_bound_of_continuousOn hφd_c.continuousOn
  obtain ⟨Bs, hBs⟩ := (isCompact_Icc (a := -s.rx) (b := s.rx)).exists_bound_of_continuousOn hsd_c.continuousOn
  let B : ℝ := max (max Bφ Bs) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  let a_0 : ℝ := min (1 / 32) (min (1 / 8) s.aMax)
  have ha_0 : 0 < a_0 := lt_min (by norm_num) (lt_min (by norm_num) s.aMax_pos)
  let r_0 : ℝ := min (min (s.rx / 6) (s.rz / 12))
    (min (√(s.dMax / 4)) (min (min (rφ / 7) (rs / 7)) (1 / (100 * M_cl * B))))
  have hr_0 : 0 < r_0 :=
    lt_min (lt_min (div_pos s.rx_pos (by norm_num)) (div_pos s.rz_pos (by norm_num)))
      (lt_min (Real.sqrt_pos_of_pos (div_pos s.dMax_pos (by norm_num)))
        (lt_min (lt_min (div_pos hrφ (by norm_num)) (div_pos hrs (by norm_num)))
          (by positivity)))
  have hr_le_rx : 6 * r_0 ≤ s.rx := by
    have : r_0 ≤ s.rx / 6 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [this]
  have hr_le_rz : 6 * r_0 ≤ s.rz / 2 := by
    have : r_0 ≤ s.rz / 12 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [this]
  have hr_sq : r_0 ^ 2 ≤ s.dMax / 4 := by
    have hle : r_0 ≤ √(s.dMax / 4) := (min_le_right _ _).trans (min_le_left _ _)
    exact (pow_le_pow_left₀ hr_0.le hle 2).trans_eq (Real.sq_sqrt (by linarith only [s.dMax_pos]))
  have hr_B : r_0 ≤ 1 / (100 * M_cl * B) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨r_0, a_0, clW, M_cl, hr_0, ha_0, hM_cl, hsm, hodd, hid, hbd0, hbdj,
    min_le_right _ _, le_min hr_le_rx hr_le_rz, hr_sq, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hrφ' : r_0 ≤ rφ / 7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact hrφ_m (by rw [Real.dist_eq, sub_zero]; linarith only [hz, hrφ', hrφ])
  · intro z a hz ha
    have hrs' : r_0 ≤ rs / 7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hsm' := hrs_m (by rw [Real.dist_eq, sub_zero]; linarith only [hz, hrs', hrs])
    have ha' : a_0 ≤ 1 / 32 := min_le_left _ _
    have ha_ab : |a| ≤ 1 / 16 := by linarith only [ha, ha']
    rw [abs_le] at ha_ab
    exact ⟨by linarith only [hsm'.1, ha_ab.1], by linarith only [hsm'.2, ha_ab.2]⟩
  · intro z hz
    have hdz : |deriv (phi fast fold) z| ≤ B :=
      (show |deriv (phi fast fold) z| ≤ Bφ by simpa [Real.norm_eq_abs] using hBφ z (abs_le.mp (hz.trans hr_le_rx))).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    calc M_cl * r_0 * |deriv (phi fast fold) z|
        ≤ M_cl * (1 / (100 * M_cl * B)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_B (by linarith only [hM_cl])) hdz (abs_nonneg _) (by positivity)
      _ = 1 / 100 := by field_simp
  · intro z hz
    have hdz : |deriv slow (fold + z)| ≤ B :=
      (show |deriv slow (fold + z)| ≤ Bs by simpa [Real.norm_eq_abs] using hBs z (abs_le.mp (hz.trans hr_le_rx))).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    calc M_cl * r_0 * |deriv slow (fold + z)|
        ≤ M_cl * (1 / (100 * M_cl * B)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_B (by linarith only [hM_cl])) hdz (abs_nonneg _) (by positivity)
      _ = 1 / 100 := by field_simp

namespace ScaledBox

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {s : FoldSplit fast slow fold height order coeff}
  (sb : ScaledBox fast slow fold height lower upper coeff order s)

def clZ (z : ℝ) : ℝ := (10 * sb.r_0) * sb.clW (z / (10 * sb.r_0))
def clR (r : ℝ) : ℝ := (2 * sb.r_0) * sb.clW (r / (2 * sb.r_0))
def clA (a : ℝ) : ℝ := (2 * sb.a_0) * sb.clW (a / (2 * sb.a_0))

/-- Globally smooth clamped Regime B vector field with `p = (r_d, τ') : Plane` and fixed `a : ℝ`. -/
def F_cl (a : ℝ) (x : (Plane × ℝ) × ℝ) : ℝ :=
  let z := sb.clZ (sb.clR x.1.1.1 * x.2)
  (-(1 - sb.clW (x.1.1.2 * x.1.2)) + x.2 ^ 2 * phi fast fold z) /
    (sb.clA a - slow (fold + z))

theorem clZ_smooth : ContDiff ℝ ∞ sb.clZ :=
  contDiff_const.mul (sb.clW_smooth.comp (contDiff_id.div_const _))
theorem clR_smooth : ContDiff ℝ ∞ sb.clR :=
  contDiff_const.mul (sb.clW_smooth.comp (contDiff_id.div_const _))
theorem clZ_odd (z : ℝ) : sb.clZ (-z) = -sb.clZ z := by
  unfold clZ; rw [neg_div, sb.clW_odd]; ring
theorem clR_odd (r : ℝ) : sb.clR (-r) = -sb.clR r := by
  unfold clR; rw [neg_div, sb.clW_odd]; ring
theorem clZ_id {z : ℝ} (hz : |z| ≤ 5 * sb.r_0) : sb.clZ z = z := by
  have hp : 0 < 10 * sb.r_0 := by linarith only [sb.r_0_pos]
  unfold clZ
  rw [sb.clW_id _ (by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith only [hz])]
  field_simp [sb.r_0_pos.ne']
theorem clR_id {r : ℝ} (hr : |r| ≤ sb.r_0) : sb.clR r = r := by
  have hp : 0 < 2 * sb.r_0 := by linarith only [sb.r_0_pos]
  unfold clR
  rw [sb.clW_id _ (by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith only [hr])]
  field_simp [sb.r_0_pos.ne']
theorem clA_id {a : ℝ} (ha : |a| ≤ sb.a_0) : sb.clA a = a := by
  have hp : 0 < 2 * sb.a_0 := by linarith only [sb.a_0_pos]
  unfold clA
  rw [sb.clW_id _ (by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith only [ha])]
  field_simp [sb.a_0_pos.ne']
theorem clZ_bound (z : ℝ) : |sb.clZ z| ≤ 6 * sb.r_0 := by
  unfold clZ; rw [abs_mul, abs_of_pos (by linarith only [sb.r_0_pos])]
  have hm := mul_le_mul_of_nonneg_left (sb.clW_bound (z / (10 * sb.r_0))) (by linarith only [sb.r_0_pos] : 0 ≤ 10 * sb.r_0)
  linarith only [hm, sb.r_0_pos]
theorem clR_bound (r : ℝ) : |sb.clR r| ≤ (10 / 9) * sb.r_0 := by
  unfold clR; rw [abs_mul, abs_of_pos (by linarith only [sb.r_0_pos])]
  have hm := mul_le_mul_of_nonneg_left (sb.clW_bound (r / (2 * sb.r_0))) (by linarith only [sb.r_0_pos] : 0 ≤ 2 * sb.r_0)
  linarith only [hm]
theorem clA_bound (a : ℝ) : |sb.clA a| ≤ 2 * sb.a_0 := by
  unfold clA; rw [abs_mul, abs_of_pos (by linarith only [sb.a_0_pos])]
  have hm := mul_le_mul_of_nonneg_left (sb.clW_bound (a / (2 * sb.a_0))) (by linarith only [sb.a_0_pos] : 0 ≤ 2 * sb.a_0)
  linarith only [hm, sb.a_0_pos]

theorem clZ_deriv_bound (z : ℝ) : |deriv sb.clZ z| ≤ sb.M_cl := by
  have hp : 0 < 10 * sb.r_0 := by linarith only [sb.r_0_pos]
  have hd : HasDerivAt sb.clZ (deriv sb.clW (z / (10 * sb.r_0))) z := by
    refine (((sb.clW_smooth.differentiable (by simp) _).hasDerivAt.comp z
      ((hasDerivAt_id' z).div_const (10 * sb.r_0))).const_mul (10 * sb.r_0)).congr_deriv ?_
    field_simp [sb.r_0_pos.ne']
  rw [hd.deriv, ← iteratedDeriv_one]
  exact sb.clW_deriv_bound 1 (by omega) _

theorem F_cl_denom_band (a : ℝ) (x : (Plane × ℝ) × ℝ) :
    sb.clA a - slow (fold + sb.clZ (sb.clR x.1.1.1 * x.2)) ∈ Icc (7 / 8) (9 / 8) :=
  sb.speed_band _ _ (sb.clZ_bound _) (sb.clA_bound a)

theorem F_cl_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) (a : ℝ) :
    ContDiff ℝ ∞ (sb.F_cl a) := by
  have hz : ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ => sb.clZ (sb.clR x.1.1.1 * x.2)) :=
    sb.clZ_smooth.comp ((sb.clR_smooth.comp contDiff_fst.fst.fst).mul contDiff_snd)
  have hnum : ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ =>
      -(1 - sb.clW (x.1.1.2 * x.1.2)) + x.2 ^ 2 * phi fast fold (sb.clZ (sb.clR x.1.1.1 * x.2))) :=
    (contDiff_const.sub (sb.clW_smooth.comp (contDiff_fst.fst.snd.mul contDiff_fst.snd))).neg.add
      ((contDiff_snd.pow 2).mul (shape.phi_smooth.comp hz))
  have hden : ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ =>
      sb.clA a - slow (fold + sb.clZ (sb.clR x.1.1.1 * x.2))) :=
    contDiff_const.sub (control.smooth.comp (contDiff_const.add hz))
  exact hnum.div hden fun x => by linarith only [(sb.F_cl_denom_band a x).1]

theorem F_cl_barriers (a : ℝ) (p : Plane) (θ : ℝ) :
    0 < sb.F_cl a ((p, θ), 3) ∧
    0 < sb.F_cl a ((p, θ), -3) ∧
    (∀ Y ∈ Icc (-1 / 2 : ℝ) (1 / 2), sb.F_cl a ((p, θ), Y) ≤ -2 / 9) := by
  have hw := abs_le.mp (sb.clW_bound (p.2 * θ))
  have hpos3 (Y : ℝ) (hY : Y ^ 2 = 9) : 0 < sb.F_cl a ((p, θ), Y) := by
    have hφ := (sb.phi_band _ (sb.clZ_bound (sb.clR p.1 * Y))).1
    have hd := (sb.F_cl_denom_band a ((p, θ), Y)).1
    unfold F_cl; dsimp only at hd ⊢; rw [hY]
    exact div_pos (by linarith only [hw.1, hφ]) (by linarith only [hd])
  refine ⟨hpos3 3 (by norm_num), hpos3 (-3) (by norm_num), fun Y hY => ?_⟩
  have hφ_b := sb.phi_band _ (sb.clZ_bound (sb.clR p.1 * Y))
  have hd := sb.F_cl_denom_band a ((p, θ), Y)
  have hYsq : Y ^ 2 ≤ 1 / 4 := by nlinarith only [hY.1, hY.2]
  have hnum : -(1 - sb.clW (p.2 * θ)) + Y ^ 2 * phi fast fold (sb.clZ (sb.clR p.1 * Y)) ≤ -1 / 4 := by
    have hm := mul_le_mul hYsq hφ_b.2 (by linarith only [hφ_b.1]) (by norm_num)
    linarith only [hw.2, hm]
  unfold F_cl; rw [div_le_iff₀ (by linarith only [hd.1])]
  linarith only [hnum, hd.2]

theorem F_cl_deriv_Y_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ Y : ℝ) :
    let z := sb.clZ (sb.clR p.1 * Y)
    let zp := deriv sb.clZ (sb.clR p.1 * Y) * sb.clR p.1
    let N := -(1 - sb.clW (p.2 * θ)) + Y ^ 2 * phi fast fold z
    let D := sb.clA a - slow (fold + z)
    deriv (fun y => sb.F_cl a ((p, θ), y)) Y =
      (2 * Y * phi fast fold z) / D + (Y ^ 2 * deriv (phi fast fold) z * zp) / D +
        (N * deriv slow (fold + z) * zp) / D ^ 2 := by
  intro z zp N D
  have hz_d : HasDerivAt (fun y => sb.clZ (sb.clR p.1 * y)) zp Y :=
    ((sb.clZ_smooth.differentiable (by simp) _).hasDerivAt.comp Y
      (by simpa only [mul_one] using (hasDerivAt_id' Y).const_mul (sb.clR p.1)))
  have hN_d : HasDerivAt (fun y => -(1 - sb.clW (p.2 * θ)) + y ^ 2 * phi fast fold (sb.clZ (sb.clR p.1 * y)))
      (2 * Y * phi fast fold z + Y ^ 2 * deriv (phi fast fold) z * zp) Y := by
    have h1 := ((hasDerivAt_pow 2 Y).mul
      ((shape.phi_smooth.differentiable (by simp) z).hasDerivAt.comp Y hz_d)).const_add (-(1 - sb.clW (p.2 * θ)))
    exact h1.congr_deriv (by norm_num; ring)
  have hD_d : HasDerivAt (fun y => sb.clA a - slow (fold + sb.clZ (sb.clR p.1 * y)))
      (-(deriv slow (fold + z) * zp)) Y := by
    have h1 := ((control.smooth.differentiable (by simp) (fold + z)).hasDerivAt.comp Y
      (hz_d.const_add fold)).const_sub (sb.clA a)
    exact h1.congr_deriv (by ring)
  have hD_ne : D ≠ 0 := by linarith only [(sb.F_cl_denom_band a ((p, θ), Y)).1]
  have hd := (hN_d.div hD_d hD_ne).deriv
  change deriv (fun y => sb.F_cl a ((p, θ), y)) Y = _ at hd
  rw [hd]; dsimp only [N, D, z, zp]; field_simp; ring

theorem F_cl_contract (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) :
    (∀ Y ∈ Icc (-3 : ℝ) (-1 / 2), deriv (fun y => sb.F_cl a ((p, θ), y)) Y ≤ -1 / 8) ∧
    (∀ Y ∈ Icc (1 / 2 : ℝ) 3, 1 / 8 ≤ deriv (fun y => sb.F_cl a ((p, θ), y)) Y) := by
  have herr (Y : ℝ) (hY : |Y| ≤ 3) :
      let z := sb.clZ (sb.clR p.1 * Y)
      let zp := deriv sb.clZ (sb.clR p.1 * Y) * sb.clR p.1
      let N := -(1 - sb.clW (p.2 * θ)) + Y ^ 2 * phi fast fold z
      let D := sb.clA a - slow (fold + z)
      |(Y ^ 2 * deriv (phi fast fold) z * zp) / D +
        (N * deriv slow (fold + z) * zp) / D ^ 2| ≤ 1 / 4 := by
    intro z zp N D
    have hzb : |z| ≤ 6 * sb.r_0 := sb.clZ_bound _
    have hφ := sb.phi_band z hzb
    have hD := sb.F_cl_denom_band a ((p, θ), Y)
    have hhw := abs_le.mp (sb.clW_bound (p.2 * θ))
    have hYsq : Y ^ 2 ≤ 9 := by have := abs_le.mp hY; nlinarith only [this.1, this.2]
    have hzp : |zp| ≤ (10 / 9) * sb.M_cl * sb.r_0 := by
      dsimp only [zp]; rw [abs_mul]
      have hm := mul_le_mul (sb.clZ_deriv_bound (sb.clR p.1 * Y)) (sb.clR_bound p.1)
        (abs_nonneg _) (by linarith only [sb.hM_cl])
      linarith only [hm]
    have hN : |N| ≤ 7 := by
      dsimp only [N]; rw [abs_le]
      have h1 := mul_le_mul hYsq hφ.2 (by linarith only [hφ.1]) (by norm_num)
      have h2 : 0 ≤ Y ^ 2 * phi fast fold z := mul_nonneg (sq_nonneg _) (by linarith only [hφ.1])
      exact ⟨by linarith only [hhw.1, h2], by linarith only [hhw.2, h1]⟩
    have ht1 : |(Y ^ 2 * deriv (phi fast fold) z * zp) / D| ≤ 1 / 8 := by
      have hD_pos : 0 < D := by dsimp only [D]; linarith only [hD.1]
      rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg Y)]
      have h1 : Y ^ 2 * |deriv (phi fast fold) z| * |zp| ≤ 10 * (sb.M_cl * sb.r_0 * |deriv (phi fast fold) z|) := by
        have hstep := mul_le_mul_of_nonneg_left hzp (mul_nonneg (sq_nonneg Y) (abs_nonneg (deriv (phi fast fold) z)))
        have hstep2 := mul_le_mul_of_nonneg_right hYsq
          (mul_nonneg (abs_nonneg (deriv (phi fast fold) z)) (mul_nonneg (by linarith only [sb.hM_cl] : 0 ≤ (10 / 9) * sb.M_cl) sb.r_0_pos.le))
        linarith only [hstep, hstep2]
      have h2 := sb.phi_deriv_small z hzb
      have h3 : (1 / 10 : ℝ) ≤ (1 / 8 : ℝ) * D := by dsimp only [D]; linarith only [hD.1]
      linarith only [h1, h2, h3]
    have ht2 : |(N * deriv slow (fold + z) * zp) / D ^ 2| ≤ 1 / 8 := by
      have hD2 : (49 / 64 : ℝ) ≤ D ^ 2 := by dsimp only [D]; nlinarith only [hD.1]
      have hD2_pos : 0 < D ^ 2 := by linarith only [hD2]
      rw [abs_div, abs_of_pos hD2_pos, div_le_iff₀ hD2_pos, abs_mul, abs_mul]
      have h1 : |N| * |deriv slow (fold + z)| * |zp| ≤ (70 / 9) * (sb.M_cl * sb.r_0 * |deriv slow (fold + z)|) := by
        have hstep := mul_le_mul_of_nonneg_left hzp (mul_nonneg (abs_nonneg N) (abs_nonneg (deriv slow (fold + z))))
        have hstep2 := mul_le_mul_of_nonneg_right hN
          (mul_nonneg (abs_nonneg (deriv slow (fold + z))) (mul_nonneg (by linarith only [sb.hM_cl] : 0 ≤ (10 / 9) * sb.M_cl) sb.r_0_pos.le))
        linarith only [hstep, hstep2]
      have h2 := sb.slow_deriv_small z hzb
      have h3 : (7 / 90 : ℝ) ≤ (1 / 8 : ℝ) * D ^ 2 := by linarith only [hD2]
      linarith only [h1, h2, h3]
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
  constructor
  · intro Y hY
    rw [sb.F_cl_deriv_Y_eq shape control a p θ Y]
    have hmain : (2 * Y * phi fast fold (sb.clZ (sb.clR p.1 * Y))) / (sb.clA a - slow (fold + sb.clZ (sb.clR p.1 * Y))) ≤ -2 / 5 := by
      have hD := sb.F_cl_denom_band a ((p, θ), Y)
      have hφ := (sb.phi_band _ (sb.clZ_bound (sb.clR p.1 * Y))).1
      rw [div_le_iff₀ (by linarith only [hD.1])]
      have hneg : 2 * Y * phi fast fold (sb.clZ (sb.clR p.1 * Y)) ≤ -9 / 20 := by nlinarith only [hY.2, hφ]
      linarith only [hneg, hD.2]
    have he := (abs_le.mp (herr Y (abs_le.mpr ⟨hY.1, by linarith only [hY.2]⟩))).2
    linarith only [hmain, he]
  · intro Y hY
    rw [sb.F_cl_deriv_Y_eq shape control a p θ Y]
    have hmain : (2 / 5 : ℝ) ≤ (2 * Y * phi fast fold (sb.clZ (sb.clR p.1 * Y))) / (sb.clA a - slow (fold + sb.clZ (sb.clR p.1 * Y))) := by
      have hD := sb.F_cl_denom_band a ((p, θ), Y)
      have hφ := (sb.phi_band _ (sb.clZ_bound (sb.clR p.1 * Y))).1
      rw [le_div_iff₀ (by linarith only [hD.1])]
      have hpos : (9 / 20 : ℝ) ≤ 2 * Y * phi fast fold (sb.clZ (sb.clR p.1 * Y)) := by nlinarith only [hY.1, hφ]
      linarith only [hpos, hD.2]
    have he := (abs_le.mp (herr Y (abs_le.mpr ⟨by linarith only [hY.1], hY.2⟩))).1
    linarith only [hmain, he]

/-- Helper: global bound on `‖iteratedFDeriv ℝ k f x‖` for `k ≤ 5` from `ContDiff ℝ ∞` and compact support. -/
private theorem iteratedDeriv_clW_comp_bound (c : ℝ) (hc : 0 < c) :
    ∀ k ≤ 5, ∀ u : ℝ, |iteratedDeriv k (fun t => c * sb.clW (t / c)) u| ≤ max c (max 1 (1 / c ^ 4)) * sb.M_cl := by
  have hsc : ∀ (k : ℕ) (u : ℝ), iteratedDeriv k (fun t => sb.clW (t / c)) u =
      (1 / c) ^ k * iteratedDeriv k sb.clW (u / c) := by
    intro k; induction k with
    | zero => intro u; simp
    | succ k ihk =>
      intro u
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun t => sb.clW (t / c)) =
          fun t => (1 / c) ^ k * iteratedDeriv k sb.clW (t / c) from funext ihk]
      have hd_w : HasDerivAt (iteratedDeriv k sb.clW) (iteratedDeriv (k + 1) sb.clW (u / c)) (u / c) :=
        (((sb.clW_smooth.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv _
          (by exact_mod_cast Nat.lt_succ_self k) (u / c)).hasDerivAt).congr_deriv (by rw [iteratedDeriv_succ])
      have hd : HasDerivAt (fun t => (1 / c) ^ k * iteratedDeriv k sb.clW (t / c))
          ((1 / c) ^ k * (iteratedDeriv (k + 1) sb.clW (u / c) * (1 / c))) u :=
        (hd_w.comp u ((hasDerivAt_id' u).div_const c)).const_mul ((1 / c) ^ k)
      rw [hd.deriv, pow_succ]; ring
  intro k hk u
  have h1 : iteratedDeriv k (fun t => c * sb.clW (t / c)) u =
      c * ((1 / c) ^ k * iteratedDeriv k sb.clW (u / c)) := by
    have hf_cd : ContDiffAt ℝ k (fun t => sb.clW (t / c)) u :=
      (sb.clW_smooth.contDiffAt.comp u (contDiffAt_id.div_const c)).of_le (by simp)
    rw [iteratedDeriv_const_mul c hf_cd, hsc k u]
  rw [h1, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (pow_pos (one_div_pos.mpr hc) k), ← mul_assoc]
  have hpow : c * (1 / c) ^ k ≤ max c (max 1 (1 / c ^ 4)) := by
    match k with
    | 0 => simp
    | 1 => rw [pow_one, mul_one_div_cancel hc.ne']; exact (le_max_left _ _).trans (le_max_right _ _)
    | 2 =>
      have : c * (1 / c) ^ 2 = 1 / c := by field_simp
      rw [this]
      by_cases hc1 : 1 ≤ c
      · exact ((div_le_one hc).mpr hc1).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hle : 1 / c ≤ 1 / c ^ 4 := by
          rw [div_le_div_iff₀ hc (pow_pos hc 4)]
          have : c ^ 3 ≤ 1 := pow_le_one₀ hc.le (le_of_not_ge hc1)
          nlinarith only [this, hc]
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    | 3 =>
      have : c * (1 / c) ^ 3 = 1 / c ^ 2 := by field_simp
      rw [this]
      by_cases hc1 : 1 ≤ c
      · exact ((div_le_one (sq_pos_of_pos hc)).mpr (one_le_pow₀ hc1)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hle : 1 / c ^ 2 ≤ 1 / c ^ 4 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hc) (pow_pos hc 4)]
          have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le (le_of_not_ge hc1)
          nlinarith only [this, sq_pos_of_pos hc]
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    | 4 =>
      have : c * (1 / c) ^ 4 = 1 / c ^ 3 := by field_simp
      rw [this]
      by_cases hc1 : 1 ≤ c
      · exact ((div_le_one (pow_pos hc 3)).mpr (one_le_pow₀ hc1)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hle : 1 / c ^ 3 ≤ 1 / c ^ 4 := by
          rw [div_le_div_iff₀ (pow_pos hc 3) (pow_pos hc 4)]
          have : c ≤ 1 := le_of_not_ge hc1
          nlinarith only [this, pow_pos hc 3]
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    | 5 =>
      have : c * (1 / c) ^ 5 = 1 / c ^ 4 := by field_simp
      rw [this]; exact (le_max_right _ _).trans (le_max_right _ _)
  exact mul_le_mul hpow (sb.clW_deriv_bound k hk _) (abs_nonneg _) (by positivity)

/-- Product-rule term list for `dirDeriv` of a product. -/
private def dirDerivMulTerms {E : Type*} : List E → List (List E × List E)
  | [] => [([], [])]
  | v :: vs => (dirDerivMulTerms vs).flatMap fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)]

private theorem dirDerivMulTerms_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vs : List E) :
    (dirDerivMulTerms vs).length = 2 ^ vs.length ∧
    (∀ ab ∈ dirDerivMulTerms vs, ab.1.length + ab.2.length = vs.length ∧ prodNorm ab.1 * prodNorm ab.2 = prodNorm vs) := by
  induction vs with
  | nil => simp [dirDerivMulTerms, prodNorm]
  | cons v vs ih =>
    constructor
    · have hlen : ((dirDerivMulTerms vs).flatMap fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)]).length =
          (dirDerivMulTerms vs).length * 2 := by
        clear ih
        induction (dirDerivMulTerms vs) with
        | nil => simp
        | cons ab rs ihr => simp [ihr]; omega
      simp only [dirDerivMulTerms, hlen, ih.1, List.length_cons, pow_succ]
    · intro ab hab
      simp only [dirDerivMulTerms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hab
      obtain ⟨cd, hcd, rfl | rfl⟩ := hab
      · obtain ⟨hl, hp⟩ := ih.2 cd hcd
        exact ⟨by simp; omega, by simp [prodNorm_cons, ← hp]; ring⟩
      · obtain ⟨hl, hp⟩ := ih.2 cd hcd
        exact ⟨by simp; omega, by simp [prodNorm_cons, ← hp]; ring⟩

private theorem dirDeriv_mul_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : SmoothAt f p) (hg : SmoothAt g p) :
    ∀ vs : List E, dirDeriv vs (fun q => f q * g q) p =
      ((dirDerivMulTerms vs).map fun ab => dirDeriv ab.1 f p * dirDeriv ab.2 g p).sum := by
  have hfderiv_sum : ∀ (l : List (List E × List E)) (q : E) (v : E),
      (∀ ab ∈ l, SmoothAt (fun x => dirDeriv ab.1 f x * dirDeriv ab.2 g x) q) →
      fderiv ℝ (fun x => (l.map fun ab => dirDeriv ab.1 f x * dirDeriv ab.2 g x).sum) q v =
        (l.map fun ab => fderiv ℝ (fun x => dirDeriv ab.1 f x * dirDeriv ab.2 g x) q v).sum := by
    intro l q v; induction l with
    | nil => intro _; simp
    | cons ab rest ih =>
      intro hsm
      have h1 := (hsm ab (List.mem_cons_self ..)).self.differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun x => (rest.map fun cd => dirDeriv cd.1 f x * dirDeriv cd.2 g x).sum) q := by
        have hsr : SmoothAt (fun x => (rest.map fun cd => dirDeriv cd.1 f x * dirDeriv cd.2 g x).sum) q := by
          clear h1 ih
          induction rest with
          | nil => exact SmoothAt.const 0 q
          | cons cd rs ihr =>
            simpa only [List.map_cons, List.sum_cons] using
              (hsm cd (List.mem_cons_of_mem _ (List.mem_cons_self ..))).add
                (ihr fun xy hxy => hsm xy (by
                  rcases List.mem_cons.mp hxy with rfl | h'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
        exact hsr.self.differentiableAt (by simp)
      simp only [List.map_cons, List.sum_cons]
      rw [show (fun x => dirDeriv ab.1 f x * dirDeriv ab.2 g x +
            (rest.map fun ab => dirDeriv ab.1 f x * dirDeriv ab.2 g x).sum) =
            (fun x => dirDeriv ab.1 f x * dirDeriv ab.2 g x) +
            (fun x => (rest.map fun cd => dirDeriv cd.1 f x * dirDeriv cd.2 g x).sum) from rfl,
        fderiv_add h1 h2, add_apply, ih (fun xy hxy => hsm xy (List.mem_cons_of_mem _ hxy))]
  have hsum_flat : ∀ (l : List (List E × List E)) (φ : List E × List E → ℝ) (v : E),
      ((l.flatMap fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)]).map φ).sum =
        (l.map fun ab => φ (v :: ab.1, ab.2) + φ (ab.1, v :: ab.2)).sum := by
    intro l φ v; induction l with
    | nil => simp
    | cons ab rs ihr => simp [ihr, add_assoc]
  intro vs
  induction vs generalizing p with
  | nil => simp [dirDeriv, dirDerivMulTerms]
  | cons v vs ih =>
    have hloc : dirDeriv vs (fun q => f q * g q) =ᶠ[𝓝 p]
        fun q => ((dirDerivMulTerms vs).map fun ab => dirDeriv ab.1 f q * dirDeriv ab.2 g q).sum :=
      (hf.eventually.and hg.eventually).mono fun q ⟨hqf, hqg⟩ => ih hqf hqg
    change fderiv ℝ (dirDeriv vs (fun q => f q * g q)) p v = _
    rw [hloc.fderiv_eq, hfderiv_sum _ p v (fun ab _ => (dirDeriv_smooth hf).mul (dirDeriv_smooth hg)),
      dirDerivMulTerms, hsum_flat]
    congr 1; refine List.map_congr_left fun ab _ => ?_
    have h1 := (dirDeriv_smooth (vs := ab.1) hf).self.differentiableAt (by simp)
    have h2 := (dirDeriv_smooth (vs := ab.2) hg).self.differentiableAt (by simp)
    rw [show (fun x => dirDeriv ab.1 f x * dirDeriv ab.2 g x) = dirDeriv ab.1 f * dirDeriv ab.2 g from rfl,
      fderiv_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv]; ring

theorem dirDeriv_mul_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} {vs : List E} {A B : ℝ}
    (hf : SmoothAt f p) (hg : SmoothAt g p) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfb : ∀ ws : List E, ws.length ≤ vs.length → |dirDeriv ws f p| ≤ A * prodNorm ws)
    (hgb : ∀ ws : List E, ws.length ≤ vs.length → |dirDeriv ws g p| ≤ B * prodNorm ws) :
    |dirDeriv vs (fun q => f q * g q) p| ≤ (2 : ℝ) ^ vs.length * A * B * prodNorm vs := by
  rw [dirDeriv_mul_eq_sum hf hg vs]
  have ⟨hlen, hspec⟩ := dirDerivMulTerms_spec vs
  have hsum_abs : ∀ (l : List (List E × List E)),
      (∀ ab ∈ l, ab.1.length + ab.2.length = vs.length ∧ prodNorm ab.1 * prodNorm ab.2 = prodNorm vs) →
      |(l.map fun ab => dirDeriv ab.1 f p * dirDeriv ab.2 g p).sum| ≤ (l.length : ℝ) * (A * B * prodNorm vs) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons ab rest ih =>
      intro hs
      have ⟨hl, hp⟩ := hs ab (List.mem_cons_self ..)
      have hterm : |dirDeriv ab.1 f p * dirDeriv ab.2 g p| ≤ A * B * prodNorm vs := by
        rw [abs_mul]
        calc |dirDeriv ab.1 f p| * |dirDeriv ab.2 g p|
            ≤ (A * prodNorm ab.1) * (B * prodNorm ab.2) :=
              mul_le_mul (hfb ab.1 (by omega)) (hgb ab.2 (by omega)) (abs_nonneg _) (mul_nonneg hA (prodNorm_nonneg _))
          _ = A * B * (prodNorm ab.1 * prodNorm ab.2) := by ring
          _ = A * B * prodNorm vs := by rw [hp]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (by
        have hih := ih (fun cd hcd => hs cd (List.mem_cons_of_mem _ hcd))
        linarith only [hterm, hih])
  exact (hsum_abs _ hspec).trans_eq (by rw [hlen, Nat.cast_pow, Nat.cast_ofNat]; ring)

theorem dirDeriv_comp_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p : E} {M : ℝ} (hg : SmoothAt g p) (hM : 1 ≤ M) :
    ∀ {k : ℕ} (vs : List E), k ≤ 4 → vs.length ≤ k →
      (∀ ws : List E, 1 ≤ ws.length → ws.length ≤ k → |dirDeriv ws g p| ≤ M * prodNorm ws) →
      |dirDeriv vs (fun q => Real.exp (g q)) p| ≤ (16 * M) ^ k * Real.exp (g p) * prodNorm vs := by
  intro k
  induction k with
  | zero =>
    intro vs _ hlen _
    cases vs with
    | nil => simp [dirDeriv, prodNorm, abs_of_pos (Real.exp_pos _)]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro vs hk hlen hb
    cases vs with
    | nil =>
      simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, abs_of_pos (Real.exp_pos _)]
      have h1 : 1 ≤ (16 * M) ^ (k + 1) := one_le_pow₀ (by linarith only [hM])
      exact le_mul_of_one_le_left (Real.exp_pos _).le h1
    | cons v ws =>
      have hws_le : ws.length ≤ k := by simpa using hlen
      have h1_eq : dirDeriv (v :: ws) (fun q => Real.exp (g q)) p =
          dirDeriv ws (fun q => Real.exp (g q) * dirDeriv [v] g q) p := by
        have hmove : ∀ (us : List E) (h : E → ℝ) (q : E), SmoothAt h q →
            dirDeriv (us ++ [v]) h q = dirDeriv us (fun x => fderiv ℝ h x v) q := by
          intro us; induction us with
          | nil => intro h q _; simp [dirDeriv]
          | cons w ws' ihw =>
            intro h q hq
            have hnb := hq.eventually.mono fun x hx => ihw h x hx
            change fderiv ℝ (dirDeriv (ws' ++ [v]) h) q w = fderiv ℝ (dirDeriv ws' _) q w
            exact congrArg (fun L : E →L[ℝ] ℝ => L w) (Filter.EventuallyEq.fderiv_eq hnb)
        have hswap : ∀ (us : List E) (h : E → ℝ) (q : E), SmoothAt h q →
            dirDeriv (v :: us) h q = dirDeriv (us ++ [v]) h q := by
          intro us; induction us with
          | nil => intro _ _ _; rfl
          | cons w ws' ihs =>
            intro h q hq
            have hnb := hq.eventually.mono fun x hx => ihs h x hx
            have h2 := dirDeriv_smooth (vs := ws') hq
            have hsymm : (fderiv ℝ (fderiv ℝ (dirDeriv ws' h)) q v) w =
                (fderiv ℝ (fderiv ℝ (dirDeriv ws' h)) q w) v :=
              (h2.self.isSymmSndFDerivAt (by simp)).eq v w
            have hd2 : HasFDerivAt (fderiv ℝ (dirDeriv ws' h)) (fderiv ℝ (fderiv ℝ (dirDeriv ws' h)) q) q :=
              ((h2.self.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)).hasFDerivAt
            have hclm (u₁ u₂ : E) : fderiv ℝ (fun x => fderiv ℝ (dirDeriv ws' h) x u₁) q u₂ =
                (fderiv ℝ (fderiv ℝ (dirDeriv ws' h)) q u₂) u₁ := by
              have hc := (hd2.clm_apply (hasFDerivAt_const u₁ q)).fderiv
              change (fderiv ℝ (fun x => fderiv ℝ (dirDeriv ws' h) x u₁) q) u₂ = _
              rw [hc]; simp
            have hcomm : fderiv ℝ (fun x => fderiv ℝ (dirDeriv ws' h) x w) q v =
                fderiv ℝ (fun x => fderiv ℝ (dirDeriv ws' h) x v) q w := by
              rw [hclm w v, hclm v w, hsymm]
            change fderiv ℝ (fun x => fderiv ℝ (dirDeriv ws' h) x w) q v =
              fderiv ℝ (dirDeriv (ws' ++ [v]) h) q w
            rw [hcomm]
            exact congrArg (fun L : E →L[ℝ] ℝ => L w) (Filter.EventuallyEq.fderiv_eq hnb)
        rw [hswap ws _ p ((SmoothAt.of_contDiff Real.contDiff_exp).comp hg),
          hmove ws _ p ((SmoothAt.of_contDiff Real.contDiff_exp).comp hg)]
        refine (dirDeriv_congr ?_).eq_of_nhds
        filter_upwards [hg.eventually] with x hx
        have hd := ((Real.hasDerivAt_exp (g x)).comp_hasFDerivAt x (hx.self.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (Real.exp ∘ g) x v = _
        rw [hd]; simp [dirDeriv, smul_eq_mul]
      rw [h1_eq]
      have hdv_sm : SmoothAt (fun q => dirDeriv [v] g q) p := dirDeriv_smooth hg
      have hexp_sm : SmoothAt (fun q => Real.exp (g q)) p := (SmoothAt.of_contDiff Real.contDiff_exp).comp hg
      have hfb (us : List E) (hus : us.length ≤ ws.length) :
          |dirDeriv us (fun q => Real.exp (g q)) p| ≤ ((16 * M) ^ k * Real.exp (g p)) * prodNorm us :=
        ih us (by omega) (by omega) (fun zs h1 h2 => hb zs h1 (by omega))
      have hgb (us : List E) (hus : us.length ≤ ws.length) :
          |dirDeriv us (fun q => dirDeriv [v] g q) p| ≤ (M * ‖v‖) * prodNorm us := by
        have hcat : ∀ (us' : List E) {q : E}, SmoothAt g q →
            dirDeriv us' (fun x => dirDeriv [v] g x) q = dirDeriv (us' ++ [v]) g q := by
          intro us'; induction us' with
          | nil => intro _ _; simp [dirDeriv]
          | cons w ws' ihc =>
            intro q hq
            have hnb := hq.eventually.mono fun x hx => ihc hx
            change fderiv ℝ (dirDeriv ws' _) q w = fderiv ℝ (dirDeriv (ws' ++ [v]) g) q w
            exact congrArg (fun L : E →L[ℝ] ℝ => L w) (Filter.EventuallyEq.fderiv_eq hnb)
        rw [hcat us hg]
        have hpn : prodNorm (us ++ [v]) = prodNorm us * ‖v‖ := by simp [prodNorm]
        have hb' := hb (us ++ [v]) (by simp) (by simp; omega)
        rw [hpn] at hb'; exact hb'.trans_eq (by ring)
      have hres := dirDeriv_mul_bound hexp_sm hdv_sm (by positivity) (by positivity) hfb hgb
      refine hres.trans ?_
      have h2k : (2 : ℝ) ^ ws.length ≤ 16 := (pow_le_pow_right₀ (by norm_num) (by omega : ws.length ≤ 4)).trans_eq (by norm_num)
      have hnn : 0 ≤ (16 * M) ^ k * Real.exp (g p) * M * (‖v‖ * prodNorm ws) := by
        have := prodNorm_nonneg ws; positivity
      calc (2 : ℝ) ^ ws.length * ((16 * M) ^ k * Real.exp (g p)) * (M * ‖v‖) * prodNorm ws
          = (2 : ℝ) ^ ws.length * ((16 * M) ^ k * Real.exp (g p) * M * (‖v‖ * prodNorm ws)) := by ring
        _ ≤ 16 * ((16 * M) ^ k * Real.exp (g p) * M * (‖v‖ * prodNorm ws)) :=
            mul_le_mul_of_nonneg_right h2k hnn
        _ = (16 * M) ^ (k + 1) * Real.exp (g p) * prodNorm (v :: ws) := by
            rw [prodNorm_cons, pow_succ]; ring

/-- Uniform `K = 5` `evalPartial` bound on `sb.F_cl a ((·, θ), ·)` over all `(a, p, θ)` and `|Y| ≤ 3`. -/
theorem F_cl_evalPartial_bound (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ M_F ≥ 1, ∀ a p θ Y, |Y| ≤ 3 → ∀ α β, 1 ≤ α.length + β → α.length + β ≤ 5 →
      |evalPartial (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, θ), qz.2)) α β p Y| ≤
        M_F * (1 + |θ|) ^ 5 * prodNorm α := by
  -- Smooth factor `H1 (A, R, Y) = (A - slow (fold + clZ (R * Y)))⁻¹`, `H2 = Y^2 * phi (clZ (R * Y)) * H1`
  let H1 : (ℝ × ℝ) × ℝ → ℝ := fun t => (t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2)))⁻¹
  let H2 : (ℝ × ℝ) × ℝ → ℝ := fun t => t.2 ^ 2 * phi fast fold (sb.clZ (t.1.2 * t.2)) * H1 t
  have hden_pos (t : (ℝ × ℝ) × ℝ) (ha : |t.1.1| ≤ 2 * sb.a_0) :
      7 / 8 ≤ t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2)) :=
    (sb.speed_band _ _ (sb.clZ_bound _) ha).1
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc (-2 * sb.a_0) (2 * sb.a_0) ×ˢ Icc (-2 * sb.r_0) (2 * sb.r_0)) ×ˢ Icc (-3 : ℝ) 3
  have hH1_open : IsOpen {t : (ℝ × ℝ) × ℝ | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))} :=
    isOpen_lt continuous_const (continuous_fst.fst.sub (control.smooth.continuous.comp
      (continuous_const.add (sb.clZ_smooth.continuous.comp (continuous_fst.snd.mul continuous_snd)))))
  have hH1_on : ContDiffOn ℝ ∞ H1 {t | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))} :=
    (contDiff_fst.fst.sub (control.smooth.comp (contDiff_const.add
      (sb.clZ_smooth.comp (contDiff_fst.snd.mul contDiff_snd))))).contDiffOn.inv fun _ ht => ht.ne'
  have hH2_on : ContDiffOn ℝ ∞ H2 {t | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))} :=
    ((contDiff_snd.pow 2).mul (shape.phi_smooth.comp (sb.clZ_smooth.comp
      (contDiff_fst.snd.mul contDiff_snd)))).contDiffOn.mul hH1_on
  have hK_mem : K ⊆ {t | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))} := fun t ht => by
    have ha : |t.1.1| ≤ 2 * sb.a_0 := abs_le.mpr ⟨by linarith only [ht.1.1.1], by linarith only [ht.1.1.2]⟩
    have hd := hden_pos t ha
    show 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))
    linarith only [hd]
  have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hbd_H (G : (ℝ × ℝ) × ℝ → ℝ) (hG : ContDiffOn ℝ ∞ G {t | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))}) :
      ∃ M ≥ 1, ∀ t ∈ K, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k G t‖ ≤ M := by
    have hb_k (k : ℕ) : ∃ Bk ≥ 0, ∀ t ∈ K, ‖iteratedFDeriv ℝ k G t‖ ≤ Bk := by
      have hc : ContinuousOn (fun t => ‖iteratedFDeriv ℝ k G t‖) K := fun t ht =>
        (((hG.contDiffAt (hH1_open.mem_nhds (hK_mem ht))).of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).continuousAt_iteratedFDeriv
          (by simp)).norm.continuousWithinAt
      obtain ⟨Bk, hBk⟩ := hK_cpt.exists_bound_of_continuousOn hc
      refine ⟨max Bk 0, le_max_right _ _, fun t ht => ?_⟩
      have h1 := hBk t ht
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    choose Bk hBk_nn hBk_bd using hb_k
    let M : ℝ := max 1 (max (Bk 0) (max (Bk 1) (max (Bk 2) (max (Bk 3) (max (Bk 4) (Bk 5))))))
    refine ⟨M, le_max_left _ _, fun t ht k hk => (hBk_bd k t ht).trans ?_⟩
    have hle : Bk k ≤ max (Bk 0) (max (Bk 1) (max (Bk 2) (max (Bk 3) (max (Bk 4) (Bk 5))))) := by
      interval_cases k
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    exact hle.trans (le_max_right _ _)
  obtain ⟨M1, hM1, hH1_bd⟩ := hbd_H H1 hH1_on
  obtain ⟨M2, hM2, hH2_bd⟩ := hbd_H H2 hH2_on
  let C_R : ℝ := max (2 * sb.r_0) (max 1 (1 / (2 * sb.r_0) ^ 4)) * sb.M_cl
  have hCR1 : 1 ≤ C_R := one_le_mul_of_one_le_of_one_le ((le_max_left _ _).trans (le_max_right _ _)) sb.hM_cl
  -- Direct `iteratedFDeriv` bound via `ContDiffAt.iteratedFDeriv_comp_le` or inductive `evalPartial` bound:
  -- Even simpler: bound `|evalPartial (fun qz => H (clA a, clR qz.1.1, qz.2)) α β p Y|` using a 1-step `comp` bound!
  have hcomp_bd (H : (ℝ × ℝ) × ℝ → ℝ) (M_H : ℝ) (hMH : 1 ≤ M_H)
      (hH : ContDiffOn ℝ ∞ H {t | 0 < t.1.1 - slow (fold + sb.clZ (t.1.2 * t.2))})
      (hH_bd : ∀ t ∈ K, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k H t‖ ≤ M_H)
      (a : ℝ) (p : Plane) (Y : ℝ) (hY : |Y| ≤ 3)
      (α : List Plane) (β : ℕ) (hord : α.length + β ≤ 5) :
      |evalPartial (fun qz : Plane × ℝ => H ((sb.clA a, sb.clR qz.1.1), qz.2)) α β p Y| ≤
        (16 * C_R) ^ 5 * M_H * prodNorm α := by
    have hclR_2 (r : ℝ) : |sb.clR r| ≤ 2 * sb.r_0 := (sb.clR_bound r).trans (by linarith only [sb.r_0_pos])
    have hψ_bd (r : ℝ) (k : ℕ) (hk : k ≤ 5) : |iteratedDeriv k sb.clR r| ≤ C_R :=
      sb.iteratedDeriv_clW_comp_bound (2 * sb.r_0) (by linarith only [sb.r_0_pos]) k hk r
    have hmem_K (R z : ℝ) (hR : |R| ≤ 2 * sb.r_0) (hz : |z| ≤ 3) : ((sb.clA a, R), z) ∈ K :=
      ⟨⟨⟨by linarith only [(abs_le.mp (sb.clA_bound a)).1], (abs_le.mp (sb.clA_bound a)).2⟩,
        ⟨by linarith only [(abs_le.mp hR).1], (abs_le.mp hR).2⟩⟩,
        ⟨by linarith only [(abs_le.mp hz).1], (abs_le.mp hz).2⟩⟩
    have hsm_H_at (R z : ℝ) (hR : |R| ≤ 2 * sb.r_0) (hz : |z| ≤ 3) : SmoothAt H ((sb.clA a, R), z) :=
      SmoothAt.of_contDiffOn hH1_open hH (hK_mem (hmem_K R z hR hz))
    have hreduce : ∀ (us : List Plane) (b : ℕ) (q : Plane) (z : ℝ), |z| ≤ 3 →
        evalPartial (fun qz : Plane × ℝ => H ((sb.clA a, sb.clR qz.1.1), qz.2)) us b q z =
          (us.map Prod.fst).prod *
            evalPartial (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2))
              (List.replicate us.length (1 : ℝ)) b q.1 z := by
      intro us b; induction us with
      | nil => intro q z _; simp [evalPartial, dirDeriv]
      | cons v vs ih =>
        intro q z hz
        have hloc : (fun q' : Plane => evalPartial (fun qz : Plane × ℝ => H ((sb.clA a, sb.clR qz.1.1), qz.2)) vs b q' z) =ᶠ[𝓝 q]
            fun q' => (vs.map Prod.fst).prod *
              evalPartial (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2)) (List.replicate vs.length 1) b q'.1 z :=
          .of_forall fun q' => ih q' z hz
        change fderiv ℝ (fun q' : Plane => evalPartial (fun qz : Plane × ℝ => H ((sb.clA a, sb.clR qz.1.1), qz.2)) vs b q' z) q v = _
        rw [hloc.fderiv_eq]
        have hsm_r : SmoothAt (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2)) (q.1, z) :=
          (hsm_H_at (sb.clR q.1) z (hclR_2 q.1) hz).comp (g := H)
            (f := fun rz : ℝ × ℝ => ((sb.clA a, sb.clR rz.1), rz.2))
            (SmoothAt.of_contDiff ((contDiff_const.prodMk (sb.clR_smooth.comp contDiff_fst)).prodMk contDiff_snd))
        have hsm_e := evalPartial_smooth (α := List.replicate vs.length (1 : ℝ)) (β := b) hsm_r
        have hdiff_r := ((hsm_e.self.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
        have hfd := ((hdiff_r.comp_hasFDerivAt q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul (vs.map Prod.fst).prod).fderiv
        have hfd' : fderiv ℝ (fun q' : Plane => (vs.map Prod.fst).prod *
            evalPartial (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2)) (List.replicate vs.length 1) b q'.1 z) q = _ := hfd
        rw [hfd']
        have hf1 : fderiv ℝ (fun r : ℝ => evalPartial (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2))
            (List.replicate vs.length 1) b r z) q.1 1 =
            evalPartial (fun rz : ℝ × ℝ => H ((sb.clA a, sb.clR rz.1), rz.2)) (List.replicate (v :: vs).length 1) b q.1 z := rfl
        simp only [smul_apply, ContinuousLinearMap.coe_fst',
          smul_eq_mul, List.map_cons, List.prod_cons, List.length_cons, List.replicate_succ]
        rw [show deriv ((fun qz : ℝ × ℝ =>
            evalPartial (fun rz => H ((sb.clA a, sb.clR rz.1), rz.2)) (List.replicate vs.length 1) b qz.1 qz.2) ∘
            fun x => (id x, z)) q.1 =
            deriv (fun r : ℝ => evalPartial (fun rz => H ((sb.clA a, sb.clR rz.1), rz.2))
              (List.replicate vs.length 1) b r z) q.1 from rfl,
          ← fderiv_apply_one_eq_deriv, hf1, List.length_cons, List.replicate_succ]; ring
    rw [hreduce α β p Y hY, abs_mul]
    have hfst_le : |(α.map Prod.fst).prod| ≤ prodNorm α := by
      clear hord
      induction α with
      | nil => simp [prodNorm]
      | cons v vs ih =>
        rw [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
        exact mul_le_mul (by simp [Prod.norm_def, Real.norm_eq_abs]) ih (abs_nonneg _) (norm_nonneg _)
    let H0 : ℝ × ℝ → ℝ := fun rz => H ((sb.clA a, rz.1), rz.2)
    have hgen_z (k : ℕ) (R' x : ℝ) (hx : SmoothAt H ((sb.clA a, R'), x)) :
        iteratedDeriv k (fun t => H ((sb.clA a, R'), t)) x =
          dirDeriv (List.replicate k ((0, 0), 1)) H ((sb.clA a, R'), x) := by
      induction k generalizing x with
      | zero => simp [dirDeriv]
      | succ k ihk =>
        have hnb : ∀ᶠ t in 𝓝 x, SmoothAt H ((sb.clA a, R'), t) :=
          (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hx.eventually
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (hnb.mono fun t ht => ihk t ht)]
        have hds := (dirDeriv_smooth (vs := List.replicate k ((0, 0), 1)) hx).self
        exact ((hds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_const x (sb.clA a, R')).prodMk (hasDerivAt_id' x))).deriv
    have hgen_rz (i j : ℕ) (R' w' : ℝ) (hsm' : SmoothAt H ((sb.clA a, R'), w')) :
        evalPartial H0 (List.replicate i 1) j R' w' =
          dirDeriv (List.replicate i ((0, 1), 0) ++ List.replicate j ((0, 0), 1)) H ((sb.clA a, R'), w') := by
      induction i generalizing R' with
      | zero => simpa [evalPartial, dirDeriv, H0] using hgen_z j R' w' hsm'
      | succ i ihi =>
        have hnb : ∀ᶠ t in 𝓝 R', SmoothAt H ((sb.clA a, t), w') :=
          ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).tendsto.eventually hsm'.eventually
        rw [List.replicate_succ, evalPartial]
        change fderiv ℝ (fun t => evalPartial H0 (List.replicate i 1) j t w') R' 1 = _
        rw [fderiv_apply_one_eq_deriv, Filter.EventuallyEq.deriv_eq (hnb.mono fun t ht => ihi t ht)]
        have hds := (dirDeriv_smooth (vs := List.replicate i ((0, 1), 0) ++ List.replicate j ((0, 0), 1)) hsm').self
        simpa [List.replicate_succ, List.cons_append, dirDeriv, Function.comp_def] using
          ((hds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt R'
            (((hasDerivAt_const R' (sb.clA a)).prodMk (hasDerivAt_id' R')).prodMk (hasDerivAt_const R' w'))).deriv
    have hH0_bd (i j : ℕ) (hij : i + j ≤ 5) (R w : ℝ) (hR : |R| ≤ 2 * sb.r_0) (hw : |w| ≤ 3) :
        |evalPartial H0 (List.replicate i 1) j R w| ≤ M_H := by
      have hsm_H' := hsm_H_at R w hR hw
      let vs : List ((ℝ × ℝ) × ℝ) := List.replicate i ((0, 1), 0) ++ List.replicate j ((0, 0), 1)
      have hlen : vs.length = i + j := by simp [vs]
      have hpn : prodNorm vs = 1 := by
        have hrep : ∀ (n : ℕ) (e : (ℝ × ℝ) × ℝ), ‖e‖ = 1 → prodNorm (List.replicate n e) = 1 := by
          intro n e he; induction n with
          | zero => simp [prodNorm]
          | succ n ih => rw [List.replicate_succ, prodNorm_cons, he, one_mul, ih]
        have hmul : ∀ l1 l2 : List ((ℝ × ℝ) × ℝ), prodNorm (l1 ++ l2) = prodNorm l1 * prodNorm l2 := by
          intro l1 l2; simp [prodNorm]
        rw [hmul, hrep i _ (by simp [Prod.norm_def]), hrep j _ (by simp [Prod.norm_def]), one_mul]
      rw [hgen_rz i j R w hsm_H']
      refine (abs_dirDeriv_le_norm_iteratedFDeriv hsm_H' vs).trans ?_
      rw [hpn, mul_one, hlen]; exact hH_bd _ (hmem_K R w hR hw) (i + j) hij
    have h1d (m b : ℕ) (hmb : m + b ≤ 5) (r z : ℝ) (hz : |z| ≤ 3) :
        |evalPartial (fun rz : ℝ × ℝ => H0 (sb.clR rz.1, rz.2)) (List.replicate m 1) b r z| ≤
          (16 * C_R) ^ m * M_H := by
      have hiter_eq : ∀ (k : ℕ) (x : ℝ),
          evalPartial (fun rz : ℝ × ℝ => H0 (sb.clR rz.1, rz.2)) (List.replicate k 1) b x z =
            iteratedDeriv k (fun t => evalPartial H0 [] b (sb.clR t) z) x := by
        intro k; induction k with
        | zero => intro x; simp [evalPartial, dirDeriv]
        | succ k ihk =>
          intro x
          rw [List.replicate_succ, evalPartial]
          change fderiv ℝ (fun t => evalPartial (fun rz : ℝ × ℝ => H0 (sb.clR rz.1, rz.2))
            (List.replicate k 1) b t z) x 1 = _
          rw [fderiv_apply_one_eq_deriv, Filter.EventuallyEq.deriv_eq (.of_forall ihk), ← iteratedDeriv_succ]
      have hcomp_k : ∀ (k : ℕ) (d : ℕ), d ≤ k → ∀ (j : ℕ) (x : ℝ), d + j + b ≤ 5 →
          |iteratedDeriv d (fun t => evalPartial H0 (List.replicate j 1) b (sb.clR t) z) x| ≤
            (16 * C_R) ^ k * M_H := by
        intro k; induction k with
        | zero =>
          intro d hd j x hkj
          have hd0 : d = 0 := by omega
          subst hd0; rw [iteratedDeriv_zero, pow_zero, one_mul]
          exact hH0_bd j b (by omega) (sb.clR x) z (hclR_2 x) hz
        | succ k ihk =>
          intro d hd j x hkj
          cases d with
          | zero =>
            rw [iteratedDeriv_zero]
            exact (hH0_bd j b (by omega) (sb.clR x) z (hclR_2 x) hz).trans
              (le_mul_of_one_le_left (by linarith only [hMH]) (one_le_pow₀ (by linarith only [hCR1])))
          | succ d =>
            have hsm_ev (j' : ℕ) (t : ℝ) : SmoothAt (fun R' => evalPartial H0 (List.replicate j' 1) b R' z) (sb.clR t) := by
              have hsm0 : SmoothAt H0 (sb.clR t, z) :=
                (hsm_H_at (sb.clR t) z (hclR_2 t) hz).comp (g := H)
                  (f := fun rz : ℝ × ℝ => ((sb.clA a, rz.1), rz.2))
                  (SmoothAt.of_contDiff ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
              exact (evalPartial_smooth (α := List.replicate j' 1) (β := b) hsm0).comp
                (g := fun rz : ℝ × ℝ => evalPartial H0 (List.replicate j' 1) b rz.1 rz.2)
                (f := fun R' : ℝ => (R', z))
                (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))
            have hd_eq : deriv (fun t => evalPartial H0 (List.replicate j 1) b (sb.clR t) z) =
                fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z * deriv sb.clR t := by
              funext t
              have h1 := ((hsm_ev j t).self.differentiableAt (by simp)).hasDerivAt.comp t
                (sb.clR_smooth.differentiable (by simp) t).hasDerivAt
              change deriv ((fun R' => evalPartial H0 (List.replicate j 1) b R' z) ∘ sb.clR) t = _
              rw [h1.deriv]; congr 1
            rw [iteratedDeriv_succ', hd_eq]
            have hf1_cd : ContDiffAt ℝ d (fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z) x :=
              ((hsm_ev (j + 1) x).self.comp x sb.clR_smooth.contDiffAt).of_le (by simp)
            have hf2_cd : ContDiffAt ℝ d (deriv sb.clR) x :=
              ((contDiff_infty_iff_deriv.mp sb.clR_smooth).2.contDiffAt).of_le (by simp)
            have hmul_f : (fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z * deriv sb.clR t) =
                (fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z) * (deriv sb.clR) := rfl
            rw [hmul_f, iteratedDeriv_mul (n := d) hf1_cd hf2_cd]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hsum : ∑ i ∈ Finset.range (d + 1),
                |(d.choose i : ℝ) * iteratedDeriv i (fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z) x *
                  iteratedDeriv (d - i) (deriv sb.clR) x| ≤
                (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) * (((16 * C_R) ^ k * M_H) * C_R) := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
              have hbi : |iteratedDeriv i (fun t => evalPartial H0 (List.replicate (j + 1) 1) b (sb.clR t) z) x| ≤ (16 * C_R) ^ k * M_H :=
                ihk i (by omega) (j + 1) x (by omega)
              have hbd' : |iteratedDeriv (d - i) (deriv sb.clR) x| ≤ C_R := by
                rw [← iteratedDeriv_succ']; exact hψ_bd x (d - i + 1) (by omega)
              exact mul_le_mul_of_nonneg_left (mul_le_mul hbi hbd' (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
            refine hsum.trans ?_
            have hch : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast Nat.sum_range_choose d
            have h2d : (2 : ℝ) ^ d ≤ 16 := (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 4)).trans_eq (by norm_num)
            rw [hch, pow_succ]
            have hnn : 0 ≤ (16 * C_R) ^ k * M_H * C_R := by positivity
            have hm := mul_le_mul_of_nonneg_right h2d hnn
            linarith only [hm]
      rw [hiter_eq m r]; exact hcomp_k m m le_rfl 0 r (by omega)
    refine (mul_le_mul hfst_le (h1d α.length β hord p.1 Y hY) (abs_nonneg _) (prodNorm_nonneg α)).trans ?_
    have hp_le : (16 * C_R) ^ α.length ≤ (16 * C_R) ^ 5 := pow_le_pow_right₀ (by linarith only [hCR1]) (by omega)
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le (by linarith only [hMH] : 0 ≤ M_H)) (prodNorm_nonneg α)
    linarith only [hstep]
  -- Combine `-(1 - clW (τ' * θ)) * H1 + H2` using `dirDeriv_add` and `dirDeriv_mul_bound`
  let M_F : ℝ := max (32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * (M1 + M2) + (16 * C_R) ^ 5 * M2) 1
  refine ⟨M_F, le_max_right _ _, fun a p θ Y hY α β _ h5 => ?_⟩
  let f1 : Plane × ℝ → ℝ := fun qz => -(1 - sb.clW (qz.1.2 * θ))
  let f2 : Plane × ℝ → ℝ := fun qz => H1 ((sb.clA a, sb.clR qz.1.1), qz.2)
  let f3 : Plane × ℝ → ℝ := fun qz => H2 ((sb.clA a, sb.clR qz.1.1), qz.2)
  have heq : (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, θ), qz.2)) = fun qz => f1 qz * f2 qz + f3 qz := by
    funext qz; unfold F_cl; dsimp only [f1, f2, f3, H1, H2]; ring
  rw [heq]
  have hclR_2p : |sb.clR p.1| ≤ 2 * sb.r_0 := (sb.clR_bound p.1).trans (by linarith only [sb.r_0_pos])
  have hsm_f1 : SmoothAt f1 (p, Y) := SmoothAt.of_contDiff
    (contDiff_const.sub (sb.clW_smooth.comp (contDiff_fst.snd.mul contDiff_const))).neg
  have hp_mem : ((sb.clA a, sb.clR p.1), Y) ∈ K :=
    ⟨⟨⟨by linarith only [(abs_le.mp (sb.clA_bound a)).1], (abs_le.mp (sb.clA_bound a)).2⟩,
      ⟨by linarith only [(abs_le.mp hclR_2p).1], (abs_le.mp hclR_2p).2⟩⟩,
      ⟨by linarith only [(abs_le.mp hY).1], (abs_le.mp hY).2⟩⟩
  have hsm_f2 : SmoothAt f2 (p, Y) :=
    (SmoothAt.of_contDiffOn hH1_open hH1_on (hK_mem hp_mem)).comp (g := H1)
      (f := fun qz : Plane × ℝ => ((sb.clA a, sb.clR qz.1.1), qz.2))
      (SmoothAt.of_contDiff ((contDiff_const.prodMk (sb.clR_smooth.comp contDiff_fst.fst)).prodMk contDiff_snd))
  have hsm_f3 : SmoothAt f3 (p, Y) :=
    (SmoothAt.of_contDiffOn hH1_open hH2_on (hK_mem hp_mem)).comp (g := H2)
      (f := fun qz : Plane × ℝ => ((sb.clA a, sb.clR qz.1.1), qz.2))
      (SmoothAt.of_contDiff ((contDiff_const.prodMk (sb.clR_smooth.comp contDiff_fst.fst)).prodMk contDiff_snd))
  have hf1_bd (us : List Plane) (hus : us.length ≤ 5) :
      |dirDeriv us (fun q => f1 (q, Y)) p| ≤ 2 * sb.M_cl * (1 + |θ|) ^ 5 * prodNorm us := by
    have hsnd : ∀ (ws : List Plane) (q : Plane),
        dirDeriv ws (fun q' : Plane => -(1 - sb.clW (q'.2 * θ))) q =
          (ws.map Prod.snd).prod * θ ^ ws.length *
            iteratedDeriv ws.length (fun u => -(1 - sb.clW u)) (q.2 * θ) := by
      intro ws; induction ws with
      | nil => intro q; simp [dirDeriv]
      | cons v vs ih =>
        intro q
        change fderiv ℝ (fun q' => dirDeriv vs (fun q'' : Plane => -(1 - sb.clW (q''.2 * θ))) q') q v = _
        rw [Filter.EventuallyEq.fderiv_eq (.of_forall fun q' => ih q')]
        have hc : ContDiff ℝ ∞ (fun x : ℝ => -(1 - sb.clW x)) := (contDiff_const.sub sb.clW_smooth).neg
        have hd_u : HasDerivAt (fun u : ℝ => iteratedDeriv vs.length (fun x => -(1 - sb.clW x)) u)
            (iteratedDeriv (vs.length + 1) (fun x => -(1 - sb.clW x)) (q.2 * θ)) (q.2 * θ) :=
          ((hc.of_le (by simp : ((vs.length + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv _
            (by exact_mod_cast Nat.lt_succ_self vs.length) _).hasDerivAt.congr_deriv (by rw [iteratedDeriv_succ])
        have hfd := (((hd_u.comp q.2 ((hasDerivAt_id' q.2).mul_const θ)).comp_hasFDerivAt q
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul ((vs.map Prod.snd).prod * θ ^ vs.length)).fderiv
        change fderiv ℝ (fun q' : Plane => (vs.map Prod.snd).prod * θ ^ vs.length *
          iteratedDeriv vs.length (fun x => -(1 - sb.clW x)) (q'.2 * θ)) q v = _
        have hfd' : fderiv ℝ (fun q' : Plane => (vs.map Prod.snd).prod * θ ^ vs.length *
            iteratedDeriv vs.length (fun x => -(1 - sb.clW x)) (q'.2 * θ)) q = _ := hfd
        rw [hfd']
        simp only [smul_apply, ContinuousLinearMap.coe_snd',
          smul_eq_mul, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        ring
    rw [show (fun q => f1 (q, Y)) = fun q' : Plane => -(1 - sb.clW (q'.2 * θ)) from rfl,
      hsnd us p, abs_mul, abs_mul, abs_pow]
    have hsnd_le : |(us.map Prod.snd).prod| ≤ prodNorm us := by
      clear hus
      induction us with
      | nil => simp [prodNorm]
      | cons v vs ih =>
        rw [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
        exact mul_le_mul (by simp [Prod.norm_def, Real.norm_eq_abs]) ih (abs_nonneg _) (norm_nonneg _)
    have hθ_le : |θ| ^ us.length ≤ (1 + |θ|) ^ 5 :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith only [] : |θ| ≤ 1 + |θ|) _).trans
        (pow_le_pow_right₀ (by linarith only [abs_nonneg θ]) hus)
    have hd_bd : |iteratedDeriv us.length (fun u => -(1 - sb.clW u)) (p.2 * θ)| ≤ 2 * sb.M_cl := by
      match hlen : us.length with
      | 0 =>
        rw [iteratedDeriv_zero]
        have := abs_le.mp (sb.clW_bound (p.2 * θ))
        exact abs_le.mpr ⟨by linarith only [this.1, sb.hM_cl], by linarith only [this.2, sb.hM_cl]⟩
      | k + 1 =>
        have heq' : (fun u : ℝ => -(1 - sb.clW u)) = sb.clW + fun _ => (-1 : ℝ) := by funext u; simp; ring
        have hcw_cd : ContDiffAt ℝ (k + 1 : ℕ) sb.clW (p.2 * θ) := sb.clW_smooth.contDiffAt.of_le (by simp)
        rw [heq', iteratedDeriv_add hcw_cd contDiffAt_const, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero k), add_zero]
        exact (sb.clW_deriv_bound (k + 1) (by omega) _).trans (by linarith only [sb.hM_cl])
    exact (mul_le_mul (mul_le_mul hsnd_le hθ_le (by positivity) (prodNorm_nonneg us)) hd_bd (abs_nonneg _)
      (mul_nonneg (prodNorm_nonneg us) (pow_nonneg (by linarith only [abs_nonneg θ]) 5))).trans_eq (by ring)
  have hpull_eq : (fun q => iteratedDeriv β (fun z => f1 (q, z) * f2 (q, z) + f3 (q, z)) Y) =ᶠ[𝓝 p]
      fun q => f1 (q, Y) * evalPartial f2 [] β q Y + evalPartial f3 [] β q Y := by
    have hnb := (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hsm_f2.eventually.and hsm_f3.eventually)
    exact hnb.mono fun q ⟨h2', h3'⟩ => by
      have hf2c : ContDiffAt ℝ β (fun z => f2 (q, z)) Y := (h2'.self.comp Y (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
      have hf3c : ContDiffAt ℝ β (fun z => f3 (q, z)) Y := (h3'.self.comp Y (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
      have hconst : (fun z => f1 (q, z) * f2 (q, z)) = fun z => (-(1 - sb.clW (q.2 * θ))) * f2 (q, z) := rfl
      show iteratedDeriv β ((fun z => (-(1 - sb.clW (q.2 * θ))) * f2 (q, z)) + (fun z => f3 (q, z))) Y = _
      rw [iteratedDeriv_add (contDiffAt_const.mul hf2c) hf3c, iteratedDeriv_const_mul _ hf2c]
      rfl
  have hsm_f1p : SmoothAt (fun q : Plane => f1 (q, Y)) p :=
    hsm_f1.comp (g := f1) (f := fun q : Plane => (q, Y)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))
  have hsm_f2p : SmoothAt (fun q : Plane => evalPartial f2 [] β q Y) p :=
    (evalPartial_smooth (α := []) (β := β) hsm_f2).comp (g := fun qz : Plane × ℝ => evalPartial f2 [] β qz.1 qz.2)
      (f := fun q : Plane => (q, Y)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))
  have hsm_f3p : SmoothAt (fun q : Plane => evalPartial f3 [] β q Y) p :=
    (evalPartial_smooth (α := []) (β := β) hsm_f3).comp (g := fun qz : Plane × ℝ => evalPartial f3 [] β qz.1 qz.2)
      (f := fun q : Plane => (q, Y)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))
  unfold evalPartial
  rw [(dirDeriv_congr hpull_eq).eq_of_nhds,
    dirDeriv_add (hsm_f1p.mul hsm_f2p) hsm_f3p]
  have hMcl_nn : 0 ≤ sb.M_cl := by linarith only [sb.hM_cl]
  have hb_f12 : |dirDeriv α (fun q => f1 (q, Y) * evalPartial f2 [] β q Y) p| ≤
      32 * (2 * sb.M_cl * (1 + |θ|) ^ 5) * ((16 * C_R) ^ 5 * M1) * prodNorm α := by
    have hm := dirDeriv_mul_bound (vs := α) hsm_f1p hsm_f2p
      (A := 2 * sb.M_cl * (1 + |θ|) ^ 5) (B := (16 * C_R) ^ 5 * M1)
      (by positivity) (by positivity)
      (fun ws hws => hf1_bd ws (by omega))
      (fun ws hws => by
        rw [show dirDeriv ws (fun q => evalPartial f2 [] β q Y) p = evalPartial f2 ws β p Y by
          simp [evalPartial, dirDeriv]]
        exact hcomp_bd H1 M1 hM1 hH1_on hH1_bd a p Y hY ws β (by omega))
    have h2a : (2 : ℝ) ^ α.length ≤ 32 := (pow_le_pow_right₀ (by norm_num) (by omega : α.length ≤ 5)).trans_eq (by norm_num)
    refine hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2a (by positivity)) (by positivity)) (prodNorm_nonneg α))
  have hb_f3 : |dirDeriv α (fun q => evalPartial f3 [] β q Y) p| ≤ (16 * C_R) ^ 5 * M2 * prodNorm α := by
    rw [show dirDeriv α (fun q => evalPartial f3 [] β q Y) p = evalPartial f3 α β p Y by
      simp [evalPartial, dirDeriv]]
    exact hcomp_bd H2 M2 hM2 hH2_on hH2_bd a p Y hY α β h5
  have h1θ : 1 ≤ (1 + |θ|) ^ 5 := one_le_pow₀ (by linarith only [abs_nonneg θ])
  have hMF_lb : 32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * (M1 + M2) + (16 * C_R) ^ 5 * M2 ≤ M_F := le_max_left _ _
  refine (abs_add_le _ _).trans ?_
  have hb1 : |dirDeriv α (fun q => f1 (q, Y) * evalPartial f2 [] β q Y) p| ≤
      32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * (M1 + M2) * (1 + |θ|) ^ 5 * prodNorm α := by
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [show 0 ≤ 32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * M2 by positivity] :
        32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * M1 ≤ 32 * (2 * sb.M_cl) * (16 * C_R) ^ 5 * (M1 + M2))
      (by linarith only [h1θ] : 0 ≤ (1 + |θ|) ^ 5)) (prodNorm_nonneg α)
    exact hb_f12.trans (by linarith only [hstep])
  have hb2 := hb_f3.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ (16 * C_R) ^ 5 * M2) h1θ) (prodNorm_nonneg α))
  have htot := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hMF_lb (by linarith only [h1θ] : 0 ≤ (1 + |θ|) ^ 5)) (prodNorm_nonneg α)
  linarith only [hb1, hb2, htot]

/-! #### Global Regime B solution `Y_ind` and kernel `K_ind` -/

private theorem exists_Y_ind_global (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) :
    ∃ path : ℝ → ℝ, path 0 = 0 ∧
      (∀ θ, HasDerivAt path (sb.F_cl a ((p, θ), path θ)) θ) ∧
      (∀ θ ≥ 0, path θ ∈ Icc (-3 : ℝ) 0) ∧
      (∀ θ ≤ 0, path θ ∈ Icc (0 : ℝ) 3) := by
  have hsm := sb.F_cl_smooth shape control a
  have huniq_fwd (T : ℝ) (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
      (hreg : BoxRegular F 0 T (-3) 0) {f g : ℝ → ℝ}
      (hf0 : f 0 = 0) (hg0 : g 0 = 0)
      (hfd : ∀ t ∈ Icc 0 T, HasDerivAt f (F t (f t)) t)
      (hgd : ∀ t ∈ Icc 0 T, HasDerivAt g (F t (g t)) t)
      (hfb : MapsTo f (Icc 0 T) (Icc (-3) 0)) (hgb : MapsTo g (Icc 0 T) (Icc (-3) 0)) :
      ∀ t ∈ Icc 0 T, f t = g t := fun t ht => le_antisymm
    (hreg.compare hT hfd hgd (by linarith only [hf0, hg0]) hfb hgb (fun _ _ => le_rfl) (fun _ _ => le_rfl) t ht)
    (hreg.compare hT hgd hfd (by linarith only [hf0, hg0]) hgb hfb (fun _ _ => le_rfl) (fun _ _ => le_rfl) t ht)
  have hex_pos (T : ℝ) (hT : 0 ≤ T) :
      ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ t ∈ Icc 0 T, HasDerivAt f (sb.F_cl a ((p, t), f t)) t) ∧
        (∀ t ∈ Icc 0 T, f t ∈ Icc (-3 : ℝ) 0) := by
    have hreg : BoxRegular (fun t y => sb.F_cl a ((p, t), y)) 0 T (-3) 0 :=
      ((hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp)).contDiffOn
    exact hreg.trapped_solution hT (by norm_num)
      (fun t _ => hasDerivAt_const t (-3)) (fun t _ => hasDerivAt_const t 0)
      ⟨by norm_num, le_rfl⟩ (fun _ _ => ⟨le_rfl, by norm_num⟩) (fun _ _ => ⟨by norm_num, le_rfl⟩)
      (fun t _ => (sb.F_cl_barriers a p t).2.1.le)
      (fun t _ => by linarith only [(sb.F_cl_barriers a p t).2.2 0 ⟨by norm_num, by norm_num⟩])
  have hex_neg (T : ℝ) (hT : 0 ≤ T) :
      ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ t ∈ Icc 0 T, HasDerivAt g (sb.F_cl a ((p, -t), -g t)) t) ∧
        (∀ t ∈ Icc 0 T, g t ∈ Icc (-3 : ℝ) 0) := by
    have hreg : BoxRegular (fun t y => sb.F_cl a ((p, -t), -y)) 0 T (-3) 0 :=
      ((hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp)).contDiffOn
    exact hreg.trapped_solution hT (by norm_num)
      (fun t _ => hasDerivAt_const t (-3)) (fun t _ => hasDerivAt_const t 0)
      ⟨by norm_num, le_rfl⟩ (fun _ _ => ⟨le_rfl, by norm_num⟩) (fun _ _ => ⟨by norm_num, le_rfl⟩)
      (fun t _ => by simpa only [neg_neg] using (sb.F_cl_barriers a p (-t)).1.le)
      (fun t _ => by rw [neg_zero]; linarith only [(sb.F_cl_barriers a p (-t)).2.2 0 ⟨by norm_num, by norm_num⟩])
  choose f hf0 hfd hfb using fun n : ℕ => hex_pos (n : ℝ) (Nat.cast_nonneg n)
  choose g hg0 hgd hgb using fun n : ℕ => hex_neg (n : ℝ) (Nat.cast_nonneg n)
  have hf_ag (n m : ℕ) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 (n : ℝ)) : f n t = f m t := by
    have hreg : BoxRegular (fun x y => sb.F_cl a ((p, x), y)) 0 (n : ℝ) (-3) 0 :=
      ((hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp)).contDiffOn
    exact huniq_fwd n (Nat.cast_nonneg n) hreg
      (hf0 n) (hf0 m) (hfd n) (fun x hx => hfd m x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩)
      (hfb n) (fun x hx => hfb m x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩) t ht
  have hg_ag (n m : ℕ) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 (n : ℝ)) : g n t = g m t := by
    have hreg : BoxRegular (fun x y => sb.F_cl a ((p, -x), -y)) 0 (n : ℝ) (-3) 0 :=
      ((hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp)).contDiffOn
    exact huniq_fwd n (Nat.cast_nonneg n) hreg
      (hg0 n) (hg0 m) (hgd n) (fun x hx => hgd m x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩)
      (hgb n) (fun x hx => hgb m x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩) t ht
  let path : ℝ → ℝ := fun θ => if 0 ≤ θ then f (Nat.ceil θ + 1) θ else -g (Nat.ceil (-θ) + 1) (-θ)
  have hpath_pos (N : ℕ) (θ : ℝ) (hθ : θ ∈ Icc 0 (N : ℝ)) : path θ = f N θ := by
    simp only [path, hθ.1, ↓reduceIte]
    by_cases hle : Nat.ceil θ + 1 ≤ N
    · exact hf_ag _ N hle θ ⟨hθ.1, by have := Nat.le_ceil θ; push_cast; linarith only [this]⟩
    · exact (hf_ag N _ (by omega) θ hθ).symm
  have hpath_neg (N : ℕ) (θ : ℝ) (hθ : θ ∈ Icc (-(N : ℝ)) 0) : path θ = -g N (-θ) := by
    by_cases hz : θ = 0
    · subst hz; simp [path, hf0 1, hg0 N]
    · have hlt : ¬(0 ≤ θ) := not_le_of_gt (lt_of_le_of_ne hθ.2 hz)
      simp only [path, hlt, ↓reduceIte]; congr 1
      by_cases hle : Nat.ceil (-θ) + 1 ≤ N
      · exact hg_ag _ N hle (-θ) ⟨by linarith only [hθ.2], by have := Nat.le_ceil (-θ); push_cast; linarith only [this]⟩
      · exact (hg_ag N _ (by omega) (-θ) ⟨by linarith only [hθ.2], by linarith only [hθ.1]⟩).symm
  refine ⟨path, by rw [hpath_pos 0 0 ⟨le_rfl, by simp⟩]; exact hf0 0, ?_, ?_, ?_⟩
  · intro θ
    rcases lt_trichotomy θ 0 with hneg | rfl | hpos
    · let N := Nat.ceil (-θ) + 2
      have hlo : -(N : ℝ) < θ := by have := Nat.le_ceil (-θ); dsimp only [N]; push_cast; linarith only [this]
      have hd : HasDerivAt (fun t => -g N (-t)) (sb.F_cl a ((p, θ), -g N (-θ))) θ := by
        have h1 := ((hgd N (-θ) ⟨by linarith only [hneg], by linarith only [hlo]⟩).comp θ (hasDerivAt_id' θ).neg).neg
        exact h1.congr_deriv (by simp)
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by rw [hpath_neg N θ ⟨hlo.le, hneg.le⟩])
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hneg⟩] with t ht
      exact hpath_neg N t ⟨ht.1.le, ht.2.le⟩
    · have hpos_d : HasDerivWithinAt path (sb.F_cl a ((p, 0), path 0)) (Ici 0) 0 := by
        have hd := (hfd 1 0 ⟨le_rfl, by norm_num⟩).hasDerivWithinAt (s := Ici 0)
        refine (hd.congr_of_eventuallyEq ?_ (hpath_pos 1 0 ⟨le_rfl, by norm_num⟩)).congr_deriv
          (by rw [hpath_pos 1 0 ⟨le_rfl, by norm_num⟩])
        filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with t ht
        exact hpath_pos 1 t (by simpa using ht)
      have hneg_d : HasDerivWithinAt path (sb.F_cl a ((p, 0), path 0)) (Iic 0) 0 := by
        have hg0' : HasDerivAt (g 1) (sb.F_cl a ((p, -(0 : ℝ)), -g 1 (-(0 : ℝ)))) (-(0 : ℝ)) := by
          simpa only [neg_zero] using hgd 1 0 ⟨le_rfl, by norm_num⟩
        have hd := ((hg0'.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).neg.congr_deriv
          (show -(sb.F_cl a ((p, -(0 : ℝ)), -g 1 (-(0 : ℝ))) * (-1)) = sb.F_cl a ((p, 0), -g 1 0) by simp)).hasDerivWithinAt (s := Iic 0)
        refine (hd.congr_of_eventuallyEq ?_ (hpath_neg 1 0 ⟨by norm_num, le_rfl⟩)).congr_deriv
          (by rw [hpath_neg 1 0 ⟨by norm_num, le_rfl⟩, neg_zero])
        filter_upwards [Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0)] with t ht
        exact hpath_neg 1 t (by simpa using ht)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hneg_d.union hpos_d
    · let N := Nat.ceil θ + 2
      have hhi : θ < (N : ℝ) := by have := Nat.le_ceil θ; dsimp only [N]; push_cast; linarith only [this]
      have hd := hfd N θ ⟨hpos.le, hhi.le⟩
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by rw [hpath_pos N θ ⟨hpos.le, hhi.le⟩])
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hpos, hhi⟩] with t ht
      exact hpath_pos N t ⟨ht.1.le, ht.2.le⟩
  · intro θ hθ
    rw [hpath_pos (Nat.ceil θ + 1) θ ⟨hθ, by have := Nat.le_ceil θ; push_cast; linarith only [this]⟩]
    exact hfb _ θ ⟨hθ, by have := Nat.le_ceil θ; push_cast; linarith only [this]⟩
  · intro θ hθ
    rw [hpath_neg (Nat.ceil (-θ) + 1) θ ⟨by have := Nat.le_ceil (-θ); push_cast; linarith only [this], hθ⟩]
    have hm := hgb (Nat.ceil (-θ) + 1) (-θ) ⟨by linarith only [hθ], by have := Nat.le_ceil (-θ); push_cast; linarith only [this]⟩
    exact ⟨by linarith only [hm.2], by linarith only [hm.1]⟩

/-- Global Regime B solution `Y_ind a (p, θ)` through `Y_ind a (p, 0) = 0`. -/
def Y_ind (a : ℝ) (pθ : Plane × ℝ) : ℝ :=
  if h : ∃ path : ℝ → ℝ, path 0 = 0 ∧
      (∀ θ, HasDerivAt path (sb.F_cl a ((pθ.1, θ), path θ)) θ) ∧
      (∀ θ ≥ 0, path θ ∈ Icc (-3 : ℝ) 0) ∧
      (∀ θ ≤ 0, path θ ∈ Icc (0 : ℝ) 3)
  then h.choose pθ.2
  else 0

theorem Y_ind_spec (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) :
    sb.Y_ind a (p, 0) = 0 ∧
    (∀ θ, HasDerivAt (fun t => sb.Y_ind a (p, t)) (sb.F_cl a ((p, θ), sb.Y_ind a (p, θ))) θ) ∧
    (∀ θ ≥ 0, sb.Y_ind a (p, θ) ∈ Icc (-3 : ℝ) 0) ∧
    (∀ θ ≤ 0, sb.Y_ind a (p, θ) ∈ Icc (0 : ℝ) 3) := by
  have h := sb.exists_Y_ind_global shape control a p
  have heq : (fun t => sb.Y_ind a (p, t)) = h.choose := by
    funext t; unfold Y_ind; rw [dite_eq_left h]
  have hspec := h.choose_spec
  refine ⟨by rw [congrFun heq 0]; exact hspec.1,
    fun θ => by rw [congrFun heq θ]; simpa only [heq] using hspec.2.1 θ,
    fun θ hθ => by rw [congrFun heq θ]; exact hspec.2.2.1 θ hθ,
    fun θ hθ => by rw [congrFun heq θ]; exact hspec.2.2.2 θ hθ⟩

theorem Y_ind_zero (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) : sb.Y_ind a (p, 0) = 0 := (sb.Y_ind_spec shape control a p).1

theorem Y_ind_ode (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) :
    HasDerivAt (fun t => sb.Y_ind a (p, t)) (sb.F_cl a ((p, θ), sb.Y_ind a (p, θ))) θ :=
  (sb.Y_ind_spec shape control a p).2.1 θ

theorem Y_ind_range_nonneg (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) {θ : ℝ} (hθ : 0 ≤ θ) : sb.Y_ind a (p, θ) ∈ Icc (-3 : ℝ) 0 :=
  (sb.Y_ind_spec shape control a p).2.2.1 θ hθ

theorem Y_ind_range_nonpos (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) {θ : ℝ} (hθ : θ ≤ 0) : sb.Y_ind a (p, θ) ∈ Icc (0 : ℝ) 3 :=
  (sb.Y_ind_spec shape control a p).2.2.2 θ hθ

theorem Y_ind_abs_le (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) : |sb.Y_ind a (p, θ)| ≤ 3 := by
  by_cases h : 0 ≤ θ
  · have hm := sb.Y_ind_range_nonneg shape control a p h; exact abs_le.mpr ⟨hm.1, by linarith only [hm.2]⟩
  · have hm := sb.Y_ind_range_nonpos shape control a p (le_of_not_ge h); exact abs_le.mpr ⟨by linarith only [hm.1], hm.2⟩

theorem Y_ind_escape_pos (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) {θ : ℝ} (hθ : 3 ≤ θ) : sb.Y_ind a (p, θ) ∈ Icc (-3 : ℝ) (-1 / 2) := by
  have hsm := sb.F_cl_smooth shape control a
  have hlo : -3 ≤ sb.Y_ind a (p, θ) := (sb.Y_ind_range_nonneg shape control a p (by linarith only [hθ])).1
  refine ⟨hlo, ?_⟩
  let u : ℝ → ℝ := fun t => -(2 / 9) * t
  have hreg1 : BoxRegular (fun t y => sb.F_cl a ((p, t), y)) 0 (9 / 4) (-3) 0 :=
    (hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp) |>.contDiffOn
  have hle_bar : sb.Y_ind a (p, 9 / 4) ≤ -1 / 2 := by
    have hcmp := hreg1.compare (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (fun t _ => sb.Y_ind_ode shape control a p t)
      (fun t _ => ((hasDerivAt_id' t).const_mul (-(2 / 9 : ℝ))).congr_deriv (by ring))
      (by simp [sb.Y_ind_zero shape control a p])
      (fun t ht => sb.Y_ind_range_nonneg shape control a p ht.1)
      (fun t ht => ⟨by dsimp [u]; linarith only [ht.2], by dsimp [u]; linarith only [ht.1]⟩)
      (fun _ _ => le_rfl)
      (fun t ht => (sb.F_cl_barriers a p t).2.2 (u t) ⟨by dsimp [u]; linarith only [ht.2], by dsimp [u]; linarith only [ht.1]⟩)
      (9 / 4) ⟨by norm_num, le_rfl⟩
    linarith only [hcmp]
  have hreg2 : BoxRegular (fun t y => sb.F_cl a ((p, t), y)) (9 / 4) θ (-3) 0 :=
    (hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp) |>.contDiffOn
  exact hreg2.compare (by linarith only [hθ])
    (fun t _ => sb.Y_ind_ode shape control a p t)
    (fun t _ => hasDerivAt_const t (-1 / 2))
    hle_bar
    (fun t ht => sb.Y_ind_range_nonneg shape control a p (by linarith only [ht.1]))
    (fun _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ => le_rfl)
    (fun t _ => by linarith only [(sb.F_cl_barriers a p t).2.2 (-1 / 2) ⟨le_rfl, by norm_num⟩])
    θ ⟨by linarith only [hθ], le_rfl⟩

theorem Y_ind_escape_neg (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) {θ : ℝ} (hθ : θ ≤ -3) : sb.Y_ind a (p, θ) ∈ Icc (1 / 2 : ℝ) 3 := by
  have hsm := sb.F_cl_smooth shape control a
  have hhi : sb.Y_ind a (p, θ) ≤ 3 := (sb.Y_ind_range_nonpos shape control a p (by linarith only [hθ])).2
  refine ⟨?_, hhi⟩
  let Z : ℝ → ℝ := fun t => -sb.Y_ind a (p, -t)
  have hZ_ode (t : ℝ) : HasDerivAt Z (sb.F_cl a ((p, -t), -Z t)) t := by
    have h1 := ((sb.Y_ind_ode shape control a p (-t)).comp t (hasDerivAt_id' t).neg).neg
    exact h1.congr_deriv (by simp [Z])
  have hZ_mem (t : ℝ) (ht : 0 ≤ t) : Z t ∈ Icc (-3 : ℝ) 0 := by
    have hm := sb.Y_ind_range_nonpos shape control a p (show -t ≤ 0 by linarith only [ht])
    exact ⟨by dsimp [Z]; linarith only [hm.2], by dsimp [Z]; linarith only [hm.1]⟩
  let u : ℝ → ℝ := fun t => -(2 / 9) * t
  have hreg1 : BoxRegular (fun t y => sb.F_cl a ((p, -t), -y)) 0 (9 / 4) (-3) 0 :=
    (hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp) |>.contDiffOn
  have hle_bar : Z (9 / 4) ≤ -1 / 2 := by
    have hcmp := hreg1.compare (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (fun t _ => hZ_ode t)
      (fun t _ => ((hasDerivAt_id' t).const_mul (-(2 / 9 : ℝ))).congr_deriv (by ring))
      (by simp [Z, sb.Y_ind_zero shape control a p])
      (fun t ht => hZ_mem t ht.1)
      (fun t ht => ⟨by dsimp [u]; linarith only [ht.2], by dsimp [u]; linarith only [ht.1]⟩)
      (fun _ _ => le_rfl)
      (fun t ht => (sb.F_cl_barriers a p (-t)).2.2 (-u t) ⟨by dsimp [u]; linarith only [ht.1], by dsimp [u]; linarith only [ht.2]⟩)
      (9 / 4) ⟨by norm_num, le_rfl⟩
    linarith only [hcmp]
  have hreg2 : BoxRegular (fun t y => sb.F_cl a ((p, -t), -y)) (9 / 4) (-θ) (-3) 0 :=
    (hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp) |>.contDiffOn
  have hZ_end := hreg2.compare (by linarith only [hθ])
    (fun t _ => hZ_ode t) (fun t _ => hasDerivAt_const t (-1 / 2)) hle_bar
    (fun t ht => hZ_mem t (by linarith only [ht.1]))
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => le_rfl)
    (fun t _ => by linarith only [(sb.F_cl_barriers a p (-t)).2.2 (1 / 2) ⟨by norm_num, le_rfl⟩])
    (-θ) ⟨by linarith only [hθ], le_rfl⟩
  dsimp only [Z] at hZ_end; rw [neg_neg] at hZ_end; linarith only [hZ_end]

theorem Y_ind_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) : SmoothAt (sb.Y_ind a) (p, θ) := by
  let T : ℝ := |θ| + 2
  have hθ_o : θ ∈ Ioo (-T) T := ⟨by dsimp [T]; linarith only [neg_le_abs θ], by dsimp [T]; linarith only [le_abs_self θ]⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by dsimp [T]; linarith only [abs_nonneg θ], by dsimp [T]; linarith only [abs_nonneg θ]⟩
  obtain ⟨u, hu_eq, hu_sm⟩ := smooth_scalar_ode_read
    (tube := (univ : Set ScalarRead.Variable))
    (rate := fun x : ScalarRead.Variable => sb.F_cl a ((x.1, x.2.1), x.2.2))
    (params := id) (paths := fun q t => sb.Y_ind a (q, t))
    (base := p) (start := -T) (stop := T) (pivot := 0)
    isOpen_univ
    ((sb.F_cl_smooth shape control a).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)).contDiffOn h0_mem
    (.of_forall fun q => ⟨contDiffAt_id, by
        have : (fun input => sb.Y_ind a (input, 0)) = fun _ => 0 := funext fun r => sb.Y_ind_zero shape control a r
        rw [this]; exact contDiffAt_const,
      fun t _ => ⟨mem_univ _, sb.Y_ind_ode shape control a q t⟩⟩)
  have hnear : u =ᶠ[𝓝 (p, θ)] sb.Y_ind a := by
    filter_upwards [continuousAt_fst.tendsto.eventually hu_eq,
      continuousAt_snd.tendsto.eventually (isOpen_Ioo.mem_nhds hθ_o)] with qt hqt htm
    exact (hqt qt.2 (Ioo_subset_Icc_self htm)).1
  exact (hu_sm θ (Ioo_subset_Icc_self hθ_o)).congr hnear

/-- Normalized Regime B variational kernel `K_ind a (p, θ)`. -/
def K_ind (a : ℝ) (pθ : Plane × ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..pθ.2, deriv (fun y => sb.F_cl a ((pθ.1, u), y)) (sb.Y_ind a (pθ.1, u))) /
    (sb.clA a - slow fold)

theorem K_ind_pos (a : ℝ) (pθ : Plane × ℝ) : 0 < sb.K_ind a pθ := by
  have hd := sb.speed_band 0 (sb.clA a) (by simp [sb.r_0_pos.le]) (sb.clA_bound a)
  rw [add_zero] at hd
  exact div_pos (Real.exp_pos _) (by linarith only [hd.1])

theorem K_ind_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) : SmoothAt (sb.K_ind a) (p, θ) := by
  have hF_sm := sb.F_cl_smooth shape control a
  let g : Plane × ℝ → ℝ := fun qu => deriv (fun y => sb.F_cl a ((qu.1, qu.2), y)) (sb.Y_ind a qu)
  have hg_sm (q : Plane) (u : ℝ) : SmoothAt g (q, u) := by
    have hp : SmoothAt (fun xy : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (xy.1, y)) xy.2)
        ((q, u), sb.Y_ind a (q, u)) := .of_forall fun _ => partial_smooth (func := fun a' y => sb.F_cl a (a', y)) hF_sm.contDiffAt
    exact hp.comp (f := fun qu : Plane × ℝ => (qu, sb.Y_ind a qu))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (sb.Y_ind_smooth shape control a q u))
  have hsub (q : Plane) (t : ℝ) : (∫ u in (0 : ℝ)..t, g (q, u)) = ∫ v in (0 : ℝ)..1, t * g (q, t * v) := by
    by_cases ht : t = 0
    · subst ht; simp
    · have hcomp := intervalIntegral.integral_comp_mul_left (fun u => g (q, u)) ht (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hint_sm : SmoothAt (fun pθ : Plane × ℝ => ∫ u in (0 : ℝ)..pθ.2, g (pθ.1, u)) (p, θ) := by
    have hrew : (fun pθ : Plane × ℝ => ∫ u in (0 : ℝ)..pθ.2, g (pθ.1, u)) =
        fun pθ : Plane × ℝ => ∫ v in (0 : ℝ)..1, pθ.2 * g (pθ.1, pθ.2 * v) :=
      funext fun pθ => hsub pθ.1 pθ.2
    rw [hrew]
    refine integral_smooth (f := fun data : (Plane × ℝ) × ℝ => data.1.2 * g (data.1.1, data.1.2 * data.2)) ?_
    intro v _
    exact (SmoothAt.of_contDiff contDiff_fst.snd).mul
      ((hg_sm p (θ * v)).comp (g := g) (f := fun data : (Plane × ℝ) × ℝ => (data.1.1, data.1.2 * data.2))
        (SmoothAt.of_contDiff (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))))
  exact (((SmoothAt.of_contDiff Real.contDiff_exp).comp hint_sm).mul
    (SmoothAt.const (sb.clA a - slow fold)⁻¹ (p, θ))).congr
    (.of_forall fun q => by dsimp only [K_ind, g]; rw [div_eq_mul_inv])

/-! #### Regime B higher derivative bounds, matching, symmetry, and endpoints -/

/-- Polynomial degree growth of `contractConst (m * T ^ 5) (i₀ * T ^ P) k` in `T`. -/
def contractDeg (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (contractDeg P k) (max P (5 + (k + 1) * contractDeg P k))

theorem contractConst_poly_le {m i₀ T : ℝ} {P : ℕ} (hm : 0 ≤ m) (hi₀ : 0 ≤ i₀) (hT : 1 ≤ T) :
    ∀ k : ℕ, contractConst (m * T ^ 5) (i₀ * T ^ P) k ≤ contractConst m i₀ k * T ^ contractDeg P k := by
  intro k
  induction k with
  | zero => simp [contractConst]
  | succ k ih =>
    set dk := contractDeg P k
    set D := contractDeg P (k + 1)
    have hdk_le : dk ≤ D := le_max_left _ _
    have hP_le : P ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have h5_le : 5 + (k + 1) * dk ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have hC_nn : 0 ≤ contractConst m i₀ k := contractConst_nonneg k
    have hC1_nn : 0 ≤ contractConst m i₀ (k + 1) := contractConst_nonneg (k + 1)
    have hTdk_ge1 : 1 ≤ T ^ dk := one_le_pow₀ hT
    refine max_le ?_ ?_
    · calc contractConst (m * T ^ 5) (i₀ * T ^ P) k
          ≤ contractConst m i₀ k * T ^ dk := ih
        _ ≤ contractConst m i₀ (k + 1) * T ^ D :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hT hdk_le) (by positivity) hC1_nn
    · have hbase : 1 + contractConst (m * T ^ 5) (i₀ * T ^ P) k ≤ (1 + contractConst m i₀ k) * T ^ dk := by
        linarith only [ih, hTdk_ge1]
      have hpow : (1 + contractConst (m * T ^ 5) (i₀ * T ^ P) k) ^ (k + 1) ≤
          (1 + contractConst m i₀ k) ^ (k + 1) * T ^ ((k + 1) * dk) := by
        calc _ ≤ ((1 + contractConst m i₀ k) * T ^ dk) ^ (k + 1) :=
              pow_le_pow_left₀ (by linarith [contractConst_nonneg (M := m * T ^ 5) (I₀ := i₀ * T ^ P) k]) hbase _
          _ = (1 + contractConst m i₀ k) ^ (k + 1) * T ^ ((k + 1) * dk) := by
              rw [mul_pow, ← pow_mul, mul_comm dk (k + 1)]
      have ht1 : i₀ * T ^ P ≤ i₀ * T ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hP_le) hi₀
      have ht2 : (lowerCount (k + 1) : ℝ) * (m * T ^ 5) *
          (1 + contractConst (m * T ^ 5) (i₀ * T ^ P) k) ^ (k + 1) ≤
          (lowerCount (k + 1) : ℝ) * m * (1 + contractConst m i₀ k) ^ (k + 1) * T ^ D := by
        calc _ ≤ (lowerCount (k + 1) : ℝ) * (m * T ^ 5) *
              ((1 + contractConst m i₀ k) ^ (k + 1) * T ^ ((k + 1) * dk)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (lowerCount (k + 1) : ℝ) * m * (1 + contractConst m i₀ k) ^ (k + 1) *
              T ^ (5 + (k + 1) * dk) := by rw [pow_add]; ring
          _ ≤ (lowerCount (k + 1) : ℝ) * m * (1 + contractConst m i₀ k) ^ (k + 1) * T ^ D :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h5_le) (by positivity)
      calc i₀ * T ^ P + (lowerCount (k + 1) : ℝ) * (m * T ^ 5) *
              (1 + contractConst (m * T ^ 5) (i₀ * T ^ P) k) ^ (k + 1)
          ≤ (i₀ + (lowerCount (k + 1) : ℝ) * m * (1 + contractConst m i₀ k) ^ (k + 1)) * T ^ D := by
              linarith only [ht1, ht2]
        _ ≤ contractConst m i₀ (k + 1) * T ^ D :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem evalPartial_comp_sign_last {f : Plane × ℝ → ℝ} {p : Plane} {w σ : ℝ}
    (_hσ : σ = 1 ∨ σ = -1) (hf : ContDiff ℝ ∞ f) (α : List Plane) (β : ℕ) :
    evalPartial (fun qz : Plane × ℝ => f (qz.1, σ * qz.2)) α β p w =
      σ ^ β * evalPartial f α β p (σ * w) := by
  have hsc : ∀ (k : ℕ) (g : ℝ → ℝ) (z : ℝ), ContDiff ℝ ∞ g →
      iteratedDeriv k (fun t => g (σ * t)) z = σ ^ k * iteratedDeriv k g (σ * z) := by
    intro k; induction k with
    | zero => intro g z _; simp
    | succ k ihk =>
      intro g z hg
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun t => g (σ * t)) =
          fun t => σ ^ k * iteratedDeriv k g (σ * t) from funext fun t => ihk g t hg]
      have hg_d : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (σ * z)) (σ * z) :=
        (((hg.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv _
          (by exact_mod_cast Nat.lt_succ_self k) (σ * z)).hasDerivAt).congr_deriv (by rw [iteratedDeriv_succ])
      have hd : HasDerivAt (fun t => σ ^ k * iteratedDeriv k g (σ * t))
          (σ ^ k * (iteratedDeriv (k + 1) g (σ * z) * σ)) z :=
        (hg_d.comp z (by simpa only [mul_one] using (hasDerivAt_id' z).const_mul σ)).const_mul (σ ^ k)
      rw [hd.deriv, pow_succ]; ring
  have hloc : (fun q => iteratedDeriv β (fun z => f (q, σ * z)) w) = fun q =>
      σ ^ β * evalPartial f [] β q (σ * w) := funext fun q => by
    simpa [evalPartial, dirDeriv] using hsc β (fun z => f (q, z)) w (hf.comp (contDiff_const.prodMk contDiff_id))
  unfold evalPartial
  rw [hloc, dirDeriv_const_mul (σ ^ β) ((evalPartial_smooth (α := []) (β := β)
    (SmoothAt.of_contDiff hf)).comp
    (g := fun qz : Plane × ℝ => evalPartial f [] β qz.1 qz.2)
    (f := fun q : Plane => (q, σ * w)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const)))]
  rfl

private theorem Y_ind_deriv_bounds_sign (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (M_F : ℝ) (hMF : 1 ≤ M_F)
    (hF_bd : ∀ a p θ Y, |Y| ≤ 3 → ∀ α β, 1 ≤ α.length + β → α.length + β ≤ 5 →
      |evalPartial (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, θ), qz.2)) α β p Y| ≤
        M_F * (1 + |θ|) ^ 5 * prodNorm α)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ C_Y ≥ 1, ∃ N_Y : ℕ, ∀ a p t, 0 ≤ t → ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 4 →
      |dirDeriv vs (fun q => σ * sb.Y_ind a (q, σ * t)) p| ≤ C_Y * (1 + t) ^ N_Y * prodNorm vs := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let M_0 : ℝ := M_F * 4 ^ 5
  let B_0 : ℝ := Real.exp (3 * M_0)
  let C_0 : ℝ := polyBoundConst B_0 3 M_0 0 4
  let N_Y : ℕ := contractDeg 0 4
  let C_Y : ℝ := max (max C_0 (contractConst (8 * M_F) C_0 4)) 1
  have hM0_nn : 0 ≤ M_0 := by unfold M_0; linarith only [hMF]
  have hC0_nn : 0 ≤ C_0 := polyBoundConst_nonneg B_0 3 M_0 0 4
  have hB0_ge1 : 1 ≤ B_0 := Real.one_le_exp (by linarith only [hM0_nn])
  refine ⟨C_Y, le_max_right _ _, N_Y, fun a p t ht vs h1 h4 => ?_⟩
  let u : Plane × ℝ → ℝ := fun qτ => σ * sb.Y_ind a (qτ.1, σ * qτ.2)
  let G : (Plane × ℝ) × ℝ → ℝ := fun qτw => sb.F_cl a ((qτw.1.1, σ * qτw.1.2), σ * qτw.2)
  have hu_sm (τ : ℝ) : SmoothAt u (p, τ) :=
    (SmoothAt.const σ _).mul ((sb.Y_ind_smooth shape control a p (σ * τ)).comp
      (g := sb.Y_ind a) (f := fun qτ : Plane × ℝ => (qτ.1, σ * qτ.2))
      (SmoothAt.of_contDiff (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))))
  have hG_sm (τ : ℝ) : SmoothAt G ((p, τ), u (p, τ)) :=
    (SmoothAt.of_contDiff (sb.F_cl_smooth shape control a)).comp
      (g := sb.F_cl a) (f := fun qτw : (Plane × ℝ) × ℝ => ((qτw.1.1, σ * qτw.1.2), σ * qτw.2))
      (SmoothAt.of_contDiff ((contDiff_fst.fst.prodMk (contDiff_const.mul contDiff_fst.snd)).prodMk (contDiff_const.mul contDiff_snd)))
  have hu_ode (τ : ℝ) : ∀ᶠ q in 𝓝 p, HasDerivAt (fun r => u (q, r)) (G ((q, τ), u (q, τ))) τ :=
    .of_forall fun q => by
      have hd := (((sb.Y_ind_ode shape control a q (σ * τ)).comp τ
        (by simpa only [mul_one] using (hasDerivAt_id' τ).const_mul σ)).const_mul σ)
      refine hd.congr_deriv ?_
      dsimp only [G, u]
      have hss : σ * (σ * sb.Y_ind a (q, σ * τ)) = sb.Y_ind a (q, σ * τ) := by
        rw [← mul_assoc, hσ_sq, one_mul]
      rw [hss]
      calc σ * (sb.F_cl a ((q, σ * τ), sb.Y_ind a (q, σ * τ)) * σ)
          = (σ * σ) * sb.F_cl a ((q, σ * τ), sb.Y_ind a (q, σ * τ)) := by ring
        _ = sb.F_cl a ((q, σ * τ), sb.Y_ind a (q, σ * τ)) := by rw [hσ_sq, one_mul]
  have hu_abs (τ : ℝ) : |σ * u (p, τ)| ≤ 3 := by
    dsimp only [u]; rw [← mul_assoc, hσ_sq, one_mul]
    exact sb.Y_ind_abs_le shape control a p (σ * τ)
  have hG_ep (τ : ℝ) (α : List Plane) (β : ℕ) (ha1 : 1 ≤ α.length + β) (ha5 : α.length + β ≤ 5) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (u (p, τ))| ≤
        M_F * (1 + |τ|) ^ 5 * prodNorm α := by
    have hsmF : ContDiff ℝ ∞ (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, σ * τ), qz.2)) :=
      (sb.F_cl_smooth shape control a).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [evalPartial_comp_sign_last hσ hsmF α β, abs_mul, abs_pow, hσ_abs, one_pow, one_mul]
    simpa [abs_mul, hσ_abs] using hF_bd a p (σ * τ) (σ * u (p, τ)) (hu_abs τ) α β ha1 ha5
  have hG_deriv_w (τ : ℝ) : deriv (fun w => G ((p, τ), w)) (u (p, τ)) =
      σ * deriv (fun y => sb.F_cl a ((p, σ * τ), y)) (sb.Y_ind a (p, σ * τ)) := by
    have hF_d := ((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ (fun y => sb.F_cl a ((p, σ * τ), y))).differentiable (by simp) (σ * u (p, τ))
    have hd : HasDerivAt (fun w => sb.F_cl a ((p, σ * τ), σ * w))
        (deriv (fun y => sb.F_cl a ((p, σ * τ), y)) (σ * u (p, τ)) * σ) (u (p, τ)) :=
      hF_d.hasDerivAt.comp (u (p, τ)) (by simpa only [mul_one] using (hasDerivAt_id' (u (p, τ))).const_mul σ)
    have hrew : σ * u (p, τ) = sb.Y_ind a (p, σ * τ) := by dsimp only [u]; rw [← mul_assoc, hσ_sq, one_mul]
    rw [show (fun w => G ((p, τ), w)) = fun w => sb.F_cl a ((p, σ * τ), σ * w) from rfl,
      hd.deriv, hrew, mul_comm]
  have hF_d_cont : Continuous (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2) :=
    (contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := fun a' y => sb.F_cl a (a', y))
      (sb.F_cl_smooth shape control a).contDiffAt :
      ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2)).continuous
  have h_fwd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 3) :
      |dirDeriv vs (fun q => u (q, τ)) p| ≤ C_0 * prodNorm vs := by
    have hker (r1 : ℝ) (hr1 : r1 ∈ Icc (0 : ℝ) 3) (r2 : ℝ) (hr2 : r2 ∈ Icc r1 3) :
        Real.exp (∫ s' in r1..r2, deriv (fun w => G ((p, s'), w)) (u (p, s'))) ≤ B_0 := by
      refine Real.exp_le_exp.mpr ?_
      have hcont_g : Continuous (fun s' => deriv (fun w => G ((p, s'), w)) (u (p, s'))) := by
        have hrew : (fun s' => deriv (fun w => G ((p, s'), w)) (u (p, s'))) =
            fun s' => σ * deriv (fun y => sb.F_cl a ((p, σ * s'), y)) (sb.Y_ind a (p, σ * s')) :=
          funext hG_deriv_w
        rw [hrew]
        refine continuous_iff_continuousAt.mpr fun s' => continuousAt_const.mul ?_
        have harg1 : ContinuousAt (fun t' : ℝ => (p, σ * t')) s' :=
          continuousAt_const.prodMk (continuousAt_const.mul continuousAt_id)
        have harg2 : ContinuousAt (fun t' : ℝ => sb.Y_ind a (p, σ * t')) s' :=
          (sb.Y_ind_smooth shape control a p (σ * s')).self.continuousAt.comp (f := fun t' : ℝ => (p, σ * t')) harg1
        exact hF_d_cont.continuousAt.comp (f := fun t' : ℝ => ((p, σ * t'), sb.Y_ind a (p, σ * t'))) (harg1.prodMk harg2)
      have hpt (s' : ℝ) (hs' : s' ∈ Icc r1 r2) : deriv (fun w => G ((p, s'), w)) (u (p, s')) ≤ M_0 := by
        have h := hG_ep s' [] 1 (by simp) (by simp)
        simp only [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm, List.map_nil, List.prod_nil, mul_one] at h
        have hpow : (1 + |s'|) ^ 5 ≤ (4 : ℝ) ^ 5 := by
          have ha : |s'| ≤ 3 := abs_le.mpr ⟨by linarith only [hr1.1, hs'.1], by linarith only [hs'.2, hr2.2]⟩
          exact pow_le_pow_left₀ (by linarith only [abs_nonneg s']) (by linarith only [ha]) 5
        exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hpow (by linarith only [hMF])))
      calc ∫ s' in r1..r2, deriv (fun w => G ((p, s'), w)) (u (p, s'))
          ≤ ∫ _ in r1..r2, M_0 :=
            intervalIntegral.integral_mono_on hr2.1 (hcont_g.intervalIntegrable r1 r2) intervalIntegrable_const hpt
        _ = (r2 - r1) * M_0 := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 3 * M_0 := mul_le_mul_of_nonneg_right (by linarith only [hr1.1, hr2.2]) hM0_nn
    have hbd := dirDeriv_forward_bounded_kernel_P (u := u) (G := G) (p := p)
      (a := 0) (b := 3) (R := 1) (B := B_0) (L := 3) (M := M_0) (I₀ := 0) (K := 4) (P := 0)
      (by norm_num) le_rfl hB0_ge1 (by norm_num) (by norm_num) hM0_nn le_rfl
      (fun r _ => hu_sm r) (fun r _ => hG_sm r) (fun r _ => hu_ode r) hker
      (fun r hr α β ha1 ha4 => by
        have h := hG_ep r α β ha1 (by omega)
        have hpow : (1 + |r|) ^ 5 ≤ (4 : ℝ) ^ 5 := by
          have ha : |r| ≤ 3 := abs_le.mpr ⟨by linarith only [hr.1], hr.2⟩
          exact pow_le_pow_left₀ (by linarith only [abs_nonneg r]) (by linarith only [ha]) 5
        exact h.trans (by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith only [hMF])) (prodNorm_nonneg α)))
      (fun ws _ _ => by
        have h0 : (fun q => u (q, 0)) = fun _ => 0 := funext fun q => by
          dsimp only [u]; rw [mul_zero, sb.Y_ind_zero shape control a q, mul_zero]
        have hdz : ∀ (ls : List Plane) (q : Plane), dirDeriv ls (fun _ : Plane => (0 : ℝ)) q = 0 := by
          intro ls; induction ls with
          | nil => intro q; rfl
          | cons v us ihu => intro q; change fderiv ℝ (dirDeriv us (fun _ => (0 : ℝ))) q v = 0; simp [funext ihu]
        rw [h0, hdz ws p, abs_zero, zero_mul, zero_mul])
      τ hτ vs h1 h4
    simpa only [one_pow, mul_one] using hbd
  by_cases ht3 : t ≤ 3
  · have hstep := h_fwd t ⟨ht, ht3⟩
    have hC0_le : C_0 ≤ C_Y := (le_max_left _ _).trans (le_max_left _ _)
    have h1t : 1 ≤ (1 + t) ^ N_Y := one_le_pow₀ (by linarith only [ht])
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hC0_le, hC0_nn, h1t, show 0 ≤ C_Y by positivity]) (prodNorm_nonneg vs))
  · push Not at ht3
    have hcontract (τ : ℝ) (hτ : τ ∈ Icc (3 : ℝ) t) :
        deriv (fun w => G ((p, τ), w)) (u (p, τ)) ≤ -(1 / 8) := by
      rw [hG_deriv_w τ]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul]
        exact ((sb.F_cl_contract shape control a p τ).1 _ (sb.Y_ind_escape_pos shape control a p hτ.1)).trans_eq (by ring)
      · simp only [neg_mul, one_mul]
        have h2 := (sb.F_cl_contract shape control a p (-τ)).2 _
          (sb.Y_ind_escape_neg shape control a p (show -τ ≤ -3 by linarith only [hτ.1]))
        linarith only [h2]
    let T : ℝ := 1 + t
    have hT1 : 1 ≤ T := by dsimp [T]; linarith only [ht]
    have h_init_fwd (ws : List Plane) (hw1 : 1 ≤ ws.length) (hw4 : ws.length ≤ 4) :
        |dirDeriv ws (fun q => u (q, 3)) p| ≤ C_0 * prodNorm ws := by
      have hker (r1 : ℝ) (hr1 : r1 ∈ Icc (0 : ℝ) 3) (r2 : ℝ) (hr2 : r2 ∈ Icc r1 3) :
          Real.exp (∫ s' in r1..r2, deriv (fun w => G ((p, s'), w)) (u (p, s'))) ≤ B_0 := by
        refine Real.exp_le_exp.mpr ?_
        have hcont_g : Continuous (fun s' => deriv (fun w => G ((p, s'), w)) (u (p, s'))) := by
          rw [show (fun s' => deriv (fun w => G ((p, s'), w)) (u (p, s'))) =
              fun s' => σ * deriv (fun y => sb.F_cl a ((p, σ * s'), y)) (sb.Y_ind a (p, σ * s')) from funext hG_deriv_w]
          refine continuous_iff_continuousAt.mpr fun s' => continuousAt_const.mul ?_
          have harg1 : ContinuousAt (fun t' : ℝ => (p, σ * t')) s' :=
            continuousAt_const.prodMk (continuousAt_const.mul continuousAt_id)
          have harg2 : ContinuousAt (fun t' : ℝ => sb.Y_ind a (p, σ * t')) s' :=
            (sb.Y_ind_smooth shape control a p (σ * s')).self.continuousAt.comp (f := fun t' : ℝ => (p, σ * t')) harg1
          exact hF_d_cont.continuousAt.comp (f := fun t' : ℝ => ((p, σ * t'), sb.Y_ind a (p, σ * t'))) (harg1.prodMk harg2)
        have hpt (s' : ℝ) (hs' : s' ∈ Icc r1 r2) : deriv (fun w => G ((p, s'), w)) (u (p, s')) ≤ M_0 := by
          have h := hG_ep s' [] 1 (by simp) (by simp)
          simp only [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm, List.map_nil, List.prod_nil, mul_one] at h
          have hpow : (1 + |s'|) ^ 5 ≤ (4 : ℝ) ^ 5 := by
            have ha : |s'| ≤ 3 := abs_le.mpr ⟨by linarith only [hr1.1, hs'.1], by linarith only [hs'.2, hr2.2]⟩
            exact pow_le_pow_left₀ (by linarith only [abs_nonneg s']) (by linarith only [ha]) 5
          exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hpow (by linarith only [hMF])))
        calc ∫ s' in r1..r2, deriv (fun w => G ((p, s'), w)) (u (p, s'))
            ≤ ∫ _ in r1..r2, M_0 :=
              intervalIntegral.integral_mono_on hr2.1 (hcont_g.intervalIntegrable r1 r2) intervalIntegrable_const hpt
          _ = (r2 - r1) * M_0 := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 3 * M_0 := mul_le_mul_of_nonneg_right (by linarith only [hr1.1, hr2.2]) hM0_nn
      simpa only [one_pow, mul_one] using
        dirDeriv_forward_bounded_kernel_P (u := u) (G := G) (p := p)
          (a := 0) (b := 3) (R := 1) (B := B_0) (L := 3) (M := M_0) (I₀ := 0) (K := 4) (P := 0)
          (by norm_num) le_rfl hB0_ge1 (by norm_num) (by norm_num) hM0_nn le_rfl
          (fun r _ => hu_sm r) (fun r _ => hG_sm r) (fun r _ => hu_ode r) hker
          (fun r hr α β ha1 ha4 => by
            have h := hG_ep r α β ha1 (by omega)
            have hpow : (1 + |r|) ^ 5 ≤ (4 : ℝ) ^ 5 := by
              have ha : |r| ≤ 3 := abs_le.mpr ⟨by linarith only [hr.1], hr.2⟩
              exact pow_le_pow_left₀ (by linarith only [abs_nonneg r]) (by linarith only [ha]) 5
            exact h.trans (by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith only [hMF])) (prodNorm_nonneg α)))
          (fun zs _ _ => by
            have h0 : (fun q => u (q, 0)) = fun _ => 0 := funext fun q => by
              dsimp only [u]; rw [mul_zero, sb.Y_ind_zero shape control a q, mul_zero]
            have hdz : ∀ (ls : List Plane) (q : Plane), dirDeriv ls (fun _ : Plane => (0 : ℝ)) q = 0 := by
              intro ls; induction ls with
              | nil => intro q; rfl
              | cons v us ihu => intro q; change fderiv ℝ (dirDeriv us (fun _ => (0 : ℝ))) q v = 0; simp [funext ihu]
            rw [h0, hdz zs p, abs_zero, zero_mul, zero_mul])
          3 ⟨by norm_num, le_rfl⟩ ws hw1 hw4
    have hbd := dirDeriv_contracting_bound_explicit (u := u) (G := G) (p := p)
      (a := 3) (b := t) (rate := 1 / 8) (M := (8 * M_F) * T ^ 5) (I₀ := C_0 * T ^ 0) (K := 4)
      (by norm_num) (by positivity)
      (fun τ _ => hu_sm τ) (fun τ _ => hG_sm τ) (fun τ _ => hu_ode τ) hcontract
      (fun τ hτ α β ha1 ha4 => by
        have h := hG_ep τ α β ha1 (by omega)
        have hpow : (1 + |τ|) ^ 5 ≤ T ^ 5 := by
          rw [abs_of_nonneg (by linarith only [hτ.1])]; exact pow_le_pow_left₀ (by linarith only [hτ.1]) (by dsimp [T]; linarith only [hτ.2]) 5
        calc |evalPartial (fun qz : Plane × ℝ => G ((qz.1, τ), qz.2)) α β p (u (p, τ))|
            ≤ M_F * (1 + |τ|) ^ 5 * prodNorm α := h
          _ ≤ M_F * T ^ 5 * prodNorm α :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith only [hMF])) (prodNorm_nonneg α)
          _ = (8 * M_F) * T ^ 5 * (1 / 8) * prodNorm α := by ring)
      (fun ws hw1 hw4 => by rw [pow_zero, mul_one]; exact h_init_fwd ws hw1 hw4)
      t ⟨ht3.le, le_rfl⟩ vs h1 h4
    have hpoly := contractConst_poly_le (P := 0) (by linarith only [hMF] : 0 ≤ 8 * M_F) hC0_nn hT1 4
    have hCle : contractConst (8 * M_F) C_0 4 ≤ C_Y := (le_max_right _ _).trans (le_max_left _ _)
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (hpoly.trans (mul_le_mul_of_nonneg_right hCle (by positivity))) (prodNorm_nonneg vs))

theorem Y_ind_deriv_bounds (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ C_Y ≥ 1, ∃ N_Y : ℕ, ∀ a p θ, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 4 →
      |dirDeriv vs (fun q => sb.Y_ind a (q, θ)) p| ≤ C_Y * (1 + |θ|) ^ N_Y * prodNorm vs := by
  obtain ⟨M_F, hMF, hF_bd⟩ := sb.F_cl_evalPartial_bound shape control
  obtain ⟨C1, hC1, N1, h1⟩ := sb.Y_ind_deriv_bounds_sign shape control M_F hMF hF_bd (Or.inl rfl)
  obtain ⟨C2, hC2, N2, h2⟩ := sb.Y_ind_deriv_bounds_sign shape control M_F hMF hF_bd (Or.inr rfl)
  refine ⟨max C1 C2, hC1.trans (le_max_left _ _), max N1 N2, fun a p θ vs hl1 hl4 => ?_⟩
  by_cases hθ : 0 ≤ θ
  · have hstep := h1 a p θ hθ vs hl1 hl4
    simp only [one_mul, abs_of_nonneg hθ] at hstep ⊢
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (by linarith only [hθ]) (le_max_left _ _)) (by positivity) (by positivity))
      (prodNorm_nonneg vs))
  · push Not at hθ
    have hstep := h2 a p (-θ) (by linarith only [hθ]) vs hl1 hl4
    have heq : dirDeriv vs (fun q => (-1 : ℝ) * sb.Y_ind a (q, (-1) * (-θ))) p =
        -dirDeriv vs (fun q => sb.Y_ind a (q, θ)) p := by
      rw [show (fun q => (-1 : ℝ) * sb.Y_ind a (q, (-1) * (-θ))) = fun q => (-1 : ℝ) * sb.Y_ind a (q, θ) by
        funext q; simp]
      rw [dirDeriv_const_mul (-1) ((sb.Y_ind_smooth shape control a p θ).comp
        (g := sb.Y_ind a) (f := fun q : Plane => (q, θ)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const)))]
      ring
    rw [heq, abs_neg, ← abs_of_neg hθ] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ (by linarith only [abs_nonneg θ]) (le_max_right _ _)) (by positivity) (by positivity))
      (prodNorm_nonneg vs))

/-- Differentiate `dirDeriv` under a finite interval integral `∫ v in 0..1, φ (q, v)`. -/
private theorem dirDeriv_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E × ℝ → ℝ} {p : E} (hφ : ∀ v ∈ Icc (0 : ℝ) 1, SmoothAt φ (p, v)) :
    ∀ vs : List E, dirDeriv vs (fun q => ∫ v in (0 : ℝ)..1, φ (q, v)) p =
      ∫ v in (0 : ℝ)..1, dirDeriv vs (fun q => φ (q, v)) p := by
  intro vs
  induction vs generalizing p with
  | nil => simp [dirDeriv]
  | cons w us ih =>
    have hsm_all : ∀ v ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∀ q ∈ ball p r, ∀ v' ∈ ball v r, SmoothAt φ (q, v') := by
      intro v hv
      obtain ⟨r, hr, hrm⟩ := Metric.eventually_nhds_iff.mp (hφ v hv).eventually
      refine ⟨r, hr, fun q hq v' hv' => hrm ?_⟩
      simpa [Prod.dist_eq, max_lt_iff] using ⟨mem_ball.mp hq, mem_ball.mp hv'⟩
    choose rad hrad_pos hrad_sm using fun v : Icc (0 : ℝ) 1 => hsm_all v.1 v.2
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun v : Icc (0 : ℝ) 1 => ball v.1 (rad v))
      (fun _ => isOpen_ball)
      (fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, mem_ball_self (hrad_pos ⟨v, hv⟩)⟩)
    let r₀ : ℝ := if h : t.Nonempty then t.inf' h rad else 1
    have hr₀ : 0 < r₀ := by
      dsimp only [r₀]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun v _ => hrad_pos v
      · exact zero_lt_one
    have hsm_ball (q : E) (hq : q ∈ ball p r₀) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : SmoothAt φ (q, v) := by
      obtain ⟨v₀, hv₀_t, hv₀_ball⟩ := mem_iUnion₂.mp (ht hv)
      have hr_le : r₀ ≤ rad v₀ := by
        dsimp only [r₀]; rw [dite_eq_left ⟨v₀, hv₀_t⟩]; exact Finset.inf'_le rad hv₀_t
      exact hrad_sm v₀ q (ball_subset_ball hr_le hq) v hv₀_ball
    have hloc : (fun q => dirDeriv us (fun q' => ∫ v in (0 : ℝ)..1, φ (q', v)) q) =ᶠ[𝓝 p]
        fun q => ∫ v in (0 : ℝ)..1, dirDeriv us (fun q' => φ (q', v)) q := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with q hq
      exact ih (fun v hv => hsm_ball q hq v hv)
    let ψ : E × ℝ → ℝ := fun qv => dirDeriv us (fun q' => φ (q', qv.2)) qv.1
    have hψ_sm (q : E) (hq : q ∈ ball p r₀) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : SmoothAt ψ (q, v) :=
      dirDeriv_time_smooth (vs := us) (hsm_ball q hq v hv)
    have hψ_cd1 : ContDiffOn ℝ 1 (Function.uncurry fun q v => ψ (q, v)) (ball p r₀ ×ˢ uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun qv hqv => ((hψ_sm qv.1 hqv.1 qv.2 hqv.2).self.of_le (by simp)).contDiffWithinAt
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun q v => ψ (q, v)) (isOpen_ball.mem_nhds (mem_ball_self hr₀)) hψ_cd1
    have hcont_fd : ContinuousOn (fun v => fderiv ℝ (fun q => ψ (q, v)) p) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro v hv
      have hsm := hψ_sm p (mem_ball_self hr₀) v hv
      have hfd_eq : ∀ᶠ w in 𝓝 v, fderiv ℝ (fun q => ψ (q, w)) p =
          (fderiv ℝ ψ (p, w)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
        have ht' : Tendsto (fun w : ℝ => (p, w)) (𝓝 v) (𝓝 (p, v)) := tendsto_const_nhds.prodMk_nhds tendsto_id
        exact (ht'.eventually hsm.eventually).mono fun w hw => by
          have hd := (hw.self.differentiableAt (by simp)).hasFDerivAt.comp p
            ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) w p))
          have hd' : HasFDerivAt (fun x => ψ (x, w))
              (fderiv ℝ ψ (p, w) ∘SL (ContinuousLinearMap.id ℝ E).prod 0) p := hd
          rw [hd'.fderiv]; ext v; simp
      have hc : ContinuousAt (fun w => (fderiv ℝ ψ (p, w)).comp (ContinuousLinearMap.inl ℝ E ℝ)) v := by
        have hcomp_c : ContinuousAt (fun w => fderiv ℝ ψ (p, w)) v :=
          (hsm.self.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id)
        exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.continuousAt.comp hcomp_c
      exact (hc.congr (Filter.EventuallyEq.symm hfd_eq)).continuousWithinAt
    change fderiv ℝ (fun q => dirDeriv us (fun q' => ∫ v in (0 : ℝ)..1, φ (q', v)) q) p w = _
    rw [Filter.EventuallyEq.fderiv_eq hloc]
    have hf1 : fderiv ℝ (fun q => ∫ v in (0 : ℝ)..1, ψ (q, v)) p =
        ∫ v in (0 : ℝ)..1, fderiv ℝ (fun q => ψ (q, v)) p := hfd.fderiv
    rw [show (fun q => ∫ v in (0 : ℝ)..1, dirDeriv us (fun q' => φ (q', v)) q) =
      fun q => ∫ v in (0 : ℝ)..1, ψ (q, v) from rfl, hf1,
      ContinuousLinearMap.intervalIntegral_apply (hcont_fd.intervalIntegrable (μ := volume)) w]
    rfl

theorem K_ind_deriv_bounds (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ C_K ≥ 1, ∃ N_K : ℕ, ∀ a p θ, ∀ vs : List Plane, vs.length ≤ 4 →
      |dirDeriv vs (fun q => sb.K_ind a (q, θ)) p| ≤
        C_K * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)) * prodNorm vs := by
  obtain ⟨M_F, hMF, hF_bd⟩ := sb.F_cl_evalPartial_bound shape control
  obtain ⟨C_Y, hCY, N_Y, hY_bd⟩ := sb.Y_ind_deriv_bounds shape control
  let M_0 : ℝ := M_F * 4 ^ 5
  let C_exp : ℝ := Real.exp (3 * M_0 + 3 / 8)
  let N_g : ℕ := 5 + 4 * N_Y
  let M_g : ℝ := max ((1 + (lowerCount 4 : ℝ)) * M_F * (1 + C_Y) ^ 4) 1
  have hMg1 : 1 ≤ M_g := le_max_right _ _
  let N_K : ℕ := 4 * (N_g + 1)
  let C_K : ℝ := max ((8 / 7) * (16 * M_g) ^ 4 * C_exp) 1
  refine ⟨C_K, le_max_right _ _, N_K, fun a p θ vs hlen => ?_⟩
  let g_fn : Plane × ℝ → ℝ := fun qu => deriv (fun y => sb.F_cl a ((qu.1, qu.2), y)) (sb.Y_ind a qu)
  have hg_sm (q : Plane) (u : ℝ) : SmoothAt g_fn (q, u) := by
    have hp : SmoothAt (fun xy : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (xy.1, y)) xy.2)
        ((q, u), sb.Y_ind a (q, u)) := .of_forall fun _ => partial_smooth (func := fun a' y => sb.F_cl a (a', y))
          (sb.F_cl_smooth shape control a).contDiffAt
    exact hp.comp (g := fun xy : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (xy.1, y)) xy.2)
      (f := fun qu : Plane × ℝ => (qu, sb.Y_ind a qu))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (sb.Y_ind_smooth shape control a q u))
  have hg_cont (r : ℝ) : Continuous (fun u => g_fn (p, u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hg_sm p u).self.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hg_bd_small (u : ℝ) (hu : |u| ≤ 3) : |g_fn (p, u)| ≤ M_0 := by
    have h := hF_bd a p u (sb.Y_ind a (p, u)) (sb.Y_ind_abs_le shape control a p u) [] 1 (by simp) (by simp)
    simp only [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm, List.map_nil, List.prod_nil, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [abs_nonneg u]) (by linarith only [hu]) 5) (by linarith only [hMF]))
  have hexp_bd : Real.exp (∫ u in (0 : ℝ)..θ, g_fn (p, u)) ≤ C_exp * Real.exp (-(|θ| / 8)) := by
    rw [show C_exp * Real.exp (-(|θ| / 8)) = Real.exp (3 * M_0 + 3 / 8 - |θ| / 8) by
      unfold C_exp; rw [← Real.exp_add]; congr 1]
    refine Real.exp_le_exp.mpr ?_
    have hi (x y : ℝ) : IntervalIntegrable (fun u => g_fn (p, u)) volume x y :=
      (hg_cont 0).intervalIntegrable x y
    by_cases hθ0 : 0 ≤ θ
    · rw [abs_of_nonneg hθ0]
      by_cases hθ3 : θ ≤ 3
      · have h1 := intervalIntegral.integral_mono_on hθ0 (hi 0 θ) intervalIntegrable_const
          (fun u hu => (le_abs_self _).trans (hg_bd_small u (abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2, hθ3]⟩)))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
        have h2 : θ * M_0 ≤ 3 * M_0 := mul_le_mul_of_nonneg_right hθ3 (by unfold M_0; positivity)
        linarith only [h1, h2, hθ3]
      · push Not at hθ3
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 3) (hi 3 θ)]
        have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3) (hi 0 3) intervalIntegrable_const
          (fun u hu => (le_abs_self _).trans (hg_bd_small u (abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩)))
        have h2 := intervalIntegral.integral_mono_on hθ3.le (hi 3 θ) intervalIntegrable_const
          (fun u hu => (sb.F_cl_contract shape control a p u).1 _ (sb.Y_ind_escape_pos shape control a p hu.1))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
        rw [intervalIntegral.integral_const, smul_eq_mul] at h2
        linarith only [h1, h2]
    · push Not at hθ0
      rw [abs_of_neg hθ0, intervalIntegral.integral_symm θ 0]
      by_cases hθ3 : -3 ≤ θ
      · have h1 := intervalIntegral.integral_mono_on hθ0.le (intervalIntegrable_const (c := -M_0)) (hi θ 0)
          (fun u hu => by have := (abs_le.mp (hg_bd_small u (abs_le.mpr ⟨by linarith only [hu.1, hθ3], by linarith only [hu.2]⟩))).1; linarith only [this])
        rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h1
        have h2 : (-θ) * M_0 ≤ 3 * M_0 := mul_le_mul_of_nonneg_right (by linarith only [hθ3]) (by unfold M_0; positivity)
        linarith only [h1, h2, hθ3]
      · push Not at hθ3
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi θ (-3)) (hi (-3) 0)]
        have h1 := intervalIntegral.integral_mono_on hθ3.le (intervalIntegrable_const (c := (1 / 8 : ℝ))) (hi θ (-3))
          (fun u hu => (sb.F_cl_contract shape control a p u).2 _ (sb.Y_ind_escape_neg shape control a p hu.2))
        have h2 := intervalIntegral.integral_mono_on (by norm_num : (-3 : ℝ) ≤ 0) (intervalIntegrable_const (c := -M_0)) (hi (-3) 0)
          (fun u hu => by have := (abs_le.mp (hg_bd_small u (abs_le.mpr ⟨hu.1, by linarith only [hu.2]⟩))).1; linarith only [this])
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h2
        linarith only [h1, h2]
  have hsub (q : Plane) (t : ℝ) : (∫ u in (0 : ℝ)..t, g_fn (q, u)) = ∫ v in (0 : ℝ)..1, t * g_fn (q, t * v) := by
    by_cases ht : t = 0
    · subst ht; simp
    · have hcomp := intervalIntegral.integral_comp_mul_left (fun u => g_fn (q, u)) ht (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  let G_int : Plane → ℝ := fun q => ∫ u in (0 : ℝ)..θ, g_fn (q, u)
  have hG_int_sm : SmoothAt G_int p := by
    rw [show G_int = fun q => ∫ v in (0 : ℝ)..1, θ * g_fn (q, θ * v) from funext fun q => hsub q θ]
    exact integral_smooth (f := fun qv : Plane × ℝ => θ * g_fn (qv.1, θ * qv.2)) fun v _ =>
      (SmoothAt.const θ _).mul ((hg_sm p (θ * v)).comp (g := g_fn)
        (f := fun qv : Plane × ℝ => (qv.1, θ * qv.2))
        (SmoothAt.of_contDiff (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))))
  have hg_ws_bd (u : ℝ) (ws : List Plane) (hw1 : 1 ≤ ws.length) (hw4 : ws.length ≤ 4) :
      |dirDeriv ws (fun q => g_fn (q, u)) p| ≤ M_g * (1 + |u|) ^ N_g * prodNorm ws := by
    let Gu : Plane × ℝ → ℝ := fun qy => deriv (fun y => sb.F_cl a ((qy.1, u), y)) qy.2
    have hGu_sm : SmoothAt Gu (p, sb.Y_ind a (p, u)) :=
      .of_forall fun _ => partial_smooth (func := fun a' y => sb.F_cl a ((a', u), y))
        ((sb.F_cl_smooth shape control a).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).contDiffAt
    have hYu_sm : SmoothAt (fun q : Plane => sb.Y_ind a (q, u)) p :=
      (sb.Y_ind_smooth shape control a p u).comp (g := sb.Y_ind a) (f := fun q : Plane => (q, u))
        (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))
    have hne : ws ≠ [] := List.ne_nil_of_length_pos hw1
    have hcomp := LongestPeriod.Branch.dirDeriv_comp_bound (G := Gu) (g := fun q : Plane => sb.Y_ind a (q, u))
      (p := p) (vs := ws) (M := M_F * (1 + |u|) ^ 5) (Y := C_Y * (1 + |u|) ^ N_Y)
      hGu_sm hYu_sm hne (by positivity) (by positivity)
      (fun α β ha1 haw => by
        have heq_ep : evalPartial Gu α β p (sb.Y_ind a (p, u)) =
            evalPartial (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, u), qz.2)) α (β + 1) p (sb.Y_ind a (p, u)) := by
          unfold evalPartial; congr 1; funext q
          exact (congrFun (iteratedDeriv_succ' (n := β) (f := fun z => sb.F_cl a ((q, u), z))) _).symm
        rw [heq_ep]
        exact hF_bd a p u (sb.Y_ind a (p, u)) (sb.Y_ind_abs_le shape control a p u) α (β + 1) (by omega) (by omega))
      (fun us hu1 huw => hY_bd a p u us hu1 (by omega))
    have hlc_le : (lowerCount ws.length : ℝ) ≤ (lowerCount 4 : ℝ) := by
      exact_mod_cast (by
        have hlen := ws.length
        interval_cases h : ws.length <;> decide : lowerCount ws.length ≤ lowerCount 4)
    have h1u : 1 ≤ 1 + |u| := by linarith only [abs_nonneg u]
    have hY_pow : (1 + C_Y * (1 + |u|) ^ N_Y) ^ ws.length ≤ (1 + C_Y) ^ 4 * (1 + |u|) ^ (4 * N_Y) := by
      have h1 : 1 + C_Y * (1 + |u|) ^ N_Y ≤ (1 + C_Y) * (1 + |u|) ^ N_Y := by
        have := one_le_pow₀ h1u (n := N_Y); linarith only [this]
      calc (1 + C_Y * (1 + |u|) ^ N_Y) ^ ws.length
          ≤ ((1 + C_Y) * (1 + |u|) ^ N_Y) ^ ws.length := pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ ((1 + C_Y) * (1 + |u|) ^ N_Y) ^ 4 :=
            pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith only [hCY]) (one_le_pow₀ h1u)) hw4
        _ = (1 + C_Y) ^ 4 * (1 + |u|) ^ (4 * N_Y) := by rw [mul_pow, ← pow_mul, mul_comm N_Y 4]
    calc |dirDeriv ws (fun q => g_fn (q, u)) p|
        ≤ (1 + (lowerCount ws.length : ℝ)) * (M_F * (1 + |u|) ^ 5) *
            (1 + C_Y * (1 + |u|) ^ N_Y) ^ ws.length * prodNorm ws := hcomp
      _ ≤ (1 + (lowerCount 4 : ℝ)) * (M_F * (1 + |u|) ^ 5) *
            ((1 + C_Y) ^ 4 * (1 + |u|) ^ (4 * N_Y)) * prodNorm ws :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hlc_le]) (by positivity))
              hY_pow (by positivity) (by positivity)) (prodNorm_nonneg ws)
      _ = ((1 + (lowerCount 4 : ℝ)) * M_F * (1 + C_Y) ^ 4) * (1 + |u|) ^ N_g * prodNorm ws := by
          unfold N_g; rw [pow_add]; ring
      _ ≤ M_g * (1 + |u|) ^ N_g * prodNorm ws :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (prodNorm_nonneg ws)
  have hG_int_bd (ws : List Plane) (hw1 : 1 ≤ ws.length) (hw4 : ws.length ≤ 4) :
      |dirDeriv ws G_int p| ≤ M_g * (1 + |θ|) ^ (N_g + 1) * prodNorm ws := by
    rw [show G_int = fun q => ∫ v in (0 : ℝ)..1, θ * g_fn (q, θ * v) from funext fun q => hsub q θ]
    rw [dirDeriv_intervalIntegral (φ := fun qv => θ * g_fn (qv.1, θ * qv.2)) (fun v _ =>
      (SmoothAt.const θ _).mul ((hg_sm p (θ * v)).comp (g := g_fn)
        (f := fun qv : Plane × ℝ => (qv.1, θ * qv.2))
        (SmoothAt.of_contDiff (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))))) ws]
    have hpt (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
        |dirDeriv ws (fun q => θ * g_fn (q, θ * v)) p| ≤ M_g * (1 + |θ|) ^ (N_g + 1) * prodNorm ws := by
      rw [dirDeriv_const_mul θ ((hg_sm p (θ * v)).comp (g := g_fn)
        (f := fun q : Plane => (q, θ * v)) (SmoothAt.of_contDiff (contDiff_id.prodMk contDiff_const))), abs_mul]
      have hθv : |θ * v| ≤ |θ| := by rw [abs_mul, abs_of_nonneg hv.1]; exact mul_le_of_le_one_right (abs_nonneg θ) hv.2
      have hstep := hg_ws_bd (θ * v) ws hw1 hw4
      have h1 : (1 + |θ * v|) ^ N_g ≤ (1 + |θ|) ^ N_g := pow_le_pow_left₀ (by linarith only [abs_nonneg (θ * v)]) (by linarith only [hθv]) N_g
      have hMg_nn : 0 ≤ M_g := by linarith only [hMg1]
      have hθ_le : |θ| ≤ 1 + |θ| := by linarith only []
      have hnn_rhs : 0 ≤ M_g * (1 + |θ|) ^ N_g * prodNorm ws := mul_nonneg (mul_nonneg hMg_nn (by positivity)) (prodNorm_nonneg ws)
      calc |θ| * |dirDeriv ws (fun q => g_fn (q, θ * v)) p|
          ≤ |θ| * (M_g * (1 + |θ * v|) ^ N_g * prodNorm ws) := mul_le_mul_of_nonneg_left hstep (abs_nonneg θ)
        _ ≤ (1 + |θ|) * (M_g * (1 + |θ|) ^ N_g * prodNorm ws) :=
            mul_le_mul hθ_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMg_nn) (prodNorm_nonneg ws))
              (mul_nonneg (mul_nonneg hMg_nn (pow_nonneg (by linarith only [abs_nonneg (θ * v)]) _)) (prodNorm_nonneg ws)) (by linarith only [abs_nonneg θ])
        _ = M_g * (1 + |θ|) ^ (N_g + 1) * prodNorm ws := by rw [pow_succ]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M_g * (1 + |θ|) ^ (N_g + 1) * prodNorm ws) (fun v hv => by
        rw [Real.norm_eq_abs]; exact hpt v (by rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv; exact ⟨hv.1.le, hv.2⟩))
    simpa [Real.norm_eq_abs] using hnorm
  have h1θ : 1 ≤ (1 + |θ|) ^ (N_g + 1) := one_le_pow₀ (by linarith only [abs_nonneg θ])
  have hM_ge1 : 1 ≤ M_g * (1 + |θ|) ^ (N_g + 1) := one_le_mul_of_one_le_of_one_le hMg1 h1θ
  have hexp_d := dirDeriv_comp_exp_bound (g := G_int) (p := p) (M := M_g * (1 + |θ|) ^ (N_g + 1))
    hG_int_sm hM_ge1 (k := 4) vs le_rfl hlen (fun ws hw1 hw2 => hG_int_bd ws hw1 hw2)
  have hden : 7 / 8 ≤ sb.clA a - slow fold := by
    have h := sb.speed_band 0 (sb.clA a) (by simp [sb.r_0_pos.le]) (sb.clA_bound a)
    rw [add_zero] at h; exact h.1
  have hinv_le : |(sb.clA a - slow fold)⁻¹| ≤ 8 / 7 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith only [hden]))]
    calc (sb.clA a - slow fold)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 8 / 7 := by norm_num
  have hK_eq : (fun q => sb.K_ind a (q, θ)) = fun q => (sb.clA a - slow fold)⁻¹ * Real.exp (G_int q) := by
    funext q; dsimp only [K_ind, G_int, g_fn]; rw [div_eq_mul_inv, mul_comm]
  rw [hK_eq, dirDeriv_const_mul _ ((SmoothAt.of_contDiff Real.contDiff_exp).comp hG_int_sm), abs_mul]
  have hpow_eq : (16 * (M_g * (1 + |θ|) ^ (N_g + 1))) ^ 4 = (16 * M_g) ^ 4 * (1 + |θ|) ^ N_K := by
    unfold N_K; rw [show 16 * (M_g * (1 + |θ|) ^ (N_g + 1)) = (16 * M_g) * (1 + |θ|) ^ (N_g + 1) by ring,
      mul_pow, ← pow_mul, mul_comm (N_g + 1) 4]
  calc |(sb.clA a - slow fold)⁻¹| * |dirDeriv vs (fun q => Real.exp (G_int q)) p|
      ≤ (8 / 7) * ((16 * (M_g * (1 + |θ|) ^ (N_g + 1))) ^ 4 * Real.exp (G_int p) * prodNorm vs) :=
        mul_le_mul hinv_le hexp_d (abs_nonneg _) (by norm_num)
    _ ≤ (8 / 7) * (((16 * M_g) ^ 4 * (1 + |θ|) ^ N_K) * (C_exp * Real.exp (-(|θ| / 8))) * prodNorm vs) := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) (prodNorm_nonneg vs)) (by norm_num)
    _ = ((8 / 7) * (16 * M_g) ^ 4 * C_exp) * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)) * prodNorm vs := by ring
    _ ≤ C_K * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)) * prodNorm vs :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le) (prodNorm_nonneg vs)

/-! #### Exact matching with `localPath` and `localPulse` on `|θ| ≤ depthPower s / 2` -/

theorem F_cl_eq_local_slope {delta a s' θ Y : ℝ}
    (hs : 0 < s') (hd : 0 < delta) (hr : delta * √s' ≤ sb.r_0) (ha : |a| ≤ sb.a_0)
    (hθ : |θ| ≤ depthPower s' / 2) (hY : |Y| ≤ 5) :
    sb.F_cl a (((delta * √s', tau s'), θ), Y) =
      slope fast slow fold (inner delta a) (localLevel s' θ) (√s' * Y) / s' := by
  have hsq : 0 < √s' := Real.sqrt_pos_of_pos hs
  have hdp : 0 < depthPower s' := by unfold depthPower; positivity
  have hr_id : sb.clR (delta * √s') = delta * √s' := sb.clR_id (by rwa [abs_of_pos (mul_pos hd hsq)])
  have hz_id : sb.clZ (delta * √s' * Y) = delta * √s' * Y := sb.clZ_id (by
    rw [abs_mul, abs_of_pos (mul_pos hd hsq)]
    calc delta * √s' * |Y| ≤ sb.r_0 * 5 := mul_le_mul hr hY (abs_nonneg Y) sb.r_0_pos.le
      _ = 5 * sb.r_0 := by ring)
  have ha_id : sb.clA a = a := sb.clA_id ha
  have hw_id : sb.clW (tau s' * θ) = tau s' * θ := sb.clW_id _ (by
    rw [abs_mul, show |tau s'| = 1 / depthPower s' by unfold tau depthPower; rw [abs_of_pos (by positivity)]]
    calc 1 / depthPower s' * |θ| ≤ 1 / depthPower s' * (depthPower s' / 2) :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 1 / 2 := by field_simp)
  unfold F_cl slope numerator speed inner localLevel tau
  dsimp only
  rw [hr_id, hz_id, ha_id, show sb.clW (1 / (s' * √s') * θ) = 1 / (s' * √s') * θ from hw_id]
  have hnum : -(1 - 1 / (s' * √s') * θ) + Y ^ 2 * phi fast fold (delta * √s' * Y) =
      ((-s' + θ / √s') + (√s' * Y) ^ 2 * phi fast fold (delta * (√s' * Y))) / s' := by
    rw [mul_pow, Real.sq_sqrt hs.le, mul_assoc]; field_simp; ring
  have hden : a - slow (fold + delta * √s' * Y) =
      a - slow (fold + delta * (√s' * Y)) := by ring_nf
  rw [hnum, hden, zero_add, one_mul]; ring

theorem Y_ind_agree_shot {delta a cap s' θ : ℝ} {path : ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (arc : Crossing fast slow fold delta a cap s' path)
    (hs2 : 2 ≤ s') (hscap : 3 * s' / 2 ≤ cap) (hd : 0 < delta)
    (hr : delta * √s' ≤ sb.r_0) (ha : |a| ≤ sb.a_0) (hθ : |θ| ≤ depthPower s' / 2) :
    localPath s' path θ = sb.Y_ind a ((delta * √s', tau s'), θ) := by
  have hs0 : 0 < s' := by linarith only [hs2]
  have hsq : 0 < √s' := Real.sqrt_pos_of_pos hs0
  have hloc_mem (u : ℝ) (hu : |u| ≤ depthPower s' / 2) : localLevel s' u ∈ Icc (-cap) 0 := by
    have hu' := abs_le.mp hu
    have hdiv : |u / √s'| ≤ s' / 2 := by
      rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      unfold depthPower at hu; linarith only [hu]
    have hd' := abs_le.mp hdiv
    unfold localLevel; exact ⟨by linarith only [hd'.1, hscap], by linarith only [hd'.2, hs0]⟩
  have hloc_abs (u : ℝ) (hu : |u| ≤ depthPower s' / 2) : |localPath s' path u| ≤ 5 := by
    have hdiv : |u / √s'| ≤ s' / 2 := by
      rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      unfold depthPower at hu; linarith only [hu]
    have hd' := abs_le.mp hdiv
    have hdepth_le : s' - u / √s' ≤ 3 * s' / 2 := by linarith only [hd'.1]
    have hdepth_ge : 0 ≤ s' - u / √s' := by linarith only [hd'.2, hs0]
    have hup := arc.above (s' - u / √s') ⟨hdepth_ge, by linarith only [hdepth_le, hscap]⟩
    have heq_l : -(s' - u / √s') = localLevel s' u := by unfold localLevel; ring
    rw [heq_l] at hup
    unfold localPath; rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
    have hw : wall (s' - u / √s') ≤ 5 * √s' := by
      unfold wall
      have h1 : 1 + (s' - u / √s') ≤ 2 * s' := by linarith only [hdepth_le, hs2]
      have h2 : √(1 + (s' - u / √s')) ≤ √(2 * s') := Real.sqrt_le_sqrt h1
      have h3 : 3 * √(2 * s') ≤ 5 * √s' := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have : 3 * √2 ≤ 5 := by
          have : (3 * √2) ^ 2 ≤ 5 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith only [this, Real.sqrt_nonneg 2]
        nlinarith only [this, hsq]
      linarith only [h2, h3]
    exact hup.trans hw
  have hloc_ode (u : ℝ) (hu : |u| ≤ depthPower s' / 2) :
      HasDerivAt (localPath s' path) (sb.F_cl a (((delta * √s', tau s'), u), localPath s' path u)) u := by
    have hm := hloc_mem u hu
    have heq_i := arc.equation (localLevel s' u) hm
    have hd_l : HasDerivAt (localLevel s') (1 / √s') u := by
      unfold localLevel
      simpa only [zero_add, one_div] using ((hasDerivAt_id' u).div_const (√s')).const_add (-s')
    have hd_p : HasDerivAt path (slope fast slow fold (inner delta a) (localLevel s' u) (path (localLevel s' u)))
        (localLevel s' u) := heq_i
    have hd_lp := (hd_p.comp u hd_l).div_const (√s')
    refine hd_lp.congr_deriv ?_
    rw [sb.F_cl_eq_local_slope hs0 hd hr ha hu (hloc_abs u hu)]
    have hmul_sq : √s' * localPath s' path u = path (localLevel s' u) := by
      unfold localPath; field_simp
    rw [hmul_sq, show slope fast slow fold (inner delta a) (localLevel s' u) (path (localLevel s' u)) * (1 / √s') / √s' =
      slope fast slow fold (inner delta a) (localLevel s' u) (path (localLevel s' u)) / (√s' * √s') by ring,
      Real.mul_self_sqrt hs0.le]
  have hlp0 : localPath s' path 0 = 0 := by unfold localPath localLevel; simp [arc.initial]
  let p : Plane := (delta * √s', tau s')
  have hsm := sb.F_cl_smooth shape control a
  have hdp_nn : 0 ≤ depthPower s' / 2 := by unfold depthPower; positivity
  have hθ_b := abs_le.mp hθ
  by_cases hθ0 : 0 ≤ θ
  · have hreg : BoxRegular (fun t y => sb.F_cl a ((p, t), y)) 0 θ (-5) 5 :=
      (hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp) |>.contDiffOn
    have hu_b (t : ℝ) (ht : t ∈ Icc 0 θ) : localPath s' path t ∈ Icc (-5 : ℝ) 5 :=
      abs_le.mp (hloc_abs t (abs_le.mpr ⟨by linarith only [ht.1, hdp_nn], ht.2.trans hθ_b.2⟩))
    have hy_b (t : ℝ) (_ht : t ∈ Icc 0 θ) : sb.Y_ind a (p, t) ∈ Icc (-5 : ℝ) 5 :=
      let ⟨h1, h2⟩ := abs_le.mp (sb.Y_ind_abs_le shape control a p t); ⟨by linarith only [h1], by linarith only [h2]⟩
    have hd_u (t : ℝ) (ht : t ∈ Icc 0 θ) := hloc_ode t (abs_le.mpr ⟨by linarith only [ht.1, hdp_nn], ht.2.trans hθ_b.2⟩)
    have hd_y (t : ℝ) (_ht : t ∈ Icc 0 θ) := sb.Y_ind_ode shape control a p t
    exact le_antisymm
      (hreg.compare hθ0 hd_u hd_y (by simp [hlp0, sb.Y_ind_zero shape control a p]) hu_b hy_b (fun _ _ => le_rfl) (fun _ _ => le_rfl) θ ⟨hθ0, le_rfl⟩)
      (hreg.compare hθ0 hd_y hd_u (by simp [hlp0, sb.Y_ind_zero shape control a p]) hy_b hu_b (fun _ _ => le_rfl) (fun _ _ => le_rfl) θ ⟨hθ0, le_rfl⟩)
  · push Not at hθ0
    have hreg : BoxRegular (fun t y => sb.F_cl a ((p, -t), -y)) 0 (-θ) (-5) 5 :=
      (hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp) |>.contDiffOn
    let U : ℝ → ℝ := fun t => -localPath s' path (-t)
    let V : ℝ → ℝ := fun t => -sb.Y_ind a (p, -t)
    have hu_b (t : ℝ) (ht : t ∈ Icc 0 (-θ)) : U t ∈ Icc (-5 : ℝ) 5 := by
      have ha' := abs_le.mp (hloc_abs (-t) (abs_le.mpr ⟨by linarith only [ht.2, hθ_b.1], by linarith only [ht.1, hdp_nn]⟩))
      exact ⟨by dsimp [U]; linarith only [ha'.2], by dsimp [U]; linarith only [ha'.1]⟩
    have hv_b (t : ℝ) (_ht : t ∈ Icc 0 (-θ)) : V t ∈ Icc (-5 : ℝ) 5 := by
      have ha' := abs_le.mp (sb.Y_ind_abs_le shape control a p (-t))
      exact ⟨by dsimp [V]; linarith only [ha'.2], by dsimp [V]; linarith only [ha'.1]⟩
    have hd_u (t : ℝ) (ht : t ∈ Icc 0 (-θ)) : HasDerivAt U (sb.F_cl a ((p, -t), -U t)) t := by
      have h1 := ((hloc_ode (-t) (abs_le.mpr ⟨by linarith only [ht.2, hθ_b.1], by linarith only [ht.1, hdp_nn]⟩)).comp t (hasDerivAt_id' t).neg).neg
      exact h1.congr_deriv (by dsimp only [U, p]; ring_nf)
    have hd_v (t : ℝ) (_ht : t ∈ Icc 0 (-θ)) : HasDerivAt V (sb.F_cl a ((p, -t), -V t)) t := by
      have h1 := ((sb.Y_ind_ode shape control a p (-t)).comp t (hasDerivAt_id' t).neg).neg
      exact h1.congr_deriv (by dsimp only [V, p]; ring_nf)
    have hUV := le_antisymm
      (hreg.compare (by linarith only [hθ0]) hd_u hd_v (by simp [U, V, hlp0, sb.Y_ind_zero shape control a p]) hu_b hv_b (fun _ _ => le_rfl) (fun _ _ => le_rfl) (-θ) ⟨by linarith only [hθ0], le_rfl⟩)
      (hreg.compare (by linarith only [hθ0]) hd_v hd_u (by simp [U, V, hlp0, sb.Y_ind_zero shape control a p]) hv_b hu_b (fun _ _ => le_rfl) (fun _ _ => le_rfl) (-θ) ⟨by linarith only [hθ0], le_rfl⟩)
    dsimp only [U, V, p] at hUV; rw [neg_neg] at hUV; linarith only [hUV]

theorem K_ind_agree_localPulse {delta a cap s' θ : ℝ} {path : ℝ → ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta a cap)
    (arc : Crossing fast slow fold delta a cap s' path)
    (hs2 : 2 ≤ s') (hscap : 3 * s' / 2 ≤ cap) (hd : 0 < delta)
    (hr : delta * √s' ≤ sb.r_0) (ha : |a| ≤ sb.a_0) (hθ : |θ| ≤ depthPower s' / 2) :
    localPulse fast slow fold delta a cap s' θ = sb.K_ind a ((delta * √s', tau s'), θ) := by
  have hs0 : 0 < s' := by linarith only [hs2]
  have hsq : 0 < √s' := Real.sqrt_pos_of_pos hs0
  have hloc_mem (u : ℝ) (hu : |u| ≤ depthPower s' / 2) : localLevel s' u ∈ Icc (-cap) 0 := by
    have hdiv : |u / √s'| ≤ s' / 2 := by
      rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]; unfold depthPower at hu; linarith only [hu]
    have hd' := abs_le.mp hdiv
    unfold localLevel; exact ⟨by linarith only [hd'.1, hscap], by linarith only [hd'.2, hs0]⟩
  have hmem_u (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) θ) : |u| ≤ depthPower s' / 2 := by
    have hab : |u| ≤ |θ| := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hu; rw [abs_of_nonneg hu.1, abs_of_nonneg h0]; exact hu.2
      · rw [uIcc_of_ge h0.le] at hu; rw [abs_of_nonpos hu.2, abs_of_neg h0]; linarith only [hu.1]
    exact hab.trans hθ
  have hderiv_F (u : ℝ) (hu : |u| ≤ depthPower s' / 2) :
      deriv (fun y => sb.F_cl a (((delta * √s', tau s'), u), y)) (sb.Y_ind a ((delta * √s', tau s'), u)) =
        linearRate fast slow fold delta a path (localLevel s' u) / √s' := by
    have hY_eq := (sb.Y_ind_agree_shot shape control arc hs2 hscap hd hr ha hu).symm
    have hY_abs : |sb.Y_ind a ((delta * √s', tau s'), u)| < 5 := by
      have := sb.Y_ind_abs_le shape control a (delta * √s', tau s') u; linarith only [this]
    have hev : (fun y => sb.F_cl a (((delta * √s', tau s'), u), y)) =ᶠ[𝓝 (sb.Y_ind a ((delta * √s', tau s'), u))]
        fun y => slope fast slow fold (inner delta a) (localLevel s' u) (√s' * y) / s' :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (abs_lt.mp hY_abs)) fun y hy =>
        sb.F_cl_eq_local_slope hs0 hd hr ha hu (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    rw [Filter.EventuallyEq.deriv_eq hev, hY_eq]
    have hmul_sq : √s' * localPath s' path u = path (localLevel s' u) := by unfold localPath; field_simp
    have hgood : 0 < speed slow fold (inner delta a) (path (localLevel s' u)) := by
      have := arc.drift_pos box (depth_mem_of_level (hloc_mem u hu))
      simpa only [driftAt, neg_neg] using this
    have hsd : DifferentiableAt ℝ (slope fast slow fold (inner delta a) (localLevel s' u)) (√s' * localPath s' path u) := by
      rw [hmul_sq]
      exact (numerator_partial shape delta a (localLevel s' u) (path (localLevel s' u))).differentiableAt.div
        (speed_partial control delta a (path (localLevel s' u))).differentiableAt hgood.ne'
    have h1 : HasDerivAt (fun y => slope fast slow fold (inner delta a) (localLevel s' u) (√s' * y) / s')
        (deriv (slope fast slow fold (inner delta a) (localLevel s' u)) (√s' * localPath s' path u) * √s' / s')
        (localPath s' path u) :=
      (hsd.hasDerivAt.comp (localPath s' path u)
        (by simpa only [mul_one] using (hasDerivAt_id' (localPath s' path u)).const_mul (√s'))).div_const s'
    rw [h1.deriv, hmul_sq]
    unfold linearRate
    rw [show deriv (slope fast slow fold (inner delta a) (localLevel s' u)) (path (localLevel s' u)) * √s' / s' =
      deriv (slope fast slow fold (inner delta a) (localLevel s' u)) (path (localLevel s' u)) / (s' / √s') by field_simp,
      show s' / √s' = √s' by rw [div_eq_iff hsq.ne', Real.mul_self_sqrt hs0.le]]
  let d_fn : ℝ → ℝ := fun u => driftAt slow fold delta a path (-localLevel s' u)
  have hd_pos (u : ℝ) (hu : |u| ≤ depthPower s' / 2) : 0 < d_fn u :=
    arc.drift_pos box (depth_mem_of_level (hloc_mem u hu))
  have hd_log_deriv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) θ) :
      HasDerivAt (fun t => Real.log (d_fn t)) (-localRate s' (logChange fast slow fold delta a path) u) u := by
    have hab := hmem_u u hu
    have hm := hloc_mem u hab
    have hgood := hd_pos u hab
    have hd_path : HasDerivAt path (slope fast slow fold (inner delta a) (localLevel s' u) (path (localLevel s' u)))
        (localLevel s' u) := arc.equation _ hm
    have hd_l : HasDerivAt (localLevel s') (1 / √s') u := by
      unfold localLevel; simpa only [zero_add, one_div] using ((hasDerivAt_id' u).div_const (√s')).const_add (-s')
    have hd_p_u := hd_path.comp u hd_l
    have hd_s : HasDerivAt (fun t => a - slow (fold + delta * path (localLevel s' t)))
        (-(deriv slow (fold + delta * path (localLevel s' u)) * (delta *
          (slope fast slow fold (inner delta a) (localLevel s' u) (path (localLevel s' u)) * (1 / √s'))))) u := by
      have h1 := ((contDiff_infty_iff_deriv.mp control.smooth).1 _).hasDerivAt.comp u
        ((hd_p_u.const_mul delta).const_add fold)
      exact (h1.const_sub a).congr_deriv (by dsimp only [Function.comp_def])
    have hd_eq : d_fn = fun t => a - slow (fold + delta * path (localLevel s' t)) := by
      funext t; unfold d_fn driftAt speed inner; simp [neg_neg]
    rw [hd_eq] at hgood ⊢
    exact (hd_s.log hgood.ne').congr_deriv (by
      unfold localRate logChange driftAt speed inner; simp only [neg_neg]; field_simp)
  have hcont_resp : ContinuousOn (localRate s' (responseRate fast slow fold delta a path)) (uIcc (0 : ℝ) θ) := by
    have hc : Continuous (fun u => -localLevel s' u) := by unfold localLevel; fun_prop
    have hsub_u : MapsTo (fun u => -localLevel s' u) (uIcc (0 : ℝ) θ) (Icc 0 cap) :=
      fun u hu => depth_mem_of_level (hloc_mem u (hmem_u u hu))
    exact ((arc.response_continuous box shape control).comp hc.continuousOn hsub_u).div_const _
  have hcont_log : ContinuousOn (localRate s' (logChange fast slow fold delta a path)) (uIcc (0 : ℝ) θ) := by
    have hpath_cont : ContinuousOn path (Icc (-cap) 0) :=
      fun clock hc => (arc.equation clock hc).continuousAt.continuousWithinAt
    have hpc : ContinuousOn (fun t => path (localLevel s' t)) (uIcc (0 : ℝ) θ) :=
      hpath_cont.comp (by unfold localLevel; fun_prop : Continuous (localLevel s')).continuousOn
        (fun t ht => hloc_mem t (hmem_u t ht))
    have h1 : ContinuousOn (fun t => delta * deriv slow (fold + delta * path (localLevel s' t))) (uIcc (0 : ℝ) θ) :=
      continuousOn_const.mul ((contDiff_infty_iff_deriv.mp control.smooth).2.continuous.comp_continuousOn
        (continuousOn_const.add (continuousOn_const.mul hpc)))
    have h2 : ContinuousOn (fun t => slope fast slow fold (inner delta a) (localLevel s' t) (path (localLevel s' t))) (uIcc (0 : ℝ) θ) := by
      have hnum : ContinuousOn (fun t => numerator fast fold (inner delta a) (localLevel s' t) (path (localLevel s' t))) (uIcc (0 : ℝ) θ) := by
        unfold numerator inner; simp only [zero_add, one_mul]
        have hl : Continuous (localLevel s') := by unfold localLevel; fun_prop
        exact hl.continuousOn.add ((hpc.pow 2).mul (shape.phi_smooth.continuous.comp_continuousOn
          (continuousOn_const.mul hpc)))
      have hden : ContinuousOn (fun t => speed slow fold (inner delta a) (path (localLevel s' t))) (uIcc (0 : ℝ) θ) := by
        unfold speed inner
        exact continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
          (continuousOn_const.add (continuousOn_const.mul hpc)))
      exact hnum.div hden fun t ht => by simpa only [d_fn, driftAt, neg_neg] using (hd_pos t (hmem_u t ht)).ne'
    have hden' : ContinuousOn d_fn (uIcc (0 : ℝ) θ) := by
      unfold d_fn driftAt speed inner; simp only [neg_neg]
      exact continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
        (continuousOn_const.add (continuousOn_const.mul hpc)))
    have hfull : ContinuousOn (fun t => delta * deriv slow (fold + delta * path (localLevel s' t)) *
        slope fast slow fold (inner delta a) (localLevel s' t) (path (localLevel s' t)) / d_fn t / √s') (uIcc (0 : ℝ) θ) :=
      ((h1.mul h2).div hden' fun t ht => (hd_pos t (hmem_u t ht)).ne').div_const _
    exact hfull.congr fun t _ => by unfold localRate logChange d_fn; simp [neg_neg]
  have hftc : (∫ u in (0 : ℝ)..θ, localRate s' (logChange fast slow fold delta a path) u) =
      Real.log (d_fn 0) - Real.log (d_fn θ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log_deriv hcont_log.neg.intervalIntegrable
    rw [intervalIntegral.integral_neg] at h; linarith only [h]
  have hint_eq : (∫ u in (0 : ℝ)..θ, deriv (fun y => sb.F_cl a (((delta * √s', tau s'), u), y))
      (sb.Y_ind a ((delta * √s', tau s'), u))) =
      (∫ u in (0 : ℝ)..θ, localRate s' (responseRate fast slow fold delta a path) u) +
        (Real.log (d_fn 0) - Real.log (d_fn θ)) := by
    rw [← hftc, ← intervalIntegral.integral_add hcont_resp.intervalIntegrable hcont_log.intervalIntegrable]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [hderiv_F u (hmem_u u hu)]
    have hlr := linearRate_eq shape control (hd_pos u (hmem_u u hu))
    rw [neg_neg] at hlr
    rw [hlr, add_div]; rfl
  have hd0 : d_fn 0 = a - slow fold := by
    unfold d_fn driftAt speed inner localLevel; simp [arc.initial]
  have hd0_pos : 0 < d_fn 0 := hd_pos 0 (by rw [abs_zero]; unfold depthPower; positivity)
  have hdθ_pos : 0 < d_fn θ := hd_pos θ hθ
  rw [arc.local_formula shape control box ⟨hs0, by linarith only [hs0, hscap]⟩ (hloc_mem θ hθ)]
  unfold K_ind
  rw [sb.clA_id ha, hint_eq, Real.exp_add, Real.exp_sub, Real.exp_log hd0_pos, Real.exp_log hdθ_pos, hd0]
  dsimp only [d_fn]
  field_simp [hdθ_pos.ne', (hd0 ▸ hd0_pos).ne']

/-! #### Exact symmetries and autonomous identity -/

theorem F_cl_symm (a : ℝ) (p : Plane) (θ Y : ℝ) :
    sb.F_cl a (((-p.1, -p.2), -θ), -Y) = sb.F_cl a ((p, θ), Y) := by
  unfold F_cl; simp [sb.clR_odd, neg_mul, mul_neg]

theorem Y_ind_symm (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) :
    sb.Y_ind a ((-p.1, -p.2), -θ) = -sb.Y_ind a (p, θ) := by
  have hsm := sb.F_cl_smooth shape control a
  let Z : ℝ → ℝ := fun t => -sb.Y_ind a ((-p.1, -p.2), -t)
  have hZ_ode (t : ℝ) : HasDerivAt Z (sb.F_cl a ((p, t), Z t)) t := by
    have h1 := ((sb.Y_ind_ode shape control a (-p.1, -p.2) (-t)).comp t (hasDerivAt_id' t).neg).neg
    refine h1.congr_deriv ?_
    have := sb.F_cl_symm a p t (Z t)
    dsimp only [Z] at this ⊢; simp only [neg_neg] at this; simpa using this
  have hZ0 : Z 0 = 0 := by simp [Z, sb.Y_ind_zero shape control a (-p.1, -p.2)]
  have hZ_abs (t : ℝ) : |Z t| ≤ 3 := by dsimp [Z]; rw [abs_neg]; exact sb.Y_ind_abs_le shape control a (-p.1, -p.2) (-t)
  by_cases hθ0 : 0 ≤ θ
  · have hreg : BoxRegular (fun t y => sb.F_cl a ((p, t), y)) 0 θ (-3) 3 :=
      (hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp) |>.contDiffOn
    have hZ_eq := le_antisymm
      (hreg.compare hθ0 (fun t _ => hZ_ode t) (fun t _ => sb.Y_ind_ode shape control a p t)
        (by rw [hZ0, sb.Y_ind_zero shape control a p]) (fun t _ => abs_le.mp (hZ_abs t))
        (fun t _ => abs_le.mp (sb.Y_ind_abs_le shape control a p t)) (fun _ _ => le_rfl) (fun _ _ => le_rfl) θ ⟨hθ0, le_rfl⟩)
      (hreg.compare hθ0 (fun t _ => sb.Y_ind_ode shape control a p t) (fun t _ => hZ_ode t)
        (by rw [hZ0, sb.Y_ind_zero shape control a p]) (fun t _ => abs_le.mp (sb.Y_ind_abs_le shape control a p t))
        (fun t _ => abs_le.mp (hZ_abs t)) (fun _ _ => le_rfl) (fun _ _ => le_rfl) θ ⟨hθ0, le_rfl⟩)
    dsimp only [Z] at hZ_eq; linarith only [hZ_eq]
  · push Not at hθ0
    have hreg : BoxRegular (fun t y => sb.F_cl a ((p, -t), -y)) 0 (-θ) (-3) 3 :=
      (hsm.comp ((contDiff_const.prodMk contDiff_fst.neg).prodMk contDiff_snd.neg)).of_le (by simp) |>.contDiffOn
    let Z1 : ℝ → ℝ := fun t => -Z (-t)
    let Z2 : ℝ → ℝ := fun t => -sb.Y_ind a (p, -t)
    have h1 (t : ℝ) : HasDerivAt Z1 (sb.F_cl a ((p, -t), -Z1 t)) t :=
      (((hZ_ode (-t)).comp t (hasDerivAt_id' t).neg).neg).congr_deriv (by simp [Z1])
    have h2 (t : ℝ) : HasDerivAt Z2 (sb.F_cl a ((p, -t), -Z2 t)) t :=
      (((sb.Y_ind_ode shape control a p (-t)).comp t (hasDerivAt_id' t).neg).neg).congr_deriv (by simp [Z2])
    have hZ_eq := le_antisymm
      (hreg.compare (by linarith only [hθ0]) (fun t _ => h1 t) (fun t _ => h2 t)
        (by simp [Z1, Z2, hZ0, sb.Y_ind_zero shape control a p])
        (fun t _ => abs_le.mp (by dsimp [Z1]; rw [abs_neg]; exact hZ_abs (-t)))
        (fun t _ => abs_le.mp (by dsimp [Z2]; rw [abs_neg]; exact sb.Y_ind_abs_le shape control a p (-t)))
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (-θ) ⟨by linarith only [hθ0], le_rfl⟩)
      (hreg.compare (by linarith only [hθ0]) (fun t _ => h2 t) (fun t _ => h1 t)
        (by simp [Z1, Z2, hZ0, sb.Y_ind_zero shape control a p])
        (fun t _ => abs_le.mp (by dsimp [Z2]; rw [abs_neg]; exact sb.Y_ind_abs_le shape control a p (-t)))
        (fun t _ => abs_le.mp (by dsimp [Z1]; rw [abs_neg]; exact hZ_abs (-t)))
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (-θ) ⟨by linarith only [hθ0], le_rfl⟩)
    dsimp only [Z1, Z2, Z] at hZ_eq; simp only [neg_neg] at hZ_eq; linarith only [hZ_eq]

theorem K_ind_symm (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a : ℝ) (p : Plane) (θ : ℝ) :
    sb.K_ind a ((-p.1, -p.2), -θ) = sb.K_ind a (p, θ) := by
  have hdy (u : ℝ) :
      deriv (fun y => sb.F_cl a (((-p.1, -p.2), -u), y)) (sb.Y_ind a ((-p.1, -p.2), -u)) =
        -deriv (fun y => sb.F_cl a ((p, u), y)) (sb.Y_ind a (p, u)) := by
    rw [sb.Y_ind_symm shape control a p u]
    have hfn : (fun y => sb.F_cl a (((-p.1, -p.2), -u), y)) = fun y => sb.F_cl a ((p, u), -y) := by
      funext y; simpa only [neg_neg] using sb.F_cl_symm a p u (-y)
    rw [hfn]
    have hfd : HasDerivAt (fun y => sb.F_cl a ((p, u), y))
        (deriv (fun y => sb.F_cl a ((p, u), y)) (- -sb.Y_ind a (p, u))) (- -sb.Y_ind a (p, u)) :=
      (((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ (fun y => sb.F_cl a ((p, u), y))).differentiable (by simp) _).hasDerivAt
    have hd := hfd.comp (-sb.Y_ind a (p, u)) (hasDerivAt_id' (-sb.Y_ind a (p, u))).neg
    change deriv ((fun y => sb.F_cl a ((p, u), y)) ∘ Neg.neg) (-sb.Y_ind a (p, u)) = _
    simpa only [neg_neg, mul_neg, mul_one] using hd.deriv
  unfold K_ind; congr 2
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u => deriv (fun y => sb.F_cl a (((-p.1, -p.2), u), y)) (sb.Y_ind a ((-p.1, -p.2), u))) (a := (0 : ℝ)) (b := θ)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-θ)] at hcomp
  calc ∫ u in (0 : ℝ)..(-θ), deriv (fun y => sb.F_cl a (((-p.1, -p.2), u), y)) (sb.Y_ind a ((-p.1, -p.2), u))
      = -(∫ u in (0 : ℝ)..θ, deriv (fun y => sb.F_cl a (((-p.1, -p.2), -u), y)) (sb.Y_ind a ((-p.1, -p.2), -u))) := by
        linarith only [hcomp]
    _ = ∫ u in (0 : ℝ)..θ, -deriv (fun y => sb.F_cl a (((-p.1, -p.2), -u), y)) (sb.Y_ind a ((-p.1, -p.2), -u)) :=
        (intervalIntegral.integral_neg).symm
    _ = ∫ u in (0 : ℝ)..θ, deriv (fun y => sb.F_cl a ((p, u), y)) (sb.Y_ind a (p, u)) :=
        intervalIntegral.integral_congr fun u _ => by rw [hdy u, neg_neg]

theorem Y_ind_symm_zero (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a τ' θ : ℝ) : sb.Y_ind a ((0, -τ'), -θ) = -sb.Y_ind a ((0, τ'), θ) := by
  simpa only [neg_zero] using sb.Y_ind_symm shape control a (0, τ') θ

theorem K_ind_symm_zero (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a τ' θ : ℝ) : sb.K_ind a ((0, -τ'), -θ) = sb.K_ind a ((0, τ'), θ) := by
  simpa only [neg_zero] using sb.K_ind_symm shape control a (0, τ') θ

theorem K_ind_autonomous_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (a r θ : ℝ) :
    deriv (fun t => sb.Y_ind a ((r, 0), t)) θ = -sb.K_ind a ((r, 0), θ) := by
  let g : ℝ → ℝ := fun u => deriv (fun y => sb.F_cl a (((r, 0), u), y)) (sb.Y_ind a ((r, 0), u))
  have hg_cont : Continuous g := by
    have hF_d : Continuous (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2) :=
      (contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := fun a' y => sb.F_cl a (a', y))
        (sb.F_cl_smooth shape control a).contDiffAt :
        ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2)).continuous
    exact continuous_iff_continuousAt.mpr fun u => hF_d.continuousAt.comp
      (f := fun t : ℝ => (((r, 0), t), sb.Y_ind a ((r, 0), t)))
      ((continuousAt_const.prodMk continuousAt_id).prodMk
        ((sb.Y_ind_smooth shape control a (r, 0) u).self.continuousAt.comp
          (f := fun t : ℝ => ((r, 0), t)) (continuousAt_const.prodMk continuousAt_id)))
  let h : ℝ → ℝ := fun t => Real.exp (-(∫ u in (0 : ℝ)..t, g u)) * deriv (fun τ => sb.Y_ind a ((r, 0), τ)) t
  have hderiv_zero (t : ℝ) : HasDerivAt h 0 t := by
    have hF_auto (u y : ℝ) : sb.F_cl a (((r, 0), u), y) = sb.F_cl a (((r, 0), 0), y) := by
      unfold F_cl; simp
    have hd_y : deriv (fun τ => sb.Y_ind a ((r, 0), τ)) = fun τ => sb.F_cl a (((r, 0), 0), sb.Y_ind a ((r, 0), τ)) := by
      funext τ; rw [(sb.Y_ind_ode shape control a (r, 0) τ).deriv, hF_auto]
    have hd_y' : HasDerivAt (deriv (fun τ => sb.Y_ind a ((r, 0), τ))) (g t * deriv (fun τ => sb.Y_ind a ((r, 0), τ)) t) t := by
      rw [hd_y]
      have hFd : HasDerivAt (fun y => sb.F_cl a (((r, 0), 0), y))
          (deriv (fun y => sb.F_cl a (((r, 0), 0), y)) (sb.Y_ind a ((r, 0), t))) (sb.Y_ind a ((r, 0), t)) :=
        (((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ ∞ (fun y => sb.F_cl a (((r, 0), 0), y))).differentiable (by simp) _).hasDerivAt
      have hd := hFd.comp t (sb.Y_ind_ode shape control a (r, 0) t)
      refine hd.congr_deriv ?_
      dsimp only [g]; rw [show (fun y => sb.F_cl a (((r, 0), t), y)) = fun y => sb.F_cl a (((r, 0), 0), y) by funext y; exact hF_auto t y, hF_auto]
    have hd_int : HasDerivAt (fun τ => -(∫ u in (0 : ℝ)..τ, g u)) (-g t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).neg
    have hmul := ((Real.hasDerivAt_exp (-(∫ u in (0 : ℝ)..t, g u))).comp t hd_int).mul hd_y'
    exact hmul.congr_deriv (by dsimp only [Function.comp_def]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv_zero t).differentiableAt) (fun t => (hderiv_zero t).deriv) θ 0
  have h0 : h 0 = -(sb.clA a - slow fold)⁻¹ := by
    have hz0 : sb.clZ 0 = 0 := by have := sb.clZ_odd 0; rw [neg_zero] at this; linarith only [this]
    dsimp only [h]; rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul,
      (sb.Y_ind_ode shape control a (r, 0) 0).deriv, sb.Y_ind_zero shape control a (r, 0)]
    unfold F_cl; dsimp only; rw [zero_mul, sb.clW_id 0 (by norm_num), sub_zero, mul_zero, hz0,
      zero_pow (by norm_num), zero_mul, add_zero, add_zero, neg_div, one_div]
  rw [h0] at hconst
  dsimp only [h] at hconst
  have hexp := congrArg (fun x => Real.exp (∫ u in (0 : ℝ)..θ, g u) * x) hconst
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hexp
  rw [hexp]; unfold K_ind; dsimp only; simp only [g, div_eq_mul_inv]; ring

/-! #### Autonomous endpoints `Y_plus`, `Y_minus`, and exponential convergence -/

def Y_plus (s : FoldSplit fast slow fold height order coeff) (r : ℝ) : ℝ :=
  √2 * dslope s.xInv 0 (√2 * r)
def Y_minus (s : FoldSplit fast slow fold height order coeff) (r : ℝ) : ℝ :=
  -√2 * dslope s.xInv 0 (-√2 * r)

theorem Y_plus_smooth (s : FoldSplit fast slow fold height order coeff) : ContDiff ℝ ∞ (Y_plus s) :=
  contDiff_const.mul ((smooth_chord s.xInv_smooth).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)))

theorem Y_minus_smooth (s : FoldSplit fast slow fold height order coeff) : ContDiff ℝ ∞ (Y_minus s) :=
  contDiff_const.mul ((smooth_chord s.xInv_smooth).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)))

theorem Y_plus_mul_eq (s : FoldSplit fast slow fold height order coeff) (r : ℝ) :
    fold + r * Y_plus s r = s.xInv (√2 * r) := by
  by_cases hr : r = 0
  · subst hr; simp [s.xInv_zero]
  · unfold Y_plus
    rw [dslope_of_ne _ (mul_ne_zero (Real.sqrt_pos_of_pos (by norm_num)).ne' hr), slope_def_field, sub_zero, s.xInv_zero]
    field_simp [hr, (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne']
    ring

theorem Y_minus_mul_eq (s : FoldSplit fast slow fold height order coeff) (r : ℝ) :
    fold + r * Y_minus s r = s.xInv (-√2 * r) := by
  by_cases hr : r = 0
  · subst hr; simp [s.xInv_zero]
  · unfold Y_minus
    rw [dslope_of_ne _ (mul_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne') hr),
      slope_def_field, sub_zero, s.xInv_zero]
    field_simp [hr, (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne']
    ring

theorem Y_plus_zero (s : FoldSplit fast slow fold height order coeff) : Y_plus s 0 = √2 := by
  unfold Y_plus; simp [dslope_same, s.xInv_deriv_zero]

theorem Y_minus_zero (s : FoldSplit fast slow fold height order coeff) : Y_minus s 0 = -√2 := by
  unfold Y_minus; simp [dslope_same, s.xInv_deriv_zero]

theorem Y_plus_middle {r : ℝ} (hr0 : 0 < r) (hr : r ≤ sb.r_0) :
    fold + r * Y_plus s r = middle fast fold (height - r ^ 2) := by
  rw [Y_plus_mul_eq s r, ← s.xInv_mid (r ^ 2) ⟨sq_nonneg r, by nlinarith only [sb.r_0_sq_le, hr, hr0]⟩]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr0.le]

theorem Y_minus_left {r : ℝ} (hr0 : 0 < r) (hr : r ≤ sb.r_0) :
    fold + r * Y_minus s r = left fast fold (height - r ^ 2) := by
  rw [Y_minus_mul_eq s r, ← s.xInv_left (r ^ 2) ⟨sq_nonneg r, by nlinarith only [sb.r_0_sq_le, hr, hr0]⟩]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr0.le, neg_mul]

private theorem Y_sign_eq_one (shape : H1 fast fold height) (units : Normalized fast slow fold)
    {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : |r| ≤ sb.r_0) :
    let Y := σ * √2 * dslope s.xInv 0 (σ * √2 * r)
    Y ^ 2 * phi fast fold (r * Y) = 1 ∧ |r * Y| ≤ 2 * sb.r_0 ∧ Y ∈ Icc (1 : ℝ) 2 ∨
      Y ^ 2 * phi fast fold (r * Y) = 1 ∧ |r * Y| ≤ 2 * sb.r_0 ∧ Y ∈ Icc (-2 : ℝ) (-1) := by
  intro Y
  have hsq2_pos : 0 < √2 := Real.sqrt_pos_of_pos (by norm_num)
  have hσ_sq2_ne : σ * √2 ≠ 0 := by rcases hσ with rfl | rfl <;> linarith only [hsq2_pos]
  have hσ_abs : |σ * √2| = √2 := by rcases hσ with rfl | rfl <;> simp
  have hsq2_le : √2 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hr_rz : 6 * sb.r_0 ≤ s.rz / 2 := sb.r_0_le.trans (min_le_right _ _)
  have hz_le : |σ * √2 * r| ≤ s.rz := by
    rw [abs_mul, hσ_abs]
    have hm := mul_le_mul hsq2_le hr (abs_nonneg r) (by norm_num)
    linarith only [hm, hr_rz, sb.r_0_pos]
  have hmul : fold + r * Y = s.xInv (σ * √2 * r) := by
    by_cases hr0 : r = 0
    · subst hr0; simp [s.xInv_zero]
    · dsimp only [Y]
      rw [dslope_of_ne _ (mul_ne_zero hσ_sq2_ne hr0), slope_def_field, sub_zero, s.xInv_zero]
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      field_simp [hr0, hσ_ne, hsq2_pos.ne']; ring
  have heq : Y ^ 2 * phi fast fold (r * Y) = 1 := by
    by_cases hr0 : r = 0
    · subst hr0; dsimp only [Y]; simp only [mul_zero, zero_mul, dslope_same, s.xInv_deriv_zero, mul_one, shape.phi_zero units]
      rcases hσ with rfl | rfl <;> rw [mul_pow] <;> norm_num
    · have hsc := s.signed_xInv (σ * √2 * r) hz_le
      rw [← hmul] at hsc
      have hsq_eq : signedCoord fast fold (fold + r * Y) ^ 2 = (σ * √2 * r) ^ 2 := by rw [hsc]
      have hx_le : |s.xInv (σ * √2 * r) - fold| ≤ s.rx := s.xInv_range _ hz_le
      rw [← hmul, add_sub_cancel_left] at hx_le
      have hphi_pos : 0 ≤ phi fast fold (r * Y) := by
        have := s.phi_in_band (fold + r * Y) (by simpa [add_sub_cancel_left] using hx_le)
        unfold foldBand at this; rw [add_sub_cancel_left] at this; linarith only [this.1]
      unfold signedCoord at hsq_eq
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (by linarith only [hphi_pos])] at hsq_eq
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hsimp : r ^ 2 * (Y ^ 2 * phi fast fold (r * Y)) = r ^ 2 * 1 := by
        have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hrhs : (σ * √2 * r) ^ 2 = 2 * r ^ 2 := by
          rw [mul_pow, mul_pow, hσ2, h2, one_mul]
        rw [hrhs] at hsq_eq; linarith only [hsq_eq]
      exact mul_left_cancel₀ (pow_ne_zero 2 hr0) hsimp
  have hY_sq : Y ^ 2 ∈ Icc (1 : ℝ) 4 := by
    have hphi_b : phi fast fold (r * Y) ∈ Icc (9 / 20) (11 / 20) := by
      have hY_abs_le : |r * Y| ≤ 6 * sb.r_0 := by
        by_cases hr0 : r = 0
        · subst hr0; simp [sb.r_0_pos.le]
        · have hsc := s.signed_xInv (σ * √2 * r) hz_le
          rw [← hmul] at hsc; unfold signedCoord at hsc; rw [add_sub_cancel_left] at hsc
          have hlo : 1 / 4 ≤ phi fast fold (r * Y) := by
            have := s.phi_in_band (fold + r * Y) (by rw [hmul]; exact s.xInv_range _ hz_le)
            unfold foldBand at this; rw [add_sub_cancel_left] at this; linarith only [this.1]
          have hsq_p : 1 / 2 ≤ √(2 * phi fast fold (r * Y)) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_le_sqrt (by linarith only [hlo])
          have hab := congrArg abs hsc
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul (σ * √2) r, hσ_abs] at hab
          have h1 : (1 / 2) * |r * Y| ≤ √2 * |r| := by nlinarith only [hab, hsq_p, abs_nonneg (r * Y)]
          have h2 : √2 * |r| ≤ 2 * sb.r_0 := mul_le_mul hsq2_le hr (abs_nonneg r) (by norm_num)
          linarith only [h1, h2, sb.r_0_pos]
      exact sb.phi_band _ hY_abs_le
    exact ⟨by nlinarith only [heq, hphi_b.2, sq_nonneg Y], by nlinarith only [heq, hphi_b.1, sq_nonneg Y]⟩
  have hY_abs : |Y| ≤ 2 := by nlinarith only [hY_sq.2, sq_abs Y, abs_nonneg Y]
  have hrY : |r * Y| ≤ 2 * sb.r_0 := by
    rw [abs_mul]; exact (mul_le_mul hr hY_abs (abs_nonneg Y) sb.r_0_pos.le).trans_eq (by ring)
  by_cases hpos : 0 ≤ Y
  · left; exact ⟨heq, hrY, ⟨by nlinarith only [hY_sq.1, hpos], by linarith only [(abs_le.mp hY_abs).2]⟩⟩
  · right; exact ⟨heq, hrY, ⟨by linarith only [(abs_le.mp hY_abs).1], by nlinarith only [hY_sq.1, hpos]⟩⟩

theorem Y_plus_spec (shape : H1 fast fold height) (units : Normalized fast slow fold)
    {r : ℝ} (hr : |r| ≤ sb.r_0) :
    Y_plus s r ^ 2 * phi fast fold (r * Y_plus s r) = 1 ∧ Y_plus s r ∈ Icc (1 : ℝ) 2 := by
  have hcont : ContinuousOn (Y_plus s) (Icc (-sb.r_0) sb.r_0) := (Y_plus_smooth s).continuous.continuousOn
  have hrew_y (y : ℝ) : (1 : ℝ) * √2 * dslope s.xInv 0 (1 * √2 * y) = Y_plus s y := by unfold Y_plus; simp
  have hpos_mem (x : ℝ) (hx : x ∈ Icc (-sb.r_0) sb.r_0) :
      Y_plus s x ^ 2 * phi fast fold (x * Y_plus s x) = 1 ∧ Y_plus s x ∈ Icc (1 : ℝ) 2 := by
    have h0 : Y_plus s 0 = √2 := Y_plus_zero s
    have hconn : ∀ y ∈ Icc (-sb.r_0) sb.r_0, Y_plus s y ≠ 0 := fun y hy => by
      have h := sb.Y_sign_eq_one shape units (Or.inl rfl) (abs_le.mpr hy)
      simp only [hrew_y] at h
      rcases h with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2⟩
      · linarith only [h1]
      · linarith only [h2]
    have hsign : 0 < Y_plus s x := by
      by_contra hnp; push Not at hnp
      have h0p : 0 < Y_plus s 0 := by rw [h0]; positivity
      have hx_ne : Y_plus s x ≠ 0 := hconn x hx
      have hlt : Y_plus s x < 0 := lt_of_le_of_ne hnp hx_ne
      by_cases hxr : 0 ≤ x
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxr (hcont.mono (Icc_subset_Icc (by linarith only [sb.r_0_pos]) hx.2)) ⟨hlt.le, h0p.le⟩
        exact hconn z ⟨by linarith only [hz.1, sb.r_0_pos], hz.2.trans hx.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (le_of_not_ge hxr) (hcont.mono (Icc_subset_Icc hx.1 sb.r_0_pos.le)) ⟨hlt.le, h0p.le⟩
        exact hconn z ⟨hx.1.trans hz.1, hz.2.trans sb.r_0_pos.le⟩ hz0
    have h := sb.Y_sign_eq_one shape units (Or.inl rfl) (abs_le.mpr hx)
    simp only [hrew_y] at h
    rcases h with ⟨heq, _, hmem⟩ | ⟨_, _, _, h2⟩
    · exact ⟨heq, hmem⟩
    · linarith only [hsign, h2]
  exact hpos_mem r (abs_le.mp hr)

theorem Y_minus_spec (shape : H1 fast fold height) (units : Normalized fast slow fold)
    {r : ℝ} (hr : |r| ≤ sb.r_0) :
    Y_minus s r ^ 2 * phi fast fold (r * Y_minus s r) = 1 ∧ Y_minus s r ∈ Icc (-2 : ℝ) (-1) := by
  have heq_m : Y_minus s r = -Y_plus s (-r) := by unfold Y_minus Y_plus; ring_nf
  have h := sb.Y_plus_spec shape units (r := -r) (by rwa [abs_neg])
  rw [heq_m]
  exact ⟨by simpa [mul_neg, neg_mul] using h.1, ⟨by linarith only [h.2.2], by linarith only [h.2.1]⟩⟩

theorem F_cl_Y_minus_zero (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (a : ℝ) {r : ℝ} (hr : |r| ≤ sb.r_0) (θ : ℝ) :
    sb.F_cl a (((r, 0), θ), Y_minus s r) = 0 := by
  have ⟨heq, hmem⟩ := sb.Y_minus_spec shape units hr
  have hz : |r * Y_minus s r| ≤ 5 * sb.r_0 := by
    rw [abs_mul]; have hm := mul_le_mul hr (abs_le.mpr ⟨hmem.1, by linarith only [hmem.2]⟩ : |Y_minus s r| ≤ 2) (abs_nonneg _) sb.r_0_pos.le
    linarith only [hm, sb.r_0_pos]
  unfold F_cl; dsimp only
  rw [zero_mul, sb.clW_id 0 (by norm_num), sub_zero, sb.clR_id hr, sb.clZ_id hz, heq, neg_add_cancel, zero_div]

theorem F_cl_Y_plus_zero (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (a : ℝ) {r : ℝ} (hr : |r| ≤ sb.r_0) (θ : ℝ) :
    sb.F_cl a (((r, 0), θ), Y_plus s r) = 0 := by
  have ⟨heq, hmem⟩ := sb.Y_plus_spec shape units hr
  have hz : |r * Y_plus s r| ≤ 5 * sb.r_0 := by
    rw [abs_mul]; have hm := mul_le_mul hr (abs_le.mpr ⟨by linarith only [hmem.1], hmem.2⟩ : |Y_plus s r| ≤ 2) (abs_nonneg _) sb.r_0_pos.le
    linarith only [hm, sb.r_0_pos]
  unfold F_cl; dsimp only
  rw [zero_mul, sb.clW_id 0 (by norm_num), sub_zero, sb.clR_id hr, sb.clZ_id hz, heq, neg_add_cancel, zero_div]

theorem Y_ind_end_exp_conv (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ C_end ≥ 1, ∀ a r Θ, |r| ≤ sb.r_0 → 3 ≤ Θ →
      ∀ k ≤ 2,
        |iteratedDeriv k (fun t => sb.Y_ind a ((r, 0), t) - Y_minus s r) Θ| ≤
          C_end * Real.exp (-(Θ / 8)) ∧
        |iteratedDeriv k (fun t => sb.Y_ind a ((r, 0), -t) - Y_plus s r) Θ| ≤
          C_end * Real.exp (-(Θ / 8)) := by
  obtain ⟨M_F, hMF, hF_bd⟩ := sb.F_cl_evalPartial_bound shape control
  let C_0 : ℝ := 3 * Real.exp (3 / 8)
  let C_end : ℝ := max (C_0 * max 1 (max M_F (M_F ^ 2))) 1
  have hM_bd (a r t Y : ℝ) (hY : |Y| ≤ 3) :
      |deriv (fun y => sb.F_cl a (((r, 0), t), y)) Y| ≤ M_F := by
    have h := hF_bd a (r, 0) 0 Y hY [] 1 (by simp) (by simp)
    have hauto : (fun y => sb.F_cl a (((r, 0), t), y)) = fun y => sb.F_cl a (((r, 0), 0), y) := by
      funext y; unfold F_cl; simp
    rw [hauto]; simpa [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm] using h
  have hdecay (a r Θ : ℝ) (hr : |r| ≤ sb.r_0) (hΘ : 3 ≤ Θ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      let y_inf := if σ = 1 then Y_minus s r else Y_plus s r
      ∀ k ≤ 2, |iteratedDeriv k (fun t => sb.Y_ind a ((r, 0), σ * t) - y_inf) Θ| ≤
        C_end * Real.exp (-(Θ / 8)) := by
    intro y_inf
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let e : ℝ → ℝ := fun t => σ * (sb.Y_ind a ((r, 0), σ * t) - y_inf)
    have hmem_e (t : ℝ) (ht : 3 ≤ t) :
        σ * sb.Y_ind a ((r, 0), σ * t) ∈ Icc (-3 : ℝ) (-1 / 2) ∧ σ * y_inf ∈ Icc (-3 : ℝ) (-1 / 2) := by
      rcases hσ with rfl | rfl
      · have h1 := sb.Y_ind_escape_pos shape control a (r, 0) ht
        have h2 := (sb.Y_minus_spec shape units hr).2
        simp only [y_inf, ↓reduceIte, one_mul]
        exact ⟨h1, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
      · have h1 := sb.Y_ind_escape_neg shape control a (r, 0) (by linarith only [ht] : -t ≤ -3)
        have h2 := (sb.Y_plus_spec shape units hr).2
        simp only [y_inf, show ¬((-1 : ℝ) = 1) by norm_num, ↓reduceIte, neg_mul, one_mul]
        exact ⟨⟨by linarith only [h1.2], by linarith only [h1.1]⟩, ⟨by linarith only [h2.2], by linarith only [h2.1]⟩⟩
    have hf_zero (t : ℝ) : sb.F_cl a (((r, 0), σ * t), y_inf) = 0 := by
      rcases hσ with rfl | rfl
      · simp only [y_inf, ↓reduceIte]; exact sb.F_cl_Y_minus_zero shape units a hr _
      · simp only [y_inf, show ¬((-1 : ℝ) = 1) by norm_num, ↓reduceIte]; exact sb.F_cl_Y_plus_zero shape units a hr _
    have he_ode (t : ℝ) : HasDerivAt e (sb.F_cl a (((r, 0), σ * t), sb.Y_ind a ((r, 0), σ * t)) -
        sb.F_cl a (((r, 0), σ * t), y_inf)) t := by
      have hd := (((sb.Y_ind_ode shape control a (r, 0) (σ * t)).comp t
        (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul σ)).sub_const y_inf).const_mul σ
      refine hd.congr_deriv ?_
      rw [hf_zero t, sub_zero]
      calc σ * (sb.F_cl a (((r, 0), σ * t), sb.Y_ind a ((r, 0), σ * t)) * σ)
          = (σ * σ) * sb.F_cl a (((r, 0), σ * t), sb.Y_ind a ((r, 0), σ * t)) := by ring
        _ = sb.F_cl a (((r, 0), σ * t), sb.Y_ind a ((r, 0), σ * t)) := by rw [hσ2, one_mul]
    have hcontract_e (t : ℝ) (ht : 3 ≤ t) : e t * deriv e t ≤ -(1 / 8) * e t ^ 2 := by
      let y1 := σ * sb.Y_ind a ((r, 0), σ * t)
      let y2 := σ * y_inf
      have ⟨h1, h2⟩ := hmem_e t ht
      let G : ℝ → ℝ := fun w => sb.F_cl a (((r, 0), σ * t), σ * w)
      have hG_diff : Differentiable ℝ G :=
        ((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))).differentiable (by simp)
      have hG_d (w : ℝ) (hw : w ∈ Icc (-3 : ℝ) (-1 / 2)) : deriv G w ≤ -(1 / 8) := by
        have hcomp : HasDerivAt G (deriv (fun y => sb.F_cl a (((r, 0), σ * t), y)) (σ * w) * σ) w :=
          ((((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id) :
            ContDiff ℝ ∞ (fun y => sb.F_cl a (((r, 0), σ * t), y))).differentiable (by simp) (σ * w)).hasDerivAt.comp w
            (by simpa only [mul_one] using (hasDerivAt_id' w).const_mul σ))
        rw [hcomp.deriv]
        rcases hσ with rfl | rfl
        · have h := (sb.F_cl_contract shape control a (r, 0) (1 * t)).1 w hw; simp only [one_mul] at h ⊢; linarith only [h]
        · have hc := (sb.F_cl_contract shape control a (r, 0) (-1 * t)).2 (-w) ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
          simp only [neg_mul, one_mul, mul_neg, mul_one] at hc ⊢; linarith only [hc]
      have hmv (u v : ℝ) (hu : u ∈ Icc (-3 : ℝ) (-1 / 2)) (hv : v ∈ Icc (-3 : ℝ) (-1 / 2)) (huv : u ≤ v) :
          G v - G u ≤ -(1 / 8) * (v - u) := by
        rcases huv.eq_or_lt with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope G hlt hG_diff.continuous.continuousOn hG_diff.differentiableOn
          have hξ_m : ξ ∈ Icc (-3 : ℝ) (-1 / 2) := ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
          have hd := hG_d ξ hξ_m
          rw [hξ_eq, div_le_iff₀ (by linarith only [hlt])] at hd
          exact hd
      have hG_eq : G y1 - G y2 = deriv e t := by
        rw [(he_ode t).deriv]; dsimp only [G, y1, y2]
        rw [← mul_assoc σ, hσ2, one_mul, ← mul_assoc σ, hσ2, one_mul]
      rw [← hG_eq, show e t = y1 - y2 by dsimp [e, y1, y2]; ring]
      rcases le_or_gt y2 y1 with hle | hlt
      · have hstep := hmv y2 y1 h2 h1 hle
        nlinarith only [hstep, hle]
      · have hstep := hmv y1 y2 h1 h2 hlt.le
        nlinarith only [hstep, hlt]
    let L : ℝ → ℝ := fun t => Real.exp (t / 4) * e t ^ 2
    have hL_deriv (t : ℝ) : HasDerivAt L (Real.exp (t / 4) * (1 / 4 * e t ^ 2 + 2 * (e t * deriv e t))) t := by
      have h1 : HasDerivAt (fun τ => Real.exp (τ / 4)) (Real.exp (t / 4) * (1 / 4)) t :=
        ((Real.hasDerivAt_exp (t / 4)).comp t ((hasDerivAt_id' t).div_const 4)).congr_of_eventuallyEq (.of_forall fun _ => rfl)
      have h2 : HasDerivAt (fun τ => e τ ^ 2) (2 * e t * deriv e t) t := by
        have h := (he_ode t).pow 2
        rw [(he_ode t).deriv]
        exact h.congr_deriv (by norm_num)
      exact (h1.mul h2).congr_deriv (by ring)
    have hL_anti : AntitoneOn L (Ici (3 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 3)
        (fun t _ => (hL_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hL_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht3 : 3 ≤ t := (interior_Ici (a := (3 : ℝ)) ▸ ht).le
      rw [(hL_deriv t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hcontract_e t ht3])
    have he_sq_le : e Θ ^ 2 ≤ C_0 ^ 2 * Real.exp (-(Θ / 4)) := by
      have hL := hL_anti (show (3 : ℝ) ∈ Ici 3 from le_rfl) (show Θ ∈ Ici 3 from hΘ) hΘ
      dsimp only [L] at hL
      have he3 : |e 3| ≤ 3 := by
        have ⟨h1, h2⟩ := hmem_e 3 le_rfl
        have : e 3 = σ * sb.Y_ind a ((r, 0), σ * 3) - σ * y_inf := by dsimp [e]; ring
        rw [this]; exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
      have he3_sq : e 3 ^ 2 ≤ 9 := by nlinarith only [(abs_le.mp he3).1, (abs_le.mp he3).2]
      have hmul := mul_le_mul_of_nonneg_left hL (Real.exp_pos (-(Θ / 4))).le
      rw [← mul_assoc, ← Real.exp_add, show -(Θ / 4) + Θ / 4 = 0 by ring, Real.exp_zero, one_mul] at hmul
      calc e Θ ^ 2 ≤ Real.exp (-(Θ / 4)) * (Real.exp (3 / 4) * 9) :=
            hmul.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he3_sq (Real.exp_pos _).le) (Real.exp_pos _).le)
        _ = C_0 ^ 2 * Real.exp (-(Θ / 4)) := by
            have hC0 : C_0 ^ 2 = 9 * Real.exp (3 / 4) := by
              unfold C_0; rw [mul_pow, ← Real.exp_nat_mul]; norm_num
            rw [hC0]; ring
    have he0 : |e Θ| ≤ C_0 * Real.exp (-(Θ / 8)) := by
      have hnn : 0 ≤ C_0 * Real.exp (-(Θ / 8)) := by unfold C_0; positivity
      have hsq : |e Θ| ^ 2 ≤ (C_0 * Real.exp (-(Θ / 8))) ^ 2 := by
        calc |e Θ| ^ 2 = e Θ ^ 2 := sq_abs (e Θ)
          _ ≤ C_0 ^ 2 * Real.exp (-(Θ / 4)) := he_sq_le
          _ = (C_0 * Real.exp (-(Θ / 8))) ^ 2 := by
              rw [mul_pow C_0, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(Θ / 8)) = -(Θ / 4) by push_cast; ring]
      nlinarith only [hsq, hnn, abs_nonneg (e Θ)]
    have he_d1 : |deriv e Θ| ≤ M_F * |e Θ| := by
      rw [(he_ode Θ).deriv]
      let f : ℝ → ℝ := fun y => sb.F_cl a (((r, 0), σ * Θ), y)
      have hf_diff : Differentiable ℝ f :=
        ((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      by_cases heq : sb.Y_ind a ((r, 0), σ * Θ) = y_inf
      · simp only [heq, sub_self, abs_zero]; positivity
      · have hy1 : |sb.Y_ind a ((r, 0), σ * Θ)| ≤ 3 := sb.Y_ind_abs_le shape control a (r, 0) (σ * Θ)
        have hy2 : |y_inf| ≤ 3 := by
          have h2 := (hmem_e Θ hΘ).2
          have h2' : |σ * y_inf| ≤ 3 := abs_le.mpr ⟨h2.1, by linarith only [h2.2]⟩
          rwa [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul] at h2'
        have hmv : ∃ ξ, |ξ| ≤ 3 ∧ f (sb.Y_ind a ((r, 0), σ * Θ)) - f y_inf = deriv f ξ * (sb.Y_ind a ((r, 0), σ * Θ) - y_inf) := by
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope f hlt hf_diff.continuous.continuousOn hf_diff.differentiableOn
            refine ⟨ξ, abs_le.mpr ⟨by linarith only [(abs_le.mp hy1).1, hξ.1], by linarith only [(abs_le.mp hy2).2, hξ.2]⟩, ?_⟩
            rw [hξe]; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
          · obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope f hgt hf_diff.continuous.continuousOn hf_diff.differentiableOn
            refine ⟨ξ, abs_le.mpr ⟨by linarith only [(abs_le.mp hy2).1, hξ.1], by linarith only [(abs_le.mp hy1).2, hξ.2]⟩, ?_⟩
            rw [hξe]; field_simp [sub_ne_zero.mpr (ne_of_gt hgt)]
        obtain ⟨ξ, hξb, hξe⟩ := hmv
        rw [show sb.F_cl a (((r, 0), σ * Θ), sb.Y_ind a ((r, 0), σ * Θ)) - sb.F_cl a (((r, 0), σ * Θ), y_inf) = f _ - f y_inf from rfl,
          hξe, abs_mul]
        have hσ_e : |sb.Y_ind a ((r, 0), σ * Θ) - y_inf| = |e Θ| := by
          dsimp [e]; rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
        rw [hσ_e]
        exact mul_le_mul_of_nonneg_right (hM_bd a r (σ * Θ) ξ hξb) (abs_nonneg _)
    have he_d2 : |iteratedDeriv 2 e Θ| ≤ M_F ^ 2 * |e Θ| := by
      have hde_fn : deriv e = fun t => sb.F_cl a (((r, 0), 0), sb.Y_ind a ((r, 0), σ * t)) := by
        funext t; rw [(he_ode t).deriv, hf_zero t, sub_zero]; unfold F_cl; simp
      rw [iteratedDeriv_succ, iteratedDeriv_one, hde_fn]
      have hFd : HasDerivAt (fun y => sb.F_cl a (((r, 0), 0), y))
          (deriv (fun y => sb.F_cl a (((r, 0), 0), y)) (sb.Y_ind a ((r, 0), σ * Θ))) (sb.Y_ind a ((r, 0), σ * Θ)) :=
        (((sb.F_cl_smooth shape control a).comp (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ ∞ (fun y => sb.F_cl a (((r, 0), 0), y))).differentiable (by simp) _).hasDerivAt
      have hd_y := (sb.Y_ind_ode shape control a (r, 0) (σ * Θ)).comp Θ
        (by simpa only [mul_one] using (hasDerivAt_id' Θ).const_mul σ)
      have hd_comp : HasDerivAt (fun t => sb.F_cl a (((r, 0), 0), sb.Y_ind a ((r, 0), σ * t)))
          (deriv (fun y => sb.F_cl a (((r, 0), 0), y)) (sb.Y_ind a ((r, 0), σ * Θ)) *
            (sb.F_cl a (((r, 0), σ * Θ), sb.Y_ind a ((r, 0), σ * Θ)) * σ)) Θ :=
        (hFd.comp Θ hd_y).congr_of_eventuallyEq (.of_forall fun _ => rfl)
      rw [hd_comp.deriv, abs_mul, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, mul_one]
      have hF_eq : |sb.F_cl a (((r, 0), σ * Θ), sb.Y_ind a ((r, 0), σ * Θ))| = |deriv e Θ| := by
        rw [(he_ode Θ).deriv, hf_zero Θ, sub_zero]
      rw [hF_eq]
      calc |deriv (fun y => sb.F_cl a (((r, 0), 0), y)) (sb.Y_ind a ((r, 0), σ * Θ))| * |deriv e Θ|
          ≤ M_F * (M_F * |e Θ|) :=
            mul_le_mul (hM_bd a r 0 _ (sb.Y_ind_abs_le shape control a (r, 0) (σ * Θ))) he_d1 (abs_nonneg _) (by linarith only [hMF])
        _ = M_F ^ 2 * |e Θ| := by ring
    intro k hk
    have he_eq : (fun t => sb.Y_ind a ((r, 0), σ * t) - y_inf) = fun t => σ * e t := by
      funext t; dsimp [e]; rw [← mul_assoc, hσ2, one_mul]
    rw [he_eq, iteratedDeriv_const_mul σ (by
      have hsm : ContDiff ℝ ∞ e := contDiff_const.mul
        ((contDiff_iff_contDiffAt.mpr fun t =>
          (sb.Y_ind_smooth shape control a (r, 0) (σ * t)).self.comp t (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))).sub contDiff_const)
      exact hsm.contDiffAt.of_le (by simp)), abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    have hC0_nn : 0 ≤ C_0 := by unfold C_0; positivity
    interval_cases k
    · rw [iteratedDeriv_zero]
      exact he0.trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right hC0_nn (le_max_left _ _)).trans (le_max_left _ _)) (Real.exp_pos _).le)
    · rw [iteratedDeriv_one]
      exact (he_d1.trans (mul_le_mul_of_nonneg_left he0 (by linarith only [hMF]))).trans (by
        rw [← mul_assoc, mul_comm M_F C_0]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hC0_nn).trans (le_max_left _ _))
          (Real.exp_pos _).le)
    · exact (he_d2.trans (mul_le_mul_of_nonneg_left he0 (sq_nonneg M_F))).trans (by
        rw [← mul_assoc, mul_comm (M_F ^ 2) C_0]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hC0_nn).trans (le_max_left _ _))
          (Real.exp_pos _).le)
  exact ⟨C_end, le_max_right _ _, fun a r Θ hr hΘ k hk =>
    ⟨by simpa only [one_mul, ↓reduceIte] using hdecay a r Θ hr hΘ (Or.inl rfl) k hk,
     by simpa only [neg_mul, one_mul, show ¬((-1 : ℝ) = 1) by norm_num, ↓reduceIte] using hdecay a r Θ hr hΘ (Or.inr rfl) k hk⟩⟩

end ScaledBox
end LongestPeriod.Passage
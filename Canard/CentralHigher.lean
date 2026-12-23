module

public import Canard.RightBranchHigher
public import Canard.MiddleBranchHigher
public import Canard.RegularCenter
public import Canard.CentralClosing

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical
namespace LongestPeriod.Central
open LongestPeriod.Higher LongestPeriod.Branch

/-! ### Helpers: `deriv` of `outwardRate`, `snd`-slice bound, and compact bound -/

theorem deriv_outwardRate {fast slow : ℝ → ℝ} {eps bias side t w : ℝ} (hw : w ≠ 0) :
    deriv (fun z => outwardRate fast slow eps bias side t z) w =
      variation slow eps bias side (fun _ => w) (fun _ => w) t := by
  have hd : HasDerivAt (fun z => outwardRate fast slow eps bias side t z)
      (side * (((bias - slow (side * t)) * -(w ^ 2)⁻¹) / eps)) w := by
    unfold outwardRate vector
    have h1 := ((hasDerivAt_inv hw).const_mul (bias - slow (side * t))).const_add (deriv fast (side * t))
    exact (h1.div_const eps).const_mul side
  rw [hd.deriv]
  unfold variation
  ring

theorem evalPartial_snd_only_bound {F : Plane → ℝ} {p : Plane} {w M : ℝ} {K : ℕ}
    (hF : SmoothAt F (p.2, w)) (_hM : 0 ≤ M)
    (hbf : ∀ j k, j + k ≤ K → |partialXY j k F (p.2, w)| ≤ M)
    (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ K) :
    |evalPartial (fun qz : Plane × ℝ => F (qz.1.2, qz.2)) α β p w| ≤ M * prodNorm α := by
  have hpush : ∀ (γ : List Plane) (y : Plane), SmoothAt F (y.2, w) →
      dirDeriv γ (fun q => iteratedDeriv β (fun z => F (q.2, z)) w) y =
        (γ.map Prod.snd).prod * partialXY γ.length β F (y.2, w) := by
    intro γ
    induction γ with
    | nil =>
      intro y hy
      simp only [dirDeriv, List.map_nil, List.prod_nil, one_mul, List.length_nil, partialXY, partialList,
        List.replicate_zero, List.nil_append]
      have hrep : ∀ (m : ℕ) (b z : ℝ), SmoothAt F (b, z) →
          iteratedDeriv m (fun z' => F (b, z')) z = dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) F (b, z) := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro b z hbz
          rw [iteratedDeriv_succ]
          have hct : ContinuousAt (fun z' : ℝ => (b, z')) z := continuousAt_const.prodMk continuousAt_id
          have hn : iteratedDeriv m (fun z' => F (b, z')) =ᶠ[𝓝 z]
              fun z' => dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) F (b, z') :=
            (hct.tendsto.eventually hbz.eventually).mono fun z' hz' => ihm b z' hz'
          rw [hn.deriv_eq]
          have hsm : SmoothAt (dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) F) (b, z) := dirDeriv_smooth hbz
          have hfd := (hsm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
            ((hasDerivAt_const z b).prodMk (hasDerivAt_id' z))
          rw [show (fun z' => dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) F (b, z')) =
            (dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) F) ∘ fun z' => (b, z') from rfl, hfd.deriv]
          simp [List.replicate_succ, dirDeriv]
      exact hrep β y.2 w hy
    | cons v vs ih =>
      intro y hy
      have hct : ContinuousAt (fun q : Plane => (q.2, w)) y := continuousAt_snd.prodMk continuousAt_const
      have hn : dirDeriv vs (fun q => iteratedDeriv β (fun z => F (q.2, z)) w) =ᶠ[𝓝 y]
          fun q => (vs.map Prod.snd).prod * partialXY vs.length β F (q.2, w) :=
        (hct.tendsto.eventually hy.eventually).mono fun q hq => ih q hq
      change fderiv ℝ (dirDeriv vs (fun q => iteratedDeriv β (fun z => F (q.2, z)) w)) y v = _
      rw [hn.fderiv_eq]
      have hsm_p : SmoothAt (partialXY vs.length β F) (y.2, w) := dirDeriv_smooth hy
      have hfd := (((hsm_p.self.differentiableAt (by simp)).hasFDerivAt).comp y
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y) |>.prodMk (hasFDerivAt_const w y)) :
          HasFDerivAt (fun q : Plane => partialXY vs.length β F (q.2, w)) _ y).const_mul (vs.map Prod.snd).prod
      have hval := congrArg (fun L => L v) hfd.fderiv
      have hval' : fderiv ℝ (fun q : Plane => (vs.map Prod.snd).prod * partialXY vs.length β F (q.2, w)) y v =
          (vs.map Prod.snd).prod * fderiv ℝ (partialXY vs.length β F) (y.2, w) (v.2, 0) := by
        simpa only [partialXY, Function.comp_def, smul_eq_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          zero_apply, smul_apply] using hval
      have hsc : (v.2, (0 : ℝ)) = v.2 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hval', hsc, map_smul, smul_eq_mul, List.map_cons, List.prod_cons, List.length_cons]
      have hstep : fderiv ℝ (partialXY vs.length β F) (y.2, w) (1, 0) = partialXY (vs.length + 1) β F (y.2, w) := by
        simp only [partialXY, partialList, List.replicate_succ, List.cons_append]; rfl
      rw [hstep]; ring
  have hprod_le : ∀ γ : List Plane, |(γ.map Prod.snd).prod| ≤ prodNorm γ := by
    intro γ
    induction γ with
    | nil => simp [prodNorm]
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
      exact mul_le_mul (norm_snd_le v) ih (abs_nonneg _) (norm_nonneg v)
  rw [evalPartial, hpush α p hF, abs_mul]
  calc |(α.map Prod.snd).prod| * |partialXY α.length β F (p.2, w)|
      ≤ prodNorm α * M := mul_le_mul (hprod_le α) (hbf α.length β hαβ) (abs_nonneg _) (prodNorm_nonneg α)
    _ = M * prodNorm α := mul_comm _ _

theorem evalPartial_snd_only_zero {F : Plane → ℝ} {p : Plane} {w : ℝ}
    (hF : SmoothAt F (p.2, w)) {α : List Plane} {β : ℕ} (hd : hasDamped isFirstDir α) :
    evalPartial (fun qz : Plane × ℝ => F (qz.1.2, qz.2)) α β p w = 0 := by
  have hsm : SmoothAt (fun qz : Plane × ℝ => F (qz.1.2, qz.2)) (p, w) :=
    hF.comp (f := fun qz : Plane × ℝ => (qz.1.2, qz.2))
      (((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).prodMk
        (SmoothAt.of_contDiff contDiff_snd))
  rw [evalPartial_eq_dirDeriv hsm]
  obtain ⟨v, hv, hvd⟩ := hd
  refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun u : Plane => (u, (0 : ℝ))) hv)) hsm ?_
  filter_upwards [hsm.eventually] with qz hqz
  have hconst : (fun τ : ℝ => F ((qz + τ • (v, 0)).1.2, (qz + τ • (v, 0)).2)) = fun _ => F (qz.1.2, qz.2) := by
    funext τ; simp [hvd.1]
  have hline : HasDerivAt (fun τ : ℝ => qz + τ • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v, (0 : ℝ)) : Plane × ℝ)).const_add qz
  have hfd_q : HasFDerivAt (fun qz' : Plane × ℝ => F (qz'.1.2, qz'.2))
      (fderiv ℝ (fun qz' : Plane × ℝ => F (qz'.1.2, qz'.2)) qz) (qz + (0 : ℝ) • (v, (0 : ℝ))) := by
    simpa only [zero_smul, add_zero] using (hqz.self.differentiableAt (by simp)).hasFDerivAt
  have hd1 : HasDerivAt (fun τ : ℝ => F ((qz + τ • (v, 0)).1.2, (qz + τ • (v, 0)).2))
      (fderiv ℝ (fun qz' : Plane × ℝ => F (qz'.1.2, qz'.2)) qz (v, 0)) 0 := by
    simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
  have hd0 : HasDerivAt (fun τ : ℝ => F ((qz + τ • (v, 0)).1.2, (qz + τ • (v, 0)).2)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  exact hd1.unique hd0

private theorem compact_outward_bound {fast slow : ℝ → ℝ} {fold height lower upper cap low high side : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hlow : 0 < low) (hlow_le : low ≤ high) (hcap : 0 ≤ cap) (K : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 cap, ∀ bias ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc low high,
      ∀ α : List Plane, ∀ β : ℕ, 1 ≤ α.length + β → α.length + β ≤ K →
        |evalPartial (fun qz : Plane × ℝ =>
          side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) α β
            (0, bias) w| ≤ M * prodNorm α := by
  let H : Plane × ℝ → ℝ := fun bwt =>
    side * (deriv fast (side * bwt.2) + (bwt.1.1 - slow (side * bwt.2)) / bwt.1.2)
  let Kset : Set (Plane × ℝ) := (Icc (-1 : ℝ) 1 ×ˢ Icc low high) ×ˢ Icc 0 cap
  have hKc : IsCompact Kset := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hH_sm : ∀ x ∈ Kset, SmoothAt H x := by
    intro x hx
    have hw_pos : 0 < x.1.2 := hlow.trans_le hx.1.2.1
    have hopen : IsOpen {y : Plane × ℝ | 0 < y.1.2} := isOpen_lt continuous_const continuous_fst.snd
    have := (contDiff_infty_iff_deriv.mp shape.smooth).2
    have := control.smooth
    filter_upwards [hopen.mem_nhds hw_pos] with y hy
    have hne : y.1.2 ≠ 0 := hy.ne'
    unfold H; fun_prop (disch := assumption)
  have hsingle (j k : ℕ) : ∃ B ≥ 0, ∀ x ∈ Kset,
      |dirDeriv (List.replicate j (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ++
        List.replicate k (((0 : ℝ), (1 : ℝ)), (0 : ℝ))) H x| ≤ B := by
    let vs := List.replicate j ((((1 : ℝ), (0 : ℝ)), (0 : ℝ)) : Plane × ℝ) ++
      List.replicate k ((((0 : ℝ), (1 : ℝ)), (0 : ℝ)) : Plane × ℝ)
    have hcont : ContinuousOn (fun x => |dirDeriv vs H x|) Kset :=
      fun x hx => (dirDeriv_smooth (vs := vs) (hH_sm x hx)).self.continuousAt.abs.continuousWithinAt
    have hne : Kset.Nonempty := ⟨((0, low), 0), ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, hlow_le⟩⟩, ⟨le_rfl, hcap⟩⟩
    obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMaxOn hne hcont
    exact ⟨|dirDeriv vs H x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  choose B hB_nn hB using fun p : ℕ × ℕ => hsingle p.1 p.2
  let M := ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), B p
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => hB_nn p
  refine ⟨M, hM_nn, fun t ht bias hbias w hw α β _ hαβ => ?_⟩
  let F_t : Plane → ℝ := fun bw => H (bw, t)
  have hFt_sm : SmoothAt F_t (bias, w) :=
    (hH_sm ((bias, w), t) ⟨⟨hbias, hw⟩, ht⟩).comp (f := fun bw : Plane => (bw, t))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t _))
  have hpush_t : ∀ (xs : List Plane) (k : Plane × ℝ → ℝ) (y : Plane),
      SmoothAt k (y, t) → dirDeriv xs (fun bw => k (bw, t)) y = dirDeriv (xs.map fun v => (v, (0 : ℝ))) k (y, t) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons v vs ih =>
      intro k y hky
      have hct : ContinuousAt (fun bw : Plane => (bw, t)) y := continuousAt_id.prodMk continuousAt_const
      have hn : dirDeriv vs (fun bw => k (bw, t)) =ᶠ[𝓝 y]
          fun bw => dirDeriv (vs.map fun u => (u, (0 : ℝ))) k (bw, t) :=
        (hct.tendsto.eventually hky.eventually).mono fun bw hbw => ih k bw hbw
      change fderiv ℝ (dirDeriv vs (fun bw => k (bw, t))) y v = _
      rw [hn.fderiv_eq]
      exact fderiv_fst_eq (dirDeriv_smooth (vs := vs.map fun u => (u, (0 : ℝ))) hky).self
  have hFt_bd (j k : ℕ) (hjk : j + k ≤ K) : |partialXY j k F_t (bias, w)| ≤ M := by
    rw [partialXY, hpush_t (partialList j k) H (bias, w) (hH_sm ((bias, w), t) ⟨⟨hbias, hw⟩, ht⟩)]
    have heq : (partialList j k).map (fun v => (v, (0 : ℝ))) =
        List.replicate j (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ++
        List.replicate k (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by
      simp [partialList, List.map_append, List.map_replicate]
    rw [heq]
    have hle : B (j, k) ≤ M := Finset.single_le_sum (fun p _ => hB_nn p)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
    exact (hB (j, k) ((bias, w), t) ⟨⟨hbias, hw⟩, ht⟩).trans hle
  exact evalPartial_snd_only_bound (p := (0, bias)) hFt_sm hM_nn hFt_bd α β hαβ

/-! ### Higher-order estimates on a central wing (`side = ±1`) -/

private theorem inv_1d_iter_bound {low high w M_inv : ℝ} (hlow : 0 < low)
    (hMi_eq : M_inv = 6 * (low⁻¹ + (low⁻¹) ^ 2 + (low⁻¹) ^ 3 + (low⁻¹) ^ 4) + 1)
    (hw : w ∈ Icc low high) (β : ℕ) (hβ : β ≤ 3) :
    |iteratedDeriv β (fun z : ℝ => z⁻¹) w| ≤ M_inv := by
  have hw_pos : 0 < w := hlow.trans_le hw.1
  have hli : w⁻¹ ≤ low⁻¹ := inv_anti₀ hlow hw.1
  have hli_nn : 0 ≤ low⁻¹ := (inv_pos.mpr hlow).le
  have hwi_nn : 0 ≤ w⁻¹ := (inv_pos.mpr hw_pos).le
  have hiter1 : deriv (fun z : ℝ => z⁻¹) =ᶠ[𝓝 w] fun z => -(z ^ 2)⁻¹ :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hw_pos.ne') fun z hz => (hasDerivAt_inv hz).deriv
  have hiter2 : iteratedDeriv 2 (fun z : ℝ => z⁻¹) =ᶠ[𝓝 w] fun z => 2 * (z ^ 3)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine Filter.Eventually.mono (isOpen_ne.mem_nhds hw_pos.ne') fun z hz => ?_
    have hn : deriv (fun x : ℝ => x⁻¹) =ᶠ[𝓝 z] fun x => -(x ^ 2)⁻¹ :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun x hx => (hasDerivAt_inv hx).deriv
    have hderiv_eq : deriv (deriv fun x : ℝ => x⁻¹) z = deriv (fun x : ℝ => -(x ^ 2)⁻¹) z := hn.deriv_eq
    rw [hderiv_eq]
    have hd : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (-(-(2 * z) / (z ^ 2) ^ 2)) z := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
        simpa [pow_one] using hasDerivAt_pow 2 z
      exact (hp.inv (pow_ne_zero 2 hz)).neg
    rw [hd.deriv]; field_simp
  have hiter3 : iteratedDeriv 3 (fun z : ℝ => z⁻¹) w = -(6 * (w ^ 4)⁻¹) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hiter2.deriv_eq]
    have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * w ^ 2) w := by
      simpa using hasDerivAt_pow 3 w
    have hd : HasDerivAt (fun z : ℝ => 2 * (z ^ 3)⁻¹) (2 * (-(3 * w ^ 2) / (w ^ 3) ^ 2)) w :=
      (hp.inv (pow_ne_zero 3 hw_pos.ne')).const_mul 2
    rw [hd.deriv]; field_simp; norm_num
  rw [hMi_eq]
  match β with
  | 0 =>
    simp only [iteratedDeriv_zero, abs_of_pos (inv_pos.mpr hw_pos)]
    nlinarith [pow_nonneg hli_nn 2, pow_nonneg hli_nn 3, pow_nonneg hli_nn 4]
  | 1 =>
    rw [iteratedDeriv_one, hiter1.eq_of_nhds, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hw_pos 2)), ← inv_pow]
    have := pow_le_pow_left₀ hwi_nn hli 2
    nlinarith [hli_nn, pow_nonneg hli_nn 3, pow_nonneg hli_nn 4]
  | 2 =>
    rw [hiter2.eq_of_nhds, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (inv_pos.mpr (pow_pos hw_pos 3)), ← inv_pow]
    have := pow_le_pow_left₀ hwi_nn hli 3
    nlinarith [hli_nn, pow_nonneg hli_nn 2, pow_nonneg hli_nn 4]
  | 3 =>
    rw [hiter3, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (inv_pos.mpr (pow_pos hw_pos 4)), ← inv_pow]
    have := pow_le_pow_left₀ hwi_nn hli 4
    nlinarith [hli_nn, pow_nonneg hli_nn 2, pow_nonneg hli_nn 3]

private theorem wingCost_higher {u : Plane × ℝ → ℝ} {p : Plane}
    {cap low high eps Y_gen M_inv C_cost : ℝ} {P_gen N_cost : ℕ}
    (hcap : 0 < cap) (hlow : 0 < low) (heps : 0 < eps) (he1 : eps ≤ 1)
    (hYg_nn : 0 ≤ Y_gen) (hMi_nn : 0 ≤ M_inv)
    (hMi_eq : M_inv = 6 * (low⁻¹ + (low⁻¹) ^ 2 + (low⁻¹) ^ 3 + (low⁻¹) ^ 4) + 1)
    (hCc_eq : C_cost = cap * (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_gen) ^ 3)
    (hNc_eq : N_cost = 3 * P_gen)
    (hu_bd : ∀ t ∈ Icc 0 cap, u (p, t) ∈ Icc low high)
    (hu_sm : ∀ t ∈ Icc 0 cap, SmoothAt u (p, t))
    (hu_gen : ∀ t ∈ Icc 0 cap, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => u (q, t)) p| ≤ Y_gen * (1 / eps) ^ P_gen * prodNorm vs) :
    SmoothAt (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) p ∧
    ∀ i j, 1 ≤ i + j → i + j ≤ 3 →
      |partialXY i j (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) p| ≤ C_cost * (1 / eps) ^ N_cost := by
  have hR_ge1 : 1 ≤ 1 / eps := (one_le_div heps).mpr he1
  have hinv_sm (t : ℝ) (ht : t ∈ Icc 0 cap) : SmoothAt (fun qt : Plane × ℝ => (u qt)⁻¹) (p, t) := by
    have hpos : u (p, t) ≠ 0 := (hlow.trans_le (hu_bd t ht).1).ne'
    have hne_ev : ∀ᶠ qt in 𝓝 (p, t), u qt ≠ 0 :=
      (hu_sm t ht).self.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hpos)
    filter_upwards [hu_sm t ht, hne_ev] with qt hqt hne
    exact hqt.inv hne
  have hcost_sm : SmoothAt (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) p :=
    integral_smooth (f := fun qt : Plane × ℝ => (u qt)⁻¹)
      (a := 0) (b := cap) (p := p) (fun t ht => hinv_sm t (by rwa [uIcc_of_le hcap.le] at ht))
  refine ⟨hcost_sm, fun i j h1 h2 => ?_⟩
  have hlen_l : (partialList i j).length = i + j := partialList_length i j
  have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
  have hne_l : partialList i j ≠ [] := by intro h; simp [h] at hlen_l; omega
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => refine ih.trans ?_; cases m with | zero => simp [lowerCount] | succ n => simp [lowerCount]; nlinarith
  have hcont : ContinuousOn (fun t => |dirDeriv (partialList i j) (fun q => (u (q, t))⁻¹) p|) (Icc 0 cap) :=
    fun t ht => ((dirDeriv_time_smooth (hinv_sm t ht)).self.continuousAt.comp
      (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
  have hpt (t : ℝ) (ht : t ∈ Icc 0 cap) :
      |dirDeriv (partialList i j) (fun q => (u (q, t))⁻¹) p| ≤
        (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_gen) ^ 3 * (1 / eps) ^ N_cost := by
    have hw_pos : 0 < u (p, t) := hlow.trans_le (hu_bd t ht).1
    have hsm_i : SmoothAt (fun qw : Plane × ℝ => qw.2⁻¹) (p, u (p, t)) := by
      have hopen : IsOpen {x : Plane × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds hw_pos] with x hx
      exact contDiffAt_snd.inv hx.ne'
    have hsm_ut : SmoothAt (fun q => u (q, t)) p :=
      (hu_sm t ht).comp (f := fun q : Plane => (q, t))
        ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const t p))
    have hbc := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => qw.2⁻¹) (g := fun q => u (q, t))
      (p := p) (vs := partialList i j) (M := M_inv) (Y := Y_gen * (1 / eps) ^ P_gen)
      hsm_i hsm_ut hne_l hMi_nn (by positivity)
      (fun α β _ hb => by
        cases α with
        | nil =>
          simp only [evalPartial, dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one]
          exact inv_1d_iter_bound hlow hMi_eq (hu_bd t ht) β (by omega)
        | cons v vs =>
          have hzero : evalPartial (fun qw : Plane × ℝ => qw.2⁻¹) (v :: vs) β p (u (p, t)) = 0 := by
            rw [evalPartial_eq_dirDeriv hsm_i]
            refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
              (List.mem_append_left _ (List.mem_map_of_mem (f := fun z : Plane => (z, (0 : ℝ))) List.mem_cons_self))
              hsm_i ?_
            filter_upwards [hsm_i.eventually] with qz hqz
            have hconst : (fun τ : ℝ => (qz + τ • (v, 0)).2⁻¹) = fun _ => qz.2⁻¹ := by funext τ; simp
            have hline : HasDerivAt (fun τ : ℝ => qz + τ • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
              simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v, (0 : ℝ)) : Plane × ℝ)).const_add qz
            have hfd_q : HasFDerivAt (fun qw : Plane × ℝ => qw.2⁻¹)
                (fderiv ℝ (fun qw : Plane × ℝ => qw.2⁻¹) qz) (qz + (0 : ℝ) • (v, (0 : ℝ))) := by
              simpa only [zero_smul, add_zero] using (hqz.self.differentiableAt (by simp)).hasFDerivAt
            have hd1 : HasDerivAt (fun τ : ℝ => (qz + τ • (v, 0)).2⁻¹)
                (fderiv ℝ (fun qw : Plane × ℝ => qw.2⁻¹) qz (v, 0)) 0 := by
              simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
            exact hd1.unique (hconst ▸ hasDerivAt_const 0 _)
          rw [hzero, abs_zero]; exact mul_nonneg hMi_nn (prodNorm_nonneg _))
      (fun ws hw1 hw2 => hu_gen t ht ws hw1 (by omega))
    rw [hpn_l, mul_one] at hbc
    have h1P : (1 : ℝ) ≤ (1 / eps) ^ P_gen := one_le_pow₀ hR_ge1
    have h1_y : 1 + Y_gen * (1 / eps) ^ P_gen ≤ (1 + Y_gen) * (1 / eps) ^ P_gen := by nlinarith
    have hlc : (lowerCount (partialList i j).length : ℝ) ≤ (lowerCount 3 : ℝ) := by
      exact_mod_cast hlc_mono (by rw [hlen_l]; exact h2)
    have hpow3 : (1 + Y_gen * (1 / eps) ^ P_gen) ^ (partialList i j).length ≤
        (1 + Y_gen) ^ 3 * (1 / eps) ^ N_cost := by
      calc (1 + Y_gen * (1 / eps) ^ P_gen) ^ (partialList i j).length
          ≤ ((1 + Y_gen) * (1 / eps) ^ P_gen) ^ (partialList i j).length :=
            pow_le_pow_left₀ (by positivity) h1_y _
        _ ≤ ((1 + Y_gen) * (1 / eps) ^ P_gen) ^ 3 :=
            pow_le_pow_right₀ (by nlinarith) (by omega)
        _ = (1 + Y_gen) ^ 3 * (1 / eps) ^ N_cost := by
            rw [hNc_eq, mul_pow, ← pow_mul, mul_comm P_gen 3]
    have hlc_nn : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _
    refine hbc.trans ?_
    calc (1 + (lowerCount (partialList i j).length : ℝ)) * M_inv *
            (1 + Y_gen * (1 / eps) ^ P_gen) ^ (partialList i j).length
        ≤ (1 + (lowerCount 3 : ℝ)) * M_inv * ((1 + Y_gen) ^ 3 * (1 / eps) ^ N_cost) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hMi_nn) hpow3 (by positivity) (by positivity)
      _ = (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_gen) ^ 3 * (1 / eps) ^ N_cost := by ring
  rw [partialXY, dirDeriv_integral (f := fun qt => (u qt)⁻¹)
    (fun t ht => hinv_sm t (by rwa [uIcc_of_le hcap.le] at ht))]
  have hint_bd := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hcap.le).trans
    (intervalIntegral.integral_mono_on hcap.le (hcont.intervalIntegrable_of_Icc hcap.le)
      intervalIntegrable_const hpt)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_bd
  rw [hCc_eq]
  exact hint_bd.trans_eq (by ring)

theorem central_wing_higher {fast slow : ℝ → ℝ} {fold height lower upper cap low high room side scale : ℝ}
    (corridor : Central.Corridor fast slow cap low high room)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (inside : fold < -cap) (hunit : |side| = 1) (hscale : 0 ≤ scale) :
    ∃ radius > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ, ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ edge ∈ Icc (principal fast slow (side * cap) - radius / 2)
                   (principal fast slow (side * cap) + radius / 2),
      ∀ bias ∈ Icc (-(scale * eps)) (scale * eps),
        ∃ u : Plane × ℝ → ℝ,
          (∀ᶠ q in 𝓝 (edge, bias),
            Graph fast slow eps q.2 side 0 cap low high (fun t => u (q, t)) ∧ u (q, cap) = q.1) ∧
          (∀ t ∈ Icc 0 cap, SmoothAt u ((edge, bias), t)) ∧
          SmoothAt (fun q => u (q, 0)) (edge, bias) ∧
          SmoothAt (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) (edge, bias) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j (fun q => u (q, 0)) (edge, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) (edge, bias)| ≤ C / eps ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q => u (q, 0)) (edge, bias)| ≤ C * Real.exp (-(c / eps))) := by
  have hband := corridor.toBand
  have hlow := hband.positive
  have hlow_le := hband.ordered
  have hcap := hband.length
  have hhigh : 0 < high := hlow.trans_le hlow_le
  obtain ⟨radius, hrad, hsolv_ev⟩ := corridor.transport shape control inside (scale + 1)
  obtain ⟨M_c, hMc_nn, hMc⟩ := compact_outward_bound (side := side) shape control hlow hlow_le hcap.le 3
  -- Uniform constants independent of `eps`
  let L_loss : ℝ := lossRate low scale
  have hL_nn : 0 ≤ L_loss := by unfold L_loss lossRate; positivity
  let α_dr : ℝ := drift low high
  have hα_pos : 0 < α_dr := by unfold α_dr drift; positivity
  let B_ker : ℝ := Real.exp (L_loss * cap)
  let L_span : ℝ := max cap 1
  let Y_gen : ℝ := polyBoundConst B_ker L_span M_c 1 3
  have hYg_nn : 0 ≤ Y_gen := polyBoundConst_nonneg B_ker L_span M_c 1 3
  let P_gen : ℕ := polyExp 3
  let C_d_pre : ℝ := gaussConst cap M_c Y_gen 1 3
  have hCdp_nn : 0 ≤ C_d_pre := gaussConst_nonneg cap M_c Y_gen 1 3
  let N_d : ℕ := gaussExp P_gen 3
  let c_raw : ℝ := α_dr * cap ^ 2
  have hc_raw : 0 < c_raw := by positivity
  let c_fin : ℝ := c_raw / 2
  have hc_fin : 0 < c_fin := half_pos hc_raw
  let C_damp : ℝ := C_d_pre * Real.exp (L_loss * cap) * ((2 * (N_d + 1) : ℝ) / c_raw) ^ N_d
  -- Cost integrand `(1 / w)` bounds on `[low, high]`
  let M_inv : ℝ := 6 * (low⁻¹ + (low⁻¹) ^ 2 + (low⁻¹) ^ 3 + (low⁻¹) ^ 4) + 1
  have hMi_nn : 0 ≤ M_inv := by positivity
  let C_cost : ℝ := cap * (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_gen) ^ 3
  let N_cost : ℕ := 3 * P_gen
  let C_all : ℝ := max (max Y_gen C_cost) (max C_damp 1)
  let N_all : ℕ := max P_gen N_cost
  have hC_pos : 0 < C_all := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  -- Eventual smallness on `eps`
  have ht0 : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbias_one_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ 1 :=
    (by simpa using ht0.const_mul (scale + 1) :
      Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0)).eventually (ge_mem_nhds zero_lt_one)
  have hle1_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  refine ⟨radius, hrad, C_all, hC_pos, c_fin, hc_fin, N_all, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsolv_ev, hbias_one_ev, hle1_ev]
    with eps heps_mem hsolv hbone he1
  have heps : 0 < eps := heps_mem
  have hR_ge1 : 1 ≤ 1 / eps := (one_le_div heps).mpr he1
  intro edge hedge bias hbias
  let p : Plane := (edge, bias)
  have hb_abs : |bias| ≤ scale * eps := abs_le.mpr hbias
  have hbias_one : |bias| ≤ 1 := hb_abs.trans (by linarith [heps])
  have hedge_dist : |edge - principal fast slow (side * cap)| ≤ radius / 2 := by
    rw [abs_le]; constructor <;> linarith [hedge.1, hedge.2]
  -- Construct smooth 2-parameter ODE family `u(q, t)` pivoted backward at `t = cap`
  let zone : Set ScalarRead.Variable := {pt | 0 < pt.2.2}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt => outwardRate fast slow eps pt.1.1 side pt.2.1 pt.2.2
  have hzone_open : IsOpen zone := isOpen_lt continuous_const continuous_snd.snd
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hpos : 0 < pt.2.2 := hpt
    have := (contDiff_infty_iff_deriv.mp shape.smooth).2
    have := control.smooth
    unfold rhsSR outwardRate vector
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := positivity)).contDiffWithinAt
  have hdom_ev : ∀ᶠ q in 𝓝 p, |q.2| < (scale + 1) * eps ∧ |q.1 - principal fast slow (side * cap)| < radius := by
    have h1 : ∀ᶠ q : Plane in 𝓝 p, |q.2| < (scale + 1) * eps :=
      (continuous_snd.abs.tendsto p).eventually (gt_mem_nhds (by linarith [hb_abs, heps]))
    have h2 : ∀ᶠ q : Plane in 𝓝 p, |q.1 - principal fast slow (side * cap)| < radius :=
      ((continuous_fst.sub continuous_const).abs.tendsto p).eventually (gt_mem_nhds (by
        change |edge - principal fast slow (side * cap)| < radius; linarith [hedge_dist, hrad]))
    exact h1.and h2
  let rawPath : Plane → ℝ → ℝ := fun q =>
    if h : ∃ path, Graph fast slow eps q.2 side 0 cap low high path ∧ path cap = q.1 ∧
        MapsTo path (Icc 0 cap) (Ioo low high)
    then h.choose else fun _ => low
  have hraw_ev : ∀ᶠ q in 𝓝 p, Graph fast slow eps q.2 side 0 cap low high (rawPath q) ∧
      rawPath q cap = q.1 ∧ MapsTo (rawPath q) (Icc 0 cap) (Ioo low high) := by
    filter_upwards [hdom_ev] with q ⟨hqb, hqe⟩
    have hex := hsolv side hunit q.2 hqb.le q.1 hqe
    have hdef : rawPath q = Classical.choose hex := dite_eq_left hex
    rw [hdef]
    exact Classical.choose_spec hex
  have hsm_raw_cap : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun input => rawPath input cap) q := by
    filter_upwards [hraw_ev.eventually_nhds] with q hq
    have heq : (fun input => rawPath input cap) =ᶠ[𝓝 q] Prod.fst := hq.mono fun _ h => h.2.1
    exact contDiffAt_fst.congr_of_eventuallyEq heq
  obtain ⟨u, hu_eq, hu_sm⟩ := smooth_scalar_ode_read hzone_open hrhs_cd (right_mem_Icc.mpr hcap.le)
    (base := p) (params := fun q => (q.2, q.1)) (paths := rawPath) (by
      filter_upwards [hraw_ev, hsm_raw_cap] with q hq hcap_sm
      exact ⟨contDiffAt_snd.prodMk contDiffAt_fst, hcap_sm,
        fun t ht => ⟨hlow.trans (hq.2.2 ht).1, hq.1.equation t ht⟩⟩)
  -- Identify `u(q, ·)` with `rawPath q` on `Icc 0 cap`
  have hu_graph : ∀ᶠ q in 𝓝 p, Graph fast slow eps q.2 side 0 cap low high (fun t => u (q, t)) ∧ u (q, cap) = q.1 := by
    filter_upwards [hraw_ev, hu_eq] with q hq heq
    have hfn : ∀ t ∈ Icc 0 cap, u (q, t) = rawPath q t := fun t ht => (heq t ht).1
    refine ⟨⟨fun t ht => by rw [hfn t ht]; exact hq.1.bounded ht, fun t ht => ?_⟩, ?_⟩
    · exact (heq t ht).2
    · rw [hfn cap (right_mem_Icc.mpr hcap.le), hq.2.1]
  have hu_p := hu_graph.self_of_nhds
  -- Define RHS `G` for `ParametricODE`
  let G : (Plane × ℝ) × ℝ → ℝ := fun qtw => outwardRate fast slow eps qtw.1.1.2 side qtw.1.2 qtw.2
  have hG_sm (t : ℝ) (ht : t ∈ Icc 0 cap) : SmoothAt G ((p, t), u (p, t)) := by
    have hw_pos : 0 < u (p, t) := hlow.trans_le (hu_p.1.bounded ht).1
    have hopen : IsOpen {x : (Plane × ℝ) × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
    have := (contDiff_infty_iff_deriv.mp shape.smooth).2
    have := control.smooth
    filter_upwards [hopen.mem_nhds hw_pos] with x hx
    have hne : x.2 ≠ 0 := hx.ne'
    unfold G outwardRate vector; fun_prop (disch := assumption)
  have hu_ode (t : ℝ) (ht : t ∈ Icc 0 cap) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => u (q, τ)) (G ((q, t), u (q, t))) t :=
    hu_graph.mono fun q hq => hq.1.equation t ht
  have hvar := hband.variation_control hunit heps hb_abs le_rfl hcap.le le_rfl
    hu_p.1.continuous hu_p.1.continuous hu_p.1.bounded hu_p.1.bounded
  have hgauss (t : ℝ) (ht : t ∈ Icc 0 cap) :
      2 * (α_dr * (1 / eps)) * t - L_loss ≤ deriv (fun w => G ((p, t), w)) (u (p, t)) := by
    have hw_ne : u (p, t) ≠ 0 := (hlow.trans_le (hu_p.1.bounded ht).1).ne'
    have h := hvar.below t ht
    rw [show deriv (fun w => G ((p, t), w)) (u (p, t)) =
      variation slow eps p.2 side (fun _ => u (p, t)) (fun _ => u (p, t)) t from deriv_outwardRate hw_ne]
    have heq_v : variation slow eps p.2 side (fun _ => u (p, t)) (fun _ => u (p, t)) t =
        variation slow eps p.2 side (fun τ => u (p, τ)) (fun τ => u (p, τ)) t := rfl
    rw [heq_v]
    have hdiv : α_dr * (1 / eps) = drift low high / eps := by unfold α_dr; ring
    rw [hdiv]; exact h
  have hker (t : ℝ) (ht : t ∈ Icc 0 cap) (s : ℝ) (hs : s ∈ Icc t cap) :
      Inward.kernel (fun σ => deriv (fun w => G ((p, σ), w)) (u (p, σ))) t s ≤ B_ker := by
    have hsub : Icc t s ⊆ Icc 0 cap := Icc_subset_Icc ht.1 hs.2
    have hcont_d : ContinuousOn (fun τ => deriv (fun w => G ((p, τ), w)) (u (p, τ))) (Icc t s) :=
      (hvar.regular.mono hsub).congr fun τ hτ => by
        have hτ_cc : τ ∈ Icc 0 cap := hsub hτ
        rw [show deriv (fun w => G ((p, τ), w)) (u (p, τ)) =
          variation slow eps p.2 side (fun _ => u (p, τ)) (fun _ => u (p, τ)) τ from
          deriv_outwardRate (hlow.trans_le (hu_p.1.bounded hτ_cc).1).ne']
        rfl
    have hup := Inward.kernel_upper hs.1 hcont_d (fun τ hτ => hgauss τ (hsub hτ))
    have hdecay_nn : 0 ≤ α_dr * (1 / eps) * (s ^ 2 - t ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 hs.1 2))
    refine hup.trans ?_
    calc Real.exp (L_loss * (s - t)) * Real.exp (-(α_dr * (1 / eps) * (s ^ 2 - t ^ 2)))
        ≤ Real.exp (L_loss * cap) * 1 := mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hL_nn))
          (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = B_ker := by unfold B_ker; ring
  -- `evalPartial` bound on `G`
  have hbG (t : ℝ) (ht : t ∈ Icc 0 cap) (α : List Plane) (β : ℕ) (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t))| ≤
        M_c * (1 / eps) * prodNorm α := by
    have hrew : (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) =
        fun qz => eps⁻¹ * (side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) := by
      funext qz; simp only [G, outwardRate, vector]; ring
    have hsm_core : SmoothAt (fun qz : Plane × ℝ =>
        side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) (p, u (p, t)) := by
      have hw_pos : 0 < u (p, t) := hlow.trans_le (hu_p.1.bounded ht).1
      have hopen : IsOpen {x : Plane × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
      have := control.smooth
      filter_upwards [hopen.mem_nhds hw_pos] with x hx
      have hne : x.2 ≠ 0 := hx.ne'
      fun_prop (disch := assumption)
    rw [hrew]
    have heq_ep : evalPartial (fun qz : Plane × ℝ => eps⁻¹ * (side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)))
        α β p (u (p, t)) = eps⁻¹ * evalPartial (fun qz : Plane × ℝ =>
          side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) α β p (u (p, t)) := by
      unfold evalPartial
      have hiter : (fun q : Plane => iteratedDeriv β (fun z => eps⁻¹ * (side * (deriv fast (side * t) + (q.2 - slow (side * t)) / z))) (u (p, t))) =
          fun q => eps⁻¹ * evalPartial (fun qz : Plane × ℝ => side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) [] β q (u (p, t)) := by
        funext q; unfold evalPartial dirDeriv; rw [iteratedDeriv_const_mul_field]
      rw [hiter]
      exact dirDeriv_const_mul eps⁻¹
        ((evalPartial_smooth (α := []) (β := β) hsm_core).comp (f := fun q : Plane => (q, u (p, t)))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const (u (p, t)) p)))
    rw [heq_ep, abs_mul, abs_of_pos (inv_pos.mpr heps)]
    have hb0 := hMc t ht bias (abs_le.mp hbias_one) (u (p, t)) (hu_p.1.bounded ht) α β h1 h2
    -- Since core does not depend on `q.1`, `evalPartial` at `p = (edge, bias)` equals at `(0, bias)`
    have hshift : evalPartial (fun qz : Plane × ℝ =>
        side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) α β p (u (p, t)) =
        evalPartial (fun qz : Plane × ℝ =>
        side * (deriv fast (side * t) + (qz.1.2 - slow (side * t)) / qz.2)) α β (0, bias) (u (p, t)) := by
      unfold evalPartial
      have hcongr (vs : List Plane) (f : Plane → ℝ)
          (hf : ∀ x y, f (x, y) = f (0, y)) :
          ∀ x y, dirDeriv vs f (x, y) = dirDeriv vs f (0, y) := by
        induction vs generalizing f with
        | nil => intro x y; exact hf x y
        | cons v vs ih =>
          intro x y
          have hfd_shift : fderiv ℝ (dirDeriv vs f) (x, y) v = fderiv ℝ (dirDeriv vs f) (0, y) v := by
            have htr : (fun z : Plane => dirDeriv vs f (z + (x, 0))) = dirDeriv vs f := by
              funext z
              change dirDeriv vs f (z.1 + x, z.2 + 0) = dirDeriv vs f (z.1, z.2)
              rw [add_zero]
              exact (ih f hf (z.1 + x) z.2).trans (ih f hf z.1 z.2).symm
            have h1 := congrArg (fun g => fderiv ℝ g (0, y) v) htr
            have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := dirDeriv vs f) (x := (0, y)) (x, 0)
            have h1' := congrArg (fun L => L v) hcomp
            rw [show ((0, y) : Plane) + (x, 0) = (x, y) by ext <;> simp] at h1'
            exact h1'.symm.trans h1
          exact hfd_shift
      exact hcongr α _ (fun _ _ => rfl) edge bias
    rw [hshift]
    calc eps⁻¹ * |evalPartial _ α β (0, bias) (u (p, t))|
        ≤ eps⁻¹ * (M_c * prodNorm α) := mul_le_mul_of_nonneg_left hb0 (inv_pos.mpr heps).le
      _ = M_c * (1 / eps) * prodNorm α := by ring
  have hbG_zero (t : ℝ) (ht : t ∈ Icc 0 cap) (α : List Plane) (β : ℕ)
      (_h1 : 1 ≤ α.length + β) (_h2 : α.length + β ≤ 3) (hd : hasDamped isFirstDir α) :
      evalPartial (fun qz : Plane × ℝ => G ((qz.1, t), qz.2)) α β p (u (p, t)) = 0 := by
    let F_t : Plane → ℝ := fun bw => outwardRate fast slow eps bw.1 side t bw.2
    have hFt_sm : SmoothAt F_t (p.2, u (p, t)) := by
      have hw_pos : 0 < u (p, t) := hlow.trans_le (hu_p.1.bounded ht).1
      have hopen : IsOpen {x : Plane | 0 < x.2} := isOpen_lt continuous_const continuous_snd
      have := control.smooth
      filter_upwards [hopen.mem_nhds hw_pos] with x hx
      have hne : x.2 ≠ 0 := hx.ne'
      unfold F_t outwardRate vector; fun_prop (disch := assumption)
    exact evalPartial_snd_only_zero hFt_sm hd
  -- Terminal bound at `t = cap`: `u(q, cap) = q.1`
  have hu_cap_eq : (fun q => u (q, cap)) =ᶠ[𝓝 p] Prod.fst := hu_graph.mono fun q hq => hq.2
  have hbEnd (vs : List Plane) (h1 : 1 ≤ vs.length) (_h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => u (q, cap)) p| ≤ 1 * (1 / eps) ^ vs.length * prodNorm vs := by
    rw [(dirDeriv_congr hu_cap_eq).eq_of_nhds]
    have hfst := dirDeriv_fst_bound p vs (by intro h; simp [h] at h1)
    have hpow : (1 : ℝ) ≤ (1 / eps) ^ vs.length := one_le_pow₀ hR_ge1
    calc |dirDeriv vs Prod.fst p| ≤ prodNorm vs := hfst
      _ = 1 * 1 * prodNorm vs := by ring
      _ ≤ 1 * (1 / eps) ^ vs.length * prodNorm vs :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_one) (prodNorm_nonneg vs)
  have hbEnd_gen (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => u (q, cap)) p| ≤ 1 * prodNorm vs := by
    rw [(dirDeriv_congr hu_cap_eq).eq_of_nhds, one_mul]
    exact dirDeriv_fst_bound p vs (by intro h; simp [h] at h1)
  -- 1. General polynomial bound on `u(q, t)` for all `t ∈ [0, cap]`
  have hu_gen := dirDeriv_backward_bounded_kernel_explicit (u := u) (G := G) (p := p)
    (a := 0) (b := cap) (R := 1 / eps) (B := B_ker) (L := L_span) (M := M_c) (I₀ := 1) (K := 3)
    hcap.le hR_ge1 (Real.one_le_exp (mul_nonneg hL_nn hcap.le))
    (le_trans zero_le_one (le_max_right cap 1))
    (by
      have hc1 : cap ≤ L_span := le_max_left cap 1
      calc cap - 0 = cap := sub_zero cap
        _ ≤ L_span * 1 := by linarith
        _ ≤ L_span * (1 / eps) := mul_le_mul_of_nonneg_left hR_ge1 (le_trans zero_le_one (le_max_right cap 1)))
    hMc_nn zero_le_one hu_sm hG_sm hu_ode hker hbG hbEnd
  -- 2. Gaussian damped bound on `u(q, 0)`
  have hu_damp := dirDeriv_gaussian_damped_explicit (damped := isFirstDir) (u := u) (G := G) (p := p)
    (a := 0) (b := cap) (span := cap) (R := 1 / eps) (α := α_dr) (L := L_loss)
    (M := M_c) (Y₀ := Y_gen) (I₀ := 1) (K := 3) (P := P_gen)
    le_rfl hcap.le (by linarith) hR_ge1 hα_pos hL_nn hMc_nn hYg_nn zero_le_one
    hu_sm hG_sm hu_ode hgauss hbG hbG_zero
    (fun t ht us hu1 hu2 => hu_gen t ht us hu1 (Nat.le_of_lt hu2))
    (fun vs hv1 hv2 _ => by
      have h := hbEnd_gen vs hv1 hv2
      have hpow : (1 : ℝ) ≤ (1 / eps) ^ P_gen := one_le_pow₀ hR_ge1
      have hpn := prodNorm_nonneg vs
      exact h.trans (by calc 1 * prodNorm vs = 1 * 1 * prodNorm vs := by ring
        _ ≤ 1 * (1 / eps) ^ P_gen * prodNorm vs := by gcongr))
    0 (left_mem_Icc.mpr hcap.le)
  -- 3. Smoothness and polynomial bound on `wingCost q := ∫ t in 0..cap, (u (q, t))⁻¹`
  obtain ⟨hcost_sm, hcost_bd⟩ := wingCost_higher (u := u) (p := p)
    (cap := cap) (low := low) (high := high) (eps := eps) (Y_gen := Y_gen) (M_inv := M_inv)
    (C_cost := C_cost) (P_gen := P_gen) (N_cost := N_cost)
    hcap hlow heps he1 hYg_nn hMi_nn rfl rfl rfl hu_p.1.bounded hu_sm hu_gen
  refine ⟨u, hu_graph, hu_sm,
    (hu_sm 0 (left_mem_Icc.mpr hcap.le)).comp (f := fun q : Plane => (q, (0 : ℝ)))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const (0 : ℝ) p)),
    hcost_sm, ?_, ?_⟩
  · intro i j h1 h2
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have hpow_g : (1 / eps) ^ P_gen ≤ (1 / eps) ^ N_all := pow_le_pow_right₀ hR_ge1 (le_max_left _ _)
    have hpow_c : (1 / eps) ^ N_cost ≤ (1 / eps) ^ N_all := pow_le_pow_right₀ hR_ge1 (le_max_right _ _)
    constructor
    · have h := hu_gen 0 (left_mem_Icc.mpr hcap.le) (partialList i j) (by omega) (by omega)
      rw [partialXY]; rw [hpn_l, mul_one] at h
      calc |dirDeriv (partialList i j) (fun q => u (q, 0)) p|
          ≤ Y_gen * (1 / eps) ^ P_gen := h
        _ ≤ C_all * (1 / eps) ^ N_all :=
            mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hpow_g (by positivity) hC_pos.le
        _ = C_all / eps ^ N_all := by rw [one_div_pow]; ring
    · have h := hcost_bd i j h1 h2
      have hle_C : C_cost ≤ C_all := (le_max_right _ _).trans (le_max_left _ _)
      calc |partialXY i j (fun q => ∫ t in (0 : ℝ)..cap, (u (q, t))⁻¹) p|
          ≤ C_cost * (1 / eps) ^ N_cost := h
        _ ≤ C_all * (1 / eps) ^ N_all := mul_le_mul hle_C hpow_c (by positivity) hC_pos.le
        _ = C_all / eps ^ N_all := by rw [one_div_pow]; ring
  · intro i j hi hij
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have h := hu_damp (partialList i j) (by omega) (by omega) (hasDamped_partialList_first hi)
    rw [partialXY]; rw [hpn_l, mul_one, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h
    have hexp_abs := eps_inv_pow_mul_exp_le N_d hc_raw heps
    have hrew_c : -(α_dr * (1 / eps) * cap ^ 2) = -(c_raw / eps) := by unfold c_raw; ring
    rw [hrew_c] at h
    calc |dirDeriv (partialList i j) (fun q => u (q, 0)) p|
        ≤ C_d_pre * Real.exp (L_loss * cap) * ((1 / eps) ^ N_d * Real.exp (-(c_raw / eps))) := by
          linarith only [h]
      _ ≤ C_d_pre * Real.exp (L_loss * cap) * (((2 * (N_d + 1) : ℝ) / c_raw) ^ N_d * Real.exp (-(c_raw / 2 / eps))) :=
          mul_le_mul_of_nonneg_left hexp_abs (by positivity)
      _ = C_damp * Real.exp (-(c_fin / eps)) := by unfold C_damp c_fin; ring
      _ ≤ C_all * Real.exp (-(c_fin / eps)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le

/-! ### Lower bound on matching-gap `bias`-derivative -/

theorem central_match_deriv_lower {fast slow : ℝ → ℝ} {cap low high scale eps leftEdge rightEdge b₀ : ℝ}
    {left right : Plane → ℝ → ℝ}
    (band : Band slow cap low high) (heps : 0 < eps)
    (hleft_eq : ∀ᶠ b in 𝓝 b₀, Graph fast slow eps b (-1) 0 cap low high (left (leftEdge, b)) ∧
      left (leftEdge, b) cap = leftEdge)
    (hright_eq : ∀ᶠ b in 𝓝 b₀, Graph fast slow eps b 1 0 cap low high (right (rightEdge, b)) ∧
      right (rightEdge, b) cap = rightEdge)
    (hsmall : |b₀| < scale * eps) (hlong : √eps ≤ cap)
    (hd_left : DifferentiableAt ℝ (fun b => left (leftEdge, b) 0) b₀)
    (hd_right : DifferentiableAt ℝ (fun b => right (rightEdge, b) 0) b₀) :
    2 * Central.massFloor cap low high scale / (high * √eps) ≤
      deriv (fun b => left (leftEdge, b) 0 - right (rightEdge, b) 0) b₀ := by
  have hhd := hd_left.hasDerivAt.sub hd_right.hasDerivAt
  have htend := hhd.tendsto_slope_zero_right
  have ht_add : Tendsto (fun t : ℝ => b₀ + t) (𝓝[>] (0 : ℝ)) (𝓝 b₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have hc : ContinuousAt (fun t : ℝ => b₀ + t) 0 := continuousAt_const.add continuousAt_id
      simpa only [add_zero] using hc.tendsto)
  have hmem_l : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Graph fast slow eps (b₀ + t) (-1) 0 cap low high (left (leftEdge, b₀ + t)) ∧
      left (leftEdge, b₀ + t) cap = leftEdge := ht_add.eventually hleft_eq
  have hmem_r : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Graph fast slow eps (b₀ + t) 1 0 cap low high (right (rightEdge, b₀ + t)) ∧
      right (rightEdge, b₀ + t) cap = rightEdge := ht_add.eventually hright_eq
  have hsb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |b₀ + t| ≤ scale * eps :=
    ht_add.abs.eventually (ge_mem_nhds hsmall)
  have hev_lb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      2 * Central.massFloor cap low high scale / (high * √eps) ≤
        t⁻¹ * ((left (leftEdge, b₀ + t) 0 - right (rightEdge, b₀ + t) 0) -
               (left (leftEdge, b₀) 0 - right (rightEdge, b₀) 0)) := by
    filter_upwards [self_mem_nhdsWithin, hmem_l, hmem_r, hsb] with t ht hl hr hbt
    have ht_pos : 0 < t := ht
    let pair_t : Pair fast slow eps (b₀ + t) cap low high (left (leftEdge, b₀ + t)) (right (rightEdge, b₀ + t)) :=
      ⟨hl.1, hr.1⟩
    let pair_0 : Pair fast slow eps b₀ cap low high (left (leftEdge, b₀)) (right (rightEdge, b₀)) :=
      ⟨hleft_eq.self_of_nhds.1, hright_eq.self_of_nhds.1⟩
    -- Stronger signed version via `Graph.origin` directly gives `left - right` without `abs`
    have hm := pair_t.minus.origin pair_0.minus.trial band (by norm_num) heps hbt hlong
      (error := 0) (fun _ _ => abs_zero.le) (sign := 1) abs_one (by linarith)
    have hp := pair_t.plus.origin pair_0.plus.trial band abs_one heps hbt hlong
      (error := 0) (fun _ _ => abs_zero.le) (sign := 1) abs_one (by linarith)
    rw [hl.2, hleft_eq.self_of_nhds.2, sub_self, abs_zero, mul_zero, zero_sub] at hm
    rw [hr.2, hright_eq.self_of_nhds.2, sub_self, abs_zero, mul_zero, zero_sub] at hp
    simp only [signedGap, one_mul, neg_one_mul, sub_zero, add_sub_cancel_left] at hm hp
    have hsum : 2 * Central.massFloor cap low high scale * √eps * (t / high) ≤
        eps * ((left (leftEdge, b₀ + t) 0 - right (rightEdge, b₀ + t) 0) -
               (left (leftEdge, b₀) 0 - right (rightEdge, b₀) 0)) := by
      linarith only [hm, hp]
    have hpos_h : 0 < high := band.positive.trans_le band.ordered
    have hsq : eps = √eps * √eps := (Real.mul_self_sqrt heps.le).symm
    have h1 : 2 * Central.massFloor cap low high scale / (high * √eps) * t ≤
        (left (leftEdge, b₀ + t) 0 - right (rightEdge, b₀ + t) 0) -
        (left (leftEdge, b₀) 0 - right (rightEdge, b₀) 0) := by
      apply le_of_mul_le_mul_left _ heps
      calc eps * (2 * Central.massFloor cap low high scale / (high * √eps) * t)
          = 2 * Central.massFloor cap low high scale * √eps * (t / high) := by
            conv_lhs => arg 1; rw [hsq]
            have := (Real.sqrt_pos_of_pos heps).ne'; have := hpos_h.ne'; field_simp
        _ ≤ _ := hsum
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht_pos).le
    rwa [← mul_assoc, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one] at this
  have hhd' : HasDerivAt (fun b => left (leftEdge, b) 0 - right (rightEdge, b) 0)
      (deriv (fun b => left (leftEdge, b) 0) b₀ - deriv (fun b => right (rightEdge, b) 0) b₀) b₀ := hhd
  rw [hhd'.deriv]
  refine ge_of_tendsto ?_ hev_lb
  exact (by simpa only [smul_eq_mul, Pi.sub_apply] using htend)

end LongestPeriod.Central

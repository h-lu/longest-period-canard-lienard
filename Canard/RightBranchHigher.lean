module

public import Canard.MiddleBranchHigher
public import Canard.OuterClosure

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Branch
open LongestPeriod.Higher

/-! ### Helper: product bound when first factor vanishes at `p` -/

theorem dirDeriv_zero_factor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} {vs : List E}
    (hf : SmoothAt f p) (hg : SmoothAt g p) (hf0 : f p = 0)
    {Ae B : ℝ} (hAe : 0 ≤ Ae) (hB : 0 ≤ B)
    (hbfe : ∀ us : List E, 1 ≤ us.length → us.length ≤ vs.length → |dirDeriv us f p| ≤ Ae * prodNorm us)
    (hbg : ∀ us : List E, us.length ≤ vs.length → |dirDeriv us g p| ≤ B * prodNorm us) :
    |dirDeriv vs (fun q => f q * g q) p| ≤ (2 : ℝ) ^ vs.length * Ae * B * prodNorm vs := by
  induction vs generalizing f g Ae B with
  | nil => simp [dirDeriv, hf0]; positivity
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
    have h1 := dirDeriv_product_bound (vs := vs) (dirDeriv_smooth (vs := [v]) hf) hg
      (mul_nonneg hAe (norm_nonneg v)) hB
      (fun us hus => by
        rw [← dirDeriv_append]
        have := hbfe (us ++ [v]) (by simp) (by simp; omega)
        simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
      (fun us hus => hbg us (by simp at hus ⊢; omega))
    have h2 := ih hf (dirDeriv_smooth (vs := [v]) hg) hf0 hAe (mul_nonneg hB (norm_nonneg v))
      (fun us hu1 hu2 => hbfe us hu1 (by simp at hu2 ⊢; omega))
      (fun us hus => by
        rw [← dirDeriv_append]
        have := hbg (us ++ [v]) (by simp; omega)
        simpa [prodNorm_append, prodNorm_cons, prodNorm, mul_assoc, mul_left_comm, mul_comm] using this)
    calc |dirDeriv vs (fun q => dirDeriv [v] f q * g q) p +
            dirDeriv vs (fun q => f q * dirDeriv [v] g q) p|
        ≤ (2 : ℝ) ^ vs.length * (Ae * ‖v‖) * B * prodNorm vs +
          (2 : ℝ) ^ vs.length * Ae * (B * ‖v‖) * prodNorm vs :=
          (abs_add_le ..).trans (add_le_add h1 h2)
      _ = (2 : ℝ) ^ (v :: vs).length * Ae * B * prodNorm (v :: vs) := by
          simp only [List.length_cons, pow_succ, prodNorm_cons]; ring

/-! ### Helper: `dirDeriv` pushforward along a smooth map `φ : Plane → Plane` -/

theorem evalPartial_fst_swap_bound {f : Plane → ℝ} {p : Plane} {w M : ℝ}
    (hf : SmoothAt f (w, p.2))
    (α : List Plane) (β : ℕ) (hbf : |partialXY β α.length f (w, p.2)| ≤ M) :
    |evalPartial (fun qw : Plane × ℝ => f (qw.2, qw.1.2)) α β p w| ≤ M * prodNorm α := by
  let G : Plane × ℝ → ℝ := fun qw => f (qw.2, qw.1.2)
  have hG : SmoothAt G (p, w) :=
    hf.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
      ((SmoothAt.of_contDiff contDiff_snd).prodMk
        ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)))
  have hstep_b : ∀ (xs : List Plane) (k : ℕ) (q : Plane) (z : ℝ), SmoothAt f (z, q.2) →
      dirDeriv xs (fun q' => iteratedDeriv k (fun z' => f (z', q'.2)) z) q =
      (xs.map Prod.snd).prod * partialXY k xs.length f (z, q.2) := by
    intro xs
    induction xs with
    | nil =>
      intro k q z hfz
      have h1 : iteratedDeriv k (fun z' => f (z', q.2)) z = partialXY k 0 f (z, q.2) := by
        rw [partialXY, partialList, List.replicate_zero, List.append_nil]
        induction k generalizing z with
        | zero => rfl
        | succ k ih =>
          have hn : iteratedDeriv k (fun z' => f (z', q.2)) =ᶠ[𝓝 z]
              fun z' => dirDeriv (List.replicate k ((1 : ℝ), (0 : ℝ))) f (z', q.2) :=
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hfz.eventually).mono fun z' hz' => ih z' hz'
          rw [iteratedDeriv_succ, hn.deriv_eq, List.replicate_succ]
          have h1 := fderiv_fst_eq (v := 1) (dirDeriv_smooth (vs := List.replicate k ((1 : ℝ), (0 : ℝ))) hfz).self
          change (fderiv ℝ (fun q_1 => dirDeriv (List.replicate k (1, 0)) f (q_1, q.2)) z) 1 =
            (fderiv ℝ (dirDeriv (List.replicate k (1, 0)) f) (z, q.2)) (1, 0)
          exact h1
      simpa [dirDeriv] using h1
    | cons v xs ih =>
      intro k q z hfz
      have hn : dirDeriv xs (fun q' => iteratedDeriv k (fun z' => f (z', q'.2)) z) =ᶠ[𝓝 q]
          fun q' => (xs.map Prod.snd).prod * partialXY k xs.length f (z, q'.2) :=
        ((continuousAt_const.prodMk continuousAt_snd).tendsto.eventually hfz.eventually).mono fun q' hq' =>
          ih k q' z hq'
      change fderiv ℝ (dirDeriv xs (fun q' => iteratedDeriv k (fun z' => f (z', q'.2)) z)) q v = _
      rw [hn.fderiv_eq]
      have hsm_p : SmoothAt (partialXY k xs.length f) (z, q.2) := dirDeriv_smooth hfz
      have hfd := ((hsm_p.self.differentiableAt (by simp)).hasFDerivAt.comp q
        ((hasFDerivAt_const z q).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)))).const_mul
        (xs.map Prod.snd).prod
      have hval := congrArg (fun L => L v) hfd.fderiv
      have hps : fderiv ℝ (partialXY k xs.length f) (z, q.2) (0, v.2) =
          v.2 * partialXY k (xs.length + 1) f (z, q.2) := by
        have hswap : dirDeriv ((0, 1) :: partialList k xs.length) f (z, q.2) =
            dirDeriv (partialList k (xs.length + 1)) f (z, q.2) := by
          have hmove : ∀ (as bs : List Plane) (a pt : Plane), SmoothAt f pt →
              dirDeriv (a :: (as ++ bs)) f pt = dirDeriv (as ++ a :: bs) f pt := by
            intro as; induction as with
            | nil => intro _ _ _ _; rfl
            | cons x as iha =>
              intro bs a pt hpt
              rw [show (x :: as) ++ bs = x :: (as ++ bs) from rfl, dirDeriv_swap_head a x (as ++ bs) hpt]
              have hev : dirDeriv (a :: (as ++ bs)) f =ᶠ[𝓝 pt] dirDeriv (as ++ a :: bs) f :=
                hpt.eventually.mono fun pt' hpt' => iha bs a pt' hpt'
              change fderiv ℝ (dirDeriv (a :: (as ++ bs)) f) pt x =
                fderiv ℝ (dirDeriv (as ++ a :: bs) f) pt x
              rw [hev.fderiv_eq]
          simpa [partialList, List.replicate_succ, List.append_assoc] using
            hmove (List.replicate k (1, 0)) (List.replicate xs.length (0, 1)) (0, 1) (z, q.2) hfz
        rw [partialXY, ← hswap]
        have hsc : ((0 : ℝ), v.2) = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hsc, map_smul, smul_eq_mul]; rfl
      have hval' : fderiv ℝ (fun x : Plane => (xs.map Prod.snd).prod * partialXY k xs.length f (z, x.2)) q v =
          (xs.map Prod.snd).prod * fderiv ℝ (partialXY k xs.length f) (z, q.2) (0, v.2) := by
        simpa [Function.comp_def, smul_eq_mul] using hval
      change fderiv ℝ (fun x : Plane => (xs.map Prod.snd).prod * partialXY k xs.length f (z, x.2)) q v = _
      rw [hval', hps, List.map_cons, List.prod_cons, List.length_cons]
      ring
  rw [evalPartial, hstep_b α β p w hf, abs_mul]
  have hprod_le : ∀ xs : List Plane, |(xs.map Prod.snd).prod| ≤ prodNorm xs := by
    intro xs
    induction xs with
    | nil => simp [prodNorm]
    | cons v xs ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, prodNorm_cons]
      exact mul_le_mul (norm_snd_le v) ih (abs_nonneg _) (norm_nonneg v)
  exact (mul_le_mul (hprod_le α) hbf (abs_nonneg _) (prodNorm_nonneg α)).trans_eq (mul_comm _ _)

theorem evalPartial_fst_swap_zero {f : Plane → ℝ} {p : Plane} {w : ℝ}
    (hf : SmoothAt f (w, p.2)) {α : List Plane} {β : ℕ} (hd : hasDamped isFirstDir α) :
    evalPartial (fun qw : Plane × ℝ => f (qw.2, qw.1.2)) α β p w = 0 := by
  let G : Plane × ℝ → ℝ := fun qw => f (qw.2, qw.1.2)
  have hG : SmoothAt G (p, w) :=
    hf.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
      ((SmoothAt.of_contDiff contDiff_snd).prodMk
        ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)))
  rw [evalPartial_eq_dirDeriv hG]
  obtain ⟨v, hv, hvd⟩ := hd
  refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun u : Plane => (u, (0 : ℝ))) hv)) hG ?_
  filter_upwards [hG.eventually] with qz hqz
  have hconst : (fun τ : ℝ => G (qz + τ • (v, 0))) = fun _ => G qz := by
    funext τ; simp [G, hvd.1]
  have hline : HasDerivAt (fun τ : ℝ => qz + τ • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v, (0 : ℝ)) : Plane × ℝ)).const_add qz
  have hfd_q : HasFDerivAt G (fderiv ℝ G qz) (qz + (0 : ℝ) • (v, (0 : ℝ))) := by
    simpa only [zero_smul, add_zero] using (hqz.self.differentiableAt (by simp)).hasFDerivAt
  have hd1 : HasDerivAt (fun τ : ℝ => G (qz + τ • (v, 0))) (fderiv ℝ G qz (v, 0)) 0 := by
    simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
  have hd0 : HasDerivAt (fun τ : ℝ => G (qz + τ • (v, 0))) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  exact hd1.unique hd0

/-! ### Local `Jump.Channel` on the right branch `[port, xStar]` -/

theorem right_subchannel {fast slow : ℝ → ℝ} {fold height lower upper port xStar margin : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (_hport : 0 < port) (horder : port < xStar) (hmargin_pos : 0 < margin)
    (hmargin_lt : margin < height)
    (hgap : ∀ pos ∈ Icc port xStar, fast pos < height - margin) :
    Nonempty (Jump.Channel fast slow height port xStar) := by
  have one := shape.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have two := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  let domain := Icc (-1 : ℝ) 1 ×ˢ (Icc port xStar ×ˢ Jump.band height margin)
  let expr := fun data : ℝ × ℝ × ℝ => Jump.velocity fast slow data.1 data.2.1 data.2.2
  have smooth : ContDiffOn ℝ 1 expr domain := by
    unfold expr Jump.velocity
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop)
      (fun _ mem => sub_ne_zero.mpr ((hgap _ mem.2.1).trans_le mem.2.2.1).ne')
  have compact : IsCompact domain := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨bound, bounds⟩ := compact.bddAbove_image smooth.continuousOn.abs
  obtain ⟨lip, lipschitz⟩ := smooth.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))) compact
  let size := max 1 (max bound (lip : ℝ))
  refine ⟨margin, size, horder, hmargin_pos, hmargin_lt, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    hgap, ?_, ?_, ?_⟩
  · intro eps bias
    unfold BoxRegular Function.uncurry Jump.velocity
    exact contDiffOn_const.mul (ContDiffOn.fun_div (by fun_prop) (by fun_prop)
      (fun _ mem => sub_ne_zero.mpr ((hgap _ mem.1).trans_le mem.2.1).ne'))
  · intro bias tiny pos mem level inside
    exact (bounds (mem_image_of_mem _ (show (bias, pos, level) ∈ domain from ⟨abs_le.mp tiny, mem, inside⟩))).trans
      ((le_max_left ..).trans (le_max_right ..))
  · intro bias target tiny near pos mem first here last there
    have result := lipschitz.dist_le_mul (bias, pos, first) ⟨abs_le.mp tiny, mem, here⟩
      (target, pos, last) ⟨abs_le.mp near, mem, there⟩
    simp only [expr, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (first - last))] at result
    exact result.trans (mul_le_mul ((le_max_right ..).trans (le_max_right ..))
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      (le_max_of_le_left (abs_nonneg _)) (by unfold size; positivity))

/-! ### Piece 1 identification via `BoxRegular.compare` (zero inverse functions!) -/

theorem piece1_identify {fast slow path : ℝ → ℝ} {lo hi small large eps bias entry port xStar length height : ℝ}
    {channel : Jump.Channel fast slow height port xStar} {result : Plane}
    (box : Box fast slow lo hi small large)
    (heps : 0 < eps) (hbias : |bias| ≤ small)
    (hsub : Icc port xStar ⊆ Icc lo hi)
    (hseg : Jump.Segment channel (eps, entry, bias) result)
    (htrack : Track fast slow eps bias entry length lo hi path)
    (hstart : path 0 = port)
    (hlen : entry - result.1 ≤ length) :
    0 < entry - result.1 ∧
    path (entry - result.1) = xStar ∧
    (∫ t in (0 : ℝ)..(entry - result.1), (slow (path t) - bias)⁻¹) = result.2 := by
  obtain ⟨curve, hc0, hc1, hcb, hcd⟩ := hseg
  let tFun : ℝ → ℝ := fun x => entry - (curve x).1
  have ht_deriv (x : ℝ) (hx : x ∈ Icc port xStar) :
      HasDerivAt tFun (eps * (slow x - bias) / ((curve x).1 - fast x)) x := by
    have hd1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hcd x hx)).const_sub entry
    have hne : (curve x).1 - fast x ≠ 0 :=
      (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'
    refine hd1.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', Jump.velocity]
    field_simp; ring
  have ht_pos (x : ℝ) (hx : x ∈ Icc port xStar) :
      0 < eps * (slow x - bias) / ((curve x).1 - fast x) :=
    div_pos (mul_pos heps (box.speed_pos hbias (hsub hx)))
      (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1))
  have ht_cont : ContinuousOn tFun (Icc port xStar) := HasDerivAt.continuousOn ht_deriv
  have ht_mono : StrictMonoOn tFun (Icc port xStar) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) ht_cont fun x hx => by
      rw [(ht_deriv x (interior_subset hx)).deriv]; exact ht_pos x (interior_subset hx)
  have ht0 : tFun port = 0 := by simp [tFun, hc0]
  have ht1 : tFun xStar = entry - result.1 := by simp [tFun, hc1]
  have ht_star_pos : 0 < entry - result.1 := by
    rw [← ht1, ← ht0]
    exact ht_mono (left_mem_Icc.mpr channel.order.le) (right_mem_Icc.mpr channel.order.le) channel.order
  have ht_mem (x : ℝ) (hx : x ∈ Icc port xStar) : tFun x ∈ Icc 0 length := by
    rw [← ht0]
    exact ⟨ht_mono.monotoneOn (left_mem_Icc.mpr channel.order.le) hx hx.1,
      (ht_mono.monotoneOn hx (right_mem_Icc.mpr channel.order.le) hx.2).trans (ht1.le.trans hlen)⟩
  -- Compare `g(x) := path (tFun x)` with `id` using `BoxRegular.compare`
  let g : ℝ → ℝ := fun x => path (tFun x)
  let F : ℝ → ℝ → ℝ := fun x w =>
    (((curve x).1 - fast w) / ((curve x).1 - fast x)) * ((slow x - bias) / (slow w - bias))
  have hg_ode (x : ℝ) (hx : x ∈ Icc port xStar) : HasDerivAt g (F x (g x)) x := by
    have hd := (htrack.equation (tFun x) (ht_mem x hx)).comp x (ht_deriv x hx)
    refine hd.congr_deriv ?_
    have hsp_x : slow x - bias ≠ 0 := (box.speed_pos hbias (hsub hx)).ne'
    have hsp_g : slow (g x) - bias ≠ 0 := (box.speed_pos hbias (htrack.bounded (ht_mem x hx))).ne'
    have hgp_x : (curve x).1 - fast x ≠ 0 :=
      (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'
    have hsub_eq : entry - tFun x = (curve x).1 := by unfold tFun; ring
    simp only [F, g, velocity, hsub_eq]
    have he := heps.ne'
    field_simp
  have hid_ode (x : ℝ) (hx : x ∈ Icc port xStar) : HasDerivAt id (F x (id x)) x := by
    have hsp_x : slow x - bias ≠ 0 := (box.speed_pos hbias (hsub hx)).ne'
    have hgp_x : (curve x).1 - fast x ≠ 0 :=
      (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'
    have h := hasDerivAt_id' x
    exact h.congr_deriv (by simp [F, id, div_self hgp_x, div_self hsp_x])
  have hF_reg : BoxRegular F port xStar lo hi := by
    have hfast := box.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    have hslow := box.regular.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    have hcurve_cd : ContDiffOn ℝ 1 (fun x => (curve x).1) (Icc port xStar) := by
      have hd_c (x : ℝ) (hx : x ∈ Icc port xStar) :
          HasDerivAt (fun z => (curve z).1) (eps * Jump.velocity fast slow bias x (curve x).1) x :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hcd x hx))
      have hcont_c : ContinuousOn (fun x => (curve x).1) (Icc port xStar) := HasDerivAt.continuousOn hd_c
      have hcont_d : ContinuousOn (fun x => eps * Jump.velocity fast slow bias x (curve x).1) (Icc port xStar) := by
        unfold Jump.velocity
        exact continuousOn_const.mul (ContinuousOn.div (continuousOn_const.sub hslow.continuous.continuousOn)
          (hcont_c.sub hfast.continuous.continuousOn)
          (fun x hx => (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'))
      exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc channel.order)).mpr
        ⟨fun x hx => (hd_c x hx).differentiableAt.differentiableWithinAt,
         hcont_d.congr fun x hx => (hd_c x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc channel.order x hx)⟩
    let D := Icc port xStar ×ˢ Icc lo hi
    unfold BoxRegular Function.uncurry F
    have hc_fst : ContDiffOn ℝ 1 (fun xw : ℝ × ℝ => (curve xw.1).1) D :=
      hcurve_cd.comp contDiffOn_fst (fun _ m => m.1)
    have hf_fst : ContDiffOn ℝ 1 (fun xw : ℝ × ℝ => fast xw.1) D :=
      hfast.contDiffOn.comp contDiffOn_fst (fun _ _ => mem_univ _)
    have hf_snd : ContDiffOn ℝ 1 (fun xw : ℝ × ℝ => fast xw.2) D :=
      hfast.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)
    have hs_fst : ContDiffOn ℝ 1 (fun xw : ℝ × ℝ => slow xw.1) D :=
      hslow.contDiffOn.comp contDiffOn_fst (fun _ _ => mem_univ _)
    have hs_snd : ContDiffOn ℝ 1 (fun xw : ℝ × ℝ => slow xw.2) D :=
      hslow.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)
    exact ContDiffOn.mul
      (ContDiffOn.fun_div (hc_fst.sub hf_snd) (hc_fst.sub hf_fst)
        (fun _ m => (sub_pos.mpr ((channel.gap _ m.1).trans_le (hcb _ m.1).1)).ne'))
      (ContDiffOn.fun_div (hs_fst.sub contDiffOn_const) (hs_snd.sub contDiffOn_const)
        (fun _ m => (box.speed_pos hbias m.2).ne'))
  have hg0 : g port = port := by simp [g, ht0, hstart]
  have hle1 := hF_reg.compare channel.order.le hg_ode hid_ode hg0.le
    (fun x hx => htrack.bounded (ht_mem x hx)) (fun x hx => hsub hx) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hle2 := hF_reg.compare channel.order.le hid_ode hg_ode hg0.ge
    (fun x hx => hsub hx) (fun x hx => htrack.bounded (ht_mem x hx)) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hsame (x : ℝ) (hx : x ∈ Icc port xStar) : path (tFun x) = x := (hle1 x hx).antisymm (hle2 x hx)
  refine ⟨ht_star_pos, by rw [← ht1]; exact hsame xStar (right_mem_Icc.mpr channel.order.le), ?_⟩
  -- Change of variables `t = tFun x`
  have hS_deriv (x : ℝ) (hx : x ∈ Icc port xStar) :
      HasDerivAt (fun z => (curve z).2) (eps * ((curve x).1 - fast x)⁻¹) x := by
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hcd x hx)
    simpa [Function.comp_def] using this
  have hcont_c : ContinuousOn (fun x => (curve x).1) (Icc port xStar) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp_continuousOn (HasDerivAt.continuousOn hcd)
  have hcv := intervalIntegral.integral_comp_mul_deriv'' (a := port) (b := xStar) (f := tFun)
    (f' := fun x => eps * (slow x - bias) / ((curve x).1 - fast x))
    (g := fun t => (slow (path t) - bias)⁻¹)
    (by rwa [uIcc_of_le channel.order.le])
    (fun x hx => (ht_deriv x (by
      rw [min_eq_left channel.order.le, max_eq_right channel.order.le] at hx
      exact Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (by
      rw [uIcc_of_le channel.order.le]
      exact ContinuousOn.div (continuousOn_const.mul (box.regular.continuous.continuousOn.sub continuousOn_const))
        (hcont_c.sub box.smooth.continuous.continuousOn)
        (fun x hx => (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'))
    (by
      have himg : tFun '' uIcc port xStar ⊆ Icc 0 length := by
        rw [uIcc_of_le channel.order.le]; rintro _ ⟨x, hx, rfl⟩; exact ht_mem x hx
      refine ContinuousOn.inv₀ ?_ (fun t ht => (box.speed_pos hbias (htrack.bounded (himg ht))).ne')
      exact (box.regular.continuous.comp_continuousOn (htrack.continuous.mono himg)).sub continuousOn_const)
  rw [ht0, ht1] at hcv
  change (∫ x in port..xStar, (slow (path (tFun x)) - bias)⁻¹ *
    (eps * (slow x - bias) / ((curve x).1 - fast x))) = _ at hcv
  rw [← hcv]
  have hcongr : (∫ x in port..xStar, (slow (path (tFun x)) - bias)⁻¹ *
      (eps * (slow x - bias) / ((curve x).1 - fast x))) =
      ∫ x in port..xStar, eps * ((curve x).1 - fast x)⁻¹ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le channel.order.le] at hx
      rw [hsame x hx]
      have hsp := (box.speed_pos hbias (hsub hx)).ne'
      have hgp := (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'
      field_simp
  rw [hcongr]
  have hcont_S : ContinuousOn (fun x => eps * ((curve x).1 - fast x)⁻¹) (Icc port xStar) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (hcont_c.sub box.smooth.continuous.continuousOn)
      (fun x hx => (sub_pos.mpr ((channel.gap x hx).trans_le (hcb x hx).1)).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hS_deriv x (by rwa [uIcc_of_le channel.order.le] at hx))
    (hcont_S.intervalIntegrable_of_Icc channel.order.le)]
  simp [hc0, hc1]

/-! ### Helpers for Piece 2 & Piece 3 -/

theorem evalPartial_nested_dirDeriv {H : (Plane × ℝ) × ℝ → ℝ} {p : Plane} {t w : ℝ}
    {γ : List Plane} {δ β : ℕ} (hH : SmoothAt H ((p, t), w)) :
    evalPartial (fun qt : Plane × ℝ => iteratedDeriv β (fun w' => H (qt, w')) w) γ δ p t =
      dirDeriv ((γ.map (fun v => ((v, (0 : ℝ)), (0 : ℝ))) ++
        List.replicate δ (((0 : Plane), (1 : ℝ)), (0 : ℝ))) ++
        List.replicate β (((0 : Plane), (0 : ℝ)), (1 : ℝ))) H ((p, t), w) := by
  let g_fn : Plane × ℝ → (Plane × ℝ) × ℝ := fun qt => (qt, w)
  let incl : Plane × ℝ → (Plane × ℝ) × ℝ := fun vt => (vt, (0 : ℝ))
  have hinner : (fun qt : Plane × ℝ => iteratedDeriv β (fun w' => H (qt, w')) w) =ᶠ[𝓝 (p, t)]
      fun qt => dirDeriv (List.replicate β (((0 : Plane), (0 : ℝ)), (1 : ℝ))) H (qt, w) := by
    have hct : ContinuousAt g_fn (p, t) := by unfold g_fn; fun_prop
    filter_upwards [hct.tendsto.eventually hH.eventually] with qt hqt
    have := evalPartial_eq_dirDeriv (F := H) (p := qt) (z := w) (α := []) (β := β) hqt
    have h0 : (0 : Plane × ℝ) = ((0 : Plane), (0 : ℝ)) := rfl
    simpa [evalPartial, dirDeriv, h0] using this
  have hpush : ∀ (xs : List (Plane × ℝ)) (k : (Plane × ℝ) × ℝ → ℝ) (y : Plane × ℝ),
      SmoothAt k (y, w) → dirDeriv xs (fun qt => k (qt, w)) y = dirDeriv (xs.map incl) k (y, w) := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro k y hky
      have hct : ContinuousAt g_fn y := by unfold g_fn; fun_prop
      have hn : dirDeriv xs (fun qt => k (qt, w)) =ᶠ[𝓝 y] fun z => dirDeriv (xs.map incl) k (z, w) :=
        (hct.tendsto.eventually hky.eventually).mono fun z hz => ih k z hz
      change fderiv ℝ (dirDeriv xs (fun qt => k (qt, w))) y x =
        fderiv ℝ (dirDeriv (xs.map incl) k) (y, w) (incl x)
      rw [hn.fderiv_eq]
      exact fderiv_fst_eq (dirDeriv_smooth (vs := xs.map incl) hky).self
  have hsm_in : SmoothAt (fun qt : Plane × ℝ => dirDeriv (List.replicate β (((0 : Plane), (0 : ℝ)), (1 : ℝ))) H (qt, w)) (p, t) :=
    (dirDeriv_smooth hH).comp (f := g_fn) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const w _))
  have hinner_eq : (fun qt : Plane × ℝ => iteratedDeriv β (fun w' => H (qt, w')) w) =
      fun qt => evalPartial H [] β qt w := by
    funext qt; simp [evalPartial, dirDeriv]
  have hsm_ep : SmoothAt (fun qz : (Plane × ℝ) × ℝ => evalPartial H [] β qz.1 qz.2) ((p, t), w) :=
    evalPartial_smooth (α := []) (β := β) hH
  have hsm_ep_t : SmoothAt (fun qt : Plane × ℝ => evalPartial H [] β qt w) (p, t) :=
    hsm_ep.comp (f := g_fn) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const w _))
  have hstep1 := evalPartial_eq_dirDeriv (F := fun qt : Plane × ℝ => evalPartial H [] β qt w)
    (p := p) (z := t) (α := γ) (β := δ) hsm_ep_t
  rw [hinner_eq, hstep1]
  have hcongr : (fun qt : Plane × ℝ => evalPartial H [] β qt w) =ᶠ[𝓝 (p, t)]
      fun qt => dirDeriv (List.replicate β (((0 : Plane), (0 : ℝ)), (1 : ℝ))) H (qt, w) := by
    rw [← hinner_eq]; exact hinner
  rw [(dirDeriv_congr hcongr).eq_of_nhds,
    hpush _ _ (p, t) (dirDeriv_smooth hH),
    ← dirDeriv_append]
  simp only [List.map_append, List.map_map, List.map_replicate]
  rfl

theorem dirDeriv_slice_fst {f : Plane → ℝ} {e b : ℝ} {us : List ℝ} (hf : SmoothAt f (e, b)) :
    dirDeriv us (fun x => f (x, b)) e = us.prod * partialXY us.length 0 f (e, b) := by
  induction us generalizing e with
  | nil => simp [dirDeriv, partialXY, partialList]
  | cons v us ih =>
    have hct : ContinuousAt (fun x : ℝ => (x, b)) e := continuousAt_id.prodMk continuousAt_const
    have hn : dirDeriv us (fun x => f (x, b)) =ᶠ[𝓝 e] fun x => us.prod * partialXY us.length 0 f (x, b) :=
      (hct.tendsto.eventually hf.eventually).mono fun x hx => ih hx
    change fderiv ℝ (dirDeriv us (fun x => f (x, b))) e v = _
    rw [hn.fderiv_eq]
    have hsm_p : SmoothAt (partialXY us.length 0 f) (e, b) := dirDeriv_smooth hf
    have hfd := (((hsm_p.self.differentiableAt (by simp)).hasFDerivAt).comp e
      (((hasDerivAt_id' e).hasFDerivAt).prodMk (hasFDerivAt_const b e)) :
        HasFDerivAt (fun x : ℝ => partialXY us.length 0 f (x, b)) _ e).const_mul us.prod
    have hval := congrArg (fun L => L v) hfd.fderiv
    change fderiv ℝ (fun x : ℝ => us.prod * partialXY us.length 0 f (x, b)) e v = _
    have hval' : fderiv ℝ (fun x : ℝ => us.prod * partialXY us.length 0 f (x, b)) e v =
        us.prod * fderiv ℝ (partialXY us.length 0 f) (e, b) (v, 0) := by
      simpa [partialXY, Function.comp_def, smul_eq_mul] using hval
    have hsc : (v, (0 : ℝ)) = v • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hval', hsc, map_smul, smul_eq_mul, List.prod_cons, List.length_cons]
    have hstep : fderiv ℝ (partialXY us.length 0 f) (e, b) (1, 0) = partialXY (us.length + 1) 0 f (e, b) := by
      simp only [partialXY, partialList, List.replicate_succ]; rfl
    rw [hstep]; ring

theorem invF_evalPartial_zero_first {slow : ℝ → ℝ} {p : Plane} {w : ℝ}
    (hs : ContDiff ℝ ∞ slow) (hpos : 0 < slow w - p.2)
    {α : List Plane} {β : ℕ} (hd : hasDamped isFirstDir α) :
    evalPartial (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) α β p w = 0 := by
  let invF : Plane × ℝ → ℝ := fun qw => (slow qw.2 - qw.1.2)⁻¹
  have hopen : IsOpen {y : Plane × ℝ | 0 < slow y.2 - y.1.2} :=
    isOpen_lt continuous_const ((hs.continuous.comp continuous_snd).sub continuous_fst.snd)
  have hsm : SmoothAt invF (p, w) := by
    filter_upwards [hopen.mem_nhds hpos] with y hy
    have hne : slow y.2 - y.1.2 ≠ 0 := hy.ne'
    unfold invF; fun_prop (disch := assumption)
  rw [evalPartial_eq_dirDeriv hsm]
  obtain ⟨v, hv, hvd⟩ := hd
  refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun u : Plane => (u, (0 : ℝ))) hv)) hsm ?_
  filter_upwards [hsm.eventually] with qz hqz
  have hconst : (fun τ : ℝ => invF (qz + τ • (v, 0))) = fun _ => invF qz := by
    funext τ; simp [invF, hvd.1]
  have hline : HasDerivAt (fun τ : ℝ => qz + τ • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v, (0 : ℝ)) : Plane × ℝ)).const_add qz
  have hfd_q : HasFDerivAt invF (fderiv ℝ invF qz) (qz + (0 : ℝ) • (v, (0 : ℝ))) := by
    simpa only [zero_smul, add_zero] using (hqz.self.differentiableAt (by simp)).hasFDerivAt
  have hd1 : HasDerivAt (fun τ : ℝ => invF (qz + τ • (v, 0))) (fderiv ℝ invF qz (v, 0)) 0 := by
    simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
  have hd0 : HasDerivAt (fun τ : ℝ => invF (qz + τ • (v, 0))) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  exact hd1.unique hd0

/-! ### Complete 3-piece higher-order estimate on `rightPart` -/

theorem dirDeriv_fst_bound (p : Plane) (vs : List Plane) (hne : vs ≠ []) :
    |dirDeriv vs (Prod.fst : Plane → ℝ) p| ≤ prodNorm vs := by
  have h1 (q : Plane) (u : Plane) : dirDeriv [u] (Prod.fst : Plane → ℝ) q = u.1 := by
    change fderiv ℝ (Prod.fst : Plane → ℝ) q u = u.1
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).fderiv]; rfl
  have hconst : ∀ (rs : List Plane) (u : Plane),
      dirDeriv (u :: rs) (Prod.fst : Plane → ℝ) = fun _ => dirDeriv (u :: rs) (Prod.fst : Plane → ℝ) p := by
    intro rs; induction rs with
    | nil => intro u; funext q; simp only [h1]
    | cons z zs ih =>
      intro u; funext q
      change fderiv ℝ (dirDeriv (z :: zs) (Prod.fst : Plane → ℝ)) q u =
        fderiv ℝ (dirDeriv (z :: zs) (Prod.fst : Plane → ℝ)) p u
      rw [ih z, (hasFDerivAt_const _ q).fderiv, (hasFDerivAt_const _ p).fderiv]
  match vs with
  | [] => exact absurd rfl hne
  | [v] =>
    rw [h1 p v]; simpa [prodNorm] using norm_fst_le v
  | v :: w :: rest =>
    change |fderiv ℝ (dirDeriv (w :: rest) (Prod.fst : Plane → ℝ)) p v| ≤ _
    rw [hconst rest w, (hasFDerivAt_const _ p).fderiv]; simpa using prodNorm_nonneg (v :: w :: rest)

private theorem piece2_higher {fast slow : ℝ → ℝ}
    {after : Plane × ℝ → ℝ} {tStar L : Plane → ℝ} {p : Plane}
    {lo hi small large eps xStar len y₁ ρ₀ r_e height M_v2 M_inv B_t B_L : ℝ}
    (heps : 0 < eps) (hρ₀ : 0 < ρ₀) (hdcy : 0 < decay small large)
    (hMv2_nn : 0 ≤ M_v2) (hMi_nn : 0 ≤ M_inv) (hBt_nn : 0 ≤ B_t) (hBL_nn : 0 ≤ B_L)
    (hshape : ContDiff ℝ ∞ fast) (hcontrol : ContDiff ℝ ∞ slow)
    (hbox : Box fast slow lo hi small large)
    (hp_entry : p.1 ∈ Icc (height - r_e) (height + r_e))
    (hp_bias : |p.2| ≤ small)
    (hrun_p : Track fast slow eps p.2 p.1 len lo hi (fun t => after (p, t)))
    (hafter_sm : ∀ t ∈ Icc 0 len, SmoothAt after (p, t))
    (hpaths_run : ∀ᶠ q in 𝓝 p, Track fast slow eps q.2 q.1 len lo hi (fun t => after (q, t)))
    (htStar_sm : SmoothAt tStar p) (hL_sm : SmoothAt L p)
    (_hL_def : ∀ q, L q = q.1 - tStar q - y₁)
    (htStar_p_pos : 0 < tStar p) (hL_p_lo : 3 / 4 * ρ₀ ≤ L p) (hL_p_pos : 0 < L p)
    (hL_end_ev : ∀ᶠ q in 𝓝 p, 0 < tStar q ∧ 0 < L q ∧ tStar q + L q ≤ len)
    (hgap_after : ∀ t ∈ Icc (tStar p) len, |fast (after (p, t)) - (p.1 - t)| ≤ gapMargin small large)
    (hp1_xStar : ∀ᶠ q in 𝓝 p, after (q, tStar q) = xStar)
    (htStar_deriv_bd : ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs tStar p| ≤ B_t * prodNorm vs)
    (hL_deriv_bd : ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs L p| ≤ B_L * prodNorm vs)
    (hvelR_sm : ∀ x ∈ ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi,
      SmoothAt (fun qtw : (Plane × ℝ) × ℝ => (qtw.1.1.1 - qtw.1.2 - fast qtw.2) / (slow qtw.2 - qtw.1.1.2)) x)
    (hMv2 : ∀ x ∈ ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi,
      ∀ vs : List ((Plane × ℝ) × ℝ), vs.length ≤ 3 →
        |dirDeriv vs (fun qtw : (Plane × ℝ) × ℝ => (qtw.1.1.1 - qtw.1.2 - fast qtw.2) / (slow qtw.2 - qtw.1.1.2)) x| ≤
          M_v2 * prodNorm vs)
    (hinv_sm : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      SmoothAt (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x)
    (hMi : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      ∀ vs : List (Plane × ℝ), vs.length ≤ 3 →
        |dirDeriv vs (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x| ≤ M_inv * prodNorm vs) :
    let dcy := decay small large
    let M_G2_c := (2 : ℝ) ^ 3 * B_L * ((1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3)
    let rate2_coef := 9 / 16 * ρ₀ * dcy
    let M_r2 := M_G2_c / rate2_coef
    let Y_Z1 := max (contractConst M_r2 0 3) 1
    let B_I2 := (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_Z1) ^ 3
    let C_p2 := (2 : ℝ) ^ 3 * B_L * B_I2
    let τFun : Plane → ℝ → ℝ := fun q s => tStar q + s * L q
    let Z : Plane × ℝ → ℝ := fun qs => after (qs.1, τFun qs.1 qs.2)
    let invF : Plane × ℝ → ℝ := fun qw => (slow qw.2 - qw.1.2)⁻¹
    let piece2Cost : Plane → ℝ := fun q => L q * ∫ s in (0 : ℝ)..1, invF (q, Z (q, s))
    (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => Z (q, 1)) p| ≤ Y_Z1 * prodNorm vs) ∧
    SmoothAt piece2Cost p ∧
    (∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs piece2Cost p| ≤ C_p2 * prodNorm vs) := by
  intro dcy M_G2_c rate2_coef M_r2 Y_Z1 B_I2 C_p2 τFun Z invF piece2Cost
  let velR : (Plane × ℝ) × ℝ → ℝ := fun qtw => (qtw.1.1.1 - qtw.1.2 - fast qtw.2) / (slow qtw.2 - qtw.1.1.2)
  have hr2c_pos : 0 < rate2_coef := by positivity
  have hMr2_nn : 0 ≤ M_r2 := by
    have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _
    unfold M_r2 M_G2_c; positivity
  have hYZ1_nn : 0 ≤ Y_Z1 := le_trans zero_le_one (le_max_right _ _)
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      cases m with
      | zero => simp [lowerCount]
      | succ n => simp only [lowerCount]; nlinarith
  have hτ_mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : τFun p s ∈ Icc (tStar p) len := by
    have hsum := hL_end_ev.self_of_nhds.2.2
    exact ⟨by unfold τFun; linarith [mul_nonneg hs.1 hL_p_pos.le],
      by unfold τFun; linarith [mul_le_mul_of_nonneg_right hs.2 hL_p_pos.le, hsum]⟩
  have hZ_sm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : SmoothAt Z (p, s) := by
    have ht_cc : τFun p s ∈ Icc (0 : ℝ) len := ⟨htStar_p_pos.le.trans (hτ_mem s hs).1, (hτ_mem s hs).2⟩
    exact (hafter_sm _ ht_cc).comp (f := fun qs : Plane × ℝ => (qs.1, τFun qs.1 qs.2))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk
        ((htStar_sm.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).add
          ((SmoothAt.of_contDiff contDiff_snd).mul
            (hL_sm.comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)))))
  let G₂ : (Plane × ℝ) × ℝ → ℝ := fun qsw => (L qsw.1.1 / eps) * velR ((qsw.1.1, τFun qsw.1.1 qsw.1.2), qsw.2)
  have hG₂_sm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : SmoothAt G₂ ((p, s), Z (p, s)) := by
    have ht_cc : τFun p s ∈ Icc (0 : ℝ) len := ⟨htStar_p_pos.le.trans (hτ_mem s hs).1, (hτ_mem s hs).2⟩
    have hmemK : ((p, τFun p s), Z (p, s)) ∈
        ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi :=
      ⟨⟨⟨hp_entry, abs_le.mp hp_bias⟩, ht_cc⟩, hrun_p.bounded ht_cc⟩
    have hL_comp : SmoothAt (fun x : (Plane × ℝ) × ℝ => L x.1.1) ((p, s), Z (p, s)) :=
      hL_sm.comp (f := fun x : (Plane × ℝ) × ℝ => x.1.1)
        ((SmoothAt.of_contDiff contDiff_fst).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))
    have hdiv_sm : SmoothAt (fun x : (Plane × ℝ) × ℝ => L x.1.1 / eps) ((p, s), Z (p, s)) := by
      have heq : (fun x : (Plane × ℝ) × ℝ => L x.1.1 / eps) = fun x => L x.1.1 * eps⁻¹ := by
        funext x; rw [div_eq_mul_inv]
      rw [heq]; exact hL_comp.mul (SmoothAt.const eps⁻¹ _)
    exact hdiv_sm.mul
      ((hvelR_sm _ hmemK).comp (f := fun x : (Plane × ℝ) × ℝ => ((x.1.1, τFun x.1.1 x.1.2), x.2))
        (((SmoothAt.of_contDiff contDiff_fst).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst) |>.prodMk
          ((htStar_sm.comp (f := fun x : (Plane × ℝ) × ℝ => x.1.1)
            ((SmoothAt.of_contDiff contDiff_fst).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst))).add
            (((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).mul
              hL_comp))).prodMk
          (SmoothAt.of_contDiff contDiff_snd)))
  have hZ_ode (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun σ => Z (q, σ)) (G₂ ((q, s), Z (q, s))) s := by
    filter_upwards [hL_end_ev, hpaths_run] with q ⟨htp, hLp, hsum⟩ hrun
    have hτ_in : τFun q s ∈ Icc 0 len :=
      ⟨by unfold τFun; linarith [htp, mul_nonneg hs.1 hLp.le],
       by unfold τFun; linarith [mul_le_mul_of_nonneg_right hs.2 hLp.le, hsum]⟩
    have hd_τ : HasDerivAt (fun σ => τFun q σ) (L q) s := by
      have h := ((hasDerivAt_id' s).mul_const (L q)).const_add (tStar q)
      simpa only [one_mul, τFun] using h
    have hd := (hrun.equation _ hτ_in).comp s hd_τ
    refine hd.congr_deriv ?_
    simp only [G₂, velR, velocity, Z]; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  let rate₂ : ℝ := rate2_coef / eps
  have hrate₂_pos : 0 < rate₂ := div_pos hr2c_pos heps
  have hG₂_contract (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      deriv (fun w => G₂ ((p, s), w)) (Z (p, s)) ≤ -rate₂ := by
    have hτ_in := hτ_mem s hs
    have hτ_cc : τFun p s ∈ Icc 0 len := ⟨htStar_p_pos.le.trans hτ_in.1, hτ_in.2⟩
    have hvel_eq : (fun w => G₂ ((p, s), w)) = fun w => L p * velocity fast slow eps p.2 p.1 (τFun p s) w := by
      funext w; unfold G₂ velR velocity; dsimp only
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hvel_eq, deriv_const_mul (L p) (by
      have hsp : eps * (slow (Z (p, s)) - p.2) ≠ 0 :=
        (mul_pos heps (hbox.speed_pos hp_bias (hrun_p.bounded hτ_cc))).ne'
      have hnum := ((contDiff_infty_iff_deriv.mp hshape).1 (Z (p, s))).hasDerivAt.const_sub (p.1 - τFun p s)
      have hden := (((contDiff_infty_iff_deriv.mp hcontrol).1 (Z (p, s))).hasDerivAt.sub_const p.2).const_mul eps
      exact (hnum.div hden hsp).differentiableAt)]
    have hc := hbox.velocity_contracting heps hp_bias (hrun_p.bounded hτ_cc) (hgap_after (τFun p s) hτ_in)
    refine (mul_le_mul_of_nonneg_left hc hL_p_pos.le).trans ?_
    have h2 : 9 / 16 * ρ₀ * dcy / eps ≤ L p * (3 / 4 * (dcy / eps)) := by
      have : 0 ≤ 3 / 4 * (dcy / eps) := by positivity
      calc 9 / 16 * ρ₀ * dcy / eps = (3 / 4 * ρ₀) * (3 / 4 * (dcy / eps)) := by ring
        _ ≤ L p * (3 / 4 * (dcy / eps)) := mul_le_mul_of_nonneg_right hL_p_lo this
    unfold rate₂ rate2_coef; linarith
  have hτ_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (us : List Plane) (_hu1 : 1 ≤ us.length) (hu2 : us.length ≤ 3) :
      |dirDeriv us (fun q => τFun q s) p| ≤ (B_t + B_L) * prodNorm us := by
    change |dirDeriv us (fun q => tStar q + s * L q) p| ≤ _
    rw [dirDeriv_add htStar_sm ((SmoothAt.const s p).mul hL_sm), dirDeriv_const_mul s hL_sm]
    have h1 := htStar_deriv_bd us hu2
    have h2 := hL_deriv_bd us hu2
    calc |dirDeriv us tStar p + s * dirDeriv us L p|
        ≤ |dirDeriv us tStar p| + s * |dirDeriv us L p| := by
          have := abs_add_le (dirDeriv us tStar p) (s * dirDeriv us L p)
          rwa [abs_mul, abs_of_nonneg hs.1] at this
      _ ≤ B_t * prodNorm us + 1 * (B_L * prodNorm us) :=
          add_le_add h1 (mul_le_mul hs.2 h2 (abs_nonneg _) zero_le_one)
      _ = (B_t + B_L) * prodNorm us := by ring
  have hG₂_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (α : List Plane) (β : ℕ)
      (_ha : 1 ≤ α.length + β) (hb : α.length + β ≤ 3) :
      |evalPartial (fun qw : Plane × ℝ => G₂ ((qw.1, s), qw.2)) α β p (Z (p, s))| ≤
      M_r2 * rate₂ * prodNorm α := by
    have hτ_in := hτ_mem s hs
    have hτ_cc : τFun p s ∈ Icc 0 len := ⟨htStar_p_pos.le.trans hτ_in.1, hτ_in.2⟩
    have hmemK : ((p, τFun p s), Z (p, s)) ∈
        ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi :=
      ⟨⟨⟨hp_entry, abs_le.mp hp_bias⟩, hτ_cc⟩, hrun_p.bounded hτ_cc⟩
    let F_β : Plane × ℝ → ℝ := fun qt => iteratedDeriv β (fun w' => velR (qt, w')) (Z (p, s))
    have hsm_vel_sl : SmoothAt velR ((p, τFun p s), Z (p, s)) := hvelR_sm _ hmemK
    have hsm_Fβ : SmoothAt F_β (p, τFun p s) := by
      have h := evalPartial_smooth (G := velR) (α := []) (β := β) hsm_vel_sl
      have heq : (fun qz : (Plane × ℝ) × ℝ => evalPartial velR [] β qz.1 qz.2) =
          fun qz => iteratedDeriv β (fun w' => velR (qz.1, w')) qz.2 := by
        funext qz; simp [evalPartial, dirDeriv]
      rw [heq] at h
      exact h.comp (f := fun qt : Plane × ℝ => (qt, Z (p, s)))
        ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const (Z (p, s)) _))
    have hsm_τs : SmoothAt (fun q => τFun q s) p := htStar_sm.add ((SmoothAt.const s p).mul hL_sm)
    have hFβ_bd (γ : List Plane) (δ : ℕ) (hgd : γ.length + δ ≤ 3 - β) :
        |evalPartial F_β γ δ p (τFun p s)| ≤ M_v2 * prodNorm γ := by
      rw [evalPartial_nested_dirDeriv hsm_vel_sl]
      have hpn_eq : prodNorm ((γ.map (fun v => ((v, (0 : ℝ)), (0 : ℝ))) ++
          List.replicate δ (((0 : Plane), (1 : ℝ)), (0 : ℝ))) ++
          List.replicate β (((0 : Plane), (0 : ℝ)), (1 : ℝ))) = prodNorm γ := by
        rw [prodNorm_append, prodNorm_append]
        have h1 : ∀ (γ' : List Plane), prodNorm (γ'.map (fun v => ((v, (0 : ℝ)), (0 : ℝ)))) = prodNorm γ' := by
          intro γ'; induction γ' with
          | nil => rfl
          | cons v γ' ih' => rw [List.map_cons, prodNorm_cons, prodNorm_cons, ih']; simp [Prod.norm_def]
        have h2 : ∀ (m : ℕ), prodNorm (List.replicate m ((((0 : Plane), (1 : ℝ)), (0 : ℝ)) : (Plane × ℝ) × ℝ)) = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [List.replicate_succ, prodNorm_cons, ihm]; simp [Prod.norm_def]
        have h3 : ∀ (m : ℕ), prodNorm (List.replicate m ((((0 : Plane), (0 : ℝ)), (1 : ℝ)) : (Plane × ℝ) × ℝ)) = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [List.replicate_succ, prodNorm_cons, ihm]; simp [Prod.norm_def]
        rw [h1 γ, h2 δ, h3 β, mul_one, mul_one]
      rw [← hpn_eq]
      exact hMv2 _ hmemK _ (by simp; omega)
    have hV_bd (us : List Plane) (hus : us.length ≤ α.length) :
        |dirDeriv us (fun q => F_β (q, τFun q s)) p| ≤
          (1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3 * prodNorm us := by
      by_cases hne : us = []
      · subst hne
        have h0 := hFβ_bd [] 0 (by omega)
        simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, evalPartial] at h0 ⊢
        have h1 : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by
          have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; linarith
        have h2 : (1 : ℝ) ≤ (1 + 2 * B_t + B_L) ^ 3 := one_le_pow₀ (by linarith)
        exact h0.trans (by
          calc M_v2 = 1 * M_v2 * 1 := by ring
            _ ≤ (1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3 := by gcongr)
      · have hbc := dirDeriv_comp_bound (G := F_β) (g := fun q => τFun q s) (p := p) (vs := us)
          (M := M_v2) (Y := B_t + B_L) hsm_Fβ hsm_τs hne hMv2_nn (by positivity)
          (fun γ δ _ hgd => hFβ_bd γ δ (by omega))
          (fun ws hw1 hw2 => hτ_bd s hs ws hw1 (by omega))
        refine hbc.trans ?_
        have hlc : (lowerCount us.length : ℝ) ≤ (lowerCount 3 : ℝ) := by
          exact_mod_cast hlc_mono (by omega : us.length ≤ 3)
        have hbase : 1 + (B_t + B_L) ≤ 1 + 2 * B_t + B_L := by linarith
        have hpow : (1 + (B_t + B_L)) ^ us.length ≤ (1 + 2 * B_t + B_L) ^ 3 :=
          (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ (by linarith) (by omega))
        have hpn := prodNorm_nonneg us
        gcongr
    have hsm_V : SmoothAt (fun q => F_β (q, τFun q s)) p :=
      hsm_Fβ.comp (f := fun q => (q, τFun q s)) ((SmoothAt.of_contDiff contDiff_id).prodMk hsm_τs)
    have heq_G2 : evalPartial (fun qw : Plane × ℝ => G₂ ((qw.1, s), qw.2)) α β p (Z (p, s)) =
        eps⁻¹ * dirDeriv α (fun q => L q * F_β (q, τFun q s)) p := by
      have hiter (q : Plane) :
          iteratedDeriv β (fun w' => G₂ ((q, s), w')) (Z (p, s)) =
          eps⁻¹ * (L q * F_β (q, τFun q s)) := by
        have hrew : (fun w' => G₂ ((q, s), w')) =
            fun w' => (eps⁻¹ * L q) * velR ((q, τFun q s), w') := by
          funext w'; unfold G₂; dsimp only; rw [div_eq_mul_inv]; ring
        rw [hrew, iteratedDeriv_const_mul_field]
        change (eps⁻¹ * L q) * F_β (q, τFun q s) = eps⁻¹ * (L q * F_β (q, τFun q s)); ring
      rw [evalPartial]; simp_rw [hiter]
      rw [dirDeriv_const_mul eps⁻¹ (hL_sm.mul hsm_V)]
    rw [heq_G2, abs_mul, abs_of_pos (inv_pos.mpr heps)]
    have hprod := dirDeriv_product_bound (vs := α) hL_sm hsm_V hBL_nn
      (by have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)
      (fun us hus => hL_deriv_bd us (by omega)) hV_bd
    have hpow2 : (2 : ℝ) ^ α.length ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hV_c_nn : 0 ≤ (1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3 := by
      have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity
    calc eps⁻¹ * |dirDeriv α (fun q => L q * F_β (q, τFun q s)) p|
        ≤ eps⁻¹ * ((2 : ℝ) ^ 3 * B_L * ((1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3) * prodNorm α) := by
          refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (inv_pos.mpr heps).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow2 hBL_nn) hV_c_nn)
            (prodNorm_nonneg α)
      _ = M_r2 * rate₂ * prodNorm α := by
          have hcanc : M_r2 * rate₂ = eps⁻¹ * M_G2_c := by
            unfold M_r2 rate₂; rw [div_mul_div_cancel₀ hr2c_pos.ne', div_eq_inv_mul]
          rw [hcanc]; change eps⁻¹ * (M_G2_c * prodNorm α) = eps⁻¹ * M_G2_c * prodNorm α; ring
  have hZ_init_eq : (fun q => Z (q, 0)) =ᶠ[𝓝 p] fun _ => xStar :=
    hp1_xStar.mono fun q hq => by simp only [Z, τFun, zero_mul, add_zero, hq]
  have hZ_init_bd (vs : List Plane) (h1 : 1 ≤ vs.length) (_h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => Z (q, 0)) p| ≤ 0 * prodNorm vs := by
    rw [(dirDeriv_congr hZ_init_eq).eq_of_nhds, dirDeriv_const xStar p (by intro h; simp [h] at h1), abs_zero, zero_mul]
  have hZ_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => Z (q, s)) p| ≤ Y_Z1 * prodNorm vs :=
    (dirDeriv_contracting_bound_explicit hrate₂_pos hMr2_nn hZ_sm hG₂_sm hZ_ode hG₂_contract
      hG₂_bd hZ_init_bd s hs vs h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (prodNorm_nonneg vs))
  have hinvZ_sm (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : SmoothAt (fun qs : Plane × ℝ => invF (qs.1, Z qs)) (p, s) := by
    rw [uIcc_of_le zero_le_one] at hs
    have hτ_cc : τFun p s ∈ Icc 0 len := ⟨htStar_p_pos.le.trans (hτ_mem s hs).1, (hτ_mem s hs).2⟩
    have hmemK : (p, Z (p, s)) ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi :=
      ⟨⟨hp_entry, abs_le.mp hp_bias⟩, hrun_p.bounded hτ_cc⟩
    exact (hinv_sm _ hmemK).comp (f := fun qs : Plane × ℝ => (qs.1, Z qs))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk (hZ_sm s hs))
  refine ⟨hZ_bd 1 (right_mem_Icc.mpr zero_le_one), hL_sm.mul (integral_smooth hinvZ_sm), ?_⟩
  intro vs hvs
  have hbI (us : List Plane) (hus : us.length ≤ vs.length) :
      |dirDeriv us (fun q => ∫ s in (0 : ℝ)..1, invF (q, Z (q, s))) p| ≤ B_I2 * prodNorm us := by
    rw [dirDeriv_integral hinvZ_sm]
    have hcont : ContinuousOn (fun s => |dirDeriv us (fun q => invF (q, Z (q, s))) p|) (Icc 0 1) :=
      fun s hs => ((dirDeriv_time_smooth (hinvZ_sm s (by rwa [uIcc_of_le zero_le_one]))).self.continuousAt.comp
        (f := fun σ : ℝ => (p, σ)) (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
    have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        |dirDeriv us (fun q => invF (q, Z (q, s))) p| ≤ B_I2 * prodNorm us := by
      have hτ_cc : τFun p s ∈ Icc 0 len := ⟨htStar_p_pos.le.trans (hτ_mem s hs).1, (hτ_mem s hs).2⟩
      have hmemK : (p, Z (p, s)) ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi :=
      ⟨⟨hp_entry, abs_le.mp hp_bias⟩, hrun_p.bounded hτ_cc⟩
      by_cases hne : us = []
      · subst hne
        have h0 := hMi _ hmemK [] (by simp)
        simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one] at h0 ⊢
        have h1 : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by
          have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; linarith
        have h2 : (1 : ℝ) ≤ (1 + Y_Z1) ^ 3 := one_le_pow₀ (by linarith)
        exact h0.trans (by unfold B_I2; calc M_inv = 1 * M_inv * 1 := by ring
          _ ≤ (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_Z1) ^ 3 := by gcongr)
      · have hsm_Zs : SmoothAt (fun q => Z (q, s)) p :=
          (hZ_sm s hs).comp (f := fun q => (q, s)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const s p))
        have hbc := dirDeriv_comp_bound (G := invF) (g := fun q => Z (q, s)) (p := p) (vs := us)
          (M := M_inv) (Y := Y_Z1) (hinv_sm _ hmemK) hsm_Zs hne hMi_nn hYZ1_nn
          (fun α β _ hb => by
            rw [evalPartial_eq_dirDeriv (hinv_sm _ hmemK), ← prodNorm_lift_zero α β]
            exact hMi _ hmemK _ (by simp; omega))
          (fun ws hw1 hw2 => hZ_bd s hs ws hw1 (by omega))
        refine hbc.trans ?_
        have hlc : (lowerCount us.length : ℝ) ≤ (lowerCount 3 : ℝ) := by
          exact_mod_cast hlc_mono (by omega : us.length ≤ 3)
        have hpow : (1 + Y_Z1) ^ us.length ≤ (1 + Y_Z1) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hpn := prodNorm_nonneg us
        unfold B_I2; gcongr
    have hstep := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (μ := volume)) hpt)
    simpa [intervalIntegral.integral_const] using hstep
  have hprod := dirDeriv_product_bound (vs := vs) hL_sm (integral_smooth hinvZ_sm) hBL_nn
    (by unfold B_I2; have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)
    (fun us hus => hL_deriv_bd us (by omega)) hbI
  refine hprod.trans ?_
  have hpow2 : (2 : ℝ) ^ vs.length ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hvs
  have hpn := prodNorm_nonneg vs
  unfold C_p2; gcongr

private theorem piece3_fixed_pure {slow : ℝ → ℝ}
    {X_low : Plane × ℝ → ℝ} {u_hit : Plane → ℝ} {p : Plane}
    {lo hi small eps height r_e dcy u_max len y₁ M_inv Y₃ Y_d3 C_p3_fix : ℝ}
    (heps : 0 < eps) (he1 : eps ≤ 1) (hdcy : 0 < dcy)
    (hMi_nn : 0 ≤ M_inv) (hY₃_nn : 0 ≤ Y₃) (hYd3_nn : 0 ≤ Y_d3)
    (hCfix_eq : C_p3_fix = (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 * (M_inv * (216 * Y_d3)) * (8 / (3 * dcy)))
    (hcontrol : ContDiff ℝ ∞ slow)
    (hspeed_pos : ∀ b, |b| ≤ small → ∀ x ∈ Icc lo hi, 0 < slow x - b)
    (hp_entry : p.1 ∈ Icc (height - r_e) (height + r_e)) (hp_bias : |p.2| ≤ small)
    (hrun_p_bd : ∀ t ∈ Icc 0 len, X_low (p, t - (p.1 - y₁)) ∈ Icc lo hi)
    (hshift_mem : ∀ u ∈ Icc (0 : ℝ) u_max, (p.1 - y₁) + u ∈ Icc 0 len)
    (huh_cc : u_hit p ∈ Icc (0 : ℝ) u_max)
    (huh_sm : SmoothAt u_hit p)
    (hX_sm : ∀ u ∈ Icc (0 : ℝ) u_max, SmoothAt X_low (p, u))
    (hinv_sm : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      SmoothAt (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x)
    (hMi : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      ∀ vs : List (Plane × ℝ), vs.length ≤ 3 →
        |dirDeriv vs (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x| ≤ M_inv * prodNorm vs)
    (hX_all : ∀ u ∈ Icc (0 : ℝ) u_max, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => X_low (q, u)) p| ≤ Y₃ * prodNorm vs)
    (hX_damp : ∀ u ∈ Icc (0 : ℝ) u_max, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      hasDamped isFirstDir vs →
        |dirDeriv vs (fun q => X_low (q, u)) p| ≤
          Y_d3 * (1 + (3 / 4 * (dcy / eps)) * u) ^ 3 * Real.exp (-((3 / 4 * (dcy / eps)) * u)) * prodNorm vs) :
    SmoothAt (fun q => ∫ u in (0 : ℝ)..u_hit p, (slow (X_low (q, u)) - q.2)⁻¹) p ∧
    SmoothAt (fun q => ∫ u in u_hit p..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹) p ∧
    ((fun q => ∫ u in (0 : ℝ)..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹) =ᶠ[𝓝 p]
      fun q => (∫ u in (0 : ℝ)..u_hit p, (slow (X_low (q, u)) - q.2)⁻¹) +
               (∫ u in u_hit p..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹)) ∧
    (∀ i, 1 ≤ i → i ≤ 3 →
      |partialXY i 0 (fun q => ∫ u in (0 : ℝ)..u_hit p, (slow (X_low (q, u)) - q.2)⁻¹) p| ≤ C_p3_fix) := by
  subst hCfix_eq
  let invF : Plane × ℝ → ℝ := fun qw => (slow qw.2 - qw.1.2)⁻¹
  let rate₃ : ℝ := 3 / 4 * (dcy / eps)
  have hrate₃_pos : 0 < rate₃ := by positivity
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      cases m with
      | zero => simp [lowerCount]
      | succ n => simp only [lowerCount]; nlinarith
  have hX_bd_u (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) : X_low (p, u) ∈ Icc lo hi := by
    have h := hrun_p_bd ((p.1 - y₁) + u) (hshift_mem u hu)
    simpa only [add_sub_cancel_left] using h
  have hinvX_sm_u (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) (u_hit p)) :
      SmoothAt (fun qu : Plane × ℝ => invF (qu.1, X_low qu)) (p, u) := by
    rw [uIcc_of_le huh_cc.1] at hu
    have hu_m : u ∈ Icc (0 : ℝ) u_max := ⟨hu.1, hu.2.trans huh_cc.2⟩
    have hmemK : (p, X_low (p, u)) ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi :=
      ⟨⟨hp_entry, abs_le.mp hp_bias⟩, hX_bd_u u hu_m⟩
    exact (hinv_sm _ hmemK).comp (f := fun qu : Plane × ℝ => (qu.1, X_low qu))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk (hX_sm u hu_m))
  have hp3f_sm : SmoothAt (fun q => ∫ u in (0 : ℝ)..u_hit p, invF (q, X_low (q, u))) p :=
    integral_smooth hinvX_sm_u
  have hp3d_sm : SmoothAt (fun q => ∫ u in u_hit p..u_hit q, invF (q, X_low (q, u))) p := by
    have hsm_d : ∀ u ∈ uIcc (u_hit p) (u_hit p), SmoothAt (fun qu : Plane × ℝ => invF (qu.1, X_low qu)) (p, u) := by
      intro u hu; rw [uIcc_self] at hu; subst hu
      exact hinvX_sm_u (u_hit p) (by rw [uIcc_of_le huh_cc.1]; exact right_mem_Icc.mpr huh_cc.1)
    exact moving_integral_smooth huh_sm hsm_d
  have hp3_split_eq : (fun q => ∫ u in (0 : ℝ)..u_hit q, invF (q, X_low (q, u))) =ᶠ[𝓝 p]
      fun q => (∫ u in (0 : ℝ)..u_hit p, invF (q, X_low (q, u))) +
               (∫ u in u_hit p..u_hit q, invF (q, X_low (q, u))) := by
    have hopen : IsOpen {qu : Plane × ℝ | SmoothAt (fun xy : Plane × ℝ => invF (xy.1, X_low xy)) qu} :=
      isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
    obtain ⟨r_t1, hr_t1, htube1⟩ := tube_ball hopen hinvX_sm_u
    have hsm_uh_pt : SmoothAt (fun qu : Plane × ℝ => invF (qu.1, X_low qu)) (p, u_hit p) :=
      hinvX_sm_u (u_hit p) (by rw [uIcc_of_le huh_cc.1]; exact right_mem_Icc.mpr huh_cc.1)
    obtain ⟨r_t2, hr_t2, hball2⟩ := Metric.eventually_nhds_iff.mp hsm_uh_pt.eventually
    have hnear_uh : ∀ᶠ q in 𝓝 p, |u_hit q - u_hit p| < r_t2 / 2 ∧ dist q p < min r_t1 (r_t2 / 2) :=
      ((huh_sm.self.continuousAt.sub continuousAt_const).abs.tendsto.eventually_lt_const (by simp [half_pos hr_t2])).and
        (Metric.ball_mem_nhds p (lt_min hr_t1 (half_pos hr_t2)))
    filter_upwards [hnear_uh] with q ⟨hdu, hqp⟩
    have hc1 : ContinuousOn (fun u => invF (q, X_low (q, u))) (uIcc 0 (u_hit p)) := fun u hu =>
      ((htube1 q (hqp.trans_le (min_le_left ..)) u hu).self.continuousAt.comp
        (f := fun τ : ℝ => (q, τ)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hc2 : ContinuousOn (fun u => invF (q, X_low (q, u))) (uIcc (u_hit p) (u_hit q)) := by
      intro u hu
      have hdist_u : dist (q, u) (p, u_hit p) < r_t2 := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hqp.trans_le (min_le_right ..) |>.trans (half_lt_self hr_t2), ?_⟩
        have hmem_i : |u - u_hit p| ≤ |u_hit q - u_hit p| := by
          rcases le_total (u_hit p) (u_hit q) with hle | hge
          · rw [uIcc_of_le hle] at hu; rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hu.2]
          · rw [uIcc_of_ge hge] at hu; rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hge)]
            linarith [hu.1]
        rw [Real.dist_eq]; exact hmem_i.trans_lt (hdu.trans (half_lt_self hr_t2))
      exact ((hball2 hdist_u).self.continuousAt.comp
        (f := fun τ : ℝ => (q, τ)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (intervalIntegral.integral_add_adjacent_intervals hc1.intervalIntegrable hc2.intervalIntegrable).symm
  refine ⟨hp3f_sm, hp3d_sm, hp3_split_eq, ?_⟩
  intro i hi1 hi3
  rw [partialXY, dirDeriv_integral hinvX_sm_u]
  have hcont : ContinuousOn (fun u => |dirDeriv (partialList i 0) (fun q => invF (q, X_low (q, u))) p|)
      (Icc 0 (u_hit p)) := fun u hu =>
    ((dirDeriv_time_smooth (hinvX_sm_u u (by rwa [uIcc_of_le huh_cc.1]))).self.continuousAt.comp
      (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
  have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (u_hit p)) :
      |dirDeriv (partialList i 0) (fun q => invF (q, X_low (q, u))) p| ≤
      (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 * (M_inv * (216 * Y_d3)) *
        Real.exp (-(rate₃ / 2 * u)) := by
    have hu_m : u ∈ Icc (0 : ℝ) u_max := ⟨hu.1, hu.2.trans huh_cc.2⟩
    have hmemK : (p, X_low (p, u)) ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi :=
      ⟨⟨hp_entry, abs_le.mp hp_bias⟩, hX_bd_u u hu_m⟩
    have hsm_Xu : SmoothAt (fun q => X_low (q, u)) p :=
      (hX_sm u hu_m).comp (f := fun q => (q, u)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const u p))
    have hne : partialList i 0 ≠ [] := by intro h; have := partialList_length i 0; simp [h] at this; omega
    have hlen_l : (partialList i 0).length = i := by simp [partialList_length]
    have hd_l : hasDamped isFirstDir (partialList i 0) := hasDamped_partialList_first hi1
    set Ye := Y_d3 * (1 + rate₃ * u) ^ 3 * Real.exp (-(rate₃ * u))
    have htag := dirDeriv_comp_tagged_bound (damped := isFirstDir) (G := invF)
      (g := fun q => X_low (q, u)) (p := p) (vs := partialList i 0)
      (M := M_inv) (Y := Y₃) (M_exp := 0) (Y_exp := Ye)
      (hinv_sm _ hmemK) hsm_Xu hne hd_l hMi_nn hY₃_nn le_rfl (by unfold Ye; have := hu.1; positivity)
      (fun α β _ hb => by
        rw [evalPartial_eq_dirDeriv (hinv_sm _ hmemK), ← prodNorm_lift_zero α β]
        exact hMi _ hmemK _ (by simp; omega))
      (fun α β _ _ hda => by
        rw [invF_evalPartial_zero_first hcontrol (hspeed_pos p.2 hp_bias (X_low (p, u)) (hX_bd_u u hu_m)) hda, abs_zero, zero_mul])
      (fun us ha hb => hX_all u hu_m us ha (by omega))
      (fun us ha hb hdu => hX_damp u hu_m us ha (by omega) hdu)
    rw [zero_add, hlen_l, prodNorm_partialList, mul_one] at htag
    have hpoly := poly_exp_cubic_bound (mul_nonneg hrate₃_pos.le hu.1)
    have hYe_le : Ye ≤ 216 * Y_d3 * Real.exp (-(rate₃ / 2 * u)) := by
      unfold Ye
      calc Y_d3 * (1 + rate₃ * u) ^ 3 * Real.exp (-(rate₃ * u))
          = Y_d3 * ((1 + rate₃ * u) ^ 3 * Real.exp (-(rate₃ * u))) := by ring
        _ ≤ Y_d3 * (216 * Real.exp (-(rate₃ * u / 2))) := mul_le_mul_of_nonneg_left hpoly hYd3_nn
        _ = 216 * Y_d3 * Real.exp (-(rate₃ / 2 * u)) := by
            rw [show rate₃ * u / 2 = rate₃ / 2 * u by ring]; ring
    have hlc : (lowerCount i : ℝ) ≤ (lowerCount 3 : ℝ) := by exact_mod_cast hlc_mono hi3
    have hpow : (1 + Y₃) ^ i ≤ (1 + Y₃) ^ 3 := pow_le_pow_right₀ (by linarith) hi3
    exact htag.trans (by
      have hlc_nn : (0 : ℝ) ≤ (lowerCount i : ℝ) := Nat.cast_nonneg _
      have hY_pow_nn : (0 : ℝ) ≤ (1 + Y₃) ^ i := by positivity
      have hM_Ye_nn : 0 ≤ M_inv * Ye := by unfold Ye; have := hu.1; positivity
      calc (1 + (lowerCount i : ℝ)) * (1 + Y₃) ^ i * (M_inv * Ye)
          ≤ (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 * (M_inv * (216 * Y_d3 * Real.exp (-(rate₃ / 2 * u)))) :=
            mul_le_mul (mul_le_mul (by linarith) hpow hY_pow_nn (by linarith [hlc_nn]))
              (mul_le_mul_of_nonneg_left hYe_le hMi_nn) hM_Ye_nn (by positivity)
        _ = (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 * (M_inv * (216 * Y_d3)) *
              Real.exp (-(rate₃ / 2 * u)) := by ring)
  have hstep := (intervalIntegral.abs_integral_le_integral_abs huh_cc.1).trans
    (intervalIntegral.integral_mono_on huh_cc.1 (hcont.intervalIntegrable_of_Icc huh_cc.1)
      ((by fun_prop : Continuous fun u : ℝ => (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 *
        (M_inv * (216 * Y_d3)) * Real.exp (-(rate₃ / 2 * u))).intervalIntegrable 0 (u_hit p) (μ := volume)) hpt)
  rw [intervalIntegral.integral_const_mul] at hstep
  have hrev : (∫ u in (0 : ℝ)..u_hit p, Real.exp (-(rate₃ / 2 * u))) =
      ∫ τ in (0 : ℝ)..u_hit p, Real.exp (-(rate₃ / 2 * (u_hit p - τ))) := by
    have := intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-(rate₃ / 2 * u))) (u_hit p)
      (a := (0 : ℝ)) (b := u_hit p)
    simpa only [sub_zero, sub_self] using this.symm
  have hint_le : (∫ u in (0 : ℝ)..u_hit p, Real.exp (-(rate₃ / 2 * u))) ≤ 8 / (3 * dcy) := by
    rw [hrev]
    refine (exp_integral_le_inv_rate (half_pos hrate₃_pos) huh_cc.1).trans ?_
    have : 1 / (rate₃ / 2) = 8 * eps / (3 * dcy) := by
      unfold rate₃; have := hdcy.ne'; have := heps.ne'; field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith [he1]) (by positivity)
  exact hstep.trans (mul_le_mul_of_nonneg_left hint_le (by
    have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity))

private theorem piece3_delta_pure {slow : ℝ → ℝ}
    {X_low : Plane × ℝ → ℝ} {u_hit : Plane → ℝ} {p : Plane}
    {lo hi small eps height r_e u_max len y₁ M_inv A_u3 C_uh C_damp_exp c_fin Y_u3_c C_delta_pre C_delta : ℝ}
    {N_uh N_delta : ℕ}
    (heps : 0 < eps) (he1 : eps ≤ 1) (hc_fin : 0 < c_fin)
    (hMi_nn : 0 ≤ M_inv) (hAu3_nn : 0 ≤ A_u3) (hCuh_pos : 0 < C_uh) (hCde_nn : 0 ≤ C_damp_exp)
    (hYu3_eq : Y_u3_c = (1 + (lowerCount 3 : ℝ)) * A_u3 * (1 + C_uh) ^ 3)
    (hNd_eq : N_delta = 3 * (3 + 3 * N_uh))
    (hCdp_eq : C_delta_pre = (2 : ℝ) ^ 3 * C_damp_exp * ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3))
    (hCd_eq : C_delta = C_delta_pre * ((2 * (N_delta + 1) : ℝ) / c_fin) ^ N_delta)
    (hp_entry : p.1 ∈ Icc (height - r_e) (height + r_e)) (hp_bias : |p.2| ≤ small)
    (hrun_p_bd : ∀ t ∈ Icc 0 len, X_low (p, t - (p.1 - y₁)) ∈ Icc lo hi)
    (hshift_mem : ∀ u ∈ Icc (0 : ℝ) u_max, (p.1 - y₁) + u ∈ Icc 0 len)
    (huh_cc : u_hit p ∈ Icc (0 : ℝ) u_max)
    (huh_sm : SmoothAt u_hit p)
    (hp3d_sm : SmoothAt (fun q => ∫ u in u_hit p..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹) p)
    (hX_sm : ∀ u ∈ Icc (0 : ℝ) u_max, SmoothAt X_low (p, u))
    (hinv_sm : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      SmoothAt (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x)
    (hMi : ∀ x ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi,
      ∀ vs : List (Plane × ℝ), vs.length ≤ 3 →
        |dirDeriv vs (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) x| ≤ M_inv * prodNorm vs)
    (hX_ep_cc : ∀ u ∈ Icc (0 : ℝ) u_max, ∀ α : List Plane, ∀ β : ℕ, 1 ≤ α.length + β → α.length + β ≤ 3 →
      |evalPartial X_low α β p u| ≤ A_u3 / eps ^ 3 * prodNorm α)
    (huh_gen : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs u_hit p| ≤ C_uh / eps ^ N_uh * prodNorm vs)
    (huh_damp : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs u_hit p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) * prodNorm vs) :
    ∀ i, 1 ≤ i → i ≤ 3 →
      |partialXY i 0 (fun q => ∫ u in u_hit p..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹) p| ≤ C_delta := by
  let invF : Plane × ℝ → ℝ := fun qw => (slow qw.2 - qw.1.2)⁻¹
  have hYu3_nn : 0 ≤ Y_u3_c := by
    rw [hYu3_eq]; have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity
  have hCdp_nn : 0 ≤ C_delta_pre := by
    rw [hCdp_eq]; have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity
  have hCd_nn : 0 ≤ C_delta := by rw [hCd_eq]; positivity
  have hprod_abs : ∀ ls : List ℝ, |ls.prod| = prodNorm ls := fun ls => by
    induction ls with
    | nil => simp [prodNorm]
    | cons v ls ih' => rw [List.prod_cons, abs_mul, prodNorm_cons, ih']; rfl
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      cases m with
      | zero => simp [lowerCount]
      | succ n => simp only [lowerCount]; nlinarith
  have hX_bd_u : X_low (p, u_hit p) ∈ Icc lo hi := by
    have h := hrun_p_bd ((p.1 - y₁) + u_hit p) (hshift_mem _ huh_cc)
    simpa only [add_sub_cancel_left] using h
  have hmemK : (p, X_low (p, u_hit p)) ∈ (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi :=
    ⟨⟨hp_entry, abs_le.mp hp_bias⟩, hX_bd_u⟩
  have hinv_uh : SmoothAt (fun qu : Plane × ℝ => invF (qu.1, X_low qu)) (p, u_hit p) :=
    (hinv_sm _ hmemK).comp (f := fun qu : Plane × ℝ => (qu.1, X_low qu))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk (hX_sm _ huh_cc))
  intro i hi1 hi3
  have hrew_d : (fun x : ℝ => ∫ u in u_hit p..u_hit (x, p.2), invF ((x, p.2), X_low ((x, p.2), u))) =
      fun x => (u_hit (x, p.2) - u_hit p) *
        ∫ s in (0 : ℝ)..1, invF ((x, p.2), X_low ((x, p.2), u_hit p + (u_hit (x, p.2) - u_hit p) * s)) := by
    funext x
    exact moving_integral_eq (f := fun qu : Plane × ℝ => invF (qu.1, X_low qu)) (a := u_hit p) u_hit (x, p.2)
  let f_e : ℝ → ℝ := fun x => u_hit (x, p.2) - u_hit p
  let g_e : ℝ → ℝ := fun x =>
    ∫ s in (0 : ℝ)..1, invF ((x, p.2), X_low ((x, p.2), u_hit p + (u_hit (x, p.2) - u_hit p) * s))
  have hfe_sm : SmoothAt f_e p.1 :=
    (huh_sm.comp (f := fun x : ℝ => (x, p.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p.2 p.1))).sub
      (SmoothAt.const (u_hit p) p.1)
  have hge_int_sm (s : ℝ) (_hs : s ∈ uIcc (0 : ℝ) 1) :
      SmoothAt (fun xs : ℝ × ℝ => invF ((xs.1, p.2), X_low ((xs.1, p.2),
        u_hit p + (u_hit (xs.1, p.2) - u_hit p) * xs.2))) (p.1, s) := by
    have huh_sm' : SmoothAt u_hit ((p.1, s).1, p.2) := by simpa only [Prod.mk.eta] using huh_sm
    have hmap : SmoothAt (fun xs : ℝ × ℝ => ((xs.1, p.2),
        u_hit p + (u_hit (xs.1, p.2) - u_hit p) * xs.2)) (p.1, s) := by
      have huh_x : SmoothAt (fun xs : ℝ × ℝ => u_hit (xs.1, p.2)) (p.1, s) :=
        huh_sm'.comp (f := fun xs : ℝ × ℝ => (xs.1, p.2))
          ((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const p.2 (p.1, s)))
      exact ((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const p.2 (p.1, s))).prodMk
        ((SmoothAt.const (u_hit p) (p.1, s)).add ((huh_x.sub (SmoothAt.const (u_hit p) (p.1, s))).mul
          (SmoothAt.of_contDiff contDiff_snd)))
    have hmem' : SmoothAt (fun qu : Plane × ℝ => invF (qu.1, X_low qu))
        (((p.1, s).1, p.2), u_hit p + (u_hit ((p.1, s).1, p.2) - u_hit p) * (p.1, s).2) := by
      simpa only [sub_self, zero_mul, add_zero, Prod.mk.eta] using hinv_uh
    exact hmem'.comp (f := fun xs : ℝ × ℝ => ((xs.1, p.2),
      u_hit p + (u_hit (xs.1, p.2) - u_hit p) * xs.2)) hmap
  have hge_sm : SmoothAt g_e p.1 := integral_smooth hge_int_sm
  have hslice_eq : partialXY i 0 (fun q => ∫ u in u_hit p..u_hit q, invF (q, X_low (q, u))) p =
      dirDeriv (List.replicate i (1 : ℝ)) (fun x => ∫ u in u_hit p..u_hit (x, p.2), invF ((x, p.2), X_low ((x, p.2), u))) p.1 := by
    have h := dirDeriv_slice_fst (f := fun q => ∫ u in u_hit p..u_hit q, invF (q, X_low (q, u)))
      (e := p.1) (b := p.2) (us := List.replicate i 1) hp3d_sm
    have hprod1 : (List.replicate i (1 : ℝ)).prod = 1 := by simp
    rw [hprod1, one_mul, List.length_replicate] at h
    exact h.symm
  rw [hslice_eq, hrew_d]
  have hbfe (us : List ℝ) (hu1 : 1 ≤ us.length) (hu2 : us.length ≤ i) :
      |dirDeriv us f_e p.1| ≤ (C_damp_exp * Real.exp (-(c_fin / eps))) * prodNorm us := by
    have hne : us ≠ [] := by intro h; simp [h] at hu1
    have h1 : dirDeriv us f_e p.1 = dirDeriv us (fun x => u_hit (x, p.2)) p.1 := by
      rw [show f_e = fun x => u_hit (x, p.2) - u_hit p from rfl,
        dirDeriv_sub (huh_sm.comp (f := fun x : ℝ => (x, p.2))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p.2 p.1))) (SmoothAt.const _ _),
        dirDeriv_const _ _ hne, sub_zero]
    rw [h1, dirDeriv_slice_fst huh_sm, abs_mul, hprod_abs us, mul_comm]
    have hd_b := huh_damp (partialList us.length 0) (by simp [partialList_length]; omega)
      (by simp [partialList_length]; omega) (hasDamped_partialList_first hu1)
    rw [prodNorm_partialList, mul_one] at hd_b
    exact mul_le_mul_of_nonneg_right hd_b (prodNorm_nonneg us)
  have hbg (us : List ℝ) (hus : us.length ≤ i) :
      |dirDeriv us g_e p.1| ≤ ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3) / eps ^ N_delta * prodNorm us := by
    rw [dirDeriv_integral hge_int_sm]
    have hcont : ContinuousOn (fun s => |dirDeriv us (fun x => invF ((x, p.2),
        X_low ((x, p.2), u_hit p + (u_hit (x, p.2) - u_hit p) * s))) p.1|) (Icc 0 1) := fun s hs =>
      ((dirDeriv_time_smooth (hge_int_sm s (by rwa [uIcc_of_le zero_le_one]))).self.continuousAt.comp
        (f := fun σ : ℝ => (p.1, σ)) (continuousAt_const.prodMk continuousAt_id)).abs.continuousWithinAt
    have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        |dirDeriv us (fun x => invF ((x, p.2), X_low ((x, p.2),
          u_hit p + (u_hit (x, p.2) - u_hit p) * s))) p.1| ≤
        ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3) / eps ^ N_delta * prodNorm us := by
      let h_s : Plane → ℝ := fun q => u_hit p + (u_hit q - u_hit p) * s
      have hhs_p : h_s p = u_hit p := by simp [h_s]
      have hsm_hs : SmoothAt h_s p :=
        (SmoothAt.const (u_hit p) p).add ((huh_sm.sub (SmoothAt.const (u_hit p) p)).mul (SmoothAt.const s p))
      let F_s : Plane → ℝ := fun q => invF (q, X_low (q, h_s q))
      have hinv_hp : SmoothAt invF (p, X_low (p, h_s p)) := hhs_p ▸ hinv_sm _ hmemK
      have hX_hp : SmoothAt X_low (p, h_s p) := hhs_p ▸ hX_sm _ huh_cc
      have hsm_Fs : SmoothAt F_s p :=
        hinv_hp.comp (f := fun q => (q, X_low (q, h_s q)))
          ((SmoothAt.of_contDiff contDiff_id).prodMk
            (hX_hp.comp (f := fun q => (q, h_s q)) ((SmoothAt.of_contDiff contDiff_id).prodMk hsm_hs)))
      have hsl_s := dirDeriv_slice_fst (f := F_s) (e := p.1) (b := p.2) (us := us) hsm_Fs
      change |dirDeriv us (fun x => F_s (x, p.2)) p.1| ≤ _
      rw [hsl_s, abs_mul, hprod_abs us, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg us)
      by_cases h0 : us.length = 0
      · rw [h0, partialXY, partialList]; simp only [List.replicate_zero, List.append_nil, dirDeriv]
        have hmv := hMi _ hmemK [] (by simp)
        simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one] at hmv
        have h1' : (1 : ℝ) ≤ 1 + (lowerCount 3 : ℝ) := by
          have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; linarith
        have h2' : (1 : ℝ) ≤ (1 + Y_u3_c) ^ 3 := one_le_pow₀ (by linarith)
        have h3' : 1 ≤ 1 / eps ^ N_delta := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
        have hbase : M_inv ≤ (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3 := by
          calc M_inv = 1 * M_inv * 1 := by ring
            _ ≤ (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3 :=
                mul_le_mul (mul_le_mul h1' le_rfl hMi_nn (by linarith)) h2' zero_le_one (by positivity)
        calc |F_s p| = |invF (p, X_low (p, u_hit p))| := by simp [F_s, hhs_p]
          _ ≤ M_inv := hmv
          _ ≤ ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3) * (1 / eps ^ N_delta) :=
              hbase.trans (le_mul_of_one_le_right (by linarith) h3')
          _ = _ := by ring
      · have hne_l : partialList us.length 0 ≠ [] := by
          intro h; have := partialList_length us.length 0; simp [h] at this; omega
        have hbc_X (ws : List Plane) (hw1 : 1 ≤ ws.length) (hw2 : ws.length ≤ us.length) :
            |dirDeriv ws (fun q => X_low (q, h_s q)) p| ≤ Y_u3_c / eps ^ (3 + 3 * N_uh) * prodNorm ws := by
          have hne_w : ws ≠ [] := by intro h; simp [h] at hw1
          have hbc := dirDeriv_comp_bound (G := X_low) (g := h_s) (p := p) (vs := ws)
            (M := A_u3 / eps ^ 3) (Y := C_uh / eps ^ N_uh)
            hX_hp hsm_hs hne_w (by positivity) (by positivity)
            (fun α β ha hb => hhs_p ▸ hX_ep_cc (u_hit p) huh_cc α β ha (by omega))
            (fun zs hz1 hz2 => by
              have hne_z : zs ≠ [] := by intro h; simp [h] at hz1
              rw [show h_s = fun q => u_hit p + s * (u_hit q - u_hit p) by funext q; ring,
                dirDeriv_add (SmoothAt.const _ _) ((SmoothAt.const s p).mul (huh_sm.sub (SmoothAt.const _ _))),
                dirDeriv_const _ _ hne_z, zero_add, dirDeriv_const_mul s (huh_sm.sub (SmoothAt.const _ _)),
                dirDeriv_sub huh_sm (SmoothAt.const _ _), dirDeriv_const _ _ hne_z, sub_zero,
                abs_mul, abs_of_nonneg hs.1]
              exact (mul_le_mul hs.2 (huh_gen zs hz1 (by omega)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
          have h1_c : 1 + C_uh / eps ^ N_uh ≤ (1 + C_uh) / eps ^ N_uh := by
            have : 1 ≤ 1 / eps ^ N_uh := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
            rw [add_div]; linarith
          have hlc : (lowerCount ws.length : ℝ) ≤ (lowerCount 3 : ℝ) := by
            exact_mod_cast hlc_mono (by omega : ws.length ≤ 3)
          have hpow : (1 + C_uh / eps ^ N_uh) ^ ws.length ≤ (1 + C_uh) ^ 3 / eps ^ (3 * N_uh) := by
            calc (1 + C_uh / eps ^ N_uh) ^ ws.length
                ≤ ((1 + C_uh) / eps ^ N_uh) ^ ws.length := pow_le_pow_left₀ (by positivity) h1_c _
              _ ≤ ((1 + C_uh) / eps ^ N_uh) ^ 3 := pow_le_pow_right₀ (by
                  rw [one_le_div (pow_pos heps N_uh)]
                  exact (pow_le_one₀ heps.le he1).trans (by linarith [hCuh_pos])) (by omega)
              _ = (1 + C_uh) ^ 3 / eps ^ (3 * N_uh) := by rw [div_pow, ← pow_mul, mul_comm N_uh 3]
          refine hbc.trans ?_
          have hpn := prodNorm_nonneg ws
          calc (1 + (lowerCount ws.length : ℝ)) * (A_u3 / eps ^ 3) * (1 + C_uh / eps ^ N_uh) ^ ws.length * prodNorm ws
              ≤ (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * ((1 + C_uh) ^ 3 / eps ^ (3 * N_uh)) * prodNorm ws := by gcongr
            _ = Y_u3_c / eps ^ (3 + 3 * N_uh) * prodNorm ws := by rw [hYu3_eq, pow_add]; ring
        have hbc_i := dirDeriv_comp_bound (G := invF) (g := fun q => X_low (q, h_s q)) (p := p)
          (vs := partialList us.length 0) (M := M_inv) (Y := Y_u3_c / eps ^ (3 + 3 * N_uh))
          hinv_hp
          (hX_hp.comp (f := fun q => (q, h_s q)) ((SmoothAt.of_contDiff contDiff_id).prodMk hsm_hs))
          hne_l hMi_nn (div_nonneg hYu3_nn (pow_pos heps _).le)
          (fun α β _ hb => by
            rw [hhs_p, evalPartial_eq_dirDeriv (hinv_sm _ hmemK), ← prodNorm_lift_zero α β]
            exact hMi _ hmemK _ (by simp [partialList_length] at hb ⊢; omega))
          (fun ws hw1 hw2 => hbc_X ws hw1 (by simp [partialList_length] at hw2; omega))
        rw [prodNorm_partialList, mul_one] at hbc_i
        rw [partialXY]
        have h1_y : 1 + Y_u3_c / eps ^ (3 + 3 * N_uh) ≤ (1 + Y_u3_c) / eps ^ (3 + 3 * N_uh) := by
          have : 1 ≤ 1 / eps ^ (3 + 3 * N_uh) := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
          rw [add_div]; linarith
        have hlc : (lowerCount (partialList us.length 0).length : ℝ) ≤ (lowerCount 3 : ℝ) := by
          exact_mod_cast hlc_mono (by simp [partialList_length]; omega)
        have hpow : (1 + Y_u3_c / eps ^ (3 + 3 * N_uh)) ^ (partialList us.length 0).length ≤
            (1 + Y_u3_c) ^ 3 / eps ^ N_delta := by
          calc (1 + Y_u3_c / eps ^ (3 + 3 * N_uh)) ^ (partialList us.length 0).length
              ≤ ((1 + Y_u3_c) / eps ^ (3 + 3 * N_uh)) ^ (partialList us.length 0).length :=
                pow_le_pow_left₀ (by positivity) h1_y _
            _ ≤ ((1 + Y_u3_c) / eps ^ (3 + 3 * N_uh)) ^ 3 := pow_le_pow_right₀ (by
                rw [one_le_div (pow_pos heps (3 + 3 * N_uh))]
                exact (pow_le_one₀ heps.le he1).trans (by linarith [hYu3_nn])) (by simp [partialList_length]; omega)
            _ = (1 + Y_u3_c) ^ 3 / eps ^ N_delta := by
                rw [hNd_eq, div_pow, ← pow_mul, mul_comm (3 + 3 * N_uh) 3]
        calc |dirDeriv (partialList us.length 0) F_s p|
            ≤ (1 + (lowerCount (partialList us.length 0).length : ℝ)) * M_inv *
                (1 + Y_u3_c / eps ^ (3 + 3 * N_uh)) ^ (partialList us.length 0).length := hbc_i
          _ ≤ (1 + (lowerCount 3 : ℝ)) * M_inv * ((1 + Y_u3_c) ^ 3 / eps ^ N_delta) := by gcongr
          _ = (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3 / eps ^ N_delta := by ring
    have hstep := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (μ := volume)) hpt)
    simpa [intervalIntegral.integral_const] using hstep
  have hzb := dirDeriv_zero_factor_bound (vs := List.replicate i (1 : ℝ)) hfe_sm hge_sm (by simp [f_e])
    (by positivity) (by have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)
    (fun us hu1 hu2 => hbfe us hu1 (by simpa using hu2))
    (fun us hus => hbg us (by simpa using hus))
  have hpn_r : ∀ n : ℕ, prodNorm (List.replicate n (1 : ℝ)) = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih' => rw [List.replicate_succ, prodNorm_cons, ih']; simp
  rw [List.length_replicate, hpn_r i, mul_one] at hzb
  have hpow2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hi3
  refine hzb.trans ?_
  calc (2 : ℝ) ^ i * (C_damp_exp * Real.exp (-(c_fin / eps))) *
          (((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3) / eps ^ N_delta)
      ≤ (2 : ℝ) ^ 3 * (C_damp_exp * Real.exp (-(c_fin / eps))) *
          (((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3) / eps ^ N_delta) := by gcongr
    _ = C_delta_pre * ((1 / eps) ^ N_delta * Real.exp (-(c_fin / eps))) := by
        rw [hCdp_eq, one_div_pow]; ring
    _ ≤ C_delta_pre * (((2 * (N_delta + 1) : ℝ) / c_fin) ^ N_delta * Real.exp (-(c_fin / 2 / eps))) :=
        mul_le_mul_of_nonneg_left (eps_inv_pow_mul_exp_le N_delta hc_fin heps) hCdp_nn
    _ = C_delta * Real.exp (-(c_fin / 2 / eps)) := by rw [hCd_eq]; ring
    _ ≤ C_delta * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hCd_nn
    _ = C_delta := mul_one _

private theorem piece3_ode_higher {fast slow : ℝ → ℝ}
    {after : Plane × ℝ → ℝ} {X_low : Plane × ℝ → ℝ} {u_hit : Plane → ℝ}
    {p : Plane} {lo hi small large eps height r_e dcy u_max del₃ len y₁ cut : ℝ}
    {M_H3 Y_Z1 M_r3 Y₃ Y_d3 A_u3 C_uh_raw C_uh c_raw c_fin C_damp_pre C_damp_exp : ℝ}
    {N_uh N_damp : ℕ}
    (heps : 0 < eps) (he1 : eps ≤ 1) (hdcy : 0 < dcy) (hdcy_eq : dcy = decay small large) (hmu : 0 < moves small large)
    (hMH3_nn : 0 ≤ M_H3) (hYZ1_nn : 0 ≤ Y_Z1) (hMr3_nn : 0 ≤ M_r3)
    (hY₃_nn : 0 ≤ Y₃) (hYd3_nn : 0 ≤ Y_d3) (hAu3_nn : 0 ≤ A_u3) (hCuhr_nn : 0 ≤ C_uh_raw)
    (hc_raw : 0 < c_raw) (hCdp_nn : 0 ≤ C_damp_pre)
    (hMr3_eq : M_r3 = 4 * M_H3 / (3 * dcy))
    (hY3_eq : Y₃ = contractConst M_r3 Y_Z1 3)
    (hYd3_eq : Y_d3 = contractDampedConst M_r3 Y₃ Y_Z1 3)
    (hAu3_eq : A_u3 = odeEvalConst Y₃ M_H3)
    (hcraw_eq : c_raw = 3 / 8 * dcy * del₃)
    (hcfin_eq : c_fin = c_raw / 2)
    (hNuh_eq : N_uh = 3 * impPow 3)
    (hCuhr_eq : C_uh_raw = implicitConst (moves small large) A_u3 3)
    (hCuh_le : C_uh_raw ≤ C_uh)
    (hCdp_eq : C_damp_pre = implicitDampedConst (moves small large) A_u3 C_uh_raw 3 * (216 * Y_d3 * A_u3))
    (hNdamp_eq : 3 + N_uh * impDampPow 3 ≤ N_damp)
    (hCde_eq : C_damp_exp = C_damp_pre * ((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp)
    (hshape : ContDiff ℝ ∞ fast) (hcontrol : ContDiff ℝ ∞ slow)
    (hbox : Box fast slow lo hi small large)
    (hp_entry : p.1 ∈ Icc (height - r_e) (height + r_e)) (hp_bias : |p.2| ≤ small)
    (hX_def : ∀ q u, X_low (q, u) = after (q, (q.1 - y₁) + u))
    (hshift_mem : ∀ u ∈ Icc (0 : ℝ) u_max, (p.1 - y₁) + u ∈ Icc 0 len)
    (hrun_p : Track fast slow eps p.2 p.1 len lo hi (fun t => after (p, t)))
    (hgap_after : ∀ u ∈ Icc (0 : ℝ) u_max, |fast (X_low (p, u)) - (y₁ - u)| ≤ gapMargin small large)
    (hX_sm : ∀ u ∈ Icc (0 : ℝ) u_max, SmoothAt X_low (p, u))
    (hX_init_bd : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => X_low (q, 0)) p| ≤ Y_Z1 * prodNorm vs)
    (hX_ode : ∀ u ∈ Icc (0 : ℝ) u_max, ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => X_low (q, τ)) (middleNormVel fast slow y₁ ((q, u), X_low (q, u)) / eps) u)
    (hode3_nhds : ∀ u ∈ Ioo (0 : ℝ) u_max, ∀ᶠ q in 𝓝 p, ∀ᶠ τ in 𝓝 u,
      HasDerivAt (fun s => X_low (q, s)) (middleNormVel fast slow y₁ ((q, τ), X_low (q, τ)) / eps) τ)
    (hH₁_sm : ∀ x ∈ ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 u_max) ×ˢ Icc lo hi,
      SmoothAt (middleNormVel fast slow y₁) x)
    (hMH3 : ∀ eps' ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 u_max) ×ˢ Icc lo hi,
      ∀ H ∈ ({middleNormVel fast slow y₁,
              scaledTimeStep eps' (middleNormVel fast slow y₁) (middleNormVel fast slow y₁),
              scaledTimeStep eps' (middleNormVel fast slow y₁)
                (scaledTimeStep eps' (middleNormVel fast slow y₁) (middleNormVel fast slow y₁))} :
              Set ((Plane × ℝ) × ℝ → ℝ)),
      ∀ vs : List ((Plane × ℝ) × ℝ), vs.length ≤ 3 → |dirDeriv vs H x| ≤ M_H3 * prodNorm vs)
    (humax_pos : 0 < u_max)
    (hu_hit_in : u_hit p ∈ Ioo del₃ u_max)
    (hdel₃ : 0 < del₃)
    (huh_sm : SmoothAt u_hit p)
    (heq_cut3 : ∀ᶠ q in 𝓝 p, X_low (q, u_hit q) = cut)
    (hFy_uh : moves small large ≤ |evalPartial X_low [] 1 p (u_hit p)|) :
    (∀ u ∈ Icc (0 : ℝ) u_max, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => X_low (q, u)) p| ≤ Y₃ * prodNorm vs) ∧
    (∀ u ∈ Icc (0 : ℝ) u_max, ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      hasDamped isFirstDir vs →
        |dirDeriv vs (fun q => X_low (q, u)) p| ≤
          Y_d3 * (1 + (3 / 4 * (dcy / eps)) * u) ^ 3 * Real.exp (-((3 / 4 * (dcy / eps)) * u)) * prodNorm vs) ∧
    (∀ u ∈ Icc (0 : ℝ) u_max, ∀ α : List Plane, ∀ β : ℕ, 1 ≤ α.length + β → α.length + β ≤ 3 →
      |evalPartial X_low α β p u| ≤ A_u3 / eps ^ 3 * prodNorm α) ∧
    (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs u_hit p| ≤ C_uh / eps ^ N_uh * prodNorm vs) ∧
    (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs u_hit p| ≤
        C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps))) * prodNorm vs) ∧
    (∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs u_hit p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) * prodNorm vs) := by
  let H₁ := middleNormVel fast slow y₁
  let H₂ := scaledTimeStep eps H₁ H₁
  let H₃ := scaledTimeStep eps H₁ H₂
  let G₃ : (Plane × ℝ) × ℝ → ℝ := fun quw => H₁ quw / eps
  let rate₃ : ℝ := 3 / 4 * (dcy / eps)
  have hrate₃_pos : 0 < rate₃ := by positivity
  have hR1_ge1 : 1 ≤ 1 / eps := (one_le_div heps).mpr he1
  have hR3_ge1 : 1 ≤ 1 / eps ^ 3 := (one_le_div (pow_pos heps 3)).mpr (pow_le_one₀ heps.le he1)
  have h3_le_Nuh : 3 ≤ N_uh := by rw [hNuh_eq]; unfold impPow; omega
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 1 / eps ^ a ≤ 1 / eps ^ b := fun hab =>
    one_div_le_one_div_of_le (pow_pos heps _) (pow_le_pow_of_le_one heps.le he1 hab)
  have huh_oo : u_hit p ∈ Ioo (0 : ℝ) u_max := ⟨hdel₃.trans hu_hit_in.1, hu_hit_in.2⟩
  have huh_cc : u_hit p ∈ Icc (0 : ℝ) u_max := Ioo_subset_Icc_self huh_oo
  have hX_mem_K (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) :
      ((p, u), X_low (p, u)) ∈
        ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 u_max) ×ˢ Icc lo hi :=
    ⟨⟨⟨hp_entry, abs_le.mp hp_bias⟩, hu⟩, by
      rw [hX_def]; exact hrun_p.bounded (hshift_mem u hu)⟩
  have hG₃_sm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) : SmoothAt G₃ ((p, u), X_low (p, u)) :=
    (hH₁_sm _ (hX_mem_K u hu)).mono fun _ h => h.div_const eps
  have hX_contract (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) :
      deriv (fun w => G₃ ((p, u), w)) (X_low (p, u)) ≤ -rate₃ := by
    have ht_cc := hshift_mem u hu
    have hbd : X_low (p, u) ∈ Icc lo hi := by rw [hX_def]; exact hrun_p.bounded ht_cc
    have heq_f : (fun w => G₃ ((p, u), w)) = fun w => velocity fast slow eps p.2 y₁ u w := by
      funext w; simp only [G₃, H₁, middleNormVel, velocity]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [heq_f, show rate₃ = 3 / 4 * (decay small large / eps) by unfold rate₃; rw [hdcy_eq]]
    exact hbox.velocity_contracting heps hp_bias hbd (hgap_after u hu)
  have hbdG₃ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (α : List Plane) (β : ℕ)
      (_ha : 1 ≤ α.length + β) (hb : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) α β p (X_low (p, u))| ≤
      M_r3 * rate₃ * prodNorm α := by
    have hsm_sl : SmoothAt (fun qz : Plane × ℝ => H₁ ((qz.1, u), qz.2)) (p, X_low (p, u)) :=
      (hH₁_sm _ (hX_mem_K u hu)).comp (f := fun qz : Plane × ℝ => ((qz.1, u), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const u _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    have hsm_ge : SmoothAt (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) (p, X_low (p, u)) :=
      (hG₃_sm u hu).comp (f := fun qz : Plane × ℝ => ((qz.1, u), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const u _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    have hmul_eq : (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) =
        fun qz => eps⁻¹ * H₁ ((qz.1, u), qz.2) := by funext qz; simp [G₃, div_eq_inv_mul]
    rw [evalPartial_eq_dirDeriv hsm_ge, hmul_eq, dirDeriv_const_mul eps⁻¹ hsm_sl,
      ← evalPartial_eq_dirDeriv hsm_sl, abs_mul, abs_of_pos (inv_pos.mpr heps)]
    have hsl := evalPartial_slice_bound (hH₁_sm _ (hX_mem_K u hu))
      (fun xs hxs => hMH3 eps ⟨heps.le, he1⟩ _ (hX_mem_K u hu) H₁ (Set.mem_insert _ _) xs hxs) α β hb
    calc eps⁻¹ * |evalPartial (fun qz : Plane × ℝ => H₁ ((qz.1, u), qz.2)) α β p (X_low (p, u))|
        ≤ eps⁻¹ * (M_H3 * prodNorm α) := mul_le_mul_of_nonneg_left hsl (inv_pos.mpr heps).le
      _ = M_r3 * rate₃ * prodNorm α := by
          rw [hMr3_eq]; unfold rate₃; have := hdcy.ne'; have := heps.ne'; field_simp
  have hbdG₃_zero (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (α : List Plane) (β : ℕ)
      (_ha : 1 ≤ α.length + β) (_hb : α.length + β ≤ 3) (hd : hasDamped isFirstDir α) :
      evalPartial (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) α β p (X_low (p, u)) = 0 := by
    have hsm_ge : SmoothAt (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) (p, X_low (p, u)) :=
      (hG₃_sm u hu).comp (f := fun qz : Plane × ℝ => ((qz.1, u), qz.2))
        (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const u _)).prodMk
          (SmoothAt.of_contDiff contDiff_snd))
    rw [evalPartial_eq_dirDeriv hsm_ge]
    obtain ⟨v, hv, hvd⟩ := hd
    refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun w : Plane => (w, (0 : ℝ))) hv)) hsm_ge ?_
    have hi := middleNormVel_indep_first (level := y₁) (qtw := ((p, u), X_low (p, u)))
      hshape hcontrol (hbox.speed_pos hp_bias (by rw [hX_def]; exact hrun_p.bounded (hshift_mem u hu))) hvd
    have hcont : ContinuousAt (fun qz : Plane × ℝ => ((qz.1, u), qz.2)) (p, X_low (p, u)) := by fun_prop
    filter_upwards [hcont.tendsto.eventually hi, hcont.tendsto.eventually (hH₁_sm _ (hX_mem_K u hu)).eventually]
      with qz hiz hsmz
    have hfd_in : HasFDerivAt (fun x : Plane × ℝ => ((x.1, u), x.2))
        (((ContinuousLinearMap.fst ℝ Plane ℝ).prod (0 : Plane × ℝ →L[ℝ] ℝ)).prod
          (ContinuousLinearMap.snd ℝ Plane ℝ)) qz :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const u qz)).prodMk hasFDerivAt_snd
    have hfd_sl := (hsmz.self.differentiableAt (by simp)).hasFDerivAt.comp qz hfd_in
    have hfd := (hfd_sl.const_mul eps⁻¹).fderiv
    have h := congrArg (fun L => L (v, 0)) hfd
    have heq_g : (fun qz : Plane × ℝ => G₃ ((qz.1, u), qz.2)) =
        fun x => eps⁻¹ * (H₁ ∘ fun x : Plane × ℝ => ((x.1, u), x.2)) x := by
      funext x; simp [G₃, div_eq_inv_mul]
    rw [heq_g]
    have h' : (fderiv ℝ (fun y : Plane × ℝ => eps⁻¹ * H₁ ((y.1, u), y.2)) qz) (v, 0) =
        eps⁻¹ * (fderiv ℝ H₁ ((qz.1, u), qz.2)) ((v, 0), 0) := by
      simpa [Function.comp_def] using h
    have h0 : (fderiv ℝ (fun y : Plane × ℝ => eps⁻¹ * H₁ ((y.1, u), y.2)) qz) (v, 0) = 0 := by
      rw [h', hiz, mul_zero]
    simpa only [Function.comp_def] using h0
  have hX_all (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => X_low (q, u)) p| ≤ Y₃ * prodNorm vs := by
    rw [hY3_eq]
    exact dirDeriv_contracting_bound_explicit hrate₃_pos hMr3_nn hX_sm hG₃_sm hX_ode hX_contract
      hbdG₃ hX_init_bd u hu vs h1 h2
  have hX_damp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3)
      (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs (fun q => X_low (q, u)) p| ≤
        Y_d3 * (1 + rate₃ * u) ^ 3 * Real.exp (-(rate₃ * u)) * prodNorm vs := by
    rw [hYd3_eq]
    simpa only [sub_zero] using dirDeriv_contracting_damped_explicit (damped := isFirstDir) (a := 0) (b := u_max) (K := 3)
      hrate₃_pos hMr3_nn hY₃_nn hYZ1_nn hX_sm hG₃_sm hX_ode hX_contract
      hbdG₃ hbdG₃_zero (fun s hs us hu1 hu2 => hX_all s hs us hu1 hu2.le)
      (fun us hu1 hu2 _ => hX_init_bd us hu1 hu2) u hu vs h1 h2 hd
  have hbdH3_ev (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (H : (Plane × ℝ) × ℝ → ℝ)
      (hH : H ∈ ({H₁, H₂, H₃} : Set ((Plane × ℝ) × ℝ → ℝ))) (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
      |evalPartial (fun qz : Plane × ℝ => H ((qz.1, u), qz.2)) α β p (X_low (p, u))| ≤ M_H3 * prodNorm α := by
    have hsmH : SmoothAt H ((p, u), X_low (p, u)) := by
      rcases hH with rfl | rfl | rfl
      · exact hH₁_sm _ (hX_mem_K u hu)
      · exact scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K u hu)) (hH₁_sm _ (hX_mem_K u hu))
      · exact scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K u hu))
          (scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K u hu)) (hH₁_sm _ (hX_mem_K u hu)))
    exact evalPartial_slice_bound hsmH
      (fun xs hxs => hMH3 eps ⟨heps.le, he1⟩ _ (hX_mem_K u hu) H hH xs hxs) α β hαβ
  have hi1_3 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (v : Plane) (hv : isFirstDir v) :
      ∀ᶠ q in 𝓝 ((p, u), X_low (p, u)), fderiv ℝ H₁ q ((v, 0), 0) = 0 :=
    middleNormVel_indep_first hshape hcontrol
      (hbox.speed_pos hp_bias (by rw [hX_def]; exact hrun_p.bounded (hshift_mem u hu))) hv
  have hX_ep_cc (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) (α : List Plane) (β : ℕ)
      (h1 : 1 ≤ α.length + β) (h2 : α.length + β ≤ 3) :
      |evalPartial X_low α β p u| ≤ A_u3 / eps ^ 3 * prodNorm α := by
    rw [hAu3_eq]
    have hcont : ContinuousAt (fun τ : ℝ => |evalPartial X_low α β p τ|) u :=
      ((evalPartial_smooth (α := α) (β := β) (hX_sm u hu)).self.continuousAt.comp
        (f := fun τ : ℝ => (p, τ)) (continuousAt_const.prodMk continuousAt_id)).abs
    have hcl : u ∈ closure (Ioo (0 : ℝ) u_max) := by rw [closure_Ioo humax_pos.ne]; exact hu
    have hne_nb : (𝓝[Ioo (0 : ℝ) u_max] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) u_max)))
      (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
    have hsmH1 := hH₁_sm _ (hX_mem_K τ (Ioo_subset_Icc_self hτ))
    exact (ode_evalPartial_bound_of_scaled (damped := isFirstDir) (Y := Y₃) (Y_exp := Y₃) (M := M_H3)
      heps he1 hY₃_nn hY₃_nn hMH3_nn (hX_sm τ (Ioo_subset_Icc_self hτ))
      hsmH1 (scaledTimeStep_smooth hsmH1 hsmH1)
      (scaledTimeStep_smooth hsmH1 (scaledTimeStep_smooth hsmH1 hsmH1))
      rfl rfl (hode3_nhds τ hτ) (hbdH3_ev τ (Ioo_subset_Icc_self hτ))
      (hi1_3 τ (Ioo_subset_Icc_self hτ))
      (fun us hu1 hu2 => hX_all τ (Ioo_subset_Icc_self hτ) us hu1 hu2)
      (fun us hu1 hu2 _ => hX_all τ (Ioo_subset_Icc_self hτ) us hu1 hu2)).1 α β h1 h2
  set Y_exp_uh := 216 * Y_d3 * Real.exp (-(c_raw / eps))
  have hX_ep_uh := ode_evalPartial_bound_of_scaled (damped := isFirstDir)
    (Y := Y₃) (Y_exp := Y_exp_uh) (M := M_H3)
    heps he1 hY₃_nn (by unfold Y_exp_uh; positivity) hMH3_nn (hX_sm _ huh_cc)
    (hH₁_sm _ (hX_mem_K _ huh_cc))
    (scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K _ huh_cc)) (hH₁_sm _ (hX_mem_K _ huh_cc)))
    (scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K _ huh_cc))
      (scaledTimeStep_smooth (hH₁_sm _ (hX_mem_K _ huh_cc)) (hH₁_sm _ (hX_mem_K _ huh_cc))))
    rfl rfl (hode3_nhds _ huh_oo) (hbdH3_ev _ huh_cc) (hi1_3 _ huh_cc)
    (fun us hu1 hu2 => hX_all _ huh_cc us hu1 hu2)
    (fun us hu1 hu2 hdu => by
      have hbase := hX_damp _ huh_cc us hu1 hu2 hdu
      have hx_ge : c_raw / eps ≤ rate₃ * u_hit p / 2 := by
        have h1 : del₃ ≤ u_hit p := hu_hit_in.1.le
        have h2 : 0 ≤ 3 / 4 * (dcy / eps) := by positivity
        have h3 := mul_le_mul_of_nonneg_left h1 h2
        have hlhs : c_raw / eps = 3 / 4 * (dcy / eps) * del₃ / 2 := by rw [hcraw_eq]; ring
        have hrhs : rate₃ * u_hit p / 2 = 3 / 4 * (dcy / eps) * u_hit p / 2 := by unfold rate₃; ring
        linarith only [h3, hlhs, hrhs]
      have hpoly := poly_exp_cubic_bound (mul_nonneg hrate₃_pos.le huh_cc.1)
      have hexp_le := Real.exp_le_exp.mpr (neg_le_neg hx_ge)
      exact hbase.trans (mul_le_mul_of_nonneg_right (by
        unfold Y_exp_uh
        calc Y_d3 * (1 + rate₃ * u_hit p) ^ 3 * Real.exp (-(rate₃ * u_hit p))
            = Y_d3 * ((1 + rate₃ * u_hit p) ^ 3 * Real.exp (-(rate₃ * u_hit p))) := by ring
          _ ≤ Y_d3 * (216 * Real.exp (-(rate₃ * u_hit p / 2))) := mul_le_mul_of_nonneg_left hpoly hYd3_nn
          _ ≤ Y_d3 * (216 * Real.exp (-(c_raw / eps))) := by gcongr
          _ = 216 * Y_d3 * Real.exp (-(c_raw / eps)) := by ring) (prodNorm_nonneg us)))
  have huh_gen_raw (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs u_hit p| ≤ C_uh_raw / eps ^ N_uh * prodNorm vs := by
    have hraw := implicit_general_bound_of_evalPartial_explicit (c := cut) (μ := moves small large)
      (M := A_u3 * (1 / eps ^ 3)) (K := 3) (hX_sm _ huh_cc) huh_sm heq_cut3 hmu
      (mul_nonneg hAu3_nn (by positivity)) hFy_uh
      (fun α β ha hb => by rw [hAu3_eq]; exact (hX_ep_uh.1 α β ha hb).trans_eq (by ring)) vs h1 h2
    have hsc := implicitConst_scale_le (μ := moves small large) (A := A_u3) (R := 1 / eps ^ 3) hmu hAu3_nn hR3_ge1 3
    rw [← hCuhr_eq] at hsc
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (hsc.trans_eq (by rw [hNuh_eq, one_div_pow, ← pow_mul]; ring)) (prodNorm_nonneg vs))
  have huh_gen (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs u_hit p| ≤ C_uh / eps ^ N_uh * prodNorm vs :=
    (huh_gen_raw vs h1 h2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCuh_le (pow_pos heps _).le) (prodNorm_nonneg vs))
  have huh_damp_pre (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs u_hit p| ≤
        C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps))) * prodNorm vs := by
    have hraw := implicit_damped_bound_of_evalPartial_explicit (damped := isFirstDir) (c := cut)
      (μ := moves small large) (M := A_u3 * (1 / eps ^ N_uh)) (Y := C_uh_raw * (1 / eps ^ N_uh))
      (M_exp := A_u3 / eps ^ 3 * Y_exp_uh) (K := 3) (hX_sm _ huh_cc) huh_sm heq_cut3 hmu
      (by positivity) (by positivity) (by positivity) hFy_uh
      (fun α β ha hb => by
        rw [hAu3_eq]
        exact (hX_ep_uh.1 α β ha hb).trans (mul_le_mul_of_nonneg_right
          (by have := hpow_mono h3_le_Nuh; calc odeEvalConst Y₃ M_H3 / eps ^ 3 = odeEvalConst Y₃ M_H3 * (1 / eps ^ 3) := by ring
            _ ≤ odeEvalConst Y₃ M_H3 * (1 / eps ^ N_uh) := mul_le_mul_of_nonneg_left this (odeEvalConst_nonneg Y₃ M_H3))
          (prodNorm_nonneg α)))
      (fun α β ha hb hda => by rw [hAu3_eq]; exact hX_ep_uh.2 α β ha hb hda)
      (fun us hu1 hu2 => (huh_gen_raw us hu1 hu2.le).trans_eq (by ring)) vs h1 h2 hd
    have hsc := implicitDampedConst_scale_le (μ := moves small large) (A := A_u3) (Y := C_uh_raw)
      (R := 1 / eps ^ N_uh) hmu hAu3_nn hCuhr_nn (by have := hpow_mono h3_le_Nuh; linarith) 3
    refine hraw.trans (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs))
    calc implicitDampedConst (moves small large) (A_u3 * (1 / eps ^ N_uh))
            (C_uh_raw * (1 / eps ^ N_uh)) 3 * (A_u3 / eps ^ 3 * Y_exp_uh)
        ≤ (implicitDampedConst (moves small large) A_u3 C_uh_raw 3 *
            (1 / eps ^ N_uh) ^ impDampPow 3) *
            (A_u3 / eps ^ 3 * (216 * Y_d3 * Real.exp (-(c_raw / eps)))) := by gcongr
      _ = C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps))) := by
          rw [hCdp_eq, one_div_pow, ← pow_mul, pow_add, one_div_pow, one_div_pow]; ring
  have huh_damp (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) (hd : hasDamped isFirstDir vs) :
      |dirDeriv vs u_hit p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) * prodNorm vs := by
    refine (huh_damp_pre vs h1 h2 hd).trans (mul_le_mul_of_nonneg_right ?_ (prodNorm_nonneg vs))
    calc C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps)))
        ≤ C_damp_pre * ((1 / eps) ^ N_damp * Real.exp (-(c_raw / eps))) := by
          have hp : (1 / eps) ^ (3 + N_uh * impDampPow 3) ≤ (1 / eps) ^ N_damp :=
            pow_le_pow_right₀ hR1_ge1 hNdamp_eq
          gcongr
      _ ≤ C_damp_pre * (((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp * Real.exp (-(c_raw / 2 / eps))) :=
          mul_le_mul_of_nonneg_left (eps_inv_pow_mul_exp_le N_damp hc_raw heps) hCdp_nn
      _ = C_damp_exp * Real.exp (-(c_fin / eps)) := by rw [hCde_eq, hcfin_eq]; ring
  exact ⟨hX_all, hX_damp, hX_ep_cc, huh_gen, huh_damp_pre, huh_damp⟩

private theorem right_higher_assemble {fast slow : ℝ → ℝ}
    {piece1Cost piece2Cost piece3Cost piece3Fixed piece3Delta u_hit rawStop : Plane → ℝ}
    {paths : Plane → ℝ → ℝ} {p : Plane}
    {eps cut y₁ M_inv A_u3 C_uh C₁ C_p2 C_p3_fix C_delta Y_u3_c C_cost3 C_damp_pre C_damp_exp c_raw c_fin B_t C_all : ℝ}
    {N_uh N_cost3 N_damp N_all : ℕ}
    (heps : 0 < eps) (he1 : eps ≤ 1) (hc_raw : 0 < c_raw) (hcfin_eq : c_fin = c_raw / 2)
    (hC₁ : 0 < C₁) (hCp2_nn : 0 ≤ C_p2) (hMi_nn : 0 ≤ M_inv) (hAu3_nn : 0 ≤ A_u3)
    (hCuh_pos : 0 < C_uh) (hBt_nn : 0 ≤ B_t) (hCdp_nn : 0 ≤ C_damp_pre) (hC_pos : 0 < C_all)
    (hYu3_eq : Y_u3_c = (1 + (lowerCount 3 : ℝ)) * A_u3 * (1 + C_uh) ^ 3)
    (hCc3_eq : C_cost3 = (2 : ℝ) ^ 3 * C_uh * ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3))
    (hNc3_eq : N_cost3 = N_uh + 3 * (3 + 3 * N_uh))
    (hNdamp_eq : N_damp = 4 + N_uh * impDampPow 3)
    (hCde_eq : C_damp_exp = C_damp_pre * ((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp)
    (hC_pure : C₁ + C_p2 + C_p3_fix + C_delta + 1 ≤ C_all)
    (hC_gen : C₁ + C_p2 + C_cost3 + C_uh + B_t + 1 ≤ C_all)
    (hC_d : C_damp_exp ≤ C_all)
    (hN_c3 : N_cost3 ≤ N_all) (hN_uh1 : N_uh + 1 ≤ N_all)
    (hrew_stop : rawStop = fun q => (q.1 - y₁) + u_hit q)
    (hs1_sm2 : SmoothAt piece1Cost p) (hp2_sm : SmoothAt piece2Cost p) (hp3_sm : SmoothAt piece3Cost p)
    (hp3f_sm : SmoothAt piece3Fixed p) (hp3d_sm : SmoothAt piece3Delta p) (huh_sm : SmoothAt u_hit p)
    (htotal_eq : (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) =ᶠ[𝓝 p]
      fun q => piece1Cost q + piece2Cost q + piece3Cost q)
    (hp3_split_eq : piece3Cost =ᶠ[𝓝 p] fun q => piece3Fixed q + piece3Delta q)
    (h1_bd : ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs piece1Cost p| ≤ C₁ * prodNorm vs)
    (hp2_bd : ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs piece2Cost p| ≤ C_p2 * prodNorm vs)
    (hp3_bd : ∀ vs : List Plane, vs.length ≤ 3 →
      |dirDeriv vs piece3Cost p| ≤
        (2 : ℝ) ^ 3 * (C_uh / eps ^ N_uh) * ((1 + (lowerCount 3 : ℝ)) * M_inv *
          (1 + (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * (1 + C_uh / eps ^ N_uh) ^ 3) ^ 3) * prodNorm vs)
    (hp3f_pure : ∀ i, 1 ≤ i → i ≤ 3 → |partialXY i 0 piece3Fixed p| ≤ C_p3_fix)
    (hp3d_pure : ∀ i, 1 ≤ i → i ≤ 3 → |partialXY i 0 piece3Delta p| ≤ C_delta)
    (huh_gen : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs u_hit p| ≤ C_uh / eps ^ N_uh * prodNorm vs)
    (huh_damp_pre : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs u_hit p| ≤
        C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps))) * prodNorm vs)
    (huh_damp : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 → hasDamped isFirstDir vs →
      |dirDeriv vs u_hit p| ≤ C_damp_exp * Real.exp (-(c_fin / eps)) * prodNorm vs) :
    SmoothAt (fun q => datum fast eps q.1 cut (rawStop q)) p ∧
    SmoothAt (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) p ∧
    (∀ i, 1 ≤ i → i ≤ 3 →
      |partialXY i 0 (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) p| ≤ C_all) ∧
    (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
      |partialXY i j rawStop p| ≤ C_all / eps ^ N_all ∧
      |partialXY i j (fun q => datum fast eps q.1 cut (rawStop q)) p| ≤ C_all / eps ^ N_all ∧
      |partialXY i j (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) p| ≤ C_all / eps ^ N_all) ∧
    (∀ i j, 1 ≤ i → i + j ≤ 3 →
      |partialXY i j (fun q => rawStop q - q.1) p| ≤ C_all * Real.exp (-(c_fin / eps)) ∧
      |partialXY i j (fun q => datum fast eps q.1 cut (rawStop q)) p| ≤ C_all * Real.exp (-(c_fin / eps))) := by
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 1 / eps ^ a ≤ 1 / eps ^ b := fun hab =>
    one_div_le_one_div_of_le (pow_pos heps _) (pow_le_pow_of_le_one heps.le he1 hab)
  have hCc3_nn : 0 ≤ C_cost3 := by
    rw [hCc3_eq]
    have hlc_nn : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _
    have hYu3_nn : 0 ≤ Y_u3_c := by rw [hYu3_eq]; positivity
    positivity
  have hcost_sm : SmoothAt (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) p := by
    filter_upwards [(hs1_sm2.add hp2_sm).add hp3_sm, htotal_eq.eventually_nhds] with q hq heqq
    exact hq.congr_of_eventuallyEq heqq
  have hrew_dat : (fun q => datum fast eps q.1 cut (rawStop q)) =
      fun q => (fast cut - y₁) / eps + eps⁻¹ * u_hit q := by
    funext q; unfold datum; rw [hrew_stop]; dsimp only; ring
  have hdatum_sm : SmoothAt (fun q => datum fast eps q.1 cut (rawStop q)) p := by
    rw [hrew_dat]
    exact (SmoothAt.const ((fast cut - y₁) / eps) p).add ((SmoothAt.const eps⁻¹ p).mul huh_sm)
  refine ⟨hdatum_sm, hcost_sm, ?_, ?_, ?_⟩
  · intro i hi1 hi3
    rw [partialXY, (dirDeriv_congr htotal_eq).eq_of_nhds,
      dirDeriv_add (hs1_sm2.add hp2_sm) hp3_sm,
      dirDeriv_add hs1_sm2 hp2_sm,
      (dirDeriv_congr hp3_split_eq).eq_of_nhds,
      dirDeriv_add hp3f_sm hp3d_sm]
    have h1 := h1_bd (partialList i 0) (by simp [partialList_length]; exact hi3)
    have h2 := hp2_bd (partialList i 0) (by simp [partialList_length]; exact hi3)
    rw [prodNorm_partialList, mul_one] at h1 h2
    have h3 := hp3f_pure i hi1 hi3
    have h4 := hp3d_pure i hi1 hi3
    rw [partialXY] at h3 h4
    have ha := abs_add_le (dirDeriv (partialList i 0) piece1Cost p + dirDeriv (partialList i 0) piece2Cost p)
      (dirDeriv (partialList i 0) piece3Fixed p + dirDeriv (partialList i 0) piece3Delta p)
    have hb := abs_add_le (dirDeriv (partialList i 0) piece1Cost p) (dirDeriv (partialList i 0) piece2Cost p)
    have hc := abs_add_le (dirDeriv (partialList i 0) piece3Fixed p) (dirDeriv (partialList i 0) piece3Delta p)
    linarith [h1, h2, h3, h4, ha, hb, hc, hC_pure]
  · intro i j h1 h2
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have h_uh := huh_gen (partialList i j) (by omega) (by omega)
    rw [hpn_l, mul_one] at h_uh
    have hp_all : 1 ≤ 1 / eps ^ N_all := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
    have hN_uh_le : N_uh ≤ N_all := (Nat.le_succ N_uh).trans hN_uh1
    refine ⟨?_, ?_, ?_⟩
    · rw [partialXY, hrew_stop,
        dirDeriv_add ((SmoothAt.of_contDiff contDiff_fst).sub (SmoothAt.const y₁ p)) huh_sm]
      have hf1 : |dirDeriv (partialList i j) (fun q => q.1 - y₁) p| ≤ 1 := by
        rw [dirDeriv_sub (SmoothAt.of_contDiff contDiff_fst) (SmoothAt.const y₁ p),
          dirDeriv_const _ _ hne, sub_zero]
        exact (dirDeriv_fst_bound p (partialList i j) hne).trans (by rw [hpn_l])
      have hpu : C_uh / eps ^ N_uh ≤ C_uh / eps ^ N_all := by
        calc C_uh / eps ^ N_uh = C_uh * (1 / eps ^ N_uh) := by ring
          _ ≤ C_uh * (1 / eps ^ N_all) := mul_le_mul_of_nonneg_left (hpow_mono hN_uh_le) hCuh_pos.le
          _ = C_uh / eps ^ N_all := by ring
      calc |dirDeriv (partialList i j) (fun q => q.1 - y₁) p + dirDeriv (partialList i j) u_hit p|
          ≤ 1 + C_uh / eps ^ N_uh := (abs_add_le ..).trans (add_le_add hf1 h_uh)
        _ ≤ 1 / eps ^ N_all + C_uh / eps ^ N_all := add_le_add hp_all hpu
        _ = (1 + C_uh) / eps ^ N_all := by ring
        _ ≤ C_all / eps ^ N_all :=
            div_le_div_of_nonneg_right (by linarith [hC_gen, hC₁, hCp2_nn, hCc3_nn, hBt_nn]) (pow_pos heps _).le
    · rw [partialXY, hrew_dat, dirDeriv_add (SmoothAt.const _ _) ((SmoothAt.const _ _).mul huh_sm),
        dirDeriv_const _ _ hne, zero_add, dirDeriv_const_mul eps⁻¹ huh_sm, abs_mul, abs_of_pos (inv_pos.mpr heps)]
      calc eps⁻¹ * |dirDeriv (partialList i j) u_hit p|
          ≤ eps⁻¹ * (C_uh / eps ^ N_uh) := mul_le_mul_of_nonneg_left h_uh (inv_pos.mpr heps).le
        _ = C_uh * (1 / eps ^ (N_uh + 1)) := by rw [pow_succ]; field_simp
        _ ≤ C_all * (1 / eps ^ N_all) :=
            mul_le_mul (by linarith [hC_gen, hC₁, hCp2_nn, hCc3_nn, hBt_nn]) (hpow_mono hN_uh1)
              (by positivity) hC_pos.le
        _ = C_all / eps ^ N_all := by ring
    · rw [partialXY, (dirDeriv_congr htotal_eq).eq_of_nhds,
        dirDeriv_add (hs1_sm2.add hp2_sm) hp3_sm, dirDeriv_add hs1_sm2 hp2_sm]
      have h1_c := h1_bd (partialList i j) (by omega)
      have h2_c := hp2_bd (partialList i j) (by omega)
      have h3_c := hp3_bd (partialList i j) (by omega)
      rw [hpn_l, mul_one] at h1_c h2_c h3_c
      have h1' : 1 + C_uh / eps ^ N_uh ≤ (1 + C_uh) / eps ^ N_uh := by
        have h1u : 1 ≤ 1 / eps ^ N_uh := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
        rw [add_div]; linarith
      have h2' : 1 + (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * (1 + C_uh / eps ^ N_uh) ^ 3 ≤
          (1 + Y_u3_c) / eps ^ (3 + 3 * N_uh) := by
        have hpow_c : (1 + C_uh / eps ^ N_uh) ^ 3 ≤ (1 + C_uh) ^ 3 / eps ^ (3 * N_uh) := by
          calc (1 + C_uh / eps ^ N_uh) ^ 3
              ≤ ((1 + C_uh) / eps ^ N_uh) ^ 3 := pow_le_pow_left₀ (by positivity) h1' 3
            _ = (1 + C_uh) ^ 3 / eps ^ (3 * N_uh) := by rw [div_pow, ← pow_mul, mul_comm N_uh 3]
        have h1_p : 1 ≤ 1 / eps ^ (3 + 3 * N_uh) :=
          (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
        have hmul_p := mul_le_mul_of_nonneg_left hpow_c
          (show 0 ≤ (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) by
            have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)
        calc 1 + (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * (1 + C_uh / eps ^ N_uh) ^ 3
            ≤ 1 / eps ^ (3 + 3 * N_uh) +
                (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * ((1 + C_uh) ^ 3 / eps ^ (3 * N_uh)) :=
              add_le_add h1_p hmul_p
          _ = (1 + Y_u3_c) / eps ^ (3 + 3 * N_uh) := by rw [hYu3_eq, pow_add]; field_simp
      have h3_le : |dirDeriv (partialList i j) piece3Cost p| ≤ C_cost3 / eps ^ N_cost3 := by
        have hcube := pow_le_pow_left₀
          (show 0 ≤ 1 + (1 + (lowerCount 3 : ℝ)) * (A_u3 / eps ^ 3) * (1 + C_uh / eps ^ N_uh) ^ 3 by
            have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity) h2' 3
        have hlc_nn : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _
        have hpref := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcube (show 0 ≤ (1 + (lowerCount 3 : ℝ)) * M_inv by positivity))
          (show 0 ≤ (2 : ℝ) ^ 3 * (C_uh / eps ^ N_uh) by positivity)
        calc |dirDeriv (partialList i j) piece3Cost p|
            ≤ (2 : ℝ) ^ 3 * (C_uh / eps ^ N_uh) * ((1 + (lowerCount 3 : ℝ)) * M_inv *
                ((1 + Y_u3_c) / eps ^ (3 + 3 * N_uh)) ^ 3) := h3_c.trans hpref
          _ = C_cost3 / eps ^ N_cost3 := by
              rw [hCc3_eq, hNc3_eq, div_pow, ← pow_mul, mul_comm (3 + 3 * N_uh) 3, pow_add]; ring
      have h3_all : C_cost3 / eps ^ N_cost3 ≤ C_cost3 / eps ^ N_all := by
        calc C_cost3 / eps ^ N_cost3 = C_cost3 * (1 / eps ^ N_cost3) := by ring
          _ ≤ C_cost3 * (1 / eps ^ N_all) := mul_le_mul_of_nonneg_left (hpow_mono hN_c3) hCc3_nn
          _ = C_cost3 / eps ^ N_all := by ring
      have ha := abs_add_le (dirDeriv (partialList i j) piece1Cost p + dirDeriv (partialList i j) piece2Cost p)
        (dirDeriv (partialList i j) piece3Cost p)
      have hb := abs_add_le (dirDeriv (partialList i j) piece1Cost p) (dirDeriv (partialList i j) piece2Cost p)
      have h1l : C₁ ≤ C₁ / eps ^ N_all := (le_mul_of_one_le_right hC₁.le hp_all).trans_eq (by ring)
      have h2l : C_p2 ≤ C_p2 / eps ^ N_all := (le_mul_of_one_le_right hCp2_nn hp_all).trans_eq (by ring)
      calc |dirDeriv (partialList i j) piece1Cost p + dirDeriv (partialList i j) piece2Cost p +
              dirDeriv (partialList i j) piece3Cost p|
          ≤ C₁ / eps ^ N_all + C_p2 / eps ^ N_all + C_cost3 / eps ^ N_all := by linarith
        _ = (C₁ + C_p2 + C_cost3) / eps ^ N_all := by ring
        _ ≤ C_all / eps ^ N_all :=
            div_le_div_of_nonneg_right (by linarith [hC_gen, hCuh_pos, hBt_nn]) (pow_pos heps _).le
  · intro i j h1 h2
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hlen_l : (partialList i j).length = i + j := partialList_length i j
    have hpn_l : prodNorm (partialList i j) = 1 := prodNorm_partialList i j
    have hd_l : hasDamped isFirstDir (partialList i j) := hasDamped_partialList_first h1
    refine ⟨?_, ?_⟩
    · have hrew : (fun q => rawStop q - q.1) = fun q => u_hit q - y₁ := by
        funext q; rw [hrew_stop]; dsimp only; ring
      rw [partialXY, hrew, dirDeriv_sub huh_sm (SmoothAt.const y₁ p), dirDeriv_const y₁ p hne, sub_zero]
      have h := huh_damp (partialList i j) (by omega) (by omega) hd_l
      rw [hpn_l, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right hC_d (Real.exp_pos _).le)
    · rw [partialXY, hrew_dat,
        dirDeriv_add (SmoothAt.const ((fast cut - y₁) / eps) p) ((SmoothAt.const eps⁻¹ p).mul huh_sm),
        dirDeriv_const _ p hne, zero_add, dirDeriv_const_mul eps⁻¹ huh_sm, abs_mul, abs_of_pos (inv_pos.mpr heps)]
      have hpre := huh_damp_pre (partialList i j) (by omega) (by omega) hd_l
      rw [hpn_l, mul_one] at hpre
      calc eps⁻¹ * |dirDeriv (partialList i j) u_hit p|
          ≤ eps⁻¹ * (C_damp_pre * ((1 / eps) ^ (3 + N_uh * impDampPow 3) * Real.exp (-(c_raw / eps)))) :=
            mul_le_mul_of_nonneg_left hpre (inv_pos.mpr heps).le
        _ = C_damp_pre * ((1 / eps) ^ N_damp * Real.exp (-(c_raw / eps))) := by
            have hp : (1 / eps) ^ N_damp = eps⁻¹ * (1 / eps) ^ (3 + N_uh * impDampPow 3) := by
              rw [hNdamp_eq, show 4 + N_uh * impDampPow 3 = (3 + N_uh * impDampPow 3) + 1 by omega,
                pow_succ', one_div]
            rw [hp]; ring
        _ ≤ C_damp_pre * (((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp * Real.exp (-(c_raw / 2 / eps))) :=
            mul_le_mul_of_nonneg_left (eps_inv_pow_mul_exp_le N_damp hc_raw heps) hCdp_nn
        _ = C_damp_exp * Real.exp (-(c_fin / eps)) := by rw [hCde_eq, hcfin_eq]; ring
        _ ≤ C_all * Real.exp (-(c_fin / eps)) := mul_le_mul_of_nonneg_right hC_d (Real.exp_pos _).le

theorem right_higher {fast slow : ℝ → ℝ} {fold height lower upper cut port scale : ℝ}
    (rightPart : Station fast slow cut (right fast height) height)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hport : port ∈ Ioo cut (right fast height)) (hcut_pos : 0 < cut) (_hscale : 0 ≤ scale) :
    ∃ r > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ, ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ entry ∈ Icc (height - r) (height + r), ∀ bias ∈ Icc (-(scale * eps)) (scale * eps),
        ∃ (paths : Plane → ℝ → ℝ) (finishes : Plane → ℝ),
          (∀ᶠ q in 𝓝 (entry, bias), rightPart.Run eps q.2 q.1 port (paths q) (finishes q)) ∧
          SmoothAt finishes (entry, bias) ∧
          SmoothAt (fun q => datum fast eps q.1 cut (finishes q)) (entry, bias) ∧
          SmoothAt (fun q => eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias) ∧
          (∀ i, 1 ≤ i → i ≤ 3 →
            |partialXY i 0 (fun q => eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias)| ≤ C) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j finishes (entry, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => datum fast eps q.1 cut (finishes q)) (entry, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias)| ≤ C / eps ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q => finishes q - q.1) (entry, bias)| ≤ C * Real.exp (-(c / eps)) ∧
            |partialXY i j (fun q => datum fast eps q.1 cut (finishes q)) (entry, bias)| ≤ C * Real.exp (-(c / eps))) := by
  let lo := rightPart.lo
  let hi := rightPart.hi
  let small := rightPart.small
  let large := rightPart.large
  let len := rightPart.length
  let del := rightPart.delay
  let dcy := decay small large
  have hdcy : 0 < dcy := rightPart.box.decay_pos
  have hgm : 0 < gapMargin small large := rightPart.box.gapMargin_pos
  have hdel : 0 < del := rightPart.window.long
  have hlen_pos : 0 < len := hdel.trans rightPart.window.order
  have hmu : 0 < moves small large := rightPart.box.moves_pos
  -- Step 0: Geometric 3-piece split parameters
  have hport_pos : 0 < port := hcut_pos.trans hport.1
  have hport_hi : port < hi := hport.2.trans rightPart.inner.2
  have hport_Icc : port ∈ Icc lo hi := ⟨rightPart.window.inside.1.le.trans hport.1.le, hport_hi.le⟩
  have hright_Icc : right fast height ∈ Icc lo hi :=
    ⟨(rightPart.window.inside.1.trans rightPart.inner.1).le, rightPart.inner.2.le⟩
  have hcut_Icc : cut ∈ Icc lo hi := Ioo_subset_Icc_self rightPart.window.inside
  have hfp_lt_h : fast port < height :=
    (rightPart.box.toStrip.mono hport_Icc hright_Icc hport.2).trans_eq rightPart.exactLevel
  have hfp_pos : 0 < fast port := by
    rw [← shape.bottom]
    exact shape.right_mono le_rfl hport_pos.le hport_pos
  have hfc_lt_fp : fast cut < fast port :=
    rightPart.box.toStrip.mono hcut_Icc hport_Icc hport.1
  let ρ₀ := min (gapMargin small large) ((height - fast port) / 2)
  have hρ₀ : 0 < ρ₀ := lt_min hgm (half_pos (sub_pos.mpr hfp_lt_h))
  have hρ₀_gm : ρ₀ ≤ gapMargin small large := min_le_left ..
  have hρ₀_h : ρ₀ ≤ (height - fast port) / 2 := min_le_right ..
  let y₁ := height - ρ₀
  have hfp_lt_y₁ : fast port < y₁ := by unfold y₁; linarith
  have hfc_lt_y₁ : fast cut < y₁ := hfc_lt_fp.trans hfp_lt_y₁
  -- Choose `xStar ∈ Ioo port (right fast height)` with `fast xStar = height - ρ₀ / 4`
  have htarget_in : height - ρ₀ / 4 ∈ Ioo (fast port) (fast (right fast height)) := by
    rw [rightPart.exactLevel]; exact ⟨by linarith, by linarith⟩
  obtain ⟨xStar, hxStar_oo, hfxStar⟩ := intermediate_value_Ioo hport.2.le
    shape.smooth.continuous.continuousOn htarget_in
  have hxStar_Icc : xStar ∈ Icc lo hi :=
    ⟨hport_Icc.1.trans hxStar_oo.1.le, hxStar_oo.2.le.trans hright_Icc.2⟩
  have hsub_px : Icc port xStar ⊆ Icc lo hi := fun x hx =>
    ⟨hport_Icc.1.trans hx.1, hx.2.trans hxStar_Icc.2⟩
  -- Build Piece 1 `Jump.Channel` and apply `jump_higher`
  obtain ⟨channel₁⟩ := right_subchannel (margin := ρ₀ / 8) shape control hport_pos hxStar_oo.1
    (by positivity) (by linarith) (fun x hx => by
      have hfx := rightPart.box.toStrip.mono.monotoneOn (hsub_px hx) hxStar_Icc hx.2
      linarith)
  obtain ⟨r₁, hr₁, C₁, hC₁, solve₁, _hsolve₁_0, _hsolve₁_sm, hsolve₁_seg, hsolve₁_bd⟩ :=
    jump_higher channel₁ shape control
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.eventually_nhds_iff.mp hsolve₁_seg
  let r_e := min (min (min r₁ (δ_s / 2)) rightPart.radius) (ρ₀ / 8)
  have hre : 0 < r_e := lt_min (lt_min (lt_min hr₁ (half_pos hδ_s)) rightPart.window.positive) (by positivity)
  let r := r_e / 2
  have hr : 0 < r := half_pos hre
  have hre_r1 : r_e ≤ r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hre_δs : r_e ≤ δ_s / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hre_rad : r_e ≤ rightPart.radius := (min_le_left _ _).trans (min_le_right _ _)
  have hre_ρ : r_e ≤ ρ₀ / 8 := min_le_right _ _
  -- Piece 3 domain `[0, u_max]`
  let u_max := y₁ - fast cut + rightPart.radius
  let del₃ := (y₁ - fast cut) / 2
  have hdel₃ : 0 < del₃ := half_pos (sub_pos.mpr hfc_lt_y₁)
  have humax_gt : del₃ < u_max := by unfold u_max del₃; linarith [rightPart.window.positive]
  have humax_pos : 0 < u_max := hdel₃.trans humax_gt
  -- Uniform compact bounds
  let K_inv : Set (Plane × ℝ) := (Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc lo hi
  have hK_inv : IsCompact K_inv := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let invF : Plane × ℝ → ℝ := fun qw => (slow qw.2 - qw.1.2)⁻¹
  have hinv_sm : ∀ x ∈ K_inv, SmoothAt invF x := by
    intro x hx
    have hopen : IsOpen {y : Plane × ℝ | 0 < slow y.2 - y.1.2} :=
      isOpen_lt continuous_const ((control.smooth.continuous.comp continuous_snd).sub continuous_fst.snd)
    filter_upwards [hopen.mem_nhds (rightPart.box.speed_pos (abs_le.mpr hx.1.2) hx.2)] with y hy
    have hne : slow y.2 - y.1.2 ≠ 0 := hy.ne'
    have := control.smooth
    unfold invF; fun_prop (disch := assumption)
  obtain ⟨M_inv, hMi_nn, hMi⟩ := smooth_compact_dirDeriv_bound hK_inv hinv_sm 3
  -- Piece 2 normalized velocity as a function of `(e, b, t, w)`
  let velR : (Plane × ℝ) × ℝ → ℝ := fun qtw => (qtw.1.1.1 - qtw.1.2 - fast qtw.2) / (slow qtw.2 - qtw.1.1.2)
  let K_velR : Set ((Plane × ℝ) × ℝ) :=
    ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 len) ×ˢ Icc lo hi
  have hK_velR : IsCompact K_velR :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have hvelR_sm : ∀ x ∈ K_velR, SmoothAt velR x := by
    intro x hx
    have hopen : IsOpen {y : (Plane × ℝ) × ℝ | 0 < slow y.2 - y.1.1.2} :=
      isOpen_lt continuous_const ((control.smooth.continuous.comp continuous_snd).sub continuous_fst.fst.snd)
    filter_upwards [hopen.mem_nhds (rightPart.box.speed_pos (abs_le.mpr hx.1.1.2) hx.2)] with y hy
    have hne : slow y.2 - y.1.1.2 ≠ 0 := hy.ne'
    have := shape.smooth; have := control.smooth
    unfold velR; fun_prop (disch := assumption)
  obtain ⟨M_v2, hMv2_nn, hMv2⟩ := smooth_compact_dirDeriv_bound hK_velR hvelR_sm 3
  -- Piece 3 normalized velocity (`entry`-FREE!)
  let H₁ := middleNormVel fast slow y₁
  let K_ode3 : Set ((Plane × ℝ) × ℝ) :=
    ((Icc (height - r_e) (height + r_e) ×ˢ Icc (-small) small) ×ˢ Icc 0 u_max) ×ˢ Icc lo hi
  have hK_ode3 : IsCompact K_ode3 :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have hH₁_sm : ∀ x ∈ K_ode3, SmoothAt H₁ x := fun x hx =>
    middleNormVel_smooth shape.smooth control.smooth
      (rightPart.box.speed_pos (abs_le.mpr hx.1.1.2) hx.2)
  obtain ⟨M_H3, hMH3_nn, hMH3⟩ := compact_scaled_steps_bound hK_ode3 hH₁_sm
  -- Uniform eps-independent constants for Pieces 1, 2, 3
  let B_t : ℝ := C₁ + height + r_e + len + 1
  have hBt_nn : 0 ≤ B_t := by
    have := shape.positive; linarith
  let B_L : ℝ := 2 * ρ₀ + B_t + 2
  have hBL_nn : 0 ≤ B_L := by positivity
  let M_G2_c : ℝ := (2 : ℝ) ^ 3 * B_L * ((1 + (lowerCount 3 : ℝ)) * M_v2 * (1 + 2 * B_t + B_L) ^ 3)
  let rate2_coef : ℝ := 9 / 16 * ρ₀ * dcy
  have hr2c_pos : 0 < rate2_coef := by positivity
  let M_r2 : ℝ := M_G2_c / rate2_coef
  have hMr2_nn : 0 ≤ M_r2 := by positivity
  let Y₂ : ℝ := contractConst M_r2 0 3
  have hY₂_nn : 0 ≤ Y₂ := contractConst_nonneg 3
  let Y_Z1 : ℝ := max Y₂ 1
  have hYZ1_nn : 0 ≤ Y_Z1 := by positivity
  let B_I2 : ℝ := (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_Z1) ^ 3
  let C_p2 : ℝ := (2 : ℝ) ^ 3 * B_L * B_I2
  let M_r3 : ℝ := 4 * M_H3 / (3 * dcy)
  have hMr3_nn : 0 ≤ M_r3 := by positivity
  let Y₃ : ℝ := contractConst M_r3 Y_Z1 3
  have hY₃_nn : 0 ≤ Y₃ := contractConst_nonneg 3
  let Y_d3 : ℝ := contractDampedConst M_r3 Y₃ Y_Z1 3
  have hYd3_nn : 0 ≤ Y_d3 := contractDampedConst_nonneg 3
  let c_raw : ℝ := 3 / 8 * dcy * del₃
  have hc_raw : 0 < c_raw := by positivity
  let c_fin : ℝ := c_raw / 2
  have hc_fin : 0 < c_fin := half_pos hc_raw
  let A_u3 : ℝ := odeEvalConst Y₃ M_H3
  have hAu3_nn : 0 ≤ A_u3 := odeEvalConst_nonneg Y₃ M_H3
  let N_uh : ℕ := 3 * impPow 3
  have h3_le_Nuh : 3 ≤ N_uh := by unfold N_uh; decide
  let C_uh_raw : ℝ := implicitConst (moves small large) A_u3 3
  have hCuhr_nn : 0 ≤ C_uh_raw := implicitConst_nonneg 3
  let C_uh : ℝ := max C_uh_raw (max u_max 1)
  have hCuh_pos : 0 < C_uh := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  let N_damp : ℕ := 4 + N_uh * impDampPow 3
  let C_damp_pre : ℝ := implicitDampedConst (moves small large) A_u3 C_uh_raw 3 * (216 * Y_d3 * A_u3)
  have hCdp_nn : 0 ≤ C_damp_pre := mul_nonneg (implicitDampedConst_nonneg 3) (by positivity)
  let C_damp_exp : ℝ := C_damp_pre * ((2 * (N_damp + 1) : ℝ) / c_raw) ^ N_damp
  let N_cost3 : ℕ := N_uh + 3 * (3 + 3 * N_uh)
  let Y_u3_c : ℝ := (1 + (lowerCount 3 : ℝ)) * A_u3 * (1 + C_uh) ^ 3
  let B_I3_c : ℝ := (1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3
  let C_cost3 : ℝ := (2 : ℝ) ^ 3 * C_uh * B_I3_c
  let C_p3_fix : ℝ := (1 + (lowerCount 3 : ℝ)) * (1 + Y₃) ^ 3 * (M_inv * (216 * Y_d3)) * (8 / (3 * dcy))
  let N_delta : ℕ := 3 * (3 + 3 * N_uh)
  let C_delta_pre : ℝ := (2 : ℝ) ^ 3 * C_damp_exp * ((1 + (lowerCount 3 : ℝ)) * M_inv * (1 + Y_u3_c) ^ 3)
  let C_delta : ℝ := C_delta_pre * ((2 * (N_delta + 1) : ℝ) / c_fin) ^ N_delta
  let C_pure : ℝ := C₁ + C_p2 + C_p3_fix + C_delta + 1
  let C_gen : ℝ := C₁ + C_p2 + C_cost3 + C_uh + B_t + 1
  let C_all : ℝ := max (max C_pure C_gen) (max C_damp_exp 1)
  let N_all : ℕ := max N_cost3 (N_uh + 1)
  have hC_pos : 0 < C_all := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  refine ⟨r, hr, C_all, hC_pos, c_fin, hc_fin, N_all, ?_⟩
  -- Eventual smallness conditions on `eps`
  have ht0 : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htiny_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ small :=
    (by simpa using ht0.const_mul (scale + 1) : Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0)).eventually (ge_mem_nhds rightPart.box.positive)
  have hbias_jump_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ r_e :=
    (by simpa using ht0.const_mul (scale + 1) : Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0)).eventually (ge_mem_nhds hre)
  have hbias_one_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ 1 :=
    (by simpa using ht0.const_mul (scale + 1) : Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0)).eventually (ge_mem_nhds zero_lt_one)
  have hgm_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ dcy * gapMargin small large / 2 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos (mul_pos hdcy hgm)))
  have hle1_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  have heps_r_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ r_e :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hre)
  have htstar_small : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      eps * channel₁.cost ≤ min (min (ρ₀ / 8) (len / 2)) (min (gapMargin small large / 8) 1) :=
    (by simpa using ht0.mul_const channel₁.cost : Tendsto (fun eps : ℝ => eps * channel₁.cost) (𝓝[>] 0) (𝓝 0)).eventually
      (ge_mem_nhds (lt_min (lt_min (by positivity) (half_pos hlen_pos)) (lt_min (by positivity) zero_lt_one)))
  have hdatum_ev := rightPart.box.arrival_estimate hdel
  have hdatum_small_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      (errorSize small large + scale / deriv fast cut) * eps +
        |refSlope fast slow 0 cut| * eps < min del₃ rightPart.radius := by
    filter_upwards [(by simpa using ht0.const_mul (errorSize small large + scale / deriv fast cut + |refSlope fast slow 0 cut|) :
      Tendsto (fun eps : ℝ => (errorSize small large + scale / deriv fast cut + |refSlope fast slow 0 cut|) * eps) (𝓝[>] 0) (𝓝 0)).eventually
      (gt_mem_nhds (lt_min hdel₃ rightPart.window.positive))] with eps h
    linarith
  filter_upwards [self_mem_nhdsWithin, htiny_ev, hbias_jump_ev, hbias_one_ev, hgm_ev, hle1_ev,
    heps_r_ev, htstar_small, hdatum_ev, hdatum_small_ev,
    rightPart.box.arrive rightPart.window, rightPart.box.negative_velocity hdel]
    with eps heps_mem htiny hbj hbone hgm_eps he1 her htss hdat_est hdat_sm harr hneg
  have heps : 0 < eps := heps_mem
  have hR1_ge1 : 1 ≤ 1 / eps := (one_le_div heps).mpr he1
  have hR3_ge1 : 1 ≤ 1 / eps ^ 3 := (one_le_div (pow_pos heps 3)).mpr (pow_le_one₀ heps.le he1)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 1 / eps ^ a ≤ 1 / eps ^ b := fun hab =>
    one_div_le_one_div_of_le (pow_pos heps _) (pow_le_pow_of_le_one heps.le he1 hab)
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      match m with
      | 0 => simp [lowerCount]
      | n + 1 =>
        change lowerCount (n + 1) ≤ 2 + (n + 3) * lowerCount (n + 1)
        calc lowerCount (n + 1) = 1 * lowerCount (n + 1) := (one_mul _).symm
          _ ≤ (n + 3) * lowerCount (n + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 + (n + 3) * lowerCount (n + 1) := Nat.le_add_left _ _
  intro entry hentry bias hbias
  let p : Plane := (entry, bias)
  have he_abs : |entry - height| < r_e := by
    rw [abs_lt]; constructor <;> linarith [hentry.1, hentry.2, show r = r_e / 2 from rfl]
  have hb_abs : |bias| < min small (min r_e 1) := by
    have h1 : |bias| ≤ scale * eps := abs_le.mpr hbias
    have h2 : scale * eps < (scale + 1) * eps := by linarith
    exact h1.trans_lt (h2.trans_le (le_min htiny (le_min hbj hbone)))
  have hbias_small : |bias| < small := hb_abs.trans_le (min_le_left ..)
  have hbias_re : |bias| < r_e := hb_abs.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hbias_one : |bias| < 1 := hb_abs.trans_le ((min_le_right ..).trans (min_le_right ..))
  -- Neighborhood where Piece 1, 2, 3 all hold
  have hnear_dom : ∀ᶠ q : Plane in 𝓝 p, |q.1 - height| < r_e ∧ |q.2| < min small (min r_e 1) :=
    ((continuous_fst.sub continuous_const).abs.tendsto p |>.eventually_lt_const he_abs).and
      (continuous_snd.abs.tendsto p |>.eventually_lt_const hb_abs)
  have hnear_norm : ∀ᶠ q : Plane in 𝓝 p, ‖((eps, q) : Jump.Params) - (0, height, 0)‖ ≤ r_e := by
    filter_upwards [hnear_dom] with q hq
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_of_pos heps]
    exact max_le her (max_le hq.1.le (hq.2.le.trans ((min_le_right ..).trans (min_le_left ..))))
  have hnear_seg : ∀ᶠ q : Plane in 𝓝 p, Jump.Segment channel₁ (eps, q) (solve₁ (eps, q)) := by
    filter_upwards [hnear_dom] with q hq
    apply hball_s
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos heps]
    refine max_lt (her.trans_lt (hre_δs.trans_lt (half_lt_self hδ_s))) (max_lt ?_ ?_)
    · exact hq.1.trans_le (hre_δs.trans (half_lt_self hδ_s).le)
    · exact (hq.2.trans_le ((min_le_right ..).trans (min_le_left ..))).trans_le (hre_δs.trans (half_lt_self hδ_s).le)
  have hnear_arr : ∀ᶠ q : Plane in 𝓝 p, ∃ path stop, rightPart.Run eps q.2 q.1 port path stop :=
    hnear_dom.mono fun q hq =>
      harr q.2 (hq.2.le.trans (min_le_left ..)) q.1 (hq.1.le.trans hre_rad) port ⟨hport.1, hport_hi.le⟩
  classical
  let rawPath (q : Plane) : ℝ → ℝ :=
    if h : ∃ path stop, rightPart.Run eps q.2 q.1 port path stop then h.choose else fun _ => port
  let rawStop (q : Plane) : ℝ :=
    if h : ∃ path stop, rightPart.Run eps q.2 q.1 port path stop then h.choose_spec.choose else del
  have hraw_run : ∀ᶠ q in 𝓝 p, rightPart.Run eps q.2 q.1 port (rawPath q) (rawStop q) := by
    filter_upwards [hnear_arr] with q hq
    simp only [rawPath, rawStop, hq, ↓reduceDIte]
    exact hq.choose_spec.choose_spec
  have hreg_end := rightPart.regular_end (base := p) (paths := rawPath)
    (bias := Prod.snd) (entries := Prod.fst) (initial := fun _ => port) (hits := rawStop)
    (scale := small / eps)
    ⟨by rw [div_mul_cancel₀ _ heps.ne'], fun b hb e ln pth trk t ht => by
      have hbl : |b| ≤ small := by simpa only [div_mul_cancel₀ _ heps.ne'] using hb
      exact hneg b hbl e ln pth trk t ht⟩
    heps (by
      filter_upwards [hraw_run, hnear_dom] with q hq hdom
      exact ⟨hq, by rw [div_mul_cancel₀ _ heps.ne']; exact hdom.2.le.trans (min_le_left ..),
        contDiffAt_snd, contDiffAt_fst, contDiffAt_const⟩)
  have hstop_sm : SmoothAt rawStop p := hreg_end.mono fun _ h => h.1
  -- Smooth flow `after (q, t)` agreeing with `rawPath q t` on `[0, len]`
  let zone : Set ScalarRead.Variable := {pt | 0 < slow pt.2.2 - pt.1.1}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt => velocity fast slow eps pt.1.1 pt.1.2 pt.2.1 pt.2.2
  have hzone_open : IsOpen zone :=
    isOpen_lt continuous_const ((control.smooth.continuous.comp continuous_snd.snd).sub continuous_fst.fst)
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hgood : 0 < slow pt.2.2 - pt.1.1 := hpt
    have := shape.smooth; have := control.smooth
    unfold rhsSR velocity
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := positivity)).contDiffWithinAt
  have hraw_start_ev : ∀ᶠ q in 𝓝 p, (fun input => rawPath input 0) =ᶠ[𝓝 q] fun _ => port :=
    (hraw_run.mono fun x hx => hx.start).eventually_nhds
  obtain ⟨after, hafter_eq, hafter_sm⟩ := smooth_scalar_ode_read (base := p) (params := fun q => (q.2, q.1))
    (paths := rawPath) (start := 0) (stop := len) (pivot := 0)
    hzone_open hrhs_cd (left_mem_Icc.mpr hlen_pos.le) (by
      filter_upwards [hraw_run, hnear_dom, hraw_start_ev] with q hq hdom h0
      exact ⟨contDiffAt_snd.prodMk contDiffAt_fst,
        contDiffAt_const.congr_of_eventuallyEq h0,
        fun t ht => ⟨rightPart.box.speed_pos (hq.track.bounded ht |> fun _ => hdom.2.le.trans (min_le_left ..))
          (hq.track.bounded ht), hq.track.equation t ht⟩⟩)
  let paths : Plane → ℝ → ℝ := fun q t => after (q, t)
  have hpaths_run : ∀ᶠ q in 𝓝 p, rightPart.Run eps q.2 q.1 port (paths q) (rawStop q) := by
    filter_upwards [hraw_run, hafter_eq] with q hq huq
    have heq_on : EqOn (paths q) (rawPath q) (Icc 0 len) := fun t ht => (huq t ht).1
    exact ⟨⟨hq.track.length_nonneg, hq.track.floor, hq.track.ceiling,
      fun t ht => by rw [heq_on ht]; exact hq.track.bounded ht,
      fun t ht => (huq t ht).2⟩,
      (heq_on (left_mem_Icc.mpr hlen_pos.le)).trans hq.start,
      hq.inside,
      (heq_on ⟨hdel.le.trans hq.inside.1.le, hq.inside.2.le⟩).trans hq.hit,
      fun t ht => by rw [heq_on ⟨ht.1, ht.2.le.trans hq.inside.2.le⟩]; exact hq.before t ht,
      fun t ht => by rw [heq_on ⟨hdel.le.trans (hq.inside.1.le.trans ht.1.le), ht.2⟩]; exact hq.after t ht⟩
  have hrun_p := hpaths_run.self_of_nhds
  -- === PIECE 1 ===
  let tStar : Plane → ℝ := fun q => q.1 - (solve₁ (eps, q)).1
  let piece1Cost : Plane → ℝ := fun q => (solve₁ (eps, q)).2
  have hs1_sm1 : SmoothAt (fun q : Plane => (solve₁ (eps, q)).1) p :=
    (hsolve₁_bd (eps, p) (hnear_norm.self_of_nhds.trans hre_r1)).1
  have hs1_sm2 : SmoothAt piece1Cost p :=
    (hsolve₁_bd (eps, p) (hnear_norm.self_of_nhds.trans hre_r1)).2.1
  have htStar_sm : SmoothAt tStar p := (SmoothAt.of_contDiff contDiff_fst).sub hs1_sm1
  have htStar_bd (q : Plane) (hq_seg : Jump.Segment channel₁ (eps, q) (solve₁ (eps, q)))
      (hq_b : |q.2| ≤ 1) : |tStar q| ≤ eps * channel₁.cost := by
    obtain ⟨crv, hc0, hc1, hcb, hcd⟩ := hq_seg
    have hvar := Jump.variation channel₁.order.le (mul_pos heps channel₁.large).le
      (fun x hx => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hcd x hx))
      (fun x hx => by
        change |eps * Jump.velocity fast slow q.2 x (crv x).1| ≤ eps * channel₁.size
        rw [abs_mul, abs_of_pos heps]
        exact mul_le_mul_of_nonneg_left (channel₁.bounded _ hq_b _ hx _ (hcb x hx)) heps.le)
      xStar (right_mem_Icc.mpr channel₁.order.le)
    change |(crv xStar).1 - (crv port).1| ≤ eps * channel₁.size * (xStar - port) at hvar
    rw [hc0, hc1, mul_assoc] at hvar
    simpa only [tStar, Jump.Channel.cost, abs_sub_comm] using hvar
  have hp1_id : ∀ᶠ q in 𝓝 p, 0 < tStar q ∧ tStar q ≤ len / 2 ∧
      after (q, tStar q) = xStar ∧
      (∫ t in (0 : ℝ)..tStar q, (slow (after (q, t)) - q.2)⁻¹) = piece1Cost q := by
    filter_upwards [hnear_seg, hnear_dom, hpaths_run] with q hseg hdom hrun
    have ht_le : tStar q ≤ len / 2 :=
      ((le_abs_self _).trans (htStar_bd q hseg (hdom.2.le.trans ((min_le_right ..).trans (min_le_right ..))))).trans
        (htss.trans ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨hpos, hx, hint⟩ := piece1_identify rightPart.box heps (hdom.2.le.trans (min_le_left ..))
      hsub_px hseg hrun.track hrun.start (ht_le.trans (by linarith))
    exact ⟨hpos, ht_le, hx, hint⟩
  have htStar_p_pos : 0 < tStar p := hp1_id.self_of_nhds.1
  have htStar_p_le : tStar p ≤ min (min (ρ₀ / 8) (len / 2)) (min (gapMargin small large / 8) 1) :=
    ((le_abs_self _).trans (htStar_bd p hnear_seg.self_of_nhds hbias_one.le)).trans htss
  -- Contraction gap bound on ALL of `t ∈ [tStar p, len]`
  have hgap_after (t : ℝ) (ht : t ∈ Icc (tStar p) len) :
      |fast (after (p, t)) - (p.1 - t)| ≤ gapMargin small large := by
    have hshift_tr : Track fast slow eps p.2 (p.1 - tStar p) (len - tStar p) lo hi
        (fun τ => after (p, tStar p + τ)) :=
      ⟨sub_nonneg.mpr ht.2 |> fun _ => sub_nonneg.mpr (hp1_id.self_of_nhds.2.1.trans (by linarith)),
       hrun_p.track.floor.trans_eq (by ring),
       (by
         have := hrun_p.track.ceiling
         linarith [htStar_p_pos] : p.1 - tStar p ≤ fast hi),
       fun τ hτ => hrun_p.track.bounded ⟨by linarith [hτ.1, htStar_p_pos], by linarith [hτ.2]⟩,
       fun τ hτ => by
         have hd := (hrun_p.track.equation (tStar p + τ)
           ⟨by linarith [hτ.1, htStar_p_pos], by linarith [hτ.2]⟩).comp τ
           ((hasDerivAt_id' τ).const_add (tStar p))
         exact hd.congr_deriv (by
           have heq_t : p.1 - (tStar p + τ) = p.1 - tStar p - τ := by ring
           change (p.1 - (tStar p + τ) - fast (after (p, tStar p + τ))) /
               (eps * (slow (after (p, tStar p + τ)) - p.2)) * 1 =
             (p.1 - tStar p - τ - fast (after (p, tStar p + τ))) /
               (eps * (slow (after (p, tStar p + τ)) - p.2))
           rw [mul_one, heq_t])⟩
    have hd := hshift_tr.decays rightPart.box heps hbias_small.le ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
    have h0 : |gap fast (p.1 - tStar p) (fun τ => after (p, tStar p + τ)) 0| ≤ gapMargin small large / 2 := by
      rw [gap, add_zero, sub_zero, hp1_id.self_of_nhds.2.2.1, hfxStar]
      have hts_ρ : tStar p ≤ ρ₀ / 8 := htStar_p_le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h1 : |height - ρ₀ / 4 - (entry - tStar p)| ≤ ρ₀ / 2 := by
        rw [abs_le]
        constructor <;> linarith [(abs_lt.mp he_abs).1, (abs_lt.mp he_abs).2, hre_ρ, htStar_p_pos, hts_ρ]
      exact h1.trans (by linarith [hρ₀_gm])
    have hexp : Real.exp (-(dcy / eps * (t - tStar p))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (div_pos hdcy heps).le (sub_nonneg.mpr ht.1)))
    have heps_t : eps / dcy ≤ gapMargin small large / 2 := by rw [div_le_iff₀ hdcy]; linarith
    have heq_g : gap fast (p.1 - tStar p) (fun τ => after (p, tStar p + τ)) (t - tStar p) =
        fast (after (p, t)) - (p.1 - t) := by
      unfold gap; dsimp only
      rw [show tStar p + (t - tStar p) = t by ring, show p.1 - tStar p - (t - tStar p) = p.1 - t by ring]
    rw [heq_g] at hd
    calc |fast (after (p, t)) - (p.1 - t)|
        ≤ |gap fast (p.1 - tStar p) (fun τ => after (p, tStar p + τ)) 0| *
            Real.exp (-(dcy / eps * (t - tStar p))) + eps / dcy := hd
      _ ≤ (gapMargin small large / 2) * 1 + gapMargin small large / 2 :=
          add_le_add (mul_le_mul h0 hexp (Real.exp_pos _).le (half_pos hgm).le) heps_t
      _ = gapMargin small large := by ring
  -- Bounds on `tStar` and `L`
  let L : Plane → ℝ := fun q => q.1 - tStar q - y₁
  have hL_sm : SmoothAt L p := ((SmoothAt.of_contDiff contDiff_fst).sub htStar_sm).sub (SmoothAt.const y₁ p)
  have hL_p_lo : 3 / 4 * ρ₀ ≤ L p := by
    have hts_ρ : tStar p ≤ ρ₀ / 8 := htStar_p_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    unfold L y₁; linarith [(abs_lt.mp he_abs).1, hre_ρ, hts_ρ]
  have hL_p_hi : L p ≤ 2 * ρ₀ := by
    unfold L y₁; linarith [(abs_lt.mp he_abs).2, hre_ρ, htStar_p_pos]
  have hL_p_pos : 0 < L p := lt_of_lt_of_le (by positivity) hL_p_lo
  have htStar_deriv_bd (vs : List Plane) (hvs : vs.length ≤ 3) :
      |dirDeriv vs tStar p| ≤ B_t * prodNorm vs := by
    have hbd := (hsolve₁_bd (eps, p) (hnear_norm.self_of_nhds.trans hre_r1)).2.2 vs hvs |>.1
    have hfst_bd : |dirDeriv vs (Prod.fst : Plane → ℝ) p| ≤ (height + r_e + 1) * prodNorm vs := by
      by_cases hne : vs = []
      · subst hne; simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one]
        have : |entry| ≤ height + r_e := by
          rw [abs_le]; constructor <;> linarith [(abs_lt.mp he_abs).1, (abs_lt.mp he_abs).2, shape.positive]
        linarith
      · exact (dirDeriv_fst_bound p vs hne).trans
          (le_mul_of_one_le_left (prodNorm_nonneg vs) (by linarith [shape.positive, hre]))
    rw [show tStar = fun q => q.1 - (solve₁ (eps, q)).1 from rfl,
      dirDeriv_sub (SmoothAt.of_contDiff contDiff_fst) hs1_sm1]
    calc |dirDeriv vs (Prod.fst : Plane → ℝ) p - dirDeriv vs (fun q => (solve₁ (eps, q)).1) p|
        ≤ (height + r_e + 1) * prodNorm vs + C₁ * prodNorm vs := (abs_sub ..).trans (add_le_add hfst_bd hbd)
      _ = (height + r_e + 1 + C₁) * prodNorm vs := by ring
      _ ≤ B_t * prodNorm vs := mul_le_mul_of_nonneg_right (by unfold B_t; linarith [hlen_pos]) (prodNorm_nonneg vs)
  have hL_deriv_bd (vs : List Plane) (hvs : vs.length ≤ 3) :
      |dirDeriv vs L p| ≤ B_L * prodNorm vs := by
    by_cases hne : vs = []
    · subst hne; simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, abs_of_pos hL_p_pos]
      unfold B_L; linarith [hL_p_hi, hBt_nn]
    · have hrew : L = fun q => (q.1 - tStar q) - y₁ := rfl
      rw [hrew, dirDeriv_sub ((SmoothAt.of_contDiff contDiff_fst).sub htStar_sm) (SmoothAt.const y₁ p),
        dirDeriv_const y₁ p hne, sub_zero,
        dirDeriv_sub (SmoothAt.of_contDiff contDiff_fst) htStar_sm]
      have hfst1 : |dirDeriv vs (Prod.fst : Plane → ℝ) p| ≤ 1 * prodNorm vs := by
        simpa only [one_mul] using dirDeriv_fst_bound p vs hne
      calc |dirDeriv vs (Prod.fst : Plane → ℝ) p - dirDeriv vs tStar p|
          ≤ 1 * prodNorm vs + B_t * prodNorm vs := (abs_sub ..).trans (add_le_add hfst1 (htStar_deriv_bd vs hvs))
        _ = (1 + B_t) * prodNorm vs := by ring
        _ ≤ B_L * prodNorm vs := mul_le_mul_of_nonneg_right (by unfold B_L; linarith [hρ₀]) (prodNorm_nonneg vs)
  -- === PIECE 2 ===
  let τFun : Plane → ℝ → ℝ := fun q s => tStar q + s * L q
  let Z : Plane × ℝ → ℝ := fun qs => after (qs.1, τFun qs.1 qs.2)
  let piece2Cost : Plane → ℝ := fun q => L q * ∫ s in (0 : ℝ)..1, invF (q, Z (q, s))
  have hp2_pack := piece2_higher (fast := fast) (slow := slow) (after := after) (tStar := tStar) (L := L)
    (p := p) (lo := lo) (hi := hi) (small := small) (large := large) (eps := eps)
    (xStar := xStar) (len := len) (y₁ := y₁) (ρ₀ := ρ₀) (r_e := r_e) (height := height)
    (M_v2 := M_v2) (M_inv := M_inv) (B_t := B_t) (B_L := B_L)
    heps hρ₀ hdcy hMv2_nn hMi_nn hBt_nn hBL_nn shape.smooth control.smooth rightPart.box
    ⟨by linarith [hentry.1, hre, show r = r_e / 2 from rfl], by linarith [hentry.2, hre, show r = r_e / 2 from rfl]⟩
    hbias_small.le hrun_p.track hafter_sm (hpaths_run.mono fun _ h => h.track)
    htStar_sm hL_sm (fun _ => rfl) htStar_p_pos hL_p_lo hL_p_pos
    (by
      have h1 : height + rightPart.radius - len + rightPart.radius < fast cut := rightPart.window.late
      filter_upwards [hp1_id, hnear_dom, hnear_seg] with q hq hdom hseg
      have hts_ρ : tStar q ≤ ρ₀ / 8 :=
        ((le_abs_self _).trans (htStar_bd q hseg (hdom.2.le.trans ((min_le_right ..).trans (min_le_right ..))))).trans
          (htss.trans ((min_le_left _ _).trans (min_le_left _ _)))
      exact ⟨hq.1, by unfold L y₁; linarith [(abs_lt.mp hdom.1).1, hre_ρ, hts_ρ],
        by unfold L y₁; linarith [h1, hq.1, (abs_lt.mp hdom.1).2, hre_rad, hfc_lt_y₁]⟩)
    hgap_after (hp1_id.mono fun _ h => h.2.2.1) htStar_deriv_bd hL_deriv_bd hvelR_sm hMv2 hinv_sm hMi
  have hZ1_bd : ∀ vs : List Plane, 1 ≤ vs.length → vs.length ≤ 3 →
      |dirDeriv vs (fun q => Z (q, 1)) p| ≤ Y_Z1 * prodNorm vs := hp2_pack.1
  have hp2_sm : SmoothAt piece2Cost p := hp2_pack.2.1
  have hp2_bd : ∀ vs : List Plane, vs.length ≤ 3 → |dirDeriv vs piece2Cost p| ≤ C_p2 * prodNorm vs := hp2_pack.2.2
  -- === PIECE 3 (`entry`-FREE!) ===
  let X_low : Plane × ℝ → ℝ := fun qu => after (qu.1, (qu.1.1 - y₁) + qu.2)
  let u_hit : Plane → ℝ := fun q => rawStop q - (q.1 - y₁)
  have huh_sm : SmoothAt u_hit p := hstop_sm.sub ((SmoothAt.of_contDiff contDiff_fst).sub (SmoothAt.const y₁ p))
  have hshift_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) : (p.1 - y₁) + u ∈ Icc (tStar p) len := by
    have h1 : height + rightPart.radius - len + rightPart.radius < fast cut := rightPart.window.late
    exact ⟨by linarith [hu.1, hL_p_pos, show L p = p.1 - tStar p - y₁ from rfl],
      by
        have hum : u_max = y₁ - fast cut + rightPart.radius := rfl
        linarith [hu.2, hum, (abs_lt.mp he_abs).2, hre_rad]⟩
  have hX_sm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) : SmoothAt X_low (p, u) := by
    have ht_cc : (p.1 - y₁) + u ∈ Icc 0 len := ⟨htStar_p_pos.le.trans (hshift_mem u hu).1, (hshift_mem u hu).2⟩
    exact (hafter_sm _ ht_cc).comp (f := fun qu : Plane × ℝ => (qu.1, (qu.1.1 - y₁) + qu.2))
      ((SmoothAt.of_contDiff contDiff_fst).prodMk
        ((((SmoothAt.of_contDiff contDiff_fst).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)).sub
          (SmoothAt.const y₁ _)).add (SmoothAt.of_contDiff contDiff_snd)))
  have hX_init_eq : (fun q => X_low (q, 0)) = fun q => Z (q, 1) := by
    funext q; simp only [X_low, Z, τFun, one_mul, L, add_zero]; congr 2; ring
  have hX_init_bd (vs : List Plane) (h1 : 1 ≤ vs.length) (h2 : vs.length ≤ 3) :
      |dirDeriv vs (fun q => X_low (q, 0)) p| ≤ Y_Z1 * prodNorm vs := by
    rw [hX_init_eq]; exact hZ1_bd vs h1 h2
  have hgap_X (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) :
      |fast (X_low (p, u)) - (y₁ - u)| ≤ gapMargin small large := by
    have h := hgap_after ((p.1 - y₁) + u) (hshift_mem u hu)
    simpa only [show p.1 - ((p.1 - y₁) + u) = y₁ - u by ring, X_low] using h
  have hX_ode (u : ℝ) (hu : u ∈ Icc (0 : ℝ) u_max) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun τ => X_low (q, τ)) (H₁ ((q, u), X_low (q, u)) / eps) u := by
    have h1 : height + rightPart.radius - len + rightPart.radius < fast cut := rightPart.window.late
    filter_upwards [hp1_id, hnear_dom, hpaths_run] with q _ hdom hrun
    have ht_in : (q.1 - y₁) + u ∈ Icc 0 len :=
      ⟨by linarith [hu.1, (abs_lt.mp hdom.1).1, hre_ρ, hfp_lt_y₁, show y₁ = height - ρ₀ from rfl],
       by
         have hum : u_max = y₁ - fast cut + rightPart.radius := rfl
         linarith [h1, hu.2, hum, (abs_lt.mp hdom.1).2, hre_rad]⟩
    have hd := (hrun.track.equation _ ht_in).comp u ((hasDerivAt_id' u).const_add (q.1 - y₁))
    refine hd.congr_deriv ?_
    simp only [H₁, middleNormVel, velocity, X_low, mul_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hode3_nhds (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) u_max) :
      ∀ᶠ q in 𝓝 p, ∀ᶠ τ in 𝓝 u, HasDerivAt (fun s => X_low (q, s)) (H₁ ((q, τ), X_low (q, τ)) / eps) τ := by
    have h1 : height + rightPart.radius - len + rightPart.radius < fast cut := rightPart.window.late
    filter_upwards [hnear_dom, hpaths_run] with q hdom hrun
    filter_upwards [isOpen_Ioo.mem_nhds hu] with τ hτ
    have ht_in : (q.1 - y₁) + τ ∈ Icc 0 len :=
      ⟨by linarith [hτ.1, (abs_lt.mp hdom.1).1, hre_ρ, hfp_lt_y₁, show y₁ = height - ρ₀ from rfl],
       by
         have hum : u_max = y₁ - fast cut + rightPart.radius := rfl
         linarith [h1, hτ.2, hum, (abs_lt.mp hdom.1).2, hre_rad]⟩
    have hd := (hrun.track.equation _ ht_in).comp τ ((hasDerivAt_id' τ).const_add (q.1 - y₁))
    refine hd.congr_deriv ?_
    simp only [H₁, middleNormVel, velocity, X_low, mul_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hu_hit_in : u_hit p ∈ Ioo del₃ u_max := by
    have hd := hdat_est bias hbias_small.le entry port cut len (paths p) (rawStop p) hrun_p
    have hslope_diff : |refSlope fast slow bias cut - refSlope fast slow 0 cut| ≤
        scale * eps / deriv fast cut := by
      have hd_c := rightPart.box.rises cut hcut_Icc
      have heq_r : refSlope fast slow bias cut - refSlope fast slow 0 cut = -bias / deriv fast cut := by
        unfold refSlope; ring
      rw [heq_r, abs_div, abs_neg, abs_of_pos hd_c]
      exact div_le_div_of_nonneg_right (abs_le.mpr hbias) hd_c.le
    have hgap_u : |u_hit p - (y₁ - fast cut)| < min del₃ rightPart.radius := by
      have heq_d : u_hit p - (y₁ - fast cut) = eps * datum fast eps entry cut (rawStop p) := by
        unfold u_hit datum; have := heps.ne'; field_simp; ring
      have h1 : |datum fast eps entry cut (rawStop p) - refSlope fast slow 0 cut| ≤
          (errorSize small large + scale / deriv fast cut) * eps := by
        have htri := (abs_sub_le (datum fast eps entry cut (rawStop p)) (refSlope fast slow bias cut)
          (refSlope fast slow 0 cut)).trans (add_le_add hd hslope_diff)
        have hmul : errorSize small large * eps + scale * eps / deriv fast cut =
            (errorSize small large + scale / deriv fast cut) * eps := by ring
        linarith only [htri, hmul]
      have h2 : |datum fast eps entry cut (rawStop p)| ≤
          (errorSize small large + scale / deriv fast cut) * eps + |refSlope fast slow 0 cut| := by
        have := abs_add_le (datum fast eps entry cut (rawStop p) - refSlope fast slow 0 cut) (refSlope fast slow 0 cut)
        rw [sub_add_cancel] at this; linarith only [this, h1]
      rw [heq_d, abs_mul, abs_of_pos heps]
      have h3 := mul_le_mul_of_nonneg_left h2 heps.le
      have h4 : eps * ((errorSize small large + scale / deriv fast cut) * eps) ≤
          (errorSize small large + scale / deriv fast cut) * eps := by
        have hpos_e : 0 ≤ (errorSize small large + scale / deriv fast cut) * eps := by
          have := rightPart.box.error_pos; have := rightPart.box.rises cut hcut_Icc; positivity
        exact mul_le_of_le_one_left hpos_e he1
      have h5 : eps * |refSlope fast slow 0 cut| = |refSlope fast slow 0 cut| * eps := mul_comm _ _
      linarith only [h3, h4, h5, hdat_sm]
    have hum : u_max = y₁ - fast cut + rightPart.radius := rfl
    have hdel3_eq : del₃ = (y₁ - fast cut) / 2 := rfl
    constructor
    · linarith only [(abs_lt.mp hgap_u).1, min_le_left del₃ rightPart.radius, hdel3_eq, hdel₃]
    · linarith only [(abs_lt.mp hgap_u).2, min_le_right del₃ rightPart.radius, hum]
  have huh_oo : u_hit p ∈ Ioo (0 : ℝ) u_max := ⟨hdel₃.trans hu_hit_in.1, hu_hit_in.2⟩
  have huh_cc : u_hit p ∈ Icc (0 : ℝ) u_max := Ioo_subset_Icc_self huh_oo
  have heq_cut3 : ∀ᶠ q in 𝓝 p, X_low (q, u_hit q) = cut :=
    hpaths_run.mono fun q hq => by
      change after (q, (q.1 - y₁) + (rawStop q - (q.1 - y₁))) = cut
      rw [add_sub_cancel]; exact hq.hit
  have hFy_uh : moves small large ≤ |evalPartial X_low [] 1 p (u_hit p)| := by
    have heq_s : p.1 - y₁ + u_hit p = rawStop p := by unfold u_hit; ring
    have hd_raw := hrun_p.track.equation (rawStop p) ⟨hdel.le.trans hrun_p.inside.1.le, hrun_p.inside.2.le⟩
    have hd := (heq_s.symm ▸ hd_raw).comp (u_hit p) ((hasDerivAt_id' (u_hit p)).const_add (p.1 - y₁))
    have hvel := hneg bias hbias_small.le entry len (paths p) hrun_p.track (rawStop p)
      (Ioo_subset_Icc_self hrun_p.inside)
    have hdeq : evalPartial X_low [] 1 p (u_hit p) = velocity fast slow eps bias entry (rawStop p) (paths p (rawStop p)) := by
      simp only [evalPartial, dirDeriv, iteratedDeriv_one]
      have hd' : HasDerivAt (fun τ => X_low (p, τ)) (velocity fast slow eps bias entry (rawStop p) (paths p (rawStop p))) (u_hit p) :=
        hd.congr_deriv (by simp [u_hit, paths, p, mul_one])
      exact hd'.deriv
    rw [hdeq, abs_of_neg (hvel.trans_lt (neg_lt_zero.mpr hmu))]
    exact le_neg.mp hvel
  have hp_en_mem : p.1 ∈ Icc (height - r_e) (height + r_e) :=
    ⟨by linarith [hentry.1, hre, show r = r_e / 2 from rfl], by linarith [hentry.2, hre, show r = r_e / 2 from rfl]⟩
  have hp3_ode_pack := piece3_ode_higher (fast := fast) (slow := slow) (after := after) (X_low := X_low)
    (u_hit := u_hit) (p := p) (lo := lo) (hi := hi) (small := small) (large := large) (eps := eps)
    (height := height) (r_e := r_e) (dcy := dcy) (u_max := u_max) (del₃ := del₃) (len := len) (y₁ := y₁) (cut := cut)
    (M_H3 := M_H3) (Y_Z1 := Y_Z1) (M_r3 := M_r3) (Y₃ := Y₃) (Y_d3 := Y_d3) (A_u3 := A_u3)
    (C_uh_raw := C_uh_raw) (C_uh := C_uh) (c_raw := c_raw) (c_fin := c_fin)
    (C_damp_pre := C_damp_pre) (C_damp_exp := C_damp_exp) (N_uh := N_uh) (N_damp := N_damp)
    heps he1 hdcy rfl hmu hMH3_nn hYZ1_nn hMr3_nn hY₃_nn hYd3_nn hAu3_nn hCuhr_nn hc_raw
    hCdp_nn rfl rfl rfl rfl rfl rfl rfl rfl (le_max_left C_uh_raw (max u_max 1)) rfl (by show 3 + _ ≤ 4 + _; omega) rfl
    shape.smooth control.smooth rightPart.box hp_en_mem hbias_small.le
    (fun _ _ => rfl) (fun u hu => ⟨htStar_p_pos.le.trans (hshift_mem u hu).1, (hshift_mem u hu).2⟩)
    hrun_p.track hgap_X hX_sm hX_init_bd hX_ode hode3_nhds hH₁_sm hMH3
    humax_pos hu_hit_in hdel₃ huh_sm heq_cut3 hFy_uh
  have hX_all := hp3_ode_pack.1
  have hX_damp := hp3_ode_pack.2.1
  have hX_ep_cc := hp3_ode_pack.2.2.1
  have huh_gen := hp3_ode_pack.2.2.2.1
  have huh_damp_pre := hp3_ode_pack.2.2.2.2.1
  have huh_damp := hp3_ode_pack.2.2.2.2.2
  -- Piece 3 cost: general polynomial bound via `moving_inv_speed_bound`
  let piece3Cost : Plane → ℝ := fun q => ∫ u in (0 : ℝ)..u_hit q, invF (q, X_low (q, u))
  have hp_en_mem : p.1 ∈ Icc (height - r_e) (height + r_e) :=
    ⟨by linarith [hentry.1, hre, show r = r_e / 2 from rfl], by linarith [hentry.2, hre, show r = r_e / 2 from rfl]⟩
  have hu_s_mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : u_hit p * s ∈ Icc (0 : ℝ) u_max :=
    ⟨mul_nonneg huh_cc.1 hs.1, by
      have : u_hit p * s ≤ u_hit p * 1 := mul_le_mul_of_nonneg_left hs.2 huh_cc.1; linarith [huh_cc.2]⟩
  have hmemK_s (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (p, X_low (p, u_hit p * s)) ∈ K_inv := by
    have ht_cc : (p.1 - y₁) + u_hit p * s ∈ Icc 0 len :=
      ⟨htStar_p_pos.le.trans (hshift_mem _ (hu_s_mem s hs)).1, (hshift_mem _ (hu_s_mem s hs)).2⟩
    exact ⟨⟨hp_en_mem, abs_le.mp hbias_small.le⟩, hrun_p.track.bounded ht_cc⟩
  have hB_h_p3 : |u_hit p| ≤ C_uh / eps ^ N_uh := by
    rw [abs_of_pos huh_oo.1]
    have hu_le : u_max ≤ C_uh := (le_max_left u_max 1).trans (le_max_right C_uh_raw _)
    have hpow_le : eps ^ N_uh ≤ 1 := pow_le_one₀ heps.le he1
    exact huh_oo.2.le.trans (hu_le.trans ((le_div_iff₀ (pow_pos heps N_uh)).mpr
      (mul_le_of_le_one_right (by linarith [hCuh_pos]) hpow_le)))
  have hinv_s_p3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      SmoothAt (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) (p, X_low (p, u_hit p * s)) :=
    hinv_sm _ (hmemK_s s hs)
  have hinv_bd_p3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (α : List Plane) (β : ℕ) (hαβ : α.length + β ≤ 3) :
      |evalPartial (fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹) α β p (X_low (p, u_hit p * s))| ≤
      M_inv * prodNorm α := by
    have hmemK := hmemK_s s hs
    have heq_ep := evalPartial_eq_dirDeriv (F := fun qw : Plane × ℝ => (slow qw.2 - qw.1.2)⁻¹)
      (p := p) (z := X_low (p, u_hit p * s)) (α := α) (β := β) (hinv_sm _ hmemK)
    rw [heq_ep, ← prodNorm_lift_zero α β]
    exact hMi _ hmemK _ (by simp only [List.length_append, List.length_map, List.length_replicate]; exact hαβ)
  have hp3_res := moving_inv_speed_bound (speed := slow) (u := X_low) (h := u_hit) (p := p) (K := 3)
    (B_h := C_uh / eps ^ N_uh) (B_u := A_u3 / eps ^ 3) (M_inv := M_inv)
    (div_nonneg hCuh_pos.le (pow_pos heps N_uh).le) (div_nonneg hAu3_nn (pow_pos heps 3).le) hMi_nn
    huh_sm hB_h_p3 huh_gen (fun s hs => hX_sm _ (hu_s_mem s hs))
    (fun s hs α β ha hb => hX_ep_cc _ (hu_s_mem s hs) α β ha hb)
    hinv_s_p3 hinv_bd_p3
  -- Total time decomposition `eps * time = piece1Cost + piece2Cost + piece3Cost`
  have htotal_eq : (fun q => eps * time slow eps q.2 (rawStop q) (paths q)) =ᶠ[𝓝 p]
      fun q => piece1Cost q + piece2Cost q + piece3Cost q := by
    have huh_pos_ev : ∀ᶠ q in 𝓝 p, 0 < u_hit q :=
      huh_sm.self.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds huh_oo.1)
    filter_upwards [hp1_id, hnear_dom, hnear_seg, hpaths_run, huh_pos_ev] with q hq1 hdom hseg hrun huhq
    have hcont_i : ContinuousOn (fun t => (slow (after (q, t)) - q.2)⁻¹) (Icc 0 len) := by
      have hb_q : |q.2| ≤ small := hdom.2.le.trans (min_le_left ..)
      have := control.smooth.continuous
      exact ContinuousOn.inv₀ ((this.comp_continuousOn hrun.track.continuous).sub continuousOn_const)
        (fun t ht => (rightPart.box.speed_pos hb_q (hrun.track.bounded ht)).ne')
    have ht1 : tStar q ∈ Icc 0 len := ⟨hq1.1.le, hq1.2.1.trans (by linarith)⟩
    have ht2 : q.1 - y₁ ∈ Icc 0 len := by
      have h1 : height + rightPart.radius - len + rightPart.radius < fast cut := rightPart.window.late
      exact ⟨by unfold y₁; linarith [(abs_lt.mp hdom.1).1, hre_ρ, hfp_lt_y₁],
        by unfold y₁; linarith [(abs_lt.mp hdom.1).2, hre_rad, hfc_lt_y₁]⟩
    have ht3 : rawStop q ∈ Icc 0 len := ⟨hdel.le.trans hrun.inside.1.le, hrun.inside.2.le⟩
    have hi12 : IntervalIntegrable (fun t => (slow (after (q, t)) - q.2)⁻¹) volume 0 (tStar q) :=
      (hcont_i.mono (Icc_subset_Icc_right ht1.2)).intervalIntegrable_of_Icc ht1.1
    have hts_le_qy : tStar q ≤ q.1 - y₁ := by
      have hts_ρ : tStar q ≤ ρ₀ / 8 :=
        ((le_abs_self _).trans (htStar_bd q hseg (hdom.2.le.trans ((min_le_right ..).trans (min_le_right ..))))).trans
          (htss.trans ((min_le_left _ _).trans (min_le_left _ _)))
      unfold y₁; linarith [(abs_lt.mp hdom.1).1, hre_ρ, hts_ρ]
    have hqy_le_s : q.1 - y₁ ≤ rawStop q := by unfold u_hit at huhq; linarith
    have hi23 : IntervalIntegrable (fun t => (slow (after (q, t)) - q.2)⁻¹) volume (tStar q) (q.1 - y₁) :=
      (hcont_i.mono (Icc_subset_Icc ht1.1 ht2.2)).intervalIntegrable_of_Icc hts_le_qy
    have hi34 : IntervalIntegrable (fun t => (slow (after (q, t)) - q.2)⁻¹) volume (q.1 - y₁) (rawStop q) :=
      (hcont_i.mono (Icc_subset_Icc ht2.1 ht3.2)).intervalIntegrable_of_Icc hqy_le_s
    have hsplit : (∫ t in (0 : ℝ)..rawStop q, (slow (after (q, t)) - q.2)⁻¹) =
        (∫ t in (0 : ℝ)..tStar q, (slow (after (q, t)) - q.2)⁻¹) +
        (∫ t in tStar q..(q.1 - y₁), (slow (after (q, t)) - q.2)⁻¹) +
        (∫ t in (q.1 - y₁)..rawStop q, (slow (after (q, t)) - q.2)⁻¹) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi12 hi23,
        intervalIntegral.integral_add_adjacent_intervals (hi12.trans hi23) hi34]
    have hrew_l : eps * time slow eps q.2 (rawStop q) (paths q) =
        ∫ t in (0 : ℝ)..rawStop q, (slow (after (q, t)) - q.2)⁻¹ := by
      unfold time; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ heps.ne', one_mul]
    have hp2_eq : (∫ t in tStar q..(q.1 - y₁), (slow (after (q, t)) - q.2)⁻¹) = piece2Cost q := by
      have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (f := fun t => (slow (after (q, t)) - q.2)⁻¹) (L q) (tStar q)
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at this
      have hend : L q + tStar q = q.1 - y₁ := by unfold L; ring
      rw [hend] at this
      rw [← this]
      unfold piece2Cost invF Z τFun
      congr 1; exact intervalIntegral.integral_congr fun s _ => by rw [show L q * s = s * L q by ring, add_comm]
    have hp3_eq : (∫ t in (q.1 - y₁)..rawStop q, (slow (after (q, t)) - q.2)⁻¹) = piece3Cost q := by
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u_hit q)
        (fun t => (slow (after (q, t)) - q.2)⁻¹) (q.1 - y₁)
      rw [add_zero, show q.1 - y₁ + u_hit q = rawStop q by unfold u_hit; ring] at this
      exact this.symm
    rw [hrew_l, hsplit, hq1.2.2.2, hp2_eq, hp3_eq]
  -- Pure `entry`-derivative bound on `piece3Cost = piece3Fixed + piece3Delta`
  let piece3Fixed : Plane → ℝ := fun q => ∫ u in (0 : ℝ)..u_hit p, (slow (X_low (q, u)) - q.2)⁻¹
  let piece3Delta : Plane → ℝ := fun q => ∫ u in u_hit p..u_hit q, (slow (X_low (q, u)) - q.2)⁻¹
  have hp3_fix_pack := piece3_fixed_pure (slow := slow) (X_low := X_low) (u_hit := u_hit) (p := p)
    (lo := lo) (hi := hi) (small := small) (eps := eps) (height := height)
    (r_e := r_e) (dcy := dcy) (u_max := u_max) (len := len) (y₁ := y₁) (M_inv := M_inv)
    (Y₃ := Y₃) (Y_d3 := Y_d3) (C_p3_fix := C_p3_fix)
    heps he1 hdcy hMi_nn hY₃_nn hYd3_nn rfl control.smooth
    (fun _ hb _ hx => rightPart.box.speed_pos hb hx)
    hp_en_mem hbias_small.le
    (fun t ht => by simpa only [X_low, add_sub_cancel] using hrun_p.track.bounded ht)
    (fun u hu => ⟨htStar_p_pos.le.trans (hshift_mem u hu).1, (hshift_mem u hu).2⟩)
    huh_cc huh_sm hX_sm hinv_sm hMi hX_all hX_damp
  have hp3d_pure := piece3_delta_pure (slow := slow) (X_low := X_low) (u_hit := u_hit) (p := p)
    (lo := lo) (hi := hi) (small := small) (eps := eps) (height := height)
    (r_e := r_e) (u_max := u_max) (len := len) (y₁ := y₁) (M_inv := M_inv)
    (A_u3 := A_u3) (C_uh := C_uh) (C_damp_exp := C_damp_exp) (c_fin := c_fin)
    (Y_u3_c := Y_u3_c) (C_delta_pre := C_delta_pre) (C_delta := C_delta) (N_uh := N_uh) (N_delta := N_delta)
    heps he1 hc_fin hMi_nn hAu3_nn hCuh_pos (by unfold C_damp_exp; positivity)
    rfl rfl rfl rfl hp_en_mem hbias_small.le
    (fun t ht => by simpa only [X_low, add_sub_cancel] using hrun_p.track.bounded ht)
    (fun u hu => ⟨htStar_p_pos.le.trans (hshift_mem u hu).1, (hshift_mem u hu).2⟩)
    huh_cc huh_sm hp3_fix_pack.2.1 hX_sm hinv_sm hMi hX_ep_cc huh_gen huh_damp
  have hCp2_nn : 0 ≤ C_p2 := by
    unfold C_p2 B_I2; have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity
  obtain ⟨hdatum_sm, hcost_sm, hpure_res, hgen_res, hdamp_res⟩ :=
    right_higher_assemble (fast := fast) (slow := slow)
      (piece1Cost := piece1Cost) (piece2Cost := piece2Cost) (piece3Cost := piece3Cost)
      (piece3Fixed := piece3Fixed) (piece3Delta := piece3Delta) (u_hit := u_hit) (rawStop := rawStop)
      (paths := paths) (p := p) (eps := eps) (cut := cut) (y₁ := y₁) (M_inv := M_inv)
      (A_u3 := A_u3) (C_uh := C_uh) (C₁ := C₁) (C_p2 := C_p2) (C_p3_fix := C_p3_fix) (C_delta := C_delta)
      (Y_u3_c := Y_u3_c) (C_cost3 := C_cost3) (C_damp_pre := C_damp_pre) (C_damp_exp := C_damp_exp)
      (c_raw := c_raw) (c_fin := c_fin) (B_t := B_t) (C_all := C_all)
      (N_uh := N_uh) (N_cost3 := N_cost3) (N_damp := N_damp) (N_all := N_all)
      heps he1 hc_raw rfl hC₁ hCp2_nn hMi_nn hAu3_nn hCuh_pos hBt_nn hCdp_nn hC_pos
      rfl rfl rfl rfl rfl
      ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
      ((le_max_left ..).trans (le_max_right ..))
      (le_max_left N_cost3 (N_uh + 1)) (le_max_right N_cost3 (N_uh + 1))
      (by funext q; unfold u_hit; ring)
      hs1_sm2 hp2_sm hp3_res.1 hp3_fix_pack.1 hp3_fix_pack.2.1 huh_sm
      htotal_eq hp3_fix_pack.2.2.1
      (fun vs hvs => ((hsolve₁_bd (eps, p) (hnear_norm.self_of_nhds.trans hre_r1)).2.2 vs hvs).2)
      hp2_bd hp3_res.2 hp3_fix_pack.2.2.2 hp3d_pure huh_gen huh_damp_pre huh_damp
  exact ⟨paths, rawStop, hpaths_run, hstop_sm, hdatum_sm, hcost_sm, hpure_res, hgen_res, hdamp_res⟩

/-! ### Composition of `right_higher` with an entry `Jump.Channel` -/

theorem partialXY_eq_swap_head {f : Plane → ℝ} {p : Plane} {i j : ℕ} (hf : SmoothAt f p) (hi : 1 ≤ i) :
    partialXY i j f p = dirDeriv (partialList (i - 1) j) (dirDeriv [(1, 0)] f) p := by
  have hmove : ∀ (as bs : List Plane) (a pt : Plane), SmoothAt f pt →
      dirDeriv (as ++ a :: bs) f pt = dirDeriv (a :: (as ++ bs)) f pt := by
    intro as; induction as with
    | nil => intro _ _ _ _; rfl
    | cons x as iha =>
      intro bs a pt hpt
      have hev : dirDeriv (as ++ a :: bs) f =ᶠ[𝓝 pt] dirDeriv (a :: (as ++ bs)) f :=
        hpt.eventually.mono fun pt' hpt' => iha bs a pt' hpt'
      change fderiv ℝ (dirDeriv (as ++ a :: bs) f) pt x = _
      rw [hev.fderiv_eq]
      exact (dirDeriv_swap_head a x (as ++ bs) hpt).symm
  have hsplit : partialList i j = (1, 0) :: partialList (i - 1) j := by
    unfold partialList
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp [List.replicate_succ]
  rw [partialXY, hsplit]
  have heq : dirDeriv ((1, 0) :: partialList (i - 1) j) f p =
      dirDeriv (partialList (i - 1) j ++ [(1, 0)]) f p := by
    simpa only [List.append_nil] using (hmove (partialList (i - 1) j) [] (1, 0) p hf).symm
  rw [heq, dirDeriv_append]

private theorem dirDeriv_fst_comp_single {f : Plane → ℝ} {g : Plane → ℝ} {p : Plane}
    (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p) :
    dirDeriv [(1, 0)] (fun q => f (g q, q.2)) =ᶠ[𝓝 p]
      fun q => partialXY 1 0 f (g q, q.2) * dirDeriv [(1, 0)] g q := by
  have hpair : ContinuousAt (fun q : Plane => (g q, q.2)) p := hg.self.continuousAt.prodMk continuousAt_snd
  filter_upwards [hpair.tendsto.eventually hf.eventually, hg.eventually] with q hfq hgq
  change fderiv ℝ (fun x => f (g x, x.2)) q (1, 0) =
    fderiv ℝ f (g q, q.2) (1, 0) * fderiv ℝ g q (1, 0)
  have hfd_g := (hgq.self.differentiableAt (by simp)).hasFDerivAt
  have hfd_f := (hfq.self.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hfd_f.comp q (hfd_g.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)))
  have hval := congrArg (fun L => L (1, 0)) hcomp.fderiv
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd'] at hval
  rw [hval]
  have hsc : (fderiv ℝ g q (1, 0), (0 : ℝ)) = fderiv ℝ g q (1, 0) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hsc, map_smul, smul_eq_mul, mul_comm]

theorem dirDeriv_fst_slice_eq {f : Plane → ℝ} {p : Plane} {r : ℕ} (hf : SmoothAt f p) :
    dirDeriv (partialList r 0) f p = dirDeriv (List.replicate r (1 : ℝ)) (fun e => f (e, p.2)) p.1 := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    have hct : ContinuousAt (fun e : ℝ => (e, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
    have hn : dirDeriv (List.replicate r (1 : ℝ)) (fun e => f (e, p.2)) =ᶠ[𝓝 p.1]
        fun e => dirDeriv (partialList r 0) f (e, p.2) :=
      (hct.tendsto.eventually hf.eventually).mono fun e he => (ih he).symm
    have hsm_r : SmoothAt (dirDeriv (partialList r 0) f) p := dirDeriv_smooth hf
    have h1 := fderiv_fst_eq (v := 1) hsm_r.self
    rw [partialList, List.replicate_succ, List.cons_append, List.replicate_succ]
    change fderiv ℝ (dirDeriv (partialList r 0) f) p (1, 0) =
      fderiv ℝ (dirDeriv (List.replicate r (1 : ℝ)) (fun e => f (e, p.2))) p.1 1
    rw [hn.fderiv_eq]; exact h1.symm

theorem dirDeriv_fst_comp_pure {f g : Plane → ℝ} {p : Plane} {M Y : ℝ}
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p)
    (hbf : ∀ k, 1 ≤ k → k ≤ 3 → |partialXY k 0 f (g p, p.2)| ≤ M)
    (hbg : ∀ us : List Plane, 1 ≤ us.length → us.length ≤ 3 → |dirDeriv us g p| ≤ Y * prodNorm us)
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    |partialXY i 0 (fun q => f (g q, q.2)) p| ≤
      (1 + (lowerCount 3 : ℝ)) * M * (1 + Y) ^ 3 := by
  have hsm_h : SmoothAt (fun q => f (g q, q.2)) p :=
    hf.comp (f := fun q : Plane => (g q, q.2)) (hg.prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hsm_f1d : SmoothAt (fun e : ℝ => f (e, p.2)) (g p) :=
    hf.comp (f := fun e : ℝ => (e, p.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p.2 _))
  have hsm_g1d : SmoothAt (fun e : ℝ => g (e, p.2)) p.1 :=
    hg.comp (f := fun e : ℝ => (e, p.2)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const p.2 _))
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => refine ih.trans ?_; cases m with | zero => simp [lowerCount] | succ n => simp [lowerCount]; nlinarith
  have hG_sm : SmoothAt (fun ew : ℝ × ℝ => f (ew.2, p.2)) (p.1, g p) :=
    SmoothAt.comp (g := fun e : ℝ => f (e, p.2)) (f := Prod.snd) hsm_f1d (SmoothAt.of_contDiff contDiff_snd)
  have hbd := dirDeriv_comp_bound (G := fun ew : ℝ × ℝ => f (ew.2, p.2))
    (g := fun e : ℝ => g (e, p.2)) (p := p.1) (vs := List.replicate i (1 : ℝ)) (M := M) (Y := Y)
    hG_sm hsm_g1d (by intro h; simp only [List.replicate_eq_nil_iff] at h; omega) hM hY
    (fun α β h1 h2 => by
      cases α with
      | nil =>
        have hβ1 : 1 ≤ β := by simp at h1; exact h1
        have hβ3 : β ≤ 3 := by simp at h2; omega
        have heq : evalPartial (fun ew : ℝ × ℝ => f (ew.2, p.2)) [] β p.1 (g p) =
            partialXY β 0 f (g p, p.2) := by
          rw [evalPartial, dirDeriv, partialXY, dirDeriv_fst_slice_eq hf]
          have hiter : ∀ (m : ℕ) (e : ℝ), SmoothAt (fun e' : ℝ => f (e', p.2)) e →
              iteratedDeriv m (fun e' : ℝ => f (e', p.2)) e =
                dirDeriv (List.replicate m (1 : ℝ)) (fun e' : ℝ => f (e', p.2)) e := by
            intro m; induction m with
            | zero => intro _ _; rfl
            | succ m ihm =>
              intro e he
              have hn : iteratedDeriv m (fun e' : ℝ => f (e', p.2)) =ᶠ[𝓝 e]
                  dirDeriv (List.replicate m (1 : ℝ)) (fun e' : ℝ => f (e', p.2)) :=
                he.eventually.mono fun e' he' => ihm e' he'
              rw [iteratedDeriv_succ, hn.deriv_eq, List.replicate_succ]
              exact ((dirDeriv_smooth (vs := List.replicate m (1 : ℝ)) he).self.differentiableAt
                (by simp)).hasFDerivAt.hasDerivAt.deriv
          exact hiter β (g p) hsm_f1d
        rw [heq, prodNorm, List.map_nil, List.prod_nil, mul_one]; exact hbf β hβ1 hβ3
      | cons v vs =>
        have hsm_p : SmoothAt (fun ew : ℝ × ℝ => f (ew.2, p.2)) (p.1, g p) := hG_sm
        rw [evalPartial_eq_dirDeriv hsm_p]
        have hz : dirDeriv ((v :: vs).map (fun u : ℝ => (u, (0 : ℝ))) ++ List.replicate β ((0 : ℝ), (1 : ℝ)))
            (fun ew : ℝ × ℝ => f (ew.2, p.2)) (p.1, g p) = 0 := by
          refine dirDeriv_zero_of_single_fderiv_zero (v := (v, 0))
            (List.mem_append_left _ (List.mem_map_of_mem (f := fun u : ℝ => (u, (0 : ℝ))) List.mem_cons_self))
            hsm_p ?_
          filter_upwards [hsm_p.eventually] with ew hew
          have hconst : (fun τ : ℝ => f ((ew + τ • (v, 0)).2, p.2)) = fun _ => f (ew.2, p.2) := by
            funext τ; simp
          have hline : HasDerivAt (fun τ : ℝ => ew + τ • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v, (0 : ℝ)) : ℝ × ℝ)).const_add ew
          have hfd_q : HasFDerivAt (fun x : ℝ × ℝ => f (x.2, p.2))
              (fderiv ℝ (fun x : ℝ × ℝ => f (x.2, p.2)) ew) (ew + (0 : ℝ) • (v, (0 : ℝ))) := by
            simpa only [zero_smul, add_zero] using (hew.self.differentiableAt (by simp)).hasFDerivAt
          have hd1 : HasDerivAt (fun τ : ℝ => f ((ew + τ • (v, 0)).2, p.2))
              (fderiv ℝ (fun x : ℝ × ℝ => f (x.2, p.2)) ew (v, 0)) 0 := by
            simpa only [Function.comp_def] using hfd_q.comp_hasDerivAt 0 hline
          exact hd1.unique (hconst ▸ hasDerivAt_const 0 _)
        rw [hz, abs_zero]; exact mul_nonneg hM (prodNorm_nonneg _))
    (fun us hu1 hu2 => by
      have hrep : ∀ (xs : List ℝ) (q : Plane), SmoothAt g q →
          dirDeriv xs (fun e => g (e, q.2)) q.1 = dirDeriv (xs.map fun v => (v, (0 : ℝ))) g q := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro q hq
          have hn : dirDeriv xs (fun e => g (e, q.2)) =ᶠ[𝓝 q.1]
              fun e => dirDeriv (xs.map fun v => (v, (0 : ℝ))) g (e, q.2) :=
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hq.eventually).mono fun e he => ih (e, q.2) he
          change fderiv ℝ (dirDeriv xs (fun e => g (e, q.2))) q.1 x =
            fderiv ℝ (dirDeriv (xs.map fun v => (v, (0 : ℝ))) g) q (x, 0)
          rw [hn.fderiv_eq]
          exact fderiv_fst_eq (dirDeriv_smooth (vs := xs.map fun v => (v, (0 : ℝ))) hq).self
      have hpn (xs : List ℝ) : prodNorm (xs.map fun v => (v, (0 : ℝ))) = prodNorm xs := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [prodNorm_cons, Prod.norm_def, ih]
      rw [hrep us p hg, ← hpn us]
      exact hbg _ (by simp; omega) (by simp at hu2 ⊢; omega))
  have hpn_r : ∀ n : ℕ, prodNorm (List.replicate n (1 : ℝ)) = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, prodNorm_cons, ih]
  rw [partialXY, dirDeriv_fst_slice_eq hsm_h]
  refine hbd.trans ?_
  rw [List.length_replicate, hpn_r i, mul_one]
  have hlc : (lowerCount i : ℝ) ≤ (lowerCount 3 : ℝ) := by exact_mod_cast hlc_mono hi3
  have hp : (1 + Y) ^ i ≤ (1 + Y) ^ 3 := pow_le_pow_right₀ (by linarith) hi3
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hM) hp (by positivity)
    (by have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)

theorem dirDeriv_fst_comp_bound_damped {f g : Plane → ℝ} {p : Plane} {M Y : ℝ}
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hf : SmoothAt f (g p, p.2)) (hg : SmoothAt g p)
    (hbf : ∀ k l, 1 ≤ k → k + l ≤ 3 → |partialXY k l f (g p, p.2)| ≤ M)
    (hbg : ∀ us : List Plane, 1 ≤ us.length → us.length ≤ 3 → |dirDeriv us g p| ≤ Y * prodNorm us)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ 3) :
    |partialXY i j (fun q => f (g q, q.2)) p| ≤
      (2 : ℝ) ^ 2 * (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 * Y := by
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
        (fun α β _ hαβ => evalPartial_fst_swap_bound hsm_f1 α β (by
          have heq : partialXY β α.length (partialXY 1 0 f) (g p, p.2) = partialXY (β + 1) α.length f (g p, p.2) := by
            have hmove : ∀ (as bs : List Plane) (a pt : Plane), SmoothAt f pt →
                dirDeriv (as ++ a :: bs) f pt = dirDeriv (a :: (as ++ bs)) f pt := by
              intro as; induction as with
              | nil => intro _ _ _ _; rfl
              | cons x as iha =>
                intro bs a pt hpt
                have hev : dirDeriv (as ++ a :: bs) f =ᶠ[𝓝 pt] dirDeriv (a :: (as ++ bs)) f :=
                  hpt.eventually.mono fun pt' hpt' => iha bs a pt' hpt'
                change fderiv ℝ (dirDeriv (as ++ a :: bs) f) pt x = _
                rw [hev.fderiv_eq]; exact (dirDeriv_swap_head a x (as ++ bs) hpt).symm
            rw [partialXY, partialXY, show partialXY 1 0 f = dirDeriv [(1, 0)] f from rfl, ← dirDeriv_append]
            rw [hmove _ [] (1, 0) (g p, p.2) hf]
            congr 1; simp [partialList, List.replicate_succ]
          rw [heq]; exact hbf (β + 1) α.length (by omega) (by omega)))
        (fun ws hw1 hw2 => hbg ws hw1 (by omega))
      refine hbd.trans ?_
      have hlc : (lowerCount us.length : ℝ) ≤ (lowerCount 2 : ℝ) := by exact_mod_cast hlc_mono hu
      have hp : (1 + Y) ^ us.length ≤ (1 + Y) ^ 2 := pow_le_pow_right₀ (by linarith) hu
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hM) hp
        (by positivity) (by have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity))
        (prodNorm_nonneg us)
  rw [partialXY_eq_swap_head hsm_h hi, (dirDeriv_congr (dirDeriv_fst_comp_single hf hg)).eq_of_nhds]
  have hprod := dirDeriv_product_bound (vs := partialList (i - 1) j) hsm_cf1 hsm_dg
    (by have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity) hY
    (fun us hus => hcomp_bd us (by rw [partialList_length] at hus; omega))
    (fun us hus => by
      rw [← dirDeriv_append]
      have h := hbg (us ++ [(1, 0)]) (by simp) (by rw [partialList_length] at hus; simp; omega)
      simpa [prodNorm_append, prodNorm_cons, prodNorm, Prod.norm_def] using h)
  have hlen : (partialList (i - 1) j).length ≤ 2 := by rw [partialList_length]; omega
  rw [prodNorm_partialList, mul_one] at hprod
  refine hprod.trans ?_
  have h2p : (2 : ℝ) ^ (partialList (i - 1) j).length ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_right₀ (by norm_num) hlen
  have hnn : 0 ≤ (1 + (lowerCount 2 : ℝ)) * M * (1 + Y) ^ 2 * Y := by
    have : (0 : ℝ) ≤ (lowerCount 2 : ℝ) := Nat.cast_nonneg _; positivity
  linarith [mul_le_mul_of_nonneg_right h2p hnn]

theorem right_with_jump_higher {fast slow : ℝ → ℝ} {fold height lower upper start cut port scale : ℝ}
    (channel : Jump.Channel fast slow height start port)
    (rightPart : Station fast slow cut (right fast height) height)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hport : port ∈ Ioo cut (right fast height)) (hcut_pos : 0 < cut) (hscale : 0 ≤ scale) :
    ∃ r > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ, ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ entry ∈ Icc (height - r) (height + r), ∀ bias ∈ Icc (-(scale * eps)) (scale * eps),
        ∃ (jumpVal : Plane → Plane) (paths : Plane → ℝ → ℝ) (finishes : Plane → ℝ),
          (∀ᶠ q in 𝓝 (entry, bias),
            Jump.Segment channel (eps, q) (jumpVal q) ∧
            rightPart.Run eps q.2 (jumpVal q).1 port (paths q) (finishes q)) ∧
          SmoothAt (fun q => (jumpVal q).1) (entry, bias) ∧
          SmoothAt (fun q => (jumpVal q).2) (entry, bias) ∧
          SmoothAt finishes (entry, bias) ∧
          SmoothAt (fun q => datum fast eps (jumpVal q).1 cut (finishes q)) (entry, bias) ∧
          SmoothAt (fun q => (jumpVal q).2 + eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias) ∧
          (∀ i, 1 ≤ i → i ≤ 3 →
            |partialXY i 0 (fun q => (jumpVal q).2 + eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias)| ≤ C) ∧
          (∀ i j, 1 ≤ i + j → i + j ≤ 3 →
            |partialXY i j (fun q => datum fast eps (jumpVal q).1 cut (finishes q)) (entry, bias)| ≤ C / eps ^ N ∧
            |partialXY i j (fun q => (jumpVal q).2 + eps * time slow eps q.2 (finishes q) (paths q)) (entry, bias)| ≤ C / eps ^ N) ∧
          (∀ i j, 1 ≤ i → i + j ≤ 3 →
            |partialXY i j (fun q => datum fast eps (jumpVal q).1 cut (finishes q)) (entry, bias)| ≤ C * Real.exp (-(c / eps))) := by
  obtain ⟨r_J, hrJ, C_J, hCJ, solve, hsolve_0, hsolve_sm, hsolve_seg, hsolve_bd⟩ :=
    jump_higher channel shape control
  obtain ⟨r_R, hrR, C_R, hCR, c_R, hcR, N_R, hright_ev⟩ :=
    right_higher rightPart shape control hport hcut_pos hscale
  obtain ⟨δ_s, hδs, hball_s⟩ := Metric.eventually_nhds_iff.mp hsolve_seg
  have hcont_s : ContinuousAt solve (0, height, 0) := hsolve_sm.self.continuousAt
  obtain ⟨δ_c, hδc, hball_c⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.tendsto.eventually (Metric.ball_mem_nhds (solve (0, height, 0)) hrR))
  let r_e : ℝ := min (min r_J (δ_s / 2)) (δ_c / 2)
  have hre : 0 < r_e := lt_min (lt_min hrJ (half_pos hδs)) (half_pos hδc)
  let r : ℝ := r_e / 2
  have hr : 0 < r := half_pos hre
  let C_pure : ℝ := C_J + (1 + (lowerCount 3 : ℝ)) * C_R * (1 + C_J) ^ 3
  let C_gen : ℝ := C_J + (1 + (lowerCount 3 : ℝ)) * C_R * (1 + C_J) ^ 3
  let C_damp : ℝ := (2 : ℝ) ^ 2 * (1 + (lowerCount 2 : ℝ)) * C_R * (1 + C_J) ^ 2 * C_J
  let C_all : ℝ := max (max C_pure C_gen) (max C_damp 1)
  have hC_pos : 0 < C_all := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
  have ht0 : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbj_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, (scale + 1) * eps ≤ r_e :=
    (by simpa using ht0.const_mul (scale + 1) :
      Tendsto (fun eps : ℝ => (scale + 1) * eps) (𝓝[>] 0) (𝓝 0)).eventually (ge_mem_nhds hre)
  have heps_re_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ r_e :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hre)
  have hle1_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0, eps ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  refine ⟨r, hr, C_all, hC_pos, c_R, hcR, N_R, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hright_ev, hbj_ev, heps_re_ev, hle1_ev]
    with eps heps_mem hright hbj her he1
  have heps : 0 < eps := heps_mem
  intro entry hentry bias hbias
  let p : Plane := (entry, bias)
  have he_abs : |entry - height| < r_e := by
    rw [abs_lt]; constructor <;> linarith [hentry.1, hentry.2, hre, show r = r_e / 2 from rfl]
  have hb_abs : |bias| < r_e := (abs_le.mpr hbias).trans_lt (by linarith [heps, hbj])
  have hnorm_p : ‖(eps, p) - (0, height, 0)‖ ≤ r_e := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs, abs_of_pos heps] using her)
      (max_le (by simpa [Real.norm_eq_abs] using he_abs.le) (by simpa [Real.norm_eq_abs] using hb_abs.le))
  let jumpVal : Plane → Plane := fun q => solve (eps, q)
  have hnear_seg : ∀ᶠ q : Plane in 𝓝 p, Jump.Segment channel (eps, q) (jumpVal q) := by
    have hlt_s : dist ((eps, p) : Jump.Params) (0, height, 0) < δ_s := by
      rw [dist_eq_norm]
      exact hnorm_p.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδs))
    exact ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hlt_s)).mono fun q hq => hball_s hq
  have hp_dist_c : dist ((eps, p) : Jump.Params) (0, height, 0) < δ_c := by
    rw [dist_eq_norm]
    exact hnorm_p.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδc))
  have hj1_in : (jumpVal p).1 ∈ Icc (height - r_R) (height + r_R) := by
    have hd : dist (jumpVal p) (height, 0) < r_R := by
      simpa [hsolve_0, jumpVal] using hball_c hp_dist_c
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    constructor <;> linarith [(abs_lt.mp hd.1).1, (abs_lt.mp hd.1).2]
  have hjb := hsolve_bd (eps, p) (hnorm_p.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hj1_sm : SmoothAt (fun q => (jumpVal q).1) p := hjb.1
  have hj2_sm : SmoothAt (fun q => (jumpVal q).2) p := hjb.2.1
  obtain ⟨pathsR, finishesR, hrunR, hfinR_sm, hdatR_sm, hcostR_sm, hpureR, hgenR, hdampR⟩ :=
    hright (jumpVal p).1 hj1_in bias hbias
  let p_R : Plane := ((jumpVal p).1, p.2)
  let φ : Plane → Plane := fun q => ((jumpVal q).1, q.2)
  have hφ_sm : SmoothAt φ p := hj1_sm.prodMk (SmoothAt.of_contDiff contDiff_snd)
  let paths : Plane → ℝ → ℝ := fun q => pathsR (φ q)
  let finishes : Plane → ℝ := fun q => finishesR (φ q)
  let datumR : Plane → ℝ := fun q' => datum fast eps q'.1 cut (finishesR q')
  let costR : Plane → ℝ := fun q' => eps * time slow eps q'.2 (finishesR q') (pathsR q')
  have hrun_all : ∀ᶠ q in 𝓝 p,
      Jump.Segment channel (eps, q) (jumpVal q) ∧
      rightPart.Run eps q.2 (jumpVal q).1 port (paths q) (finishes q) :=
    hnear_seg.and (hφ_sm.self.continuousAt.tendsto.eventually hrunR)
  have hfin_sm : SmoothAt finishes p := hfinR_sm.comp (f := φ) hφ_sm
  have hdat_sm : SmoothAt (fun q => datum fast eps (jumpVal q).1 cut (finishes q)) p :=
    hdatR_sm.comp (f := φ) hφ_sm
  have hcost_sm : SmoothAt (fun q => (jumpVal q).2 + eps * time slow eps q.2 (finishes q) (paths q)) p :=
    hj2_sm.add (hcostR_sm.comp (f := φ) hφ_sm)
  have hlc_mono : ∀ {a b : ℕ}, a ≤ b → lowerCount a ≤ lowerCount b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => refine ih.trans ?_; cases m with | zero => simp [lowerCount] | succ n => simp [lowerCount]; nlinarith
  have hcomp_gen (f : Plane → ℝ) (hf : SmoothAt f p_R)
      (hbf : ∀ k l, 1 ≤ k + l → k + l ≤ 3 → |partialXY k l f p_R| ≤ C_R / eps ^ N_R)
      {i j : ℕ} (h1 : 1 ≤ i + j) (h2 : i + j ≤ 3) :
      |partialXY i j (fun q => f (φ q)) p| ≤
        (1 + (lowerCount 3 : ℝ)) * (C_R / eps ^ N_R) * (1 + C_J) ^ 3 := by
    have hne : partialList i j ≠ [] := by intro h; have := partialList_length i j; simp [h] at this; omega
    have hG_sm : SmoothAt (fun qw : Plane × ℝ => f (qw.2, qw.1.2)) (p, (jumpVal p).1) :=
      hf.comp (f := fun qw : Plane × ℝ => (qw.2, qw.1.2))
        ((SmoothAt.of_contDiff contDiff_snd).prodMk
          ((SmoothAt.of_contDiff contDiff_snd).comp (f := Prod.fst) (SmoothAt.of_contDiff contDiff_fst)))
    have hbd := dirDeriv_comp_bound (G := fun qw : Plane × ℝ => f (qw.2, qw.1.2))
      (g := fun q => (jumpVal q).1) (p := p) (vs := partialList i j)
      (M := C_R / eps ^ N_R) (Y := C_J) hG_sm hj1_sm hne (by positivity) hCJ.le
      (fun α β ha hb => evalPartial_fst_swap_bound hf α β
        (hbf β α.length (by omega) (by rw [partialList_length] at hb; omega)))
      (fun us _ hu2 => (hjb.2.2 us (by rw [partialList_length] at hu2; omega)).1)
    rw [partialXY]
    refine hbd.trans ?_
    rw [partialList_length, prodNorm_partialList, mul_one]
    have hlc : (lowerCount (i + j) : ℝ) ≤ (lowerCount 3 : ℝ) := by exact_mod_cast hlc_mono h2
    have hp : (1 + C_J) ^ (i + j) ≤ (1 + C_J) ^ 3 := pow_le_pow_right₀ (by linarith) h2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hp (by positivity)
      (by have : (0 : ℝ) ≤ (lowerCount 3 : ℝ) := Nat.cast_nonneg _; positivity)
  refine ⟨jumpVal, paths, finishes, hrun_all, hj1_sm, hj2_sm, hfin_sm, hdat_sm, hcost_sm, ?_, ?_, ?_⟩
  · intro i hi1 hi3
    rw [partialXY, dirDeriv_add hj2_sm (hcostR_sm.comp (f := φ) hφ_sm)]
    have h1 := (hjb.2.2 (partialList i 0) (by rw [partialList_length]; omega)).2
    rw [prodNorm_partialList, mul_one] at h1
    have h2 := dirDeriv_fst_comp_pure hCR.le hCJ.le hcostR_sm hj1_sm
      (fun k hk1 hk3 => hpureR k hk1 hk3) (fun us _ hu2 => (hjb.2.2 us hu2).1) hi1 hi3
    have hCp : C_pure ≤ C_all := (le_max_left _ _).trans (le_max_left _ _)
    have htri := abs_add_le (dirDeriv (partialList i 0) (fun q => (jumpVal q).2) p)
      (dirDeriv (partialList i 0) (fun q => costR (φ q)) p)
    rw [partialXY] at h2
    unfold C_pure at hCp; linarith
  · intro i j h1 h2
    have hCg : C_gen ≤ C_all := (le_max_right _ _).trans (le_max_left _ _)
    have hp1 : 1 ≤ 1 / eps ^ N_R := (one_le_div (pow_pos heps _)).mpr (pow_le_one₀ heps.le he1)
    constructor
    · have hd := hcomp_gen datumR hdatR_sm (fun k l hkl1 hkl2 => (hgenR k l hkl1 hkl2).2.1) h1 h2
      refine hd.trans ?_
      have : (1 + (lowerCount 3 : ℝ)) * (C_R / eps ^ N_R) * (1 + C_J) ^ 3 =
          ((1 + (lowerCount 3 : ℝ)) * C_R * (1 + C_J) ^ 3) / eps ^ N_R := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by unfold C_gen at hCg; linarith) (pow_pos heps _).le
    · rw [partialXY, dirDeriv_add hj2_sm (hcostR_sm.comp (f := φ) hφ_sm)]
      have h1j := (hjb.2.2 (partialList i j) (by rw [partialList_length]; omega)).2
      rw [prodNorm_partialList, mul_one] at h1j
      have h2c := hcomp_gen costR hcostR_sm (fun k l hkl1 hkl2 => (hgenR k l hkl1 hkl2).2.2) h1 h2
      rw [partialXY] at h2c
      have h1jl : C_J ≤ C_J / eps ^ N_R := (le_mul_of_one_le_right hCJ.le hp1).trans_eq (by ring)
      calc |dirDeriv (partialList i j) (fun q => (jumpVal q).2) p +
              dirDeriv (partialList i j) (fun q => costR (φ q)) p|
          ≤ C_J / eps ^ N_R + (1 + (lowerCount 3 : ℝ)) * (C_R / eps ^ N_R) * (1 + C_J) ^ 3 :=
            (abs_add_le ..).trans (add_le_add (h1j.trans h1jl) h2c)
        _ = C_gen / eps ^ N_R := by unfold C_gen; ring
        _ ≤ C_all / eps ^ N_R := div_le_div_of_nonneg_right hCg (pow_pos heps _).le
  · intro i j hi hij
    have hd := dirDeriv_fst_comp_bound_damped (mul_nonneg hCR.le (Real.exp_pos _).le) hCJ.le
      hdatR_sm hj1_sm (fun k l hk hkl => (hdampR k l hk hkl).2)
      (fun us _ hu2 => (hjb.2.2 us hu2).1) hi hij
    have hCd : C_damp ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
    calc |partialXY i j (fun q => datum fast eps (jumpVal q).1 cut (finishes q)) p|
        ≤ C_damp * Real.exp (-(c_R / eps)) := by unfold C_damp; linarith only [hd]
      _ ≤ C_all * Real.exp (-(c_R / eps)) := mul_le_mul_of_nonneg_right hCd (Real.exp_pos _).le

end LongestPeriod.Branch

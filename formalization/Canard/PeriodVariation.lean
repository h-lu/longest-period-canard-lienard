module

public import Canard.AveragePrecision

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

namespace LongestPeriod.Passage
open LongestPeriod.Higher LongestPeriod.Branch

/-! ### Section 1: Exact variation on `[-cap₀, 0]` via `FoldSplit` -/

section ExactEvenLift

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap₀ base coeff : ℝ}
  {order : ℕ}

theorem exact_variation_evenLift
    (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box₀ : FoldBox fast slow fold delta bias cap₀)
    (arc₀ : Crossing fast slow fold delta bias cap₀ base path)
    (valid : base ∈ Ioo 0 cap₀)
    (hrx : delta * wall cap₀ < s.rx) (hd_pos : 0 < delta)
    (_hdrop : delta ^ 2 * cap₀ ≤ s.dDrop) (ha : |bias| ≤ s.aMax) :
    responseIntegral fast slow fold delta bias cap₀ base (densityRate slow fold delta bias path) (-cap₀) 0 =
      responseIntegral fast slow fold delta bias cap₀ base
        (fun v => s.J_fn (fold + delta * path v) (instantDrop delta v) bias (delta ^ 3)) (-cap₀) 0 +
      delta * (bias - slow (fold + delta * path 0)) *
        sensitivity fast slow fold delta bias cap₀ base 0 *
        s.E_a (height - fast (fold + delta * path 0)) 0 bias -
      delta * (bias - slow (fold + delta * path (-cap₀))) *
        sensitivity fast slow fold delta bias cap₀ base (-cap₀) *
        s.E_a (height - fast (fold + delta * path (-cap₀))) (delta ^ 2 * cap₀) bias := by
  let xAt : ℝ → ℝ := lateral fold delta path
  let HAt : ℝ → ℝ := crossingDrop fast fold height delta path
  let DAt : ℝ → ℝ := instantDrop delta
  let wAt : ℝ → ℝ := sensitivity fast slow fold delta bias cap₀ base
  let A_fn : ℝ → ℝ := fun u => s.A_a u bias
  have hA_cd3 : ContDiff ℝ 3 A_fn :=
    (s.A_a_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
      (Nat.cast_le.mpr (by omega : 3 ≤ 2 * order + 12))
  have hx_rx_lt {v : ℝ} (hv : v ∈ Icc (-cap₀) 0) : |xAt v - fold| < s.rx := by
    have hdepth : -v ∈ Icc 0 cap₀ := ⟨by linarith only [hv.2], by linarith only [hv.1]⟩
    have hp := arc₀.above (-v) hdepth
    rw [neg_neg] at hp
    have h1 : |delta * path v| ≤ delta * wall cap₀ := by
      rw [abs_mul, abs_of_pos hd_pos]
      exact mul_le_mul_of_nonneg_left (hp.trans (wall_mono hdepth.2)) hd_pos.le
    dsimp only [xAt, lateral]; simpa only [add_sub_cancel_left] using h1.trans_lt hrx
  have hx_rx {v : ℝ} (hv : v ∈ Icc (-cap₀) 0) : |xAt v - fold| ≤ s.rx := (hx_rx_lt hv).le
  have hden_pos {v : ℝ} (hv : v ∈ Icc (-cap₀) 0) : 0 < bias - slow (xAt v) := by
    have hs_b := s.slow_in_band (xAt v) (hx_rx hv)
    have ha_b := abs_le.mp (ha.trans s.aMax_le)
    linarith only [hs_b.1, ha_b.1]
  have hdens_eq (v : ℝ) (hv : v ∈ Ioo (-cap₀) 0) :
      deriv (density slow bias) (xAt v) =
        deriv A_fn (HAt v) * (-deriv fast (xAt v)) + s.J_odd (xAt v) bias := by
    have hv_cc : v ∈ Icc (-cap₀) 0 := Ioo_subset_Icc_self hv
    have hφ_pos : 0 < phi fast fold (xAt v - fold) := foldBand_pos (s.phi_in_band (xAt v) (hx_rx hv_cc))
    have hA_d : HasDerivAt (fun x => s.A_a (height - fast x) bias) (deriv A_fn (HAt v) * (-deriv fast (xAt v))) (xAt v) := by
      have hf1 : HasDerivAt (fun x => height - fast x) (-deriv fast (xAt v)) (xAt v) :=
        ((shape.diff (xAt v)).hasDerivAt.const_sub height)
      exact (((hA_cd3.of_le (by decide)).differentiable one_ne_zero (HAt v)).hasDerivAt).comp (xAt v) hf1
    have hC_d : DifferentiableAt ℝ (fun x => signedCoord fast fold x * s.C_a (height - fast x) bias) (xAt v) := by
      have hz_d : DifferentiableAt ℝ (signedCoord fast fold) (xAt v) :=
        (((contDiffAt_id.sub contDiffAt_const).mul
          ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp (xAt v)
            (contDiffAt_id.sub contDiffAt_const))).sqrt (by change 2 * phi fast fold (xAt v - fold) ≠ 0; linarith only [hφ_pos]))).differentiableAt (by simp))
      have hCa_d : DifferentiableAt ℝ (fun x => s.C_a (height - fast x) bias) (xAt v) := by
        have h1 : DifferentiableAt ℝ (fun u => s.C_a u bias) (height - fast (xAt v)) :=
          ((s.C_a_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
            (Nat.cast_le.mpr (by omega : 1 ≤ 2 * order + 12))).differentiable one_ne_zero _
        exact h1.comp (xAt v) ((shape.diff (xAt v)).hasDerivAt.const_sub height).differentiableAt
      exact hz_d.mul hCa_d
    have h_ev : density slow bias =ᶠ[𝓝 (xAt v)]
        fun x => s.A_a (height - fast x) bias + signedCoord fast fold x * s.C_a (height - fast x) bias := by
      have hlt : |xAt v - fold| < s.rx := hx_rx_lt hv_cc
      have hopen : IsOpen {x : ℝ | |x - fold| < s.rx} :=
        isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact s.density_split x bias (le_of_lt hx) ha
    rw [h_ev.deriv_eq]
    exact (hA_d.add hC_d.hasDerivAt).deriv
  let price : ℝ → ℝ := densityRate slow fold delta bias path
  let main : ℝ → ℝ := fun v => s.J_fn (xAt v) (DAt v) bias (delta ^ 3)
  let bdy : ℝ → ℝ := fun v => (bias - slow (xAt v)) * s.E_a (HAt v) (DAt v) bias
  have hp_c : ContinuousOn price (Icc (-cap₀) 0) := fun v hv =>
    (price_regular control (sample fold height delta bias path v) (arc₀.regular box₀ hv)).comp_continuousWithinAt
      (sample_continuous fold height delta bias (HasDerivAt.continuousOn arc₀.equation) v hv)
  have hpath_c : ContinuousOn xAt (Icc (-cap₀) 0) :=
    continuousOn_const.add (continuousOn_const.mul (HasDerivAt.continuousOn arc₀.equation))
  have hH_c : ContinuousOn HAt (Icc (-cap₀) 0) :=
    continuousOn_const.sub (shape.smooth.continuous.comp_continuousOn hpath_c)
  have hD_c : ContinuousOn DAt (Icc (-cap₀) 0) := continuousOn_const.mul continuousOn_id
  have hE_c : ContinuousOn (fun v => s.E_a (HAt v) (DAt v) bias) (Icc (-cap₀) 0) :=
    ((Higher.contDiff_chord_nat (n := 2) hA_cd3).continuous).comp_continuousOn (hD_c.prodMk hH_c)
  have hEd_c : ContinuousOn (fun v => s.E_a_derivD (HAt v) (DAt v) bias) (Icc (-cap₀) 0) :=
    (s.E_a_derivD_cd.continuous).comp_continuousOn ((hH_c.prodMk hD_c).prodMk continuousOn_const)
  have hodd_c : ContinuousOn (fun v => s.J_odd (xAt v) bias) (Icc (-cap₀) 0) := by
    intro v hv
    have hφ_pos : 0 < phi fast fold (xAt v - fold) := foldBand_pos (s.phi_in_band (xAt v) (hx_rx hv))
    have hz_cd : ContDiffAt ℝ 2 (signedCoord fast fold) (xAt v) :=
      ((contDiffAt_id.sub contDiffAt_const).mul
        ((contDiffAt_const.mul (shape.phi_smooth.contDiffAt.comp (xAt v)
          (contDiffAt_id.sub contDiffAt_const))).sqrt (by change 2 * phi fast fold (xAt v - fold) ≠ 0; linarith only [hφ_pos]))).of_le (by simp)
    have hC_cd : ContDiffAt ℝ 2 (fun t => s.C_a (height - fast t) bias) (xAt v) :=
      ((s.C_a_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
        (Nat.cast_le.mpr (by omega : 2 ≤ 2 * order + 12))).contDiffAt.comp (xAt v)
        ((contDiffAt_const.sub shape.smooth.contDiffAt).of_le (by simp))
    have hJ_ca : ContinuousAt (fun t => s.J_odd t bias) (xAt v) := by
      have heq : (fun t => s.J_odd t bias) =
          fun t => fderiv ℝ (fun y => signedCoord fast fold y * s.C_a (height - fast y) bias) t 1 := by
        funext t; unfold FoldSplit.J_odd; rw [fderiv_eq_smul_deriv, one_smul]
      rw [heq]
      exact (((hz_cd.mul hC_cd).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).continuousAt
    exact hJ_ca.comp_continuousWithinAt (hpath_c v hv)
  have hm_c : ContinuousOn main (Icc (-cap₀) 0) :=
    hodd_c.add (continuousOn_const.mul ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn hpath_c)).mul hEd_c))
  have hb_c : ContinuousOn bdy (Icc (-cap₀) 0) :=
    (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn hpath_c)).mul hE_c
  have htr := transport_integral (delta := delta) (price := price) (main := main) (correction := fun _ => 0)
    (boundary := bdy) (weight := wAt) (neg_nonpos.mpr box₀.nonneg) hp_c hm_c continuousOn_const hb_c
    (arc₀.sensitivity_continuous box₀ shape control valid) fun v hv => by
      have hflux := arc₀.flux_transport_finite box₀ shape control valid hA_cd3 hv
      have heq_f : (fun arg => delta * wAt arg * bdy arg) =
          fun arg => delta * crossingFlux fast slow fold delta bias cap₀ base path arg *
            dslope A_fn (instantDrop delta arg) (crossingDrop fast fold height delta path arg) := by
        funext arg; dsimp only [wAt, bdy, crossingFlux, xAt, HAt, DAt, FoldSplit.E_a, A_fn, lateral]; ring
      rw [heq_f]
      refine hflux.congr_deriv ?_
      dsimp only [price, main, wAt, densityRate, FoldSplit.J_fn, FoldSplit.J_even, FoldSplit.E_a_derivD,
        crossingFlux, xAt, HAt, DAt, A_fn, lateral] at hdens_eq ⊢
      rw [hdens_eq v hv]; dsimp only [crossingDrop, lateral]; ring
  dsimp only [responseIntegral, price, main, bdy, wAt, xAt, HAt, DAt, instantDrop, crossingDrop, lateral] at htr ⊢
  simp only [neg_mul, mul_zero, zero_mul, mul_neg, neg_neg,
    intervalIntegral.integral_zero, add_zero] at htr ⊢
  linarith only [htr]

end ExactEvenLift

/-! ### Section 2: Cutoff `cutEta`, definitions, and pointwise precision -/

section CutoffAndDefs

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

/-- Positive cutoff radius `η₀` fitting simultaneously inside `route.eta`, `FoldSplit`, `ScaledBox`, and `FactorData`. -/
def FoldSplit.cutEta {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) (eta : ℝ) : ℝ :=
  min (min (min (eta / 2) (fac.dB / 2)) (min (s.dMax / 2) (s.dDrop / 2)))
    ((min (min sb.r_0 fac.rxB) (min s.rx 1) / 7) ^ 2 / 2)

theorem FoldSplit.cutEta_pos {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) {eta : ℝ} (heta : 0 < eta) :
    0 < s.cutEta sb fac eta := by
  unfold FoldSplit.cutEta
  have h1 : 0 < min (min (eta / 2) (fac.dB / 2)) (min (s.dMax / 2) (s.dDrop / 2)) :=
    lt_min (lt_min (half_pos heta) (half_pos fac.dB_pos))
      (lt_min (half_pos s.dMax_pos) (half_pos (s.dMax_pos.trans_le s.dMax_le_dDrop)))
  have h2 : 0 < min (min sb.r_0 fac.rxB) (min s.rx 1) :=
    lt_min (lt_min sb.r_0_pos fac.rxB_pos) (lt_min s.rx_pos zero_lt_one)
  exact lt_min h1 (by positivity)

theorem FoldSplit.cutEta_wall_lt {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) {eta η₀ delta : ℝ}
    (hη₀_le : η₀ ≤ s.cutEta sb fac eta)
    (hd : 0 < delta) (hd_sq : delta ^ 2 ≤ η₀) :
    delta * wall (η₀ / delta ^ 2) < min (min sb.r_0 fac.rxB) (min s.rx 1) := by
  let R : ℝ := min (min sb.r_0 fac.rxB) (min s.rx 1)
  have hR_pos : 0 < R := lt_min (lt_min sb.r_0_pos fac.rxB_pos) (lt_min s.rx_pos zero_lt_one)
  have hη_le : η₀ ≤ (R / 7) ^ 2 / 2 := hη₀_le.trans (min_le_right _ _)
  have h1 : delta ^ 2 + η₀ ≤ (R / 7) ^ 2 := by linarith only [hd_sq, hη_le]
  have hwall : delta * wall (η₀ / delta ^ 2) = 3 * √(delta ^ 2 + η₀) := by
    unfold wall
    have : delta * √(1 + η₀ / delta ^ 2) = √(delta ^ 2 * (1 + η₀ / delta ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg delta), Real.sqrt_sq hd.le]
    rw [mul_left_comm, this]; congr 2; field_simp [hd.ne']
  rw [hwall]
  have hsq : √(delta ^ 2 + η₀) ≤ R / 7 := by
    calc √(delta ^ 2 + η₀) ≤ √((R / 7) ^ 2) := Real.sqrt_le_sqrt h1
      _ = R / 7 := Real.sqrt_sq (by linarith only [hR_pos])
  linarith only [hsq, hR_pos]

theorem FoldSplit.cutEta_wall_le {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) {eta delta : ℝ}
    (hd : 0 < delta) (hd_sq : delta ^ 2 ≤ s.cutEta sb fac eta) :
    delta * wall (s.cutEta sb fac eta / delta ^ 2) ≤ min (min sb.r_0 fac.rxB) (min s.rx 1) :=
  (s.cutEta_wall_lt sb fac le_rfl hd hd_sq).le

def Route.frozenSplitAvg (s : FoldSplit fast slow fold height order coeff)
    (cap₀ delta a s' : ℝ) : ℝ :=
  responseIntegral fast slow fold delta a cap₀ s'
    (fun v => s.J_fn (fold + delta * shot fast slow fold delta cap₀ (s', a) v)
      (instantDrop delta v) a (delta ^ 3)) (-cap₀) 0 / (2 * √(2 * s'))

def Route.frozenExitCorr (s : FoldSplit fast slow fold height order coeff)
    (delta a cap s' : ℝ) : ℝ :=
  bareFactor fast slow fold delta a cap s' *
    (delta ^ 2 * (a - slow (fold + delta * exitDatum fast slow fold delta a cap s')) *
      s.E_a (height - fast (fold + delta * exitDatum fast slow fold delta a cap s')) 0 a)

def Route.exitCorr (s : FoldSplit fast slow fold height order coeff)
    (route : Route fast slow fold height) (laps : Plane → Lap) (delta s' : ℝ) : ℝ :=
  Route.frozenExitCorr s delta (biasAt laps delta s') (route.eta / delta ^ 2) s'

def Route.reducedAvg (s : FoldSplit fast slow fold height order coeff)
    (route : Route fast slow fold height) (laps : Plane → Lap) (delta s' : ℝ) : ℝ :=
  route.approachAvg laps delta s' - Route.exitCorr s route laps delta s'

def Route.hatGain (s : FoldSplit fast slow fold height order coeff)
    (route : Route fast slow fold height) (laps : Plane → Lap) (delta s' : ℝ) : ℝ :=
  route.rawGain laps delta s' - Route.exitCorr s route laps delta s'

theorem frozenSplitAvg_precision_pointwise {terms : ℕ → ℝ → ℝ}
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {small large : ℝ} (hsmall : 0 < small)
    (hsp_lb : ∀ z a, |z| ≤ sb.r_0 → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z)) :
    ∃ C_p ≥ 1, ∀ delta a cap₀ s' : ℝ,
      0 < delta → delta ≤ 1 → |a| ≤ min (min sb.a_0 fac.aB) (1 / 4) →
      delta * wall cap₀ ≤ min (min sb.r_0 fac.rxB) 1 →
      delta ^ 2 * cap₀ ≤ min fac.dB s.dMax →
      s' ∈ Ioo 4 (cap₀ / 4) →
      FoldBox fast slow fold delta a cap₀ →
      VariationBounds fast slow fold delta a cap₀ s' small large (shot fast slow fold delta cap₀ (s', a)) →
      let d := delta ^ 2 * s'
      let eps := delta ^ 3
      let m := (s.periodPoly terms).mBeta
      let err := delta * √s' * tau s' + (tau s') ^ 2
      ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a) s' ∧
      ∀ k ≤ 2,
        |logOp^[k] (fun t => Route.frozenSplitAvg s cap₀ delta a t - s.J0_fn (delta ^ 2 * t) a eps) s'| ≤
          if 2 ≤ order then
            C_p * (d ^ order + eps * d ^ m + if s.A_coeff 1 = 0 then 0 else eps * |a|) * err
          else C_p * (d ^ order + eps) * err := by
  let Φ_odd : Plane × Plane → ℝ := fun q => fac.F_odd q.1.1 q.1.2 q.2.2
  let Φ_beta : Plane × Plane → ℝ := fac.F_beta |> fun F q => F q.1.1 q.1.2 q.2.1 q.2.2
  let Φ_gamma : Plane × Plane → ℝ := fac.F_gamma |> fun F q => F q.1.1 q.1.2 q.2.1 q.2.2
  have hΦo_poly : PolyC 6 Φ_odd := by
    let proj : Plane × Plane →L[ℝ] ℝ × Plane :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)))
    exact fac.F_odd_poly.comp (PolyC.of_clm 6 proj)
  have hΦb_poly : PolyC 6 Φ_beta := fac.F_beta_poly
  have hΦg_poly : PolyC 6 Φ_gamma := fac.F_gamma_poly
  obtain ⟨C_o, hCo, hpo⟩ := single_factor_precision sb shape control units hΦo_poly
    (fun Y _ a => fac.F_odd_even Y a) hsmall hsp_lb
  obtain ⟨C_b, hCb, hpb⟩ := single_factor_precision sb shape control units hΦb_poly
    fac.F_beta_even hsmall hsp_lb
  obtain ⟨C_g, hCg, hpg⟩ := single_factor_precision sb shape control units hΦg_poly
    fac.F_gamma_even hsmall hsp_lb
  let m := (s.periodPoly terms).mBeta
  let C_p : ℝ := max (4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)) 1
  refine ⟨C_p, le_max_right _ _, fun delta a cap₀ s' hd hd1 ha hw hdp hs box₀ vb₀ => ?_⟩
  intro d eps m' err
  have hs0 : 0 < s' := by linarith only [hs.1]
  have ha_sb : |a| ≤ min sb.a_0 (1 / 4) :=
    le_min ((ha.trans (min_le_left _ _)).trans (min_le_left _ _)) (ha.trans (min_le_right _ _))
  have ha_fac : |a| ≤ fac.aB := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hw_sb : delta * wall cap₀ ≤ min sb.r_0 1 :=
    le_min ((hw.trans (min_le_left _ _)).trans (min_le_left _ _)) (hw.trans (min_le_right _ _))
  have hw_rxB : delta * wall cap₀ ≤ fac.rxB := (hw.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ho := hpo delta a cap₀ s' hd hd1 ha_sb hw_sb hs box₀ vb₀
  have hb := hpb delta a cap₀ s' hd hd1 ha_sb hw_sb hs box₀ vb₀
  have hg := hpg delta a cap₀ s' hd hd1 ha_sb hw_sb hs box₀ vb₀
  have hIauto_eq (Φ : Plane × Plane → ℝ) (hΦ_c : Continuous Φ) {t : ℝ} (ht0 : 0 < t) (ht : t < cap₀ / 4) :
      I_auto s Φ (delta * √t) a =
        (1 / (2 * √(2 * (delta ^ 2 * t)))) *
          ∫ x in left fast fold (height - delta ^ 2 * t)..middle fast fold (height - delta ^ 2 * t),
            Φ ((delta * √t, (x - fold) / (delta * √t)), (0, a)) := by
    have hrt_pos : 0 < delta * √t := by positivity
    have hrt_le : delta * √t ≤ sb.r_0 := by
      have h1 : √t < wall cap₀ := by
        unfold wall
        have hsq : √t < √(1 + cap₀) := Real.sqrt_lt_sqrt ht0.le (by linarith only [ht, ht0])
        linarith only [hsq, Real.sqrt_nonneg (1 + cap₀)]
      exact ((mul_lt_mul_of_pos_left h1 hd).trans_le (hw_sb.trans (min_le_left _ _))).le
    have hsq_rt : (delta * √t) ^ 2 = delta ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht0.le]
    have hlo : fold + delta * √t * ScaledBox.Y_minus s (delta * √t) = left fast fold (height - delta ^ 2 * t) := by
      rw [sb.Y_minus_left hrt_pos hrt_le, hsq_rt]
    have hhi : fold + delta * √t * ScaledBox.Y_plus s (delta * √t) = middle fast fold (height - delta ^ 2 * t) := by
      rw [sb.Y_plus_middle hrt_pos hrt_le, hsq_rt]
    have hcov := intervalIntegral.integral_comp_mul_left
      (fun w => Φ ((delta * √t, w / (delta * √t)), (0, a))) hrt_pos.ne'
      (a := ScaledBox.Y_minus s (delta * √t)) (b := ScaledBox.Y_plus s (delta * √t))
    have hcov' := intervalIntegral.integral_comp_add_left
      (fun x => Φ ((delta * √t, (x - fold) / (delta * √t)), (0, a))) fold
      (a := delta * √t * ScaledBox.Y_minus s (delta * √t)) (b := delta * √t * ScaledBox.Y_plus s (delta * √t))
    rw [hlo, hhi] at hcov'
    unfold I_auto
    have h1 : (∫ Y in ScaledBox.Y_minus s (delta * √t)..ScaledBox.Y_plus s (delta * √t), Φ ((delta * √t, Y), (0, a))) =
        (delta * √t)⁻¹ * ∫ x in left fast fold (height - delta ^ 2 * t)..middle fast fold (height - delta ^ 2 * t),
          Φ ((delta * √t, (x - fold) / (delta * √t)), (0, a)) := by
      have hcov_s : (∫ w in delta * √t * ScaledBox.Y_minus s (delta * √t)..delta * √t * ScaledBox.Y_plus s (delta * √t),
            Φ ((delta * √t, w / (delta * √t)), (0, a))) =
          ∫ x in left fast fold (height - delta ^ 2 * t)..middle fast fold (height - delta ^ 2 * t),
            Φ ((delta * √t, (x - fold) / (delta * √t)), (0, a)) := by
        simpa only [add_sub_cancel_left] using hcov'
      have hcov_mul : (∫ Y in ScaledBox.Y_minus s (delta * √t)..ScaledBox.Y_plus s (delta * √t),
            Φ ((delta * √t, (delta * √t * Y) / (delta * √t)), (0, a))) =
          (delta * √t)⁻¹ * ∫ w in delta * √t * ScaledBox.Y_minus s (delta * √t)..delta * √t * ScaledBox.Y_plus s (delta * √t),
            Φ ((delta * √t, w / (delta * √t)), (0, a)) := by
        simpa only [smul_eq_mul] using hcov
      rw [← hcov_s, ← hcov_mul]
      refine intervalIntegral.integral_congr fun Y _ => ?_
      rw [mul_div_cancel_left₀ Y hrt_pos.ne']
    rw [h1, ← mul_assoc]; congr 1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg delta), Real.sqrt_sq hd.le]
    field_simp [hd.ne', (Real.sqrt_pos_of_pos ht0).ne', (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne']
  have hIauto_cd (Φ : Plane × Plane → ℝ) (hΦ_c : ContDiff ℝ 6 Φ) :
      ContDiffAt ℝ 2 (fun t => I_auto s Φ (delta * √t) a) s' := by
    have hI_cd : ContDiff ℝ 6 (fun r : ℝ => I_auto s Φ r a) := by
      unfold I_auto
      have hrew : (fun r : ℝ => ∫ Y in ScaledBox.Y_minus s r..ScaledBox.Y_plus s r, Φ ((r, Y), (0, a))) =
          fun r : ℝ => (ScaledBox.Y_plus s r - ScaledBox.Y_minus s r) *
            ∫ t in (0 : ℝ)..1,
              Φ ((r, ScaledBox.Y_minus s r + t * (ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)), (0, a)) := by
        funext r
        by_cases heq : ScaledBox.Y_plus s r = ScaledBox.Y_minus s r
        · simp [heq]
        · have hcomp := intervalIntegral.integral_comp_mul_right
            (fun w => Φ ((r, ScaledBox.Y_minus s r + w), (0, a))) (sub_ne_zero.mpr heq) (a := (0 : ℝ)) (b := 1)
          have hcomp' : (∫ t in (0 : ℝ)..1,
                Φ ((r, ScaledBox.Y_minus s r + t * (ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)), (0, a))) =
              (ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)⁻¹ *
                ∫ w in (0 : ℝ)..(ScaledBox.Y_plus s r - ScaledBox.Y_minus s r),
                  Φ ((r, ScaledBox.Y_minus s r + w), (0, a)) := by
            simpa only [zero_mul, one_mul, smul_eq_mul] using hcomp
          rw [hcomp', ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr heq), one_mul]
          simpa only [add_zero, add_sub_cancel] using
            (intervalIntegral.integral_comp_add_left (fun Y => Φ ((r, Y), (0, a))) (ScaledBox.Y_minus s r)
              (a := (0 : ℝ)) (b := ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)).symm
      simp_rw [hrew |> congrFun]
      have hYm : ContDiff ℝ 6 (ScaledBox.Y_minus s) :=
        (ScaledBox.Y_minus_smooth s).of_le (by simp)
      have hYp : ContDiff ℝ 6 (ScaledBox.Y_plus s) :=
        (ScaledBox.Y_plus_smooth s).of_le (by simp)
      have hfam : ContDiff ℝ 6 (fun rt : ℝ × ℝ =>
          Φ ((rt.1, ScaledBox.Y_minus s rt.1 + rt.2 * (ScaledBox.Y_plus s rt.1 - ScaledBox.Y_minus s rt.1)), (0, a))) :=
        hΦ_c.comp ((contDiff_fst.prodMk
          ((hYm.comp contDiff_fst).add (contDiff_snd.mul ((hYp.comp contDiff_fst).sub (hYm.comp contDiff_fst))))).prodMk
          contDiff_const)
      exact contDiff_const.mul ((hYp.sub hYm).mul hfam.parametric_intervalIntegral)
    exact (hI_cd.of_le (by decide)).contDiffAt.comp s' (contDiffAt_const.mul (contDiffAt_id.sqrt hs0.ne'))
  have hpow_cd (n : ℕ) : ContDiffAt ℝ 2 (fun t : ℝ => (delta ^ 2 * t) ^ n) s' :=
    (contDiffAt_const.mul contDiffAt_id).pow n
  have hpow_bd (n : ℕ) (j : ℕ) (hj : j ≤ 2) :
      |logOp^[j] (fun t : ℝ => (delta ^ 2 * t) ^ n) s'| ≤ ((n : ℝ) ^ 2 + 1) * d ^ n := by
    have heq : (fun t : ℝ => (delta ^ 2 * t) ^ n) = fun t => (delta ^ 2) ^ n * t ^ n := funext fun t => mul_pow _ _ _
    rw [heq]
    have := logOp_iter_pow_abs_le (c := (delta ^ 2) ^ n) (m := n) (d := s') hs0.le hj
    rwa [abs_of_nonneg (by positivity : 0 ≤ (delta ^ 2) ^ n), ← mul_pow] at this
  have hconst_bd (c : ℝ) (j : ℕ) (hj : j ≤ 2) : |logOp^[j] (fun _ : ℝ => c) s'| ≤ |c| := by
    match j with
    | 0 => simp [logOp_zero]
    | 1 => simp [logOp]
    | 2 =>
      change |s' * deriv (fun t => t * deriv (fun _ => c) t) s'| ≤ |c|
      simp
  have hsplit_ev : ∀ᶠ t in 𝓝 s',
      Route.frozenSplitAvg s cap₀ delta a t =
        if 2 ≤ order then
          (delta ^ 2 * t) ^ order * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_odd delta a cap₀ t +
          (eps * (delta ^ 2 * t) ^ m) * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_beta delta a cap₀ t +
          (eps * a) * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_gamma delta a cap₀ t
        else
          (delta ^ 2 * t) ^ order * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_odd delta a cap₀ t +
          eps * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_beta delta a cap₀ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have htcap : t ∈ Ioo 0 cap₀ := ⟨ht0, by linarith only [ht.2, ht0]⟩
    have arc := shot_spec shape control box₀ ⟨ht0.le, htcap.2.le⟩
    have hpt (v : ℝ) (hv : v ∈ Icc (-cap₀) 0) :
        s.J_fn (fold + delta * shot fast slow fold delta cap₀ (t, a) v) (instantDrop delta v) a eps =
          if 2 ≤ order then
            (delta ^ 2 * t) ^ order * Φ_odd ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) +
            (eps * (delta ^ 2 * t) ^ m) * Φ_beta ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) +
            (eps * a) * Φ_gamma ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a))
          else
            (delta ^ 2 * t) ^ order * Φ_odd ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) +
            eps * Φ_beta ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) := by
      have hsq_t : 0 < √t := Real.sqrt_pos_of_pos ht0
      have hdepth : -v ∈ Icc 0 cap₀ := ⟨by linarith only [hv.2], by linarith only [hv.1]⟩
      have hrx_v : |(delta * √t) * (shot fast slow fold delta cap₀ (t, a) v / √t)| ≤ fac.rxB := by
        rw [show (delta * √t) * (shot fast slow fold delta cap₀ (t, a) v / √t) = delta * shot fast slow fold delta cap₀ (t, a) v by field_simp [hsq_t.ne']]
        rw [abs_mul, abs_of_pos hd]
        have hp := arc.above (-v) hdepth; rw [neg_neg] at hp
        exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hdepth.2)) hd.le).trans hw_rxB
      have hd_v : |(delta * √t) ^ 2 * (1 - (1 + v / t))| ≤ fac.dB := by
        have hnv : 0 ≤ -(delta ^ 2 * v) := by
          have : v ≤ 0 := hv.2; nlinarith only [this, sq_nonneg delta]
        rw [show (delta * √t) ^ 2 * (1 - (1 + v / t)) = -(delta ^ 2 * v) by rw [mul_pow, Real.sq_sqrt ht0.le]; field_simp [ht0.ne']; ring,
          abs_of_nonneg hnv, show -(delta ^ 2 * v) = delta ^ 2 * (-v) by ring]
        exact (mul_le_mul_of_nonneg_left (by linarith only [hv.1]) (sq_nonneg delta)).trans (hdp.trans (min_le_left _ _))
      have harg_y : fold + (delta * √t) * (shot fast slow fold delta cap₀ (t, a) v / √t) =
          fold + delta * shot fast slow fold delta cap₀ (t, a) v := by field_simp [hsq_t.ne']
      have harg_D : (delta * √t) ^ 2 * (1 - (1 + v / t)) = instantDrop delta v := by
        unfold instantDrop; rw [mul_pow, Real.sq_sqrt ht0.le]; field_simp [ht0.ne']; ring
      have hodd_eq := fac.F_odd_eq (delta * √t) (shot fast slow fold delta cap₀ (t, a) v / √t) a hrx_v ha_fac
      rw [harg_y, mul_pow, Real.sq_sqrt ht0.le] at hodd_eq
      unfold FoldSplit.J_fn; rw [hodd_eq]
      split_ifs with hord
      · have hev := fac.F_even_eq_ge2 hord (delta * √t) (shot fast slow fold delta cap₀ (t, a) v / √t) (1 + v / t) a hrx_v hd_v ha_fac
        rw [harg_y, harg_D, mul_pow, Real.sq_sqrt ht0.le] at hev
        dsimp only [Φ_odd, Φ_beta, Φ_gamma, m]; rw [hev]; ring
      · have hev := fac.F_even_eq_le1 (by omega) (delta * √t) (shot fast slow fold delta cap₀ (t, a) v / √t) (1 + v / t) a hrx_v hd_v ha_fac
        rw [harg_y, harg_D] at hev
        dsimp only [Φ_odd, Φ_beta]; rw [hev]
    have hci (Φ : Plane × Plane → ℝ) (hΦ_c : Continuous Φ) :
        IntervalIntegrable (fun v => Φ ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) *
          sensitivity fast slow fold delta a cap₀ t v) volume (-cap₀) 0 := by
      have hp_c := HasDerivAt.continuousOn arc.equation
      have hs_c := arc.sensitivity_continuous box₀ shape control htcap
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith only [htcap.2, ht0]) fun v hv => ?_
      have harg_c : ContinuousWithinAt (fun x => ((delta * √t, shot fast slow fold delta cap₀ (t, a) x / √t), (1 + x / t, a))) (Icc (-cap₀) 0) v :=
        ((continuousWithinAt_const.prodMk ((hp_c v hv).div_const _))).prodMk
          ((continuousWithinAt_const.add (continuousWithinAt_id.div_const _)).prodMk continuousWithinAt_const)
      exact (hΦ_c.continuousAt.comp_continuousWithinAt harg_c).mul (hs_c v hv)
    unfold Route.frozenSplitAvg responseIntegral A_factor
    have hrew : (∫ v in (-cap₀)..0, s.J_fn (fold + delta * shot fast slow fold delta cap₀ (t, a) v) (instantDrop delta v) a eps *
        sensitivity fast slow fold delta a cap₀ t v) =
        ∫ v in (-cap₀)..0, (if 2 ≤ order then
          (delta ^ 2 * t) ^ order * (Φ_odd ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) * sensitivity fast slow fold delta a cap₀ t v) +
          (eps * (delta ^ 2 * t) ^ m) * (Φ_beta ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) * sensitivity fast slow fold delta a cap₀ t v) +
          (eps * a) * (Φ_gamma ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) * sensitivity fast slow fold delta a cap₀ t v)
        else
          (delta ^ 2 * t) ^ order * (Φ_odd ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) * sensitivity fast slow fold delta a cap₀ t v) +
          eps * (Φ_beta ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) * sensitivity fast slow fold delta a cap₀ t v)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by linarith only [htcap.2, ht0])] at hv
      rw [hpt v hv]; split_ifs <;> ring
    rw [hrew]
    split_ifs with hord
    · rw [intervalIntegral.integral_add
          (((hci Φ_odd hΦo_poly.1.continuous).const_mul _).add ((hci Φ_beta hΦb_poly.1.continuous).const_mul _))
          ((hci Φ_gamma hΦg_poly.1.continuous).const_mul _),
        intervalIntegral.integral_add
          ((hci Φ_odd hΦo_poly.1.continuous).const_mul _) ((hci Φ_beta hΦb_poly.1.continuous).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    · rw [intervalIntegral.integral_add
          ((hci Φ_odd hΦo_poly.1.continuous).const_mul _) ((hci Φ_beta hΦb_poly.1.continuous).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
  have hJ0_ev : ∀ᶠ t in 𝓝 s',
      s.J0_fn (delta ^ 2 * t) a eps =
        if 2 ≤ order then
          (delta ^ 2 * t) ^ order * I_auto s Φ_odd (delta * √t) a +
          (eps * (delta ^ 2 * t) ^ m) * I_auto s Φ_beta (delta * √t) a +
          (eps * a) * I_auto s Φ_gamma (delta * √t) a
        else
          (delta ^ 2 * t) ^ order * I_auto s Φ_odd (delta * √t) a +
          eps * I_auto s Φ_beta (delta * √t) a := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have hdt_pos : 0 < delta ^ 2 * t := by positivity
    have hdt_le : delta ^ 2 * t ≤ min fac.dB s.dMax :=
      (mul_le_mul_of_nonneg_left (by linarith only [ht.2, ht0] : t ≤ cap₀) (sq_nonneg delta)).trans hdp
    have hdt_dMax : delta ^ 2 * t ∈ Ioc 0 s.dMax := ⟨hdt_pos, hdt_le.trans (min_le_right _ _)⟩
    have hdt_dB : delta ^ 2 * t ≤ fac.dB := hdt_le.trans (min_le_left _ _)
    rw [← s.J_integral_eq_J0 shape control hdt_dMax (ha_fac.trans (fac.aB_le.trans (by linarith only [s.aMax_pos])))]
    rw [hIauto_eq Φ_odd hΦo_poly.1.continuous ht0 ht.2,
      hIauto_eq Φ_beta hΦb_poly.1.continuous ht0 ht.2,
      hIauto_eq Φ_gamma hΦg_poly.1.continuous ht0 ht.2]
    have hx_bd {x : ℝ} (hx : x ∈ uIcc (left fast fold (height - delta ^ 2 * t)) (middle fast fold (height - delta ^ 2 * t))) :
        |x - fold| ≤ fac.rxB := by
      have hrt_pos : 0 < delta * √t := by positivity
      have h2r_le : 2 * (delta * √t) ≤ delta * wall cap₀ := by
        have h1 : 2 * √t ≤ wall cap₀ := by
          unfold wall
          have hsq : √t ≤ √(1 + cap₀) := Real.sqrt_le_sqrt (by linarith only [ht.2, ht0])
          nlinarith only [hsq, Real.sqrt_nonneg (1 + cap₀)]
        linarith only [mul_le_mul_of_nonneg_left h1 hd.le]
      have hrt_le : delta * √t ≤ sb.r_0 := by
        have := h2r_le.trans (hw_sb.trans (min_le_left _ _)); linarith only [this, hrt_pos]
      have hsq_rt : (delta * √t) ^ 2 = delta ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht0.le]
      have hl : left fast fold (height - delta ^ 2 * t) = fold + delta * √t * ScaledBox.Y_minus s (delta * √t) := by
        rw [sb.Y_minus_left hrt_pos hrt_le, hsq_rt]
      have hr : middle fast fold (height - delta ^ 2 * t) = fold + delta * √t * ScaledBox.Y_plus s (delta * √t) := by
        rw [sb.Y_plus_middle hrt_pos hrt_le, hsq_rt]
      rw [hl, hr] at hx
      have hYm := (sb.Y_minus_spec shape units (by rwa [abs_of_pos hrt_pos])).2
      have hYp := (sb.Y_plus_spec shape units (by rwa [abs_of_pos hrt_pos])).2
      have hlo_b : -fac.rxB ≤ delta * √t * ScaledBox.Y_minus s (delta * √t) := by
        have h1 : -2 * (delta * √t) ≤ delta * √t * ScaledBox.Y_minus s (delta * √t) := by nlinarith only [hYm.1, hrt_pos]
        linarith only [h1, h2r_le, hw_rxB]
      have hhi_b : delta * √t * ScaledBox.Y_plus s (delta * √t) ≤ fac.rxB := by
        have h1 : delta * √t * ScaledBox.Y_plus s (delta * √t) ≤ 2 * (delta * √t) := by nlinarith only [hYp.2, hrt_pos]
        linarith only [h1, h2r_le, hw_rxB]
      have hord_lr : fold + delta * √t * ScaledBox.Y_minus s (delta * √t) ≤
          fold + delta * √t * ScaledBox.Y_plus s (delta * √t) := by
        nlinarith only [hYm.2, hYp.1, hrt_pos]
      rw [uIcc_of_le hord_lr] at hx
      exact abs_le.mpr ⟨by linarith only [hx.1, hlo_b], by linarith only [hx.2, hhi_b]⟩
    have hci (Φ : Plane × Plane → ℝ) (hΦ_c : Continuous Φ) :
        IntervalIntegrable (fun x => Φ ((delta * √t, (x - fold) / (delta * √t)), (0, a))) volume
          (left fast fold (height - delta ^ 2 * t)) (middle fast fold (height - delta ^ 2 * t)) :=
      (hΦ_c.comp ((continuous_const.prodMk ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).intervalIntegrable _ _
    have hpt (x : ℝ) (hx : x ∈ uIcc (left fast fold (height - delta ^ 2 * t)) (middle fast fold (height - delta ^ 2 * t))) :
        s.J_fn x (delta ^ 2 * t) a eps =
          if 2 ≤ order then
            (delta ^ 2 * t) ^ order * Φ_odd ((delta * √t, (x - fold) / (delta * √t)), (0, a)) +
            (eps * (delta ^ 2 * t) ^ m) * Φ_beta ((delta * √t, (x - fold) / (delta * √t)), (0, a)) +
            (eps * a) * Φ_gamma ((delta * √t, (x - fold) / (delta * √t)), (0, a))
          else
            (delta ^ 2 * t) ^ order * Φ_odd ((delta * √t, (x - fold) / (delta * √t)), (0, a)) +
            eps * Φ_beta ((delta * √t, (x - fold) / (delta * √t)), (0, a)) := by
      have hrt_pos : 0 < delta * √t := by positivity
      have hsq_rt : (delta * √t) ^ 2 = delta ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht0.le]
      have harg_x : fold + (delta * √t) * ((x - fold) / (delta * √t)) = x := by field_simp [hrt_pos.ne']; ring
      have hrx_x : |(delta * √t) * ((x - fold) / (delta * √t))| ≤ fac.rxB := by
        have : (delta * √t) * ((x - fold) / (delta * √t)) = x - fold := by field_simp [hrt_pos.ne']
        rw [this]; exact hx_bd hx
      have hd_x : |(delta * √t) ^ 2 * (1 - 0)| ≤ fac.dB := by
        rw [sub_zero, mul_one, hsq_rt, abs_of_pos hdt_pos]; exact hdt_dB
      have hodd_eq := fac.F_odd_eq (delta * √t) ((x - fold) / (delta * √t)) a hrx_x ha_fac
      rw [harg_x, hsq_rt] at hodd_eq
      unfold FoldSplit.J_fn; rw [hodd_eq]
      split_ifs with hord
      · have hev := fac.F_even_eq_ge2 hord (delta * √t) ((x - fold) / (delta * √t)) 0 a hrx_x hd_x ha_fac
        rw [harg_x, sub_zero, mul_one, hsq_rt] at hev
        dsimp only [Φ_odd, Φ_beta, Φ_gamma, m]; rw [hev]; ring
      · have hev := fac.F_even_eq_le1 (by omega) (delta * √t) ((x - fold) / (delta * √t)) 0 a hrx_x hd_x ha_fac
        rw [harg_x, sub_zero, mul_one, hsq_rt] at hev
        dsimp only [Φ_odd, Φ_beta]; rw [hev]
    have hcongr := intervalIntegral.integral_congr (μ := volume) hpt
    rw [hcongr]
    split_ifs with hord
    · rw [intervalIntegral.integral_add
          (((hci Φ_odd hΦo_poly.1.continuous).const_mul _).add ((hci Φ_beta hΦb_poly.1.continuous).const_mul _))
          ((hci Φ_gamma hΦg_poly.1.continuous).const_mul _),
        intervalIntegral.integral_add
          ((hci Φ_odd hΦo_poly.1.continuous).const_mul _) ((hci Φ_beta hΦb_poly.1.continuous).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    · rw [intervalIntegral.integral_add
          ((hci Φ_odd hΦo_poly.1.continuous).const_mul _) ((hci Φ_beta hΦb_poly.1.continuous).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
  have havg_cd : ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a) s' := by
    by_cases hord : 2 ≤ order
    · have hev : Route.frozenSplitAvg s cap₀ delta a =ᶠ[𝓝 s'] fun t =>
          (delta ^ 2 * t) ^ order * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_odd delta a cap₀ t +
          (eps * (delta ^ 2 * t) ^ m) * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_beta delta a cap₀ t +
          (eps * a) * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_gamma delta a cap₀ t :=
        hsplit_ev.mono fun t ht => by simp only [hord, ↓reduceIte] at ht; exact ht
      exact ((((hpow_cd order).mul ho.1).add (((contDiffAt_const (c := eps)).mul (hpow_cd m)).mul hb.1)).add
        ((contDiffAt_const (c := eps * a)).mul hg.1)).congr_of_eventuallyEq hev
    · have hev : Route.frozenSplitAvg s cap₀ delta a =ᶠ[𝓝 s'] fun t =>
          (delta ^ 2 * t) ^ order * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_odd delta a cap₀ t +
          eps * A_factor (fast := fast) (slow := slow) (fold := fold) Φ_beta delta a cap₀ t :=
        hsplit_ev.mono fun t ht => by simp only [hord, ↓reduceIte] at ht; exact ht
      exact (((hpow_cd order).mul ho.1).add ((contDiffAt_const (c := eps)).mul hb.1)).congr_of_eventuallyEq hev
  refine ⟨havg_cd, fun k hk => ?_⟩
  have hτ_pos : 0 < tau s' := by unfold tau; positivity
  have herr_nn : 0 ≤ err := by dsimp only [err]; positivity
  let f_o : ℝ → ℝ := fun t => A_factor (fast := fast) (slow := slow) (fold := fold) Φ_odd delta a cap₀ t - I_auto s Φ_odd (delta * √t) a
  let f_b : ℝ → ℝ := fun t => A_factor (fast := fast) (slow := slow) (fold := fold) Φ_beta delta a cap₀ t - I_auto s Φ_beta (delta * √t) a
  let f_g : ℝ → ℝ := fun t => A_factor (fast := fast) (slow := slow) (fold := fold) Φ_gamma delta a cap₀ t - I_auto s Φ_gamma (delta * √t) a
  have hfo_cd : ContDiffAt ℝ 2 f_o s' := ho.1.sub (hIauto_cd Φ_odd hΦo_poly.1)
  have hfb_cd : ContDiffAt ℝ 2 f_b s' := hb.1.sub (hIauto_cd Φ_beta hΦb_poly.1)
  have hfg_cd : ContDiffAt ℝ 2 f_g s' := hg.1.sub (hIauto_cd Φ_gamma hΦg_poly.1)
  have hto := logOp_iter_mul_le2_cd (hpow_cd order) hfo_cd
    (A := ((order : ℝ) ^ 2 + 1) * d ^ order) (B := C_o * err)
    (by positivity) (by positivity) (fun j hj => hpow_bd order j hj) (fun j hj => ho.2 j hj) hk
  have htg : |logOp^[k] (fun t => (eps * a) * f_g t) s'| ≤
      4 * (if s.A_coeff 1 = 0 then 0 else eps * |a|) * (C_g * err) := by
    by_cases hA1 : s.A_coeff 1 = 0
    · have hΦg0 : Φ_gamma = 0 := by
        funext q; dsimp only [Φ_gamma]; exact fac.F_gamma_zero_of_A1 hA1 q.1.1 q.1.2 q.2.1 q.2.2
      have hfg0 : f_g = fun _ => 0 := by
        funext t; dsimp only [f_g]; rw [hΦg0]
        simp [A_factor, I_auto]
      have hzero : (fun t => (eps * a) * f_g t) = fun _ => 0 := by funext t; rw [hfg0]; ring
      rw [hzero, ite_eq_left hA1]
      have hlog0 : logOp^[k] (fun _ : ℝ => (0 : ℝ)) s' = 0 := by
        match k with
        | 0 => simp [logOp_zero]
        | 1 => simp [logOp]
        | 2 =>
          change s' * deriv (fun t => t * deriv (fun _ => (0 : ℝ)) t) s' = 0
          simp
      rw [hlog0, abs_zero]; simp
    · rw [ite_eq_right hA1]
      exact logOp_iter_mul_le2_cd (contDiffAt_const (c := eps * a)) hfg_cd
        (A := eps * |a|) (B := C_g * err)
        (by positivity) (by positivity)
        (fun j hj => (hconst_bd (eps * a) j hj).trans_eq (by rw [abs_mul, abs_of_pos (by positivity : 0 < eps)]))
        (fun j hj => hg.2 j hj) hk
  by_cases hord : 2 ≤ order
  · simp only [hord, ↓reduceIte]
    have hdiff_ev : (fun t => Route.frozenSplitAvg s cap₀ delta a t - s.J0_fn (delta ^ 2 * t) a eps) =ᶠ[𝓝 s']
        fun t => ((delta ^ 2 * t) ^ order * f_o t + (eps * (delta ^ 2 * t) ^ m) * f_b t) + (eps * a) * f_g t :=
      (hsplit_ev.and hJ0_ev).mono fun t ⟨h1, h2⟩ => by
        dsimp only; simp only [hord, ↓reduceIte] at h1 h2; rw [h1, h2]; dsimp only [f_o, f_b, f_g]; ring
    have heps_pow_cd : ContDiffAt ℝ 2 (fun t : ℝ => eps * (delta ^ 2 * t) ^ m) s' :=
      (contDiffAt_const (c := eps)).mul (hpow_cd m)
    have htb := logOp_iter_mul_le2_cd heps_pow_cd hfb_cd
      (A := ((m : ℝ) ^ 2 + 1) * (eps * d ^ m)) (B := C_b * err)
      (by positivity) (by positivity)
      (fun j hj => by
        have hconst_m := logOp_iter_const_mul_cd eps (hpow_cd m) hj
        rw [hconst_m, abs_mul, abs_of_pos (by positivity : 0 < eps)]
        have hp := hpow_bd m j hj
        exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ eps)).trans_eq (by ring))
      (fun j hj => hb.2 j hj) hk
    rw [(logOp_iter_congr hdiff_ev k).eq_of_nhds,
      logOp_iter_add_cd (f := fun t => (delta ^ 2 * t) ^ order * f_o t + (eps * (delta ^ 2 * t) ^ m) * f_b t)
        (g := fun t => (eps * a) * f_g t)
        (((hpow_cd order).mul hfo_cd).add (heps_pow_cd.mul hfb_cd))
        ((contDiffAt_const (c := eps * a)).mul hfg_cd) hk,
      logOp_iter_add_cd (f := fun t => (delta ^ 2 * t) ^ order * f_o t)
        (g := fun t => (eps * (delta ^ 2 * t) ^ m) * f_b t)
        ((hpow_cd order).mul hfo_cd) (heps_pow_cd.mul hfb_cd) hk]
    have htri : |logOp^[k] (fun t => (delta ^ 2 * t) ^ order * f_o t) s' +
          logOp^[k] (fun t => eps * (delta ^ 2 * t) ^ m * f_b t) s' +
          logOp^[k] (fun t => eps * a * f_g t) s'| ≤
        |logOp^[k] (fun t => (delta ^ 2 * t) ^ order * f_o t) s'| +
          |logOp^[k] (fun t => eps * (delta ^ 2 * t) ^ m * f_b t) s'| +
          |logOp^[k] (fun t => eps * a * f_g t) s'| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hC_o_le : 4 * ((order : ℝ) ^ 2 + 1) * C_o ≤ C_p :=
      (by nlinarith only [hCb, hCg, (sq_nonneg (m : ℝ))] :
        4 * ((order : ℝ) ^ 2 + 1) * C_o ≤ 4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)).trans (le_max_left _ _)
    have hC_b_le : 4 * ((m : ℝ) ^ 2 + 1) * C_b ≤ C_p :=
      (by nlinarith only [hCo, hCg, (sq_nonneg (order : ℝ))] :
        4 * ((m : ℝ) ^ 2 + 1) * C_b ≤ 4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)).trans (le_max_left _ _)
    have hC_g_le : 4 * C_g ≤ C_p :=
      (by nlinarith only [hCo, hCb, (sq_nonneg (order : ℝ)), (sq_nonneg (m : ℝ))] :
        4 * C_g ≤ 4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)).trans (le_max_left _ _)
    have hγ_nn : 0 ≤ (if s.A_coeff 1 = 0 then (0 : ℝ) else eps * |a|) := by
      split_ifs <;> positivity
    calc _ ≤ 4 * (((order : ℝ) ^ 2 + 1) * d ^ order) * (C_o * err) +
              4 * (((m : ℝ) ^ 2 + 1) * (eps * d ^ m)) * (C_b * err) +
              4 * (if s.A_coeff 1 = 0 then 0 else eps * |a|) * (C_g * err) := htri.trans (add_le_add (add_le_add hto htb) htg)
      _ = (4 * ((order : ℝ) ^ 2 + 1) * C_o) * (d ^ order * err) +
          (4 * ((m : ℝ) ^ 2 + 1) * C_b) * (eps * d ^ m * err) +
          (4 * C_g) * ((if s.A_coeff 1 = 0 then 0 else eps * |a|) * err) := by ring
      _ ≤ C_p * (d ^ order * err) + C_p * (eps * d ^ m * err) + C_p * ((if s.A_coeff 1 = 0 then 0 else eps * |a|) * err) := by gcongr
      _ = C_p * (d ^ order + eps * d ^ m + if s.A_coeff 1 = 0 then 0 else eps * |a|) * err := by ring
  · simp only [hord, ↓reduceIte]
    have hdiff_ev : (fun t => Route.frozenSplitAvg s cap₀ delta a t - s.J0_fn (delta ^ 2 * t) a eps) =ᶠ[𝓝 s']
        fun t => (delta ^ 2 * t) ^ order * f_o t + eps * f_b t :=
      (hsplit_ev.and hJ0_ev).mono fun t ⟨h1, h2⟩ => by
        dsimp only; simp only [hord, ↓reduceIte] at h1 h2; rw [h1, h2]; dsimp only [f_o, f_b]; ring
    have htb := logOp_iter_mul_le2_cd (contDiffAt_const (c := eps)) hfb_cd
      (A := eps) (B := C_b * err)
      (by positivity) (by positivity)
      (fun j hj => (hconst_bd eps j hj).trans_eq (abs_of_pos (by positivity : 0 < eps)))
      (fun j hj => hb.2 j hj) hk
    rw [(logOp_iter_congr hdiff_ev k).eq_of_nhds,
      logOp_iter_add_cd (f := fun t => (delta ^ 2 * t) ^ order * f_o t)
        (g := fun t => eps * f_b t)
        ((hpow_cd order).mul hfo_cd) ((contDiffAt_const (c := eps)).mul hfb_cd) hk]
    have hC_o_le : 4 * ((order : ℝ) ^ 2 + 1) * C_o ≤ C_p :=
      (by nlinarith only [hCb, hCg, (sq_nonneg (m : ℝ))] :
        4 * ((order : ℝ) ^ 2 + 1) * C_o ≤ 4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)).trans (le_max_left _ _)
    have hC_b_le : 4 * C_b ≤ C_p :=
      (by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
        have ho0 : (0 : ℝ) ≤ (order : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hCo, hCb, hCg, hm0, ho0] :
        4 * C_b ≤ 4 * (((order : ℝ) ^ 2 + 1) * C_o + ((m : ℝ) ^ 2 + 1) * C_b + C_g)).trans (le_max_left _ _)
    calc _ ≤ 4 * (((order : ℝ) ^ 2 + 1) * d ^ order) * (C_o * err) +
              4 * eps * (C_b * err) := (abs_add_le _ _).trans (add_le_add hto htb)
      _ = (4 * ((order : ℝ) ^ 2 + 1) * C_o) * (d ^ order * err) +
          (4 * C_b) * (eps * err) := by ring
      _ ≤ C_p * (d ^ order * err) + C_p * (eps * err) := by gcongr
      _ = C_p * (d ^ order + eps) * err := by ring

end CutoffAndDefs

/-! ### Section 3A: `E_a` regularity, 1D `dirDeriv` helpers, and homogeneous ODE bounds -/

section Section3A

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

theorem FoldSplit.E_a_cd (s : FoldSplit fast slow fold height order coeff) :
    ContDiff ℝ ((2 * order + 11 : ℕ) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => s.E_a p.1.1 p.1.2 p.2) := by
  have hd1 := s.A_a_deriv1_cd
  have hfam : ContDiff ℝ ((2 * order + 11 : ℕ) : WithTop ℕ∞) (fun data : ((ℝ × ℝ) × ℝ) × ℝ =>
      deriv (fun t => s.A_a t data.1.2) (data.1.1.2 + data.2 * (data.1.1.1 - data.1.1.2))) :=
    hd1.comp ((contDiff_fst.fst.snd.add (contDiff_snd.mul (contDiff_fst.fst.fst.sub contDiff_fst.fst.snd))).prodMk
      contDiff_fst.snd)
  have hrew : (fun p : (ℝ × ℝ) × ℝ => s.E_a p.1.1 p.1.2 p.2) =
      fun p => ∫ u in (0 : ℝ)..1, deriv (fun t => s.A_a t p.2) (p.1.2 + u * (p.1.1 - p.1.2)) := by
    funext ⟨⟨U, D⟩, a⟩
    exact Higher.dslope_integral_nat (n := 2 * order + 11)
      (s.A_a_cd.comp (contDiff_id.prodMk contDiff_const)) D U
  rw [hrew]; exact hfam.parametric_intervalIntegral

theorem iteratedDeriv_mul_le2_cd {f g : ℝ → ℝ} {s₀ A B : ℝ}
    (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfb : ∀ k ≤ 2, |iteratedDeriv k f s₀| ≤ A)
    (hgb : ∀ k ≤ 2, |iteratedDeriv k g s₀| ≤ B) :
    ∀ k ≤ 2, |iteratedDeriv k (fun t => f t * g t) s₀| ≤ 4 * A * B := by
  intro k hk
  have hf1 : DifferentiableAt ℝ f s₀ := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g s₀ := hg.differentiableAt (by norm_num)
  match k with
  | 0 =>
    rw [iteratedDeriv_zero, abs_mul]
    have h0f : |f s₀| ≤ A := by simpa only [iteratedDeriv_zero] using hfb 0 (by omega)
    have h0g : |g s₀| ≤ B := by simpa only [iteratedDeriv_zero] using hgb 0 (by omega)
    calc |f s₀| * |g s₀| ≤ A * B := mul_le_mul h0f h0g (abs_nonneg _) hA
      _ ≤ 4 * A * B := by nlinarith only [mul_nonneg hA hB]
  | 1 =>
    rw [iteratedDeriv_one, (hf1.hasDerivAt.fun_mul hg1.hasDerivAt).deriv]
    have h0f : |f s₀| ≤ A := by simpa only [iteratedDeriv_zero] using hfb 0 (by omega)
    have h1f : |deriv f s₀| ≤ A := by simpa only [iteratedDeriv_one] using hfb 1 (by omega)
    have h0g : |g s₀| ≤ B := by simpa only [iteratedDeriv_zero] using hgb 0 (by omega)
    have h1g : |deriv g s₀| ≤ B := by simpa only [iteratedDeriv_one] using hgb 1 (by omega)
    calc |deriv f s₀ * g s₀ + f s₀ * deriv g s₀|
        ≤ |deriv f s₀| * |g s₀| + |f s₀| * |deriv g s₀| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ A * B + A * B := add_le_add (mul_le_mul h1f h0g (abs_nonneg _) hA)
          (mul_le_mul h0f h1g (abs_nonneg _) hA)
      _ ≤ 4 * A * B := by nlinarith only [mul_nonneg hA hB]
  | 2 =>
    have hf_ev := hf.eventually (by norm_num)
    have hg_ev := hg.eventually (by norm_num)
    have heq_d : deriv (fun t => f t * g t) =ᶠ[𝓝 s₀] fun t => deriv f t * g t + f t * deriv g t :=
      (hf_ev.and hg_ev).mono fun t ⟨hft, hgt⟩ =>
        ((hft.differentiableAt (by norm_num)).hasDerivAt.fun_mul
          (hgt.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hcd_deriv {h : ℝ → ℝ} (hh : ContDiffAt ℝ 2 h s₀) : DifferentiableAt ℝ (deriv h) s₀ := by
      have heq : deriv h = fun t => fderiv ℝ h t 1 := by funext t; rw [fderiv_eq_smul_deriv, one_smul]
      rw [heq]
      exact ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hdf1 : DifferentiableAt ℝ (deriv f) s₀ := hcd_deriv hf
    have hdg1 : DifferentiableAt ℝ (deriv g) s₀ := hcd_deriv hg
    have hd2 := ((hdf1.hasDerivAt.fun_mul hg1.hasDerivAt).fun_add (hf1.hasDerivAt.fun_mul hdg1.hasDerivAt)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq_d.deriv_eq]
    rw [show (fun t => deriv f t * g t + f t * deriv g t) = _ from rfl, hd2]
    have h0f : |f s₀| ≤ A := by simpa only [iteratedDeriv_zero] using hfb 0 (by omega)
    have h1f : |deriv f s₀| ≤ A := by simpa only [iteratedDeriv_one] using hfb 1 (by omega)
    have h2f : |deriv (deriv f) s₀| ≤ A := by
      have := hfb 2 (by omega); rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at this
    have h0g : |g s₀| ≤ B := by simpa only [iteratedDeriv_zero] using hgb 0 (by omega)
    have h1g : |deriv g s₀| ≤ B := by simpa only [iteratedDeriv_one] using hgb 1 (by omega)
    have h2g : |deriv (deriv g) s₀| ≤ B := by
      have := hgb 2 (by omega); rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at this
    calc |(deriv (deriv f) s₀ * g s₀ + deriv f s₀ * deriv g s₀) +
            (deriv f s₀ * deriv g s₀ + f s₀ * deriv (deriv g) s₀)|
        ≤ |deriv (deriv f) s₀| * |g s₀| + |deriv f s₀| * |deriv g s₀| +
          (|deriv f s₀| * |deriv g s₀| + |f s₀| * |deriv (deriv g) s₀|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          · exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ A * B + A * B + (A * B + A * B) := add_le_add
          (add_le_add (mul_le_mul h2f h0g (abs_nonneg _) hA) (mul_le_mul h1f h1g (abs_nonneg _) hA))
          (add_le_add (mul_le_mul h1f h1g (abs_nonneg _) hA) (mul_le_mul h0f h2g (abs_nonneg _) hA))
      _ = 4 * A * B := by ring

theorem dirDeriv_replicate_one_eq_iteratedDeriv {f : ℝ → ℝ} {p : ℝ}
    (hf : SmoothAt f p) (k : ℕ) :
    dirDeriv (List.replicate k (1 : ℝ)) f p = iteratedDeriv k f p := by
  induction k generalizing p with
  | zero => simp [dirDeriv]
  | succ k ih =>
    have hsm := dirDeriv_smooth (vs := List.replicate k (1 : ℝ)) hf
    have heq : dirDeriv (List.replicate k (1 : ℝ)) f =ᶠ[𝓝 p] iteratedDeriv k f :=
      hf.eventually.mono fun x hx => ih hx
    rw [List.replicate_succ, iteratedDeriv_succ, ← heq.deriv_eq]
    change fderiv ℝ (dirDeriv (List.replicate k (1 : ℝ)) f) p 1 = _
    rw [fderiv_eq_smul_deriv, one_smul]

theorem prodNorm_replicate_one (k : ℕ) : prodNorm (List.replicate k (1 : ℝ)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, prodNorm_cons, ih]

theorem partialXY_zero_eq_iteratedDeriv {F : Plane → ℝ} {p : Plane}
    (hF : SmoothAt F p) (k : ℕ) :
    partialXY k 0 F p = iteratedDeriv k (fun t => F (t, p.2)) p.1 := by
  unfold partialXY partialList
  rw [List.replicate_zero, List.append_nil]
  induction k generalizing p with
  | zero => simp [dirDeriv]
  | succ k ih =>
    have hsm := dirDeriv_smooth (vs := List.replicate k ((1 : ℝ), (0 : ℝ))) hF
    have heq : (fun t : ℝ => dirDeriv (List.replicate k ((1 : ℝ), (0 : ℝ))) F (t, p.2)) =ᶠ[𝓝 p.1]
        iteratedDeriv k (fun t => F (t, p.2)) := by
      have ht : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 p.1) (𝓝 p) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (ht.eventually hF.eventually).mono fun t hFt => ih hFt
    rw [List.replicate_succ, iteratedDeriv_succ, ← heq.deriv_eq]
    have hc := (hsm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact hc.deriv.symm

theorem lowerComp_indep_le3 {H g : ℝ → ℝ} {p : ℝ}
    (hH : SmoothAt H (g p)) (hg : SmoothAt g p) :
    lowerComp (fun qz : ℝ × ℝ => H qz.2) (List.replicate 1 (1 : ℝ)) g p = 0 ∧
    lowerComp (fun qz : ℝ × ℝ => H qz.2) (List.replicate 2 (1 : ℝ)) g p =
      iteratedDeriv 2 H (g p) * (deriv g p) ^ 2 ∧
    lowerComp (fun qz : ℝ × ℝ => H qz.2) (List.replicate 3 (1 : ℝ)) g p =
      3 * iteratedDeriv 2 H (g p) * deriv g p * iteratedDeriv 2 g p +
      iteratedDeriv 3 H (g p) * (deriv g p) ^ 3 := by
  have hcomp_sm : SmoothAt (fun q : ℝ => H (g q)) p := hH.comp hg
  have hd_ev : ∀ᶠ x in 𝓝 p, SmoothAt H (g x) ∧ SmoothAt g x :=
    ((hg.self.continuousAt.tendsto.eventually hH.eventually).and hg.eventually)
  have hd1_ev : deriv (fun q => H (g q)) =ᶠ[𝓝 p] fun q => deriv H (g q) * deriv g q :=
    hd_ev.mono fun x ⟨hHx, hgx⟩ =>
      ((hHx.self.differentiableAt (by simp)).hasDerivAt.comp x (hgx.self.differentiableAt (by simp)).hasDerivAt).deriv
  have hd2_ev : iteratedDeriv 2 (fun q => H (g q)) =ᶠ[𝓝 p]
      fun q => deriv H (g q) * iteratedDeriv 2 g q + iteratedDeriv 2 H (g q) * (deriv g q) ^ 2 := by
    have hnear : ∀ᶠ x in 𝓝 p, deriv (fun q => H (g q)) =ᶠ[𝓝 x] fun q => deriv H (g q) * deriv g q :=
      hd1_ev.eventuallyEq_nhds
    filter_upwards [hnear, hd_ev] with x hnx ⟨hHx, hgx⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hnx.deriv_eq]
    have h1 := ((hHx.deriv.self.differentiableAt (by simp)).hasDerivAt.comp x
      (hgx.self.differentiableAt (by simp)).hasDerivAt).fun_mul (hgx.deriv.self.differentiableAt (by simp)).hasDerivAt
    have h1d : deriv (fun q => deriv H (g q) * deriv g q) x =
        deriv (deriv H) (g x) * deriv g x * deriv g x + deriv H (g x) * deriv (deriv g) x := h1.deriv
    rw [h1d]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerComp
    rw [dirDeriv_replicate_one_eq_iteratedDeriv hcomp_sm 1, dirDeriv_replicate_one_eq_iteratedDeriv hg 1,
      iteratedDeriv_one, iteratedDeriv_one, hd1_ev.self_of_nhds]
    ring
  · unfold lowerComp
    rw [dirDeriv_replicate_one_eq_iteratedDeriv hcomp_sm 2, dirDeriv_replicate_one_eq_iteratedDeriv hg 2,
      hd2_ev.self_of_nhds]
    ring
  · unfold lowerComp
    rw [dirDeriv_replicate_one_eq_iteratedDeriv hcomp_sm 3, dirDeriv_replicate_one_eq_iteratedDeriv hg 3]
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_ev.deriv_eq]
    have hH1 : DifferentiableAt ℝ (deriv H) (g p) := hH.deriv.self.differentiableAt (by simp)
    have hH2_eq : iteratedDeriv 2 H = deriv (deriv H) := by
      funext y; simp [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
    have hH2 : DifferentiableAt ℝ (iteratedDeriv 2 H) (g p) := by
      rw [hH2_eq]; exact hH.deriv.deriv.self.differentiableAt (by simp)
    have hg1 : DifferentiableAt ℝ (deriv g) p := hg.deriv.self.differentiableAt (by simp)
    have hg2_eq : iteratedDeriv 2 g = deriv (deriv g) := by
      funext y; simp [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
    have hg2 : DifferentiableAt ℝ (iteratedDeriv 2 g) p := by
      rw [hg2_eq]; exact hg.deriv.deriv.self.differentiableAt (by simp)
    have hd3 := ((hH1.hasDerivAt.comp p (hg.self.differentiableAt (by simp)).hasDerivAt).fun_mul hg2.hasDerivAt).fun_add
      ((hH2.hasDerivAt.comp p (hg.self.differentiableAt (by simp)).hasDerivAt).fun_mul
        ((hg1.hasDerivAt.fun_pow 2)))
    have hd3d : deriv (fun q => deriv H (g q) * iteratedDeriv 2 g q + iteratedDeriv 2 H (g q) * deriv g q ^ 2) p =
        (deriv (deriv H) (g p) * deriv g p * iteratedDeriv 2 g p + deriv H (g p) * deriv (iteratedDeriv 2 g) p) +
        (deriv (iteratedDeriv 2 H) (g p) * deriv g p * deriv g p ^ 2 +
          iteratedDeriv 2 H (g p) * ((2 : ℕ) * deriv g p ^ (2 - 1) * deriv (deriv g) p)) := by
      simpa only [Function.comp_def] using hd3.deriv
    rw [hd3d]
    have hH2' : deriv (deriv H) (g p) = iteratedDeriv 2 H (g p) := congrFun hH2_eq.symm (g p)
    have hH3' : deriv (iteratedDeriv 2 H) (g p) = iteratedDeriv 3 H (g p) :=
      (congrFun (iteratedDeriv_succ (n := 2) (f := H)) (g p)).symm
    have hg2' : deriv (deriv g) p = iteratedDeriv 2 g p := congrFun hg2_eq.symm p
    have hg3' : deriv (iteratedDeriv 2 g) p = iteratedDeriv 3 g p :=
      (congrFun (iteratedDeriv_succ (n := 2) (f := g)) p).symm
    rw [hH2', hH3', hg2', hg3']; ring

/-- Homogeneous 1D variation bound for an `s'`-independent ODE `∂_τ u(s', τ) = G(τ, u(s', τ))` on `[0, L]`.
Because `G` does not depend on `q`, the exponentially small initial bound `I₀ ≤ 1` factors out linearly
for all three orders `k = 1, 2, 3`. -/
theorem homogeneous_ode_deriv_le3 {u : ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ} {p L B M I₀ : ℝ}
    (hL : 0 ≤ L) (hB : 1 ≤ B) (hM : 0 ≤ M) (hI₀ : 0 ≤ I₀) (hI₁ : I₀ ≤ 1)
    (hu : ∀ τ ∈ Icc (0 : ℝ) L, SmoothAt u (p, τ))
    (hG : ∀ τ ∈ Icc (0 : ℝ) L, SmoothAt G (τ, u (p, τ)))
    (hode : ∀ τ ∈ Icc (0 : ℝ) L, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => u (q, s)) (G (τ, u (q, τ))) τ)
    (hker : ∀ τ₁ ∈ Icc (0 : ℝ) L, ∀ τ₂ ∈ Icc τ₁ L,
      Real.exp (∫ σ in τ₁..τ₂, deriv (fun y => G (σ, y)) (u (p, σ))) ≤ B)
    (hbG : ∀ τ ∈ Icc (0 : ℝ) L, ∀ β : ℕ, 1 ≤ β → β ≤ 3 →
      |iteratedDeriv β (fun y => G (τ, y)) (u (p, τ))| ≤ M)
    (hbInit : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |iteratedDeriv k (fun q => u (q, 0)) p| ≤ I₀) :
    let C₁ : ℝ := B
    let C₂ : ℝ := B + B ^ 3 * L * M
    let C₃ : ℝ := B + B * L * M * (3 * B * C₂ + B ^ 3)
    ∀ τ ∈ Icc (0 : ℝ) L,
      |iteratedDeriv 1 (fun q => u (q, τ)) p| ≤ C₁ * I₀ ∧
      |iteratedDeriv 2 (fun q => u (q, τ)) p| ≤ C₂ * I₀ ∧
      |iteratedDeriv 3 (fun q => u (q, τ)) p| ≤ C₃ * I₀ := by
  intro C₁ C₂ C₃
  let G' : (ℝ × ℝ) × ℝ → ℝ := fun qτy => G (qτy.1.2, qτy.2)
  have hG'_sm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : SmoothAt G' ((p, τ), u (p, τ)) :=
    (hG τ hτ).comp (f := fun qτy : (ℝ × ℝ) × ℝ => (qτy.1.2, qτy.2))
      ((SmoothAt.of_contDiff (contDiff_snd.comp contDiff_fst)).prodMk (SmoothAt.of_contDiff contDiff_snd))
  have hode' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun s => u (q, s)) (G' ((q, τ), u (q, τ))) τ := hode τ hτ
  have hu_q (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : SmoothAt (fun q : ℝ => u (q, τ)) p :=
    (hu τ hτ).comp (f := fun q : ℝ => (q, τ)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ p))
  have hG_y (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : SmoothAt (fun y : ℝ => G (τ, y)) (u (p, τ)) :=
    (hG τ hτ).comp (f := fun y : ℝ => (τ, y)) ((SmoothAt.const τ _).prodMk (SmoothAt.of_contDiff contDiff_id))
  have hstep (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) {F : ℝ} (hF : 0 ≤ F)
      (hfl : ∀ σ ∈ Icc (0 : ℝ) τ,
        |lowerComp (fun qz : ℝ × ℝ => G' ((qz.1, σ), qz.2)) (List.replicate k (1 : ℝ)) (fun q => u (q, σ)) p| ≤ F) :
      |iteratedDeriv k (fun q => u (q, τ)) p| ≤ B * I₀ + B * L * F := by
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) L := Icc_subset_Icc_right hτ.2
    have hne : List.replicate k (1 : ℝ) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    have hbd := dirDeriv_ode_forward_bound (u := u) (G := G') (p := p) (a := 0) (b := τ)
      (vs := List.replicate k (1 : ℝ)) hτ.1 hne (fun σ hσ => hu σ (hsub hσ))
      (fun σ hσ => hG'_sm σ (hsub hσ)) (fun σ hσ => hode' σ (hsub hσ))
    rw [dirDeriv_replicate_one_eq_iteratedDeriv (hu_q τ hτ) k,
      dirDeriv_replicate_one_eq_iteratedDeriv (hu_q 0 (left_mem_Icc.mpr hL)) k] at hbd
    have hinit : Real.exp (∫ σ in (0 : ℝ)..τ, deriv (fun y => G' ((p, σ), y)) (u (p, σ))) *
        |iteratedDeriv k (fun q => u (q, 0)) p| ≤ B * I₀ :=
      mul_le_mul (hker 0 (left_mem_Icc.mpr hL) τ ⟨hτ.1, hτ.2⟩)
        (hbInit k hk1 hk3) (abs_nonneg _) (by linarith only [hB])
    have hint_le : (∫ σ in (0 : ℝ)..τ, Real.exp (∫ s in σ..τ, deriv (fun y => G' ((p, s), y)) (u (p, s))) *
          |lowerComp (fun qz : ℝ × ℝ => G' ((qz.1, σ), qz.2)) (List.replicate k (1 : ℝ)) (fun q => u (q, σ)) p|) ≤
        ∫ _ in (0 : ℝ)..τ, B * F := by
      refine intervalIntegral.integral_mono_on hτ.1 ?_ intervalIntegrable_const fun σ hσ => ?_
      · have hr_c : ContinuousOn (fun s => deriv (fun y => G (s, y)) (u (p, s))) (Icc (0 : ℝ) τ) := fun s hs => by
          have hs_e := evalPartial_smooth (G := G') (α := []) (β := 1) (hG'_sm s (hsub hs))
          have hcomp := hs_e.self.continuousAt.comp (f := fun t : ℝ => ((p, t), u (p, t)))
            ((continuousAt_const.prodMk continuousAt_id).prodMk
              ((hu s (hsub hs)).self.continuousAt.comp (f := fun t : ℝ => (p, t))
                (continuousAt_const.prodMk continuousAt_id)))
          exact (show (fun t => evalPartial G' [] 1 (p, t) (u (p, t))) =
            fun t => deriv (fun y => G (t, y)) (u (p, t)) by funext t; simp [evalPartial, dirDeriv, iteratedDeriv_one, G'])
            ▸ hcomp.continuousWithinAt
        have hP : ContinuousOn (fun σ => ∫ s in σ..τ, deriv (fun y => G (s, y)) (u (p, s))) (Icc (0 : ℝ) τ) := by
          have hi : IntegrableOn (fun s => deriv (fun y => G (s, y)) (u (p, s))) (uIcc (0 : ℝ) τ) volume := by
            rw [uIcc_of_le hτ.1]; exact hr_c.integrableOn_compact isCompact_Icc
          have hp := intervalIntegral.continuousOn_primitive_interval (a := 0) hi
          rw [uIcc_of_le hτ.1] at hp
          exact ((continuousOn_const (c := ∫ s in (0 : ℝ)..τ, deriv (fun y => G (s, y)) (u (p, s)))).sub hp).congr fun x hx => by
            have h1 := hi.mono_set (s := uIcc 0 x) (by rw [uIcc_of_le hx.1, uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hx.2)
            have h2 := hi.mono_set (s := uIcc x τ) (by rw [uIcc_of_le hx.2, uIcc_of_le hτ.1]; exact Icc_subset_Icc_left hx.1)
            change (∫ s in x..τ, deriv (fun y => G (s, y)) (u (p, s))) =
              (∫ s in (0 : ℝ)..τ, deriv (fun y => G (s, y)) (u (p, s))) -
              ∫ t in (0 : ℝ)..x, deriv (fun y => G (t, y)) (u (p, t))
            linarith only [intervalIntegral.integral_add_adjacent_intervals h1.intervalIntegrable h2.intervalIntegrable]
        have hf_c : ContinuousOn (fun σ => lowerComp (fun qz : ℝ × ℝ => G' ((qz.1, σ), qz.2))
            (List.replicate k (1 : ℝ)) (fun q => u (q, σ)) p) (Icc (0 : ℝ) τ) := fun σ hσ => by
          have hp_c : ContinuousAt (fun t : ℝ => (p, t)) σ := continuousAt_const.prodMk continuousAt_id
          have h1 := (dirDeriv_time_smooth (vs := List.replicate k (1 : ℝ))
            ((hG'_sm σ (hsub hσ)).comp (f := fun qt : ℝ × ℝ => (qt, u qt))
              ((SmoothAt.of_contDiff contDiff_id).prodMk (hu σ (hsub hσ))))).self.continuousAt.comp
            (f := fun t : ℝ => (p, t)) hp_c
          have h2 := (hr_c σ hσ).mul ((dirDeriv_time_smooth (vs := List.replicate k (1 : ℝ))
            (hu σ (hsub hσ))).self.continuousAt.comp (f := fun t : ℝ => (p, t)) hp_c).continuousWithinAt
          exact h1.continuousWithinAt.sub h2
        exact ((Real.continuous_exp.comp_continuousOn hP).mul hf_c.abs).intervalIntegrable_of_Icc hτ.1
      · exact mul_le_mul (hker σ (hsub hσ) τ ⟨hσ.2, hτ.2⟩) (hfl σ hσ) (abs_nonneg _) (by linarith only [hB])
    have hint_ev : (∫ _ in (0 : ℝ)..τ, B * F) ≤ B * L * F := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hBF : 0 ≤ B * F := by nlinarith only [hB, hF]
      calc τ * (B * F) ≤ L * (B * F) := mul_le_mul_of_nonneg_right hτ.2 hBF
        _ = B * L * F := by ring
    exact hbd.trans (add_le_add hinit (hint_le.trans hint_ev))
  have hb1 : ∀ τ ∈ Icc (0 : ℝ) L, |iteratedDeriv 1 (fun q => u (q, τ)) p| ≤ C₁ * I₀ := by
    intro τ hτ
    have h := hstep 1 le_rfl (by omega) τ hτ le_rfl fun σ hσ => by
      have h0 := (lowerComp_indep_le3 (hG_y σ (Icc_subset_Icc_right hτ.2 hσ)) (hu_q σ (Icc_subset_Icc_right hτ.2 hσ))).1
      change |lowerComp (fun qz : ℝ × ℝ => G (σ, qz.2)) _ _ p| ≤ 0
      rw [h0, abs_zero]
    dsimp only [C₁]; linarith only [h]
  have hb2 : ∀ τ ∈ Icc (0 : ℝ) L, |iteratedDeriv 2 (fun q => u (q, τ)) p| ≤ C₂ * I₀ := by
    intro τ hτ
    have h := hstep 2 (by omega) (by omega) τ hτ (F := M * (B * I₀) ^ 2) (by positivity) fun σ hσ => by
      have hσL : σ ∈ Icc (0 : ℝ) L := Icc_subset_Icc_right hτ.2 hσ
      have h0 := (lowerComp_indep_le3 (hG_y σ hσL) (hu_q σ hσL)).2.1
      change |lowerComp (fun qz : ℝ × ℝ => G (σ, qz.2)) _ _ p| ≤ _
      rw [h0, abs_mul, abs_pow]
      have hg1 : |deriv (fun q => u (q, σ)) p| ≤ B * I₀ := by
        simpa only [iteratedDeriv_one] using hb1 σ hσL
      exact mul_le_mul (hbG σ hσL 2 (by omega) (by omega))
        (pow_le_pow_left₀ (abs_nonneg _) hg1 2) (by positivity) hM
    have hI2 : I₀ ^ 2 ≤ I₀ := by nlinarith only [hI₀, hI₁]
    have hrew : B * I₀ + B * L * (M * (B * I₀) ^ 2) = B * I₀ + B ^ 3 * L * M * I₀ ^ 2 := by ring
    dsimp only [C₂]; rw [hrew] at h
    have hterm : B ^ 3 * L * M * I₀ ^ 2 ≤ B ^ 3 * L * M * I₀ :=
      mul_le_mul_of_nonneg_left hI2 (by positivity)
    linarith only [h, hterm]
  have hb3 : ∀ τ ∈ Icc (0 : ℝ) L, |iteratedDeriv 3 (fun q => u (q, τ)) p| ≤ C₃ * I₀ := by
    intro τ hτ
    have h := hstep 3 (by omega) (by omega) τ hτ (F := M * (3 * B * C₂ + B ^ 3) * I₀) (by positivity) fun σ hσ => by
      have hσL : σ ∈ Icc (0 : ℝ) L := Icc_subset_Icc_right hτ.2 hσ
      have h0 := (lowerComp_indep_le3 (hG_y σ hσL) (hu_q σ hσL)).2.2
      change |lowerComp (fun qz : ℝ × ℝ => G (σ, qz.2)) _ _ p| ≤ _
      rw [h0]
      have hg1 : |deriv (fun q => u (q, σ)) p| ≤ B * I₀ := by
        simpa only [iteratedDeriv_one] using hb1 σ hσL
      have hg2 : |iteratedDeriv 2 (fun q => u (q, σ)) p| ≤ C₂ * I₀ := hb2 σ hσL
      have hH2 := hbG σ hσL 2 (by omega) (by omega)
      have hH3 := hbG σ hσL 3 (by omega) (by omega)
      have hI2 : I₀ ^ 2 ≤ I₀ := by nlinarith only [hI₀, hI₁]
      have hI3 : I₀ ^ 3 ≤ I₀ := by nlinarith only [hI₀, hI₁, hI2]
      calc |3 * iteratedDeriv 2 (fun y => G (σ, y)) (u (p, σ)) * deriv (fun q => u (q, σ)) p *
              iteratedDeriv 2 (fun q => u (q, σ)) p +
              iteratedDeriv 3 (fun y => G (σ, y)) (u (p, σ)) * deriv (fun q => u (q, σ)) p ^ 3|
          ≤ 3 * |iteratedDeriv 2 (fun y => G (σ, y)) (u (p, σ))| * |deriv (fun q => u (q, σ)) p| *
              |iteratedDeriv 2 (fun q => u (q, σ)) p| +
              |iteratedDeriv 3 (fun y => G (σ, y)) (u (p, σ))| * |deriv (fun q => u (q, σ)) p| ^ 3 := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; rfl
            · rw [abs_mul, abs_pow]
        _ ≤ 3 * M * (B * I₀) * (C₂ * I₀) + M * (B * I₀) ^ 3 := by gcongr
        _ = M * (3 * B * C₂) * I₀ ^ 2 + M * B ^ 3 * I₀ ^ 3 := by ring
        _ ≤ M * (3 * B * C₂) * I₀ + M * B ^ 3 * I₀ := add_le_add
            (mul_le_mul_of_nonneg_left hI2 (by positivity))
            (mul_le_mul_of_nonneg_left hI3 (by positivity))
        _ = M * (3 * B * C₂ + B ^ 3) * I₀ := by ring
    dsimp only [C₃]; linarith only [h]
  exact fun τ hτ => ⟨hb1 τ hτ, hb2 τ hτ, hb3 τ hτ⟩

end Section3A

/-! ### Section 3B: Outer-tail flatness and exit-correction freezing -/

section Section3B

theorem delta_inv_pow_mul_exp_le_pv (N : ℕ) {c delta : ℝ} (hc : 0 < c) (hd : 0 < delta) (hd1 : delta ≤ 1) :
    (1 / delta) ^ N * Real.exp (-(c / delta ^ 3)) ≤
      ((2 * (N + 1 : ℝ)) / c) ^ N * Real.exp (-(c / 2 / delta ^ 3)) := by
  have heps : 0 < delta ^ 3 := pow_pos hd 3
  have h1 : (1 / delta) ^ N ≤ (1 / delta ^ 3) ^ N := by
    rw [one_div_pow, one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (eps_inv_pow_mul_exp_le N hc heps)

private theorem slow_neg_of_lt_zero {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {x : ℝ} (hx : x < 0) : slow x < 0 := by
  obtain ⟨center, _, _, huniq⟩ := control.root 0 ⟨control.lowerNeg.le, control.upperPos.le⟩
  have hc0 : center = 0 := ((huniq 0).mp control.zero).symm
  have hne : slow x ≠ 0 := fun hz => hx.ne (((huniq x).mp hz).trans hc0)
  by_contra hge
  push Not at hge
  have hpos : 0 < slow x := lt_of_le_of_ne hge hne.symm
  obtain ⟨z, hz_mem, hz0⟩ := (isPreconnected_Iio (a := (0 : ℝ))).intermediate_value
    shape.negative hx control.smooth.continuous.continuousOn ⟨by linarith only [units.2], hpos.le⟩
  exact hz_mem.ne (((huniq z).mp hz0).trans hc0)

private theorem neg_slow_band_pos {fast slow : ℝ → ℝ} {fold height lower upper size : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (hsz_pos : 0 < size) (hsz_lt : size < -fold) :
    ∃ b_max > 0, b_max ≤ 1 / 4 ∧
      ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z) := by
  have hne : (Icc (fold - size) (fold + size)).Nonempty := nonempty_Icc.mpr (by linarith only [hsz_pos])
  obtain ⟨x_min, hx_min, hm_min⟩ := isCompact_Icc.exists_isMinOn hne
    (control.smooth.continuous.neg.continuousOn)
  have hm_pos : 0 < -slow x_min := neg_pos.mpr (slow_neg_of_lt_zero shape control units (by linarith only [hx_min.2, hsz_lt]))
  refine ⟨min (1 / 4) (-slow x_min / 2), lt_min (by norm_num) (half_pos hm_pos), min_le_left _ _,
    fun z hz b hb => ?_⟩
  have hz' := abs_le.mp hz
  have h1 : -slow x_min ≤ -slow (fold + z) :=
    hm_min ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
  have h2 := (abs_le.mp hb).1
  have hbm : min (1 / 4) (-slow x_min / 2) ≤ -slow x_min / 2 := min_le_right _ _
  linarith only [h1, h2, hbm, hm_pos]

/-- Finite-smoothness (`ContDiffAt ℝ 2`) bound for `t ↦ F (z t, a t)` from bounds on `F` and `z, a`. -/
private theorem iteratedDeriv_comp_pair_le2_cd {F : Plane → ℝ} {z a : ℝ → ℝ} {s₀ M Y : ℝ}
    (hF : ContDiffAt ℝ 2 F (z s₀, a s₀)) (hz : ContDiffAt ℝ 2 z s₀) (ha : ContDiffAt ℝ 2 a s₀)
    (hM : 0 ≤ M) (hY : 1 ≤ Y)
    (hF0 : |F (z s₀, a s₀)| ≤ M)
    (hF10 : |fderiv ℝ F (z s₀, a s₀) (1, 0)| ≤ M)
    (hF01 : |fderiv ℝ F (z s₀, a s₀) (0, 1)| ≤ M)
    (hF2 : ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) v| ≤ M)
    (hz_bd : ∀ r, 1 ≤ r → r ≤ 2 → |iteratedDeriv r z s₀| ≤ Y)
    (ha_bd : ∀ r, 1 ≤ r → r ≤ 2 → |iteratedDeriv r a s₀| ≤ Y) :
    ∀ k ≤ 2, |iteratedDeriv k (fun t => F (z t, a t)) s₀| ≤ 10 * M * Y ^ 2 := by
  have hz_c : ContinuousAt (fun t => (z t, a t)) s₀ := hz.continuousAt.prodMk ha.continuousAt
  have hcomp_cd : ContDiffAt ℝ 2 (fun t => F (z t, a t)) s₀ := hF.comp s₀ (hz.prodMk ha)
  have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have hd_ev : deriv (fun t => F (z t, a t)) =ᶠ[𝓝 s₀]
      fun t => fderiv ℝ F (z t, a t) (1, 0) * deriv z t + fderiv ℝ F (z t, a t) (0, 1) * deriv a t := by
    filter_upwards [hz_c.tendsto.eventually (hF.eventually (by norm_num)),
      hz.eventually (by norm_num), ha.eventually (by norm_num)] with t hFt hzt hat
    have hfd := (hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hzt.differentiableAt (by norm_num)).hasDerivAt.prodMk (hat.differentiableAt (by norm_num)).hasDerivAt)
    have hsp : ((deriv z t, deriv a t) : Plane) = deriv z t • (1, 0) + deriv a t • (0, 1) := by ext <;> simp
    change deriv (F ∘ fun x => (z x, a x)) t = _
    rw [hfd.deriv, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hcd_d1 {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g s₀) : DifferentiableAt ℝ (deriv g) s₀ := by
    have heq : deriv g = fun t => fderiv ℝ g t 1 := by funext t; rw [fderiv_eq_smul_deriv, one_smul]
    rw [heq]; exact ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  intro k hk
  match k with
  | 0 =>
    rw [iteratedDeriv_zero]
    exact hF0.trans (by nlinarith only [hM, hY2])
  | 1 =>
    rw [iteratedDeriv_one, hd_ev.self_of_nhds]
    have hz1 : |deriv z s₀| ≤ Y := by simpa only [iteratedDeriv_one] using hz_bd 1 (by omega) (by omega)
    have ha1 : |deriv a s₀| ≤ Y := by simpa only [iteratedDeriv_one] using ha_bd 1 (by omega) (by omega)
    calc |fderiv ℝ F (z s₀, a s₀) (1, 0) * deriv z s₀ + fderiv ℝ F (z s₀, a s₀) (0, 1) * deriv a s₀|
        ≤ |fderiv ℝ F (z s₀, a s₀) (1, 0)| * |deriv z s₀| + |fderiv ℝ F (z s₀, a s₀) (0, 1)| * |deriv a s₀| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ M * Y + M * Y := add_le_add (mul_le_mul hF10 hz1 (abs_nonneg _) hM) (mul_le_mul hF01 ha1 (abs_nonneg _) hM)
      _ = 2 * M * Y := by ring
      _ ≤ 10 * M * Y ^ 2 := by
          have hMY : 0 ≤ M * Y := mul_nonneg hM (by linarith only [hY])
          nlinarith only [hMY, hY]
  | 2 =>
    have hfd_w (w : Plane) : ContDiffAt ℝ 1 (fun q => fderiv ℝ F q w) (z s₀, a s₀) :=
      (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd_comp_w (w : Plane) : HasDerivAt (fun t => fderiv ℝ F (z t, a t) w)
        (fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (1, 0) * deriv z s₀ +
         fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (0, 1) * deriv a s₀) s₀ := by
      have hfd := ((hfd_w w).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s₀
        ((hz.differentiableAt (by norm_num)).hasDerivAt.prodMk (ha.differentiableAt (by norm_num)).hasDerivAt)
      refine hfd.congr_deriv ?_
      have hsp : ((deriv z s₀, deriv a s₀) : Plane) = deriv z s₀ • (1, 0) + deriv a s₀ • (0, 1) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hd2 := ((hd_comp_w (1, 0)).fun_mul (hcd_d1 hz).hasDerivAt).fun_add
      ((hd_comp_w (0, 1)).fun_mul (hcd_d1 ha).hasDerivAt)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq, hd2.deriv]
    have hz1 : |deriv z s₀| ≤ Y := by simpa only [iteratedDeriv_one] using hz_bd 1 (by omega) (by omega)
    have ha1 : |deriv a s₀| ≤ Y := by simpa only [iteratedDeriv_one] using ha_bd 1 (by omega) (by omega)
    have hz2 : |deriv (deriv z) s₀| ≤ Y := by
      have := hz_bd 2 (by omega) (by omega); rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    have ha2 : |deriv (deriv a) s₀| ≤ Y := by
      have := ha_bd 2 (by omega) (by omega); rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h11 := hF2 (1, 0) (1, 0) he1 he1
    have h21 := hF2 (0, 1) (1, 0) he2 he1
    have h12 := hF2 (1, 0) (0, 1) he1 he2
    have h22 := hF2 (0, 1) (0, 1) he2 he2
    have hbt (w : Plane) (h1w : |fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (1, 0)| ≤ M)
        (h2w : |fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (0, 1)| ≤ M) :
        |fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (1, 0) * deriv z s₀ +
         fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) (0, 1) * deriv a s₀| ≤ 2 * M * Y := by
      calc _ ≤ _ * |deriv z s₀| + _ * |deriv a s₀| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M * Y + M * Y := add_le_add (mul_le_mul h1w hz1 (abs_nonneg _) hM) (mul_le_mul h2w ha1 (abs_nonneg _) hM)
        _ = 2 * M * Y := by ring
    calc |((fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (z s₀, a s₀) (1, 0) * deriv z s₀ +
              fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (z s₀, a s₀) (0, 1) * deriv a s₀) * deriv z s₀ +
            fderiv ℝ F (z s₀, a s₀) (1, 0) * deriv (deriv z) s₀) +
           ((fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (z s₀, a s₀) (1, 0) * deriv z s₀ +
              fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (z s₀, a s₀) (0, 1) * deriv a s₀) * deriv a s₀ +
            fderiv ℝ F (z s₀, a s₀) (0, 1) * deriv (deriv a) s₀)|
        ≤ (|fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (z s₀, a s₀) (1, 0) * deriv z s₀ +
              fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (z s₀, a s₀) (0, 1) * deriv a s₀| * |deriv z s₀| +
            |fderiv ℝ F (z s₀, a s₀) (1, 0)| * |deriv (deriv z) s₀|) +
           (|fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (z s₀, a s₀) (1, 0) * deriv z s₀ +
              fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (z s₀, a s₀) (0, 1) * deriv a s₀| * |deriv a s₀| +
            |fderiv ℝ F (z s₀, a s₀) (0, 1)| * |deriv (deriv a) s₀|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          · exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ ((2 * M * Y) * Y + M * Y) + ((2 * M * Y) * Y + M * Y) := add_le_add
          (add_le_add (mul_le_mul (hbt (1, 0) h11 h21) hz1 (abs_nonneg _) (by positivity))
            (mul_le_mul hF10 hz2 (abs_nonneg _) hM))
          (add_le_add (mul_le_mul (hbt (0, 1) h12 h22) ha1 (abs_nonneg _) (by positivity))
            (mul_le_mul hF01 ha2 (abs_nonneg _) hM))
      _ = 4 * M * Y ^ 2 + 2 * M * Y := by ring
      _ ≤ 10 * M * Y ^ 2 := by
          have hMY : 0 ≤ M * Y := mul_nonneg hM (by linarith only [hY])
          nlinarith only [hMY, hY, hY2]

/-- Compact uniform `C^2` bound for a `ContDiff ℝ 4` function `G : ℝ × ℝ → ℝ` on `Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂`. -/
theorem compact_plane_c2_bound {G : ℝ × ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hG : ContDiff ℝ 4 G) :
    ∃ M ≥ 0, ∀ p ∈ Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂,
      |G p| ≤ M ∧
      (∀ v : Plane, ‖v‖ = 1 → |fderiv ℝ G p v| ≤ M) ∧
      (∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fun q => fderiv ℝ G q w) p v| ≤ M) := by
  let K : Set Plane := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, _, hm₀⟩ := hK.exists_isMaxOn hne hG.continuous.norm.continuousOn
  have h1c : Continuous (fun p => ‖fderiv ℝ G p‖) :=
    (hG.continuous_fderiv (by norm_num)).norm
  obtain ⟨p₁, _, hm₁⟩ := hK.exists_isMaxOn hne h1c.continuousOn
  have h2c : Continuous (fun p => ‖fderiv ℝ (fderiv ℝ G) p‖) :=
    ((hG.fderiv_right (m := 3) (by norm_num)).continuous_fderiv (by norm_num)).norm
  obtain ⟨p₂, _, hm₂⟩ := hK.exists_isMaxOn hne h2c.continuousOn
  let M : ℝ := max (max ‖G p₀‖ ‖fderiv ℝ G p₁‖) ‖fderiv ℝ (fderiv ℝ G) p₂‖
  refine ⟨M, (norm_nonneg (fderiv ℝ (fderiv ℝ G) p₂)).trans (le_max_right _ _), fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact (show |G p| = ‖G p‖ from (Real.norm_eq_abs _).symm) ▸
      (hm₀ hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro v hv
    have h := (fderiv ℝ G p).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at h
    exact h.trans ((hm₁ hp).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro v w hv hw
    have hfd_w : fderiv ℝ (fun q => fderiv ℝ G q w) p =
        (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ G) p) := by
      have hd := ((hG.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd).fderiv
    rw [hfd_w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h1 := (fderiv ℝ (fderiv ℝ G) p v).le_opNorm w
    have h2 := (fderiv ℝ (fderiv ℝ G) p).le_opNorm v
    rw [hw, mul_one] at h1; rw [hv, mul_one] at h2
    exact (Real.norm_eq_abs _ ▸ h1).trans (h2.trans ((hm₂ hp).trans (le_max_right _ _)))

/-- Uniform `C^3` bound for `w ↦ -slope ... τ w` on `|delta * y| ≤ size`, `|a| ≤ b_max`, `|delta^2 * τ| ≤ eta`:
each derivative `β ∈ {1, 2, 3}` is `O(1 / delta^2)`. -/
private theorem outer_tail_slope_bound {fast slow : ℝ → ℝ}
    {fold height lower upper eta size b_max : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (hsz_pos : 0 < size) (heta_pos : 0 < eta) (hbmax_nn : 0 ≤ b_max)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z)) :
    ∃ M_s ≥ 0, ∀ delta a τ y : ℝ,
      0 < delta → delta ≤ 1 → |a| ≤ b_max → |delta ^ 2 * τ| ≤ eta → |delta * y| ≤ size →
      ∀ β : ℕ, 1 ≤ β → β ≤ 3 →
        |iteratedDeriv β (fun w => -slope fast slow fold (inner delta a) τ w) y| ≤ M_s / delta ^ 2 := by
  have hK : IsCompact (Icc (-b_max) b_max ×ˢ Icc (-size) size) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc (-b_max) b_max ×ˢ Icc (-size) size).Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hphi_bd : ∃ M_p ≥ 0, ∀ z ∈ Icc (-size) size, ∀ k ≤ 3, |iteratedDeriv k (phi fast fold) z| ≤ M_p := by
    have hcont (k : ℕ) : Continuous (iteratedDeriv k (phi fast fold)) :=
      shape.phi_smooth.continuous_iteratedDeriv k (by simp)
    have hI_ne : (Icc (-size) size).Nonempty := ⟨0, by linarith only [hsz_pos], by linarith only [hsz_pos]⟩
    obtain ⟨z0, _, hm0⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hcont 0).abs.continuousOn
    obtain ⟨z1, _, hm1⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hcont 1).abs.continuousOn
    obtain ⟨z2, _, hm2⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hcont 2).abs.continuousOn
    obtain ⟨z3, _, hm3⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hcont 3).abs.continuousOn
    refine ⟨max (max |iteratedDeriv 0 (phi fast fold) z0| |iteratedDeriv 1 (phi fast fold) z1|)
      (max |iteratedDeriv 2 (phi fast fold) z2| |iteratedDeriv 3 (phi fast fold) z3|),
      (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _)), fun z hz k hk => ?_⟩
    match k with
    | 0 => exact (hm0 hz).trans ((le_max_left _ _).trans (le_max_left _ _))
    | 1 => exact (hm1 hz).trans ((le_max_right _ _).trans (le_max_left _ _))
    | 2 => exact (hm2 hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    | 3 => exact (hm3 hz).trans ((le_max_right _ _).trans (le_max_right _ _))
    | _ + 4 => omega
  have hinv_bd : ∃ M_i ≥ 0, ∀ a ∈ Icc (-b_max) b_max, ∀ z ∈ Icc (-size) size, ∀ k ≤ 3,
      |iteratedDeriv k (fun t => (a - slow (fold + t))⁻¹) z| ≤ M_i := by
    let Q : Plane → ℝ := fun az => (az.1 - slow (fold + az.2))⁻¹
    have hQ_sm : ∀ p ∈ Icc (-b_max) b_max ×ˢ Icc (-size) size, SmoothAt Q p := by
      intro p hp
      have hpos : 0 < p.1 - slow (fold + p.2) := hsp_lb p.2 (abs_le.mpr hp.2) p.1 (abs_le.mpr hp.1)
      have hne_ev : ∀ᶠ q : Plane in 𝓝 p, q.1 - slow (fold + q.2) ≠ 0 :=
        (continuous_fst.sub (control.smooth.continuous.comp (continuous_const.add continuous_snd))).continuousAt.tendsto.eventually
          (isOpen_ne.mem_nhds hpos.ne')
      filter_upwards [hne_ev] with q hq
      have := control.smooth
      exact (show ContDiffAt ℝ ∞ (fun x : Plane => x.1 - slow (fold + x.2)) q by fun_prop).inv hq
    have hQ_k (k : ℕ) : ContinuousOn (fun p : Plane => |dirDeriv (List.replicate k ((0 : ℝ), (1 : ℝ))) Q p|)
        (Icc (-b_max) b_max ×ˢ Icc (-size) size) := fun p hp =>
      (dirDeriv_smooth (vs := List.replicate k ((0 : ℝ), (1 : ℝ))) (hQ_sm p hp)).self.continuousAt.abs.continuousWithinAt
    obtain ⟨p0, _, hm0⟩ := hK.exists_isMaxOn hK_ne (hQ_k 0)
    obtain ⟨p1, _, hm1⟩ := hK.exists_isMaxOn hK_ne (hQ_k 1)
    obtain ⟨p2, _, hm2⟩ := hK.exists_isMaxOn hK_ne (hQ_k 2)
    obtain ⟨p3, _, hm3⟩ := hK.exists_isMaxOn hK_ne (hQ_k 3)
    let M_i : ℝ := max (max |dirDeriv (List.replicate 0 ((0 : ℝ), (1 : ℝ))) Q p0|
        |dirDeriv (List.replicate 1 ((0 : ℝ), (1 : ℝ))) Q p1|)
      (max |dirDeriv (List.replicate 2 ((0 : ℝ), (1 : ℝ))) Q p2|
        |dirDeriv (List.replicate 3 ((0 : ℝ), (1 : ℝ))) Q p3|)
    refine ⟨M_i, (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _)), fun a ha z hz k hk => ?_⟩
    have heq_it : ∀ (m : ℕ) (p : Plane), SmoothAt Q p →
        dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) Q p = iteratedDeriv m (fun t => Q (p.1, t)) p.2 := by
      intro m; induction m with
      | zero => intro _ _; simp [dirDeriv]
      | succ m ih =>
        intro p hp
        have hsm := dirDeriv_smooth (vs := List.replicate m ((0 : ℝ), (1 : ℝ))) hp
        have hloc : (fun t => dirDeriv (List.replicate m ((0 : ℝ), (1 : ℝ))) Q (p.1, t)) =ᶠ[𝓝 p.2]
            iteratedDeriv m (fun t => Q (p.1, t)) :=
          ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hp.eventually).mono fun t ht => ih (p.1, t) ht
        rw [List.replicate_succ, iteratedDeriv_succ, ← hloc.deriv_eq]
        exact ((hsm.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm
    have hdd := (heq_it k (a, z) (hQ_sm (a, z) ⟨ha, hz⟩)).symm
    rw [show (fun t => (a - slow (fold + t))⁻¹) = fun t => Q (a, t) from rfl, hdd]
    match k with
    | 0 => exact (hm0 ⟨ha, hz⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    | 1 => exact (hm1 ⟨ha, hz⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    | 2 => exact (hm2 ⟨ha, hz⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    | 3 => exact (hm3 ⟨ha, hz⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    | _ + 4 => omega
  obtain ⟨M_p, hMp, hpb⟩ := hphi_bd
  obtain ⟨M_i, hMi, hib⟩ := hinv_bd
  -- Scale by `delta^2`: `-slope τ w = -(delta^2 * τ + (delta * w)^2 * phi(delta * w)) / delta^2 * inv(a - slow(fold + delta * w))`
  let C_num : ℝ := eta + 8 * (size ^ 2 + 4 * size + 2) * M_p
  refine ⟨8 * C_num * M_i, by positivity, fun delta a τ y hd hd1 ha hτ hy β hβ1 hβ3 => ?_⟩
  let fNum : ℝ → ℝ := fun z => -(delta ^ 2 * τ + z ^ 2 * phi fast fold z)
  let fInv : ℝ → ℝ := fun z => (a - slow (fold + z))⁻¹
  have hNum_cd : ContDiff ℝ ∞ fNum :=
    (contDiff_const.add ((contDiff_id.pow 2).mul shape.phi_smooth)).neg
  have hInv_sm : SmoothAt fInv (delta * y) := by
    have hpos : 0 < a - slow (fold + delta * y) := hsp_lb (delta * y) hy a ha
    have hne_ev : ∀ᶠ z : ℝ in 𝓝 (delta * y), a - slow (fold + z) ≠ 0 :=
      (continuous_const.sub (control.smooth.continuous.comp (continuous_const.add continuous_id))).continuousAt.tendsto.eventually
        (isOpen_ne.mem_nhds hpos.ne')
    filter_upwards [hne_ev] with z hz
    have := control.smooth
    exact (show ContDiffAt ℝ ∞ (fun t : ℝ => a - slow (fold + t)) z by fun_prop).inv hz
  have hNum_bd (k : ℕ) (hk : k ≤ 3) : |iteratedDeriv k fNum (delta * y)| ≤ C_num := by
    have hcd_z2 : ContDiff ℝ ∞ (fun z : ℝ => z ^ 2) := contDiff_id.pow 2
    have hmul_eq : iteratedDeriv k (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i (fun z : ℝ => z ^ 2) (delta * y) *
          iteratedDeriv (k - i) (phi fast fold) (delta * y) := by
      have h := iteratedDeriv_mul (f := fun z : ℝ => z ^ 2) (g := phi fast fold) (x := delta * y) (n := k)
        (hcd_z2.contDiffAt.of_le (by simp)) (shape.phi_smooth.contDiffAt.of_le (by simp))
      exact (show (fun z : ℝ => z ^ 2 * phi fast fold z) = (fun z : ℝ => z ^ 2) * phi fast fold from rfl) ▸
        by simpa only [nsmul_eq_mul] using h
    have hz_it (i : ℕ) (hi : i ≤ 3) : |iteratedDeriv i (fun z : ℝ => z ^ 2) (delta * y)| ≤ size ^ 2 + 4 * size + 2 := by
      have hd1_z : deriv (fun z : ℝ => z ^ 2) = fun z => 2 * z := by
        funext z; exact (hasDerivAt_pow 2 z).deriv.trans (by ring)
      have hd2_z : deriv (fun z : ℝ => 2 * z) = fun _ => 2 := by
        funext z; exact ((hasDerivAt_id' z).const_mul 2).deriv.trans (by ring)
      have hd3_z : deriv (fun _ : ℝ => (2 : ℝ)) = fun _ => 0 := by funext z; simp
      match i with
      | 0 =>
        rw [iteratedDeriv_zero, abs_pow]
        have : |delta * y| ^ 2 ≤ size ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
        linarith only [this, hsz_pos]
      | 1 => rw [iteratedDeriv_one, hd1_z, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hy, hsz_pos, sq_nonneg size]
      | 2 =>
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_z, hd2_z, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hsz_pos, sq_nonneg size]
      | 3 =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1_z, hd2_z, hd3_z, abs_zero]
        positivity
      | _ + 4 => omega
    have hsum_le : |iteratedDeriv k (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y)| ≤
        (2 : ℝ) ^ k * (size ^ 2 + 4 * size + 2) * M_p := by
      rw [hmul_eq]
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              |iteratedDeriv i (fun z : ℝ => z ^ 2) (delta * y)| *
              |iteratedDeriv (k - i) (phi fast fold) (delta * y)| := by
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (size ^ 2 + 4 * size + 2) * M_p :=
            Finset.sum_le_sum fun i hi => by
              have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hz_it i (hle.trans hk)) (Nat.cast_nonneg _))
                (hpb (delta * y) (abs_le.mp hy) (k - i) ((Nat.sub_le k i).trans hk)) (abs_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (size ^ 2 + 4 * size + 2) * M_p := by
            simp_rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ k * (size ^ 2 + 4 * size + 2) * M_p := by
            congr 2; exact_mod_cast Nat.sum_range_choose k
    have h2k : (2 : ℝ) ^ k ≤ 8 := (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
    have hbound : |iteratedDeriv k (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y)| ≤
        8 * (size ^ 2 + 4 * size + 2) * M_p :=
      hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k (by positivity)) hMp)
    match k with
    | 0 =>
      rw [iteratedDeriv_zero] at hbound ⊢
      have h1 : |fNum (delta * y)| ≤ |delta ^ 2 * τ| + |(delta * y) ^ 2 * phi fast fold (delta * y)| := by
        dsimp only [fNum]; rw [abs_neg]; exact abs_add_le _ _
      dsimp only [C_num]; linarith only [h1, hτ, hbound]
    | 1 =>
      have hc_eq : iteratedDeriv 1 fNum (delta * y) =
          -iteratedDeriv 1 (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y) := by
        change iteratedDeriv 1 (-(fun z : ℝ => delta ^ 2 * τ + z ^ 2 * phi fast fold z)) (delta * y) = _
        rw [iteratedDeriv_neg, iteratedDeriv_const_add (by decide : (0 : ℕ) < 1)]
      rw [hc_eq, abs_neg]; dsimp only [C_num]; linarith only [hbound, heta_pos]
    | 2 =>
      have hc_eq : iteratedDeriv 2 fNum (delta * y) =
          -iteratedDeriv 2 (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y) := by
        change iteratedDeriv 2 (-(fun z : ℝ => delta ^ 2 * τ + z ^ 2 * phi fast fold z)) (delta * y) = _
        rw [iteratedDeriv_neg, iteratedDeriv_const_add (by decide : (0 : ℕ) < 2)]
      rw [hc_eq, abs_neg]; dsimp only [C_num]; linarith only [hbound, heta_pos]
    | 3 =>
      have hc_eq : iteratedDeriv 3 fNum (delta * y) =
          -iteratedDeriv 3 (fun z : ℝ => z ^ 2 * phi fast fold z) (delta * y) := by
        change iteratedDeriv 3 (-(fun z : ℝ => delta ^ 2 * τ + z ^ 2 * phi fast fold z)) (delta * y) = _
        rw [iteratedDeriv_neg, iteratedDeriv_const_add (by decide : (0 : ℕ) < 3)]
      rw [hc_eq, abs_neg]; dsimp only [C_num]; linarith only [hbound, heta_pos]
    | _ + 4 => omega
  have hprod_eq : (fun w : ℝ => -slope fast slow fold (inner delta a) τ w) =
      fun w => (delta ^ 2)⁻¹ * (((fun z => fNum (delta * z)) * (fun z => fInv (delta * z))) w) := by
    funext w; dsimp only [fNum, fInv, Pi.mul_apply, slope, numerator, speed, inner]
    field_simp [hd.ne']; ring
  have hcomp_mul (g : ℝ → ℝ) {x : ℝ} (hg : SmoothAt g (delta * x)) (m : ℕ) :
      iteratedDeriv m (fun w : ℝ => g (delta * w)) x = delta ^ m * iteratedDeriv m g (delta * x) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      have hloc : iteratedDeriv m (fun w : ℝ => g (delta * w)) =ᶠ[𝓝 x]
          fun w => delta ^ m * iteratedDeriv m g (delta * w) :=
        ((continuousAt_const.mul continuousAt_id).tendsto.eventually hg.eventually).mono fun w hw => ih hw
      have hgm : SmoothAt (iteratedDeriv m g) (delta * x) := by
        clear ih hloc
        induction m with
        | zero => exact hg
        | succ m ihm =>
          rw [iteratedDeriv_succ]
          exact ihm.deriv
      have hd_m := ((hgm.self.differentiableAt (by simp)).hasDerivAt.comp x
        ((hasDerivAt_id' x).const_mul delta)).const_mul (delta ^ m)
      have hdm_eq : deriv (fun w : ℝ => delta ^ m * iteratedDeriv m g (delta * w)) x =
          delta ^ m * (deriv (iteratedDeriv m g) (delta * x) * delta) := by
        simpa only [Function.comp_def, mul_one] using hd_m.deriv
      rw [iteratedDeriv_succ, hloc.deriv_eq, hdm_eq, iteratedDeriv_succ, pow_succ]
      ring
  have hNum_d : SmoothAt (fun z => fNum (delta * z)) y :=
    SmoothAt.of_contDiff (hNum_cd.comp (contDiff_const.mul contDiff_id))
  have hInv_d : SmoothAt (fun z => fInv (delta * z)) y :=
    hInv_sm.comp (f := fun z : ℝ => delta * z) (SmoothAt.of_contDiff (contDiff_const.mul contDiff_id))
  rw [hprod_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd))]
  have hmul_b : |iteratedDeriv β ((fun z => fNum (delta * z)) * (fun z => fInv (delta * z))) y| ≤
      8 * C_num * M_i := by
    rw [iteratedDeriv_mul (hNum_d.self.of_le (by simp)) (hInv_d.self.of_le (by simp))]
    calc _ ≤ ∑ i ∈ Finset.range (β + 1), (β.choose i : ℝ) *
            |iteratedDeriv i (fun z => fNum (delta * z)) y| *
            |iteratedDeriv (β - i) (fun z => fInv (delta * z)) y| := by
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ i ∈ Finset.range (β + 1), (β.choose i : ℝ) * C_num * M_i :=
          Finset.sum_le_sum fun i hi => by
            have hle : i ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi_b : |iteratedDeriv i (fun z => fNum (delta * z)) y| ≤ C_num := by
              rw [hcomp_mul fNum (SmoothAt.of_contDiff hNum_cd) i, abs_mul, abs_of_pos (pow_pos hd i)]
              exact (mul_le_mul (pow_le_one₀ hd.le hd1) (hNum_bd i (hle.trans hβ3)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hbi_b : |iteratedDeriv (β - i) (fun z => fInv (delta * z)) y| ≤ M_i := by
              rw [hcomp_mul fInv hInv_sm (β - i), abs_mul, abs_of_pos (pow_pos hd (β - i))]
              exact (mul_le_mul (pow_le_one₀ hd.le hd1)
                (hib a (abs_le.mp ha) (delta * y) (abs_le.mp hy) (β - i) ((Nat.sub_le β i).trans hβ3))
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hi_b (Nat.cast_nonneg _)) hbi_b (abs_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (β + 1), (β.choose i : ℝ)) * C_num * M_i := by simp_rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ β * C_num * M_i := by congr 2; exact_mod_cast Nat.sum_range_choose β
      _ ≤ 8 * C_num * M_i := by
          have h2β : (2 : ℝ) ^ β ≤ 8 := (pow_le_pow_right₀ (by norm_num) hβ3).trans_eq (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2β (by positivity)) hMi
  calc (delta ^ 2)⁻¹ * |iteratedDeriv β ((fun z => fNum (delta * z)) * (fun z => fInv (delta * z))) y|
      ≤ (delta ^ 2)⁻¹ * (8 * C_num * M_i) := mul_le_mul_of_nonneg_left hmul_b (by positivity)
    _ = 8 * C_num * M_i / delta ^ 2 := by ring

/-- Automatic lower bound `1/2 ≤ a - slow (fold + z)` on `|z| ≤ sb.r_0, |a| ≤ 1/4` from `ScaledBox.speed_band`. -/
theorem ScaledBox.sp_lb {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s) :
    ∀ z a, |z| ≤ sb.r_0 → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z) := fun z a hz ha => by
  have h0 := (sb.speed_band z 0 (by linarith only [hz, sb.r_0_pos]) (by simp [sb.a_0_pos.le])).1
  linarith only [h0, (abs_le.mp ha).1]

/-- Finite-smoothness (`ContDiffAt ℝ 2`) bound for `t ↦ F (z t, a t)` from `compact_plane_c2_bound`. -/
theorem iteratedDeriv_comp_pair_le2_cd_simple {F : Plane → ℝ} {z a : ℝ → ℝ} {s₀ M Y : ℝ}
    (hF : ContDiffAt ℝ 2 F (z s₀, a s₀)) (hz : ContDiffAt ℝ 2 z s₀) (ha : ContDiffAt ℝ 2 a s₀)
    (hM : 0 ≤ M) (hY : 1 ≤ Y)
    (hF0 : |F (z s₀, a s₀)| ≤ M)
    (hF1 : ∀ v : Plane, ‖v‖ = 1 → |fderiv ℝ F (z s₀, a s₀) v| ≤ M)
    (hF2 : ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fun q => fderiv ℝ F q w) (z s₀, a s₀) v| ≤ M)
    (hz_bd : ∀ r, 1 ≤ r → r ≤ 2 → |iteratedDeriv r z s₀| ≤ Y)
    (ha_bd : ∀ r, 1 ≤ r → r ≤ 2 → |iteratedDeriv r a s₀| ≤ Y) :
    ∀ k ≤ 2, |iteratedDeriv k (fun t => F (z t, a t)) s₀| ≤ 10 * M * Y ^ 2 :=
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  iteratedDeriv_comp_pair_le2_cd hF hz ha hM hY hF0 (hF1 _ he1) (hF1 _ he2) hF2 hz_bd ha_bd

/-- Exact outer-tail decomposition identity for fixed `a₀` near `s₀`. -/
private theorem frozenApproachAvg_split_eq {fast slow : ℝ → ℝ}
    {fold height lower upper coeff : ℝ} {order : ℕ}
    {route : Route fast slow fold height}
    (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {delta a₀ cap₀ s₀ : ℝ}
    (hd : 0 < delta) (hcap₀_pos : 0 < cap₀) (hcap₀_le : cap₀ ≤ route.eta / delta ^ 2)
    (hs₀ : s₀ ∈ Ioo 0 cap₀) (hrx : delta * wall cap₀ < s.rx)
    (hdrop : delta ^ 2 * cap₀ ≤ s.dDrop) (ha : |a₀| ≤ s.aMax)
    (hbox : FoldBox fast slow fold delta a₀ (route.eta / delta ^ 2)) :
    let cap := route.eta / delta ^ 2
    ∀ᶠ t in 𝓝 s₀,
      route.frozenApproachAvg delta a₀ t -
        Route.frozenSplitAvg s cap₀ delta a₀ t -
        Route.frozenExitCorr s delta a₀ cap t =
      (2 * √(2 * t))⁻¹ *
        (∫ v in (-cap)..(-cap₀),
          densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
            sensitivity fast slow fold delta a₀ cap t v) -
      (2 * √(2 * t))⁻¹ *
        (delta * (a₀ - slow (fold + delta * shot fast slow fold delta cap₀ (t, a₀) (-cap₀))) *
          sensitivity fast slow fold delta a₀ cap₀ t (-cap₀) *
          s.E_a (height - fast (fold + delta * shot fast slow fold delta cap₀ (t, a₀) (-cap₀)))
            (delta ^ 2 * cap₀) a₀) := by
  intro cap
  have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox.of_le hcap₀_pos.le hcap₀_le
  filter_upwards [isOpen_Ioo.mem_nhds hs₀] with t ht
  have ht_cap : t ∈ Ioo 0 cap := ⟨ht.1, ht.2.trans_le hcap₀_le⟩
  have arc := shot_spec shape control hbox (Ioo_subset_Icc_self ht_cap)
  have arc₀ := shot_spec shape control hbox₀ (Ioo_subset_Icc_self ht)
  have hfa : route.frozenApproachAvg delta a₀ t =
      responseIntegral fast slow fold delta a₀ cap t
        (densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀))) (-cap) 0 /
        (2 * √(2 * t)) := by
    unfold Route.frozenApproachAvg Route.frozenEntrance entranceCost
    have hd_eq : deriv (fun label => cost slow (fun _ => 1) fold delta a₀
        (shot fast slow fold delta cap (label, a₀)) (-cap) 0) t =
        -(delta ^ 3) * responseIntegral fast slow fold delta a₀ cap t
          (densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀))) (-cap) 0 :=
      (arc.cost_diff hbox shape control ht_cap).deriv
    rw [hd_eq]; field_simp [hd.ne']
  have hcont_p : ContinuousOn (fun v =>
      densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
        sensitivity fast slow fold delta a₀ cap t v) (Icc (-cap) 0) :=
    ContinuousOn.mul
      (fun v hv => (price_regular control (sample fold height delta a₀ _ v) (arc.regular hbox hv)).comp_continuousWithinAt
        (sample_continuous fold height delta a₀ (HasDerivAt.continuousOn arc.equation) v hv))
      (arc.sensitivity_continuous hbox shape control ht_cap)
  have hi1 : IntervalIntegrable (fun v =>
      densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
        sensitivity fast slow fold delta a₀ cap t v) volume (-cap) (-cap₀) :=
    (hcont_p.mono (Icc_subset_Icc_right (by linarith only [hcap₀_pos]))).intervalIntegrable_of_Icc
      (by linarith only [hcap₀_le])
  have hi2 : IntervalIntegrable (fun v =>
      densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
        sensitivity fast slow fold delta a₀ cap t v) volume (-cap₀) 0 :=
    (hcont_p.mono (Icc_subset_Icc_left (by linarith only [hcap₀_le]))).intervalIntegrable_of_Icc
      (by linarith only [hcap₀_pos])
  have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have heq_inner : (∫ v in (-cap₀)..0,
      densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
        sensitivity fast slow fold delta a₀ cap t v) =
      responseIntegral fast slow fold delta a₀ cap₀ t
        (densityRate slow fold delta a₀ (shot fast slow fold delta cap₀ (t, a₀))) (-cap₀) 0 := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith only [hcap₀_pos])] at hv
    dsimp only [densityRate]
    rw [shot_eq_of_cap_le shape control hbox hcap₀_pos.le hcap₀_le ht hv,
      sensitivity_eq_of_cap_le shape control hbox hcap₀_pos.le hcap₀_le ht hv]
  have hev := exact_variation_evenLift s shape control hbox₀ arc₀ ht hrx hd hdrop ha
  have h0_mem : (0 : ℝ) ∈ Icc (-cap₀) 0 := right_mem_Icc.mpr (by linarith only [hcap₀_pos])
  have hshot0 := shot_eq_of_cap_le shape control hbox hcap₀_pos.le hcap₀_le ht h0_mem
  have hsens0 := sensitivity_eq_of_cap_le shape control hbox hcap₀_pos.le hcap₀_le ht h0_mem
  have hexit_eq : (delta * (a₀ - slow (fold + delta * shot fast slow fold delta cap₀ (t, a₀) 0)) *
        sensitivity fast slow fold delta a₀ cap₀ t 0 *
        s.E_a (height - fast (fold + delta * shot fast slow fold delta cap₀ (t, a₀) 0)) 0 a₀) /
        (2 * √(2 * t)) =
      Route.frozenExitCorr s delta a₀ cap t := by
    unfold Route.frozenExitCorr bareFactor transmitted exitDatum
    rw [← hshot0, ← hsens0]
    have hsq : √(2 * t) ≠ 0 := (Real.sqrt_pos_of_pos (by linarith only [ht.1] : 0 < 2 * t)).ne'
    have hdn : delta ≠ 0 := hd.ne'
    field_simp [hdn, hsq]; dsimp only [cap]; ring
  rw [hfa]
  unfold responseIntegral at hev ⊢
  rw [hsplit_int, heq_inner]
  change ((∫ v in (-cap)..(-cap₀), _) + (∫ v in (-cap₀)..0, _)) / (2 * √(2 * t)) - _ - _ = _
  rw [show (∫ v in (-cap₀)..0, densityRate slow fold delta a₀ (shot fast slow fold delta cap₀ (t, a₀)) v *
      sensitivity fast slow fold delta a₀ cap₀ t v) = _ from hev]
  unfold Route.frozenSplitAvg responseIntegral
  rw [← hexit_eq]
  have hsq_ne : √(2 * t) ≠ 0 := (Real.sqrt_pos_of_pos (by linarith only [ht.1] : 0 < 2 * t)).ne'
  field_simp [hsq_ne]; ring

/-- Smoothness and uniform `C^2` bound for `G_dens (z, a) = deriv (density slow a) (fold + z)`
on `Icc (-size) size ×ˢ Icc (-b_max) b_max`. -/
private theorem outer_tail_Gdens_bound {slow : ℝ → ℝ} {fold lower upper size b_max : ℝ}
    (control : H2 slow fold lower upper) (hsz_pos : 0 < size) (hbmax_pos : 0 < b_max)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z)) :
    let G_dens : Plane → ℝ := fun za => deriv (density slow za.2) (fold + za.1)
    ∃ M_d ≥ 0,
      (∀ za ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max, SmoothAt G_dens za) ∧
      (∀ za ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max,
        ∀ k ≤ 2, |iteratedDeriv k (fun z => G_dens (z, za.2)) za.1| ≤ M_d) := by
  intro G_dens
  have hGdens_sm : ∀ za ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max, SmoothAt G_dens za := by
    intro za hza
    have hpos : 0 < za.2 - slow (fold + za.1) := hsp_lb za.1 (abs_le.mpr hza.1) za.2 (abs_le.mpr hza.2)
    have hne_ev : ∀ᶠ p : Plane in 𝓝 za, 0 < p.2 - slow (fold + p.1) :=
      (continuous_snd.sub (control.smooth.continuous.comp (continuous_const.add continuous_fst))).continuousAt.tendsto.eventually
        (isOpen_Ioi.mem_nhds hpos)
    have hd_ev : ∀ᶠ p : Plane in 𝓝 za,
        G_dens p = fderiv ℝ (fun x : Sample => density slow x.1.1 x.2) ((p.2, (0 : ℝ)), fold + p.1) ((0, 0), 1) := by
      filter_upwards [hne_ev] with p hp
      have hps : ContDiffAt ℝ ∞ (fun x : Sample => density slow x.1.1 x.2) ((p.2, (0 : ℝ)), fold + p.1) :=
        price_smooth control (point := ((p.2, (0 : ℝ)), fold + p.1)) hp
      have hc := (hps.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (fold + p.1)
        ((hasDerivAt_const (fold + p.1) (p.2, (0 : ℝ))).prodMk (hasDerivAt_id' (fold + p.1)))
      exact (by simpa only [Function.comp_def, G_dens] using hc.deriv : G_dens p = _)
    have hfd_sm : ∀ᶠ p : Plane in 𝓝 za,
        ContDiffAt ℝ ∞ (fun q : Plane =>
          fderiv ℝ (fun x : Sample => density slow x.1.1 x.2) ((q.2, (0 : ℝ)), fold + q.1) ((0, 0), 1)) p := by
      filter_upwards [hne_ev] with p hp
      have hps : ContDiffAt ℝ ∞ (fun x : Sample => density slow x.1.1 x.2) ((p.2, (0 : ℝ)), fold + p.1) :=
        price_smooth control (point := ((p.2, (0 : ℝ)), fold + p.1)) hp
      exact ((hps.fderiv_right (m := ∞) (by simp)).comp p
        ((contDiffAt_snd.prodMk contDiffAt_const).prodMk (contDiffAt_const.add contDiffAt_fst))).clm_apply contDiffAt_const
    filter_upwards [hd_ev.eventually_nhds, hfd_sm] with p hpe hfp
    exact hfp.congr_of_eventuallyEq hpe
  have hK : IsCompact (Icc (-size) size ×ˢ Icc (-b_max) b_max) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-size) size ×ˢ Icc (-b_max) b_max).Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hc (k : ℕ) : ContinuousOn (fun za : Plane => |dirDeriv (List.replicate k ((1 : ℝ), (0 : ℝ))) G_dens za|)
      (Icc (-size) size ×ˢ Icc (-b_max) b_max) := fun za hza =>
    (dirDeriv_smooth (vs := List.replicate k ((1 : ℝ), (0 : ℝ))) (hGdens_sm za hza)).self.continuousAt.abs.continuousWithinAt
  obtain ⟨p0, _, hm0⟩ := hK.exists_isMaxOn hne (hc 0)
  obtain ⟨p1, _, hm1⟩ := hK.exists_isMaxOn hne (hc 1)
  obtain ⟨p2, _, hm2⟩ := hK.exists_isMaxOn hne (hc 2)
  refine ⟨max (max |dirDeriv (List.replicate 0 ((1 : ℝ), (0 : ℝ))) G_dens p0|
      |dirDeriv (List.replicate 1 ((1 : ℝ), (0 : ℝ))) G_dens p1|)
    |dirDeriv (List.replicate 2 ((1 : ℝ), (0 : ℝ))) G_dens p2|,
    (abs_nonneg _).trans (le_max_right _ _), hGdens_sm, fun za hza k hk => ?_⟩
  have heq := partialXY_zero_eq_iteratedDeriv (hGdens_sm za hza) k
  unfold partialXY partialList at heq; rw [List.replicate_zero, List.append_nil] at heq
  rw [← heq]
  match k with
  | 0 => exact (hm0 hza).trans ((le_max_left _ _).trans (le_max_left _ _))
  | 1 => exact (hm1 hza).trans ((le_max_right _ _).trans (le_max_left _ _))
  | 2 => exact (hm2 hza).trans (le_max_right _ _)
  | _ + 3 => omega

/-- Pointwise `C^2` bound for the cutoff boundary term `B_cut` in `outer_tail_flat`. -/
private theorem outer_tail_bcut_bound {fast slow : ℝ → ℝ}
    {fold height lower upper coeff : ℝ} {order : ℕ}
    (s : FoldSplit fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {η₀ delta s₀ a₀ M_bdy I₀ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs1 : 1 ≤ s₀)
    (hcap₀_pos : 0 < η₀ / delta ^ 2) (hs_cap₀_0 : s₀ ∈ Ioo 0 (η₀ / delta ^ 2))
    (ha_aMax : |a₀| ≤ s.aMax) (hnarrow_rx : delta * wall (η₀ / delta ^ 2) < s.rx)
    (hbox₀ : FoldBox fast slow fold delta a₀ (η₀ / delta ^ 2))
    (hy₀_sm : SmoothAt (fun t => shot fast slow fold delta (η₀ / delta ^ 2) (t, a₀) (-(η₀ / delta ^ 2))) s₀)
    (hI₀_nn : 0 ≤ I₀) (hI₀_le1 : I₀ ≤ 1)
    (hy₀_bd : ∀ k, 1 ≤ k → k ≤ 3 →
      |iteratedDeriv k (fun t => shot fast slow fold delta (η₀ / delta ^ 2) (t, a₀) (-(η₀ / delta ^ 2))) s₀| ≤ I₀)
    (hMbdy_nn : 0 ≤ M_bdy)
    (hGbdy_cd : ContDiff ℝ 4 (fun za : Plane =>
      (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2))
    (hGbdy_bd : ∀ p ∈ Icc (-s.rx) s.rx ×ˢ Icc (-s.aMax) s.aMax,
      |(fun za : Plane => (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2) p| ≤ M_bdy ∧
      (∀ v : Plane, ‖v‖ = 1 → |fderiv ℝ (fun za : Plane =>
        (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2) p v| ≤ M_bdy) ∧
      (∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fun q => fderiv ℝ (fun za : Plane =>
        (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2) q w) p v| ≤ M_bdy)) :
    let cap₀ := η₀ / delta ^ 2
    ∃ Bfn : ℝ → ℝ, ContDiffAt ℝ 2 Bfn s₀ ∧
      ((fun t => (2 * √(2 * t))⁻¹ *
        (delta * (a₀ - slow (fold + delta * shot fast slow fold delta cap₀ (t, a₀) (-cap₀))) *
          sensitivity fast slow fold delta a₀ cap₀ t (-cap₀) *
          s.E_a (height - fast (fold + delta * shot fast slow fold delta cap₀ (t, a₀) (-cap₀)))
            (delta ^ 2 * cap₀) a₀)) =ᶠ[𝓝 s₀] Bfn) ∧
      ∀ j ≤ 2, |iteratedDeriv j Bfn s₀| ≤ 160 * M_bdy * I₀ := by
  intro cap₀
  let G_bdy : Plane → ℝ := fun za =>
    (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2
  let y₀ : ℝ → ℝ := fun t => shot fast slow fold delta cap₀ (t, a₀) (-cap₀)
  let B_core : ℝ → ℝ := fun t => G_bdy (delta * y₀ t, a₀) * (-deriv y₀ t)
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  have hBcore_cd : ContDiffAt ℝ 2 B_core s₀ := by
    have h1 : ContDiffAt ℝ 2 (fun t => G_bdy (delta * y₀ t, a₀)) s₀ :=
      (hGbdy_cd.of_le (by norm_num)).contDiffAt.comp s₀
        ((contDiffAt_const.mul (hy₀_sm.self.of_le (by simp))).prodMk contDiffAt_const)
    have h2 : ContDiffAt ℝ 2 (fun t => -deriv y₀ t) s₀ := (hy₀_sm.deriv.self.of_le (by simp)).neg
    exact h1.mul h2
  have hdy0_mem : (delta * y₀ s₀, a₀) ∈ Icc (-s.rx) s.rx ×ˢ Icc (-s.aMax) s.aMax := by
    have harc₀ := shot_spec shape control hbox₀ (Ioo_subset_Icc_self hs_cap₀_0)
    have hp := harc₀.above cap₀ (right_mem_Icc.mpr hcap₀_pos.le)
    have hzy : |delta * y₀ s₀| ≤ s.rx := by
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left hp hd.le).trans hnarrow_rx.le
    exact ⟨abs_le.mp hzy, abs_le.mp ha_aMax⟩
  have hGbdy_comp_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => G_bdy (delta * y₀ t, a₀)) s₀| ≤ 10 * M_bdy := by
    have h0 := hGbdy_bd _ hdy0_mem
    have h := iteratedDeriv_comp_pair_le2_cd_simple (F := G_bdy)
      (z := fun t => delta * y₀ t) (a := fun _ => a₀) (s₀ := s₀) (M := M_bdy) (Y := 1)
      ((hGbdy_cd.of_le (by norm_num)).contDiffAt)
      (contDiffAt_const.mul (hy₀_sm.self.of_le (by simp))) contDiffAt_const
      hMbdy_nn le_rfl h0.1 h0.2.1 h0.2.2
      (fun r hr1 hr2 => by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
        exact (mul_le_mul hd1 ((hy₀_bd r hr1 (by omega)).trans hI₀_le1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (fun r hr1 _ => by
        match r with
        | 1 => simp [iteratedDeriv_one]
        | 2 => simp [iteratedDeriv_succ]) j hj
    simpa only [one_pow, mul_one] using h
  have hneg_dy0_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j (fun t => -deriv y₀ t) s₀| ≤ I₀ := by
    change |iteratedDeriv j (-deriv y₀) s₀| ≤ I₀
    rw [iteratedDeriv_neg, abs_neg]
    have heq : iteratedDeriv j (deriv y₀) s₀ = iteratedDeriv (j + 1) y₀ s₀ :=
      (congrFun (iteratedDeriv_succ' (n := j) (f := y₀)) s₀).symm
    rw [heq]; exact hy₀_bd (j + 1) (by omega) (by omega)
  refine ⟨fun t => delta * ((2 * √(2 * t))⁻¹ * B_core t),
    contDiffAt_const.mul ((hinv_sm.self.of_le (by simp)).mul hBcore_cd),
    Filter.Eventually.of_forall fun t => by
      have hd_η : delta ^ 2 * cap₀ = η₀ := mul_div_cancel₀ η₀ (pow_ne_zero 2 hd.ne')
      dsimp only [B_core, G_bdy, y₀, sensitivity]
      rw [hd_η]; ring,
    fun j hj => ?_⟩
  have hB1 := iteratedDeriv_mul_le2_cd
    ((hGbdy_cd.of_le (by norm_num)).contDiffAt.comp s₀
      ((contDiffAt_const.mul (hy₀_sm.self.of_le (by simp))).prodMk contDiffAt_const))
    (hy₀_sm.deriv.self.of_le (by simp)).neg
    (by positivity : 0 ≤ 10 * M_bdy) hI₀_nn hGbdy_comp_bd hneg_dy0_bd
  have hB2 := iteratedDeriv_mul_le2_cd (hinv_sm.self.of_le (by simp)) hBcore_cd
    zero_le_one (by positivity : 0 ≤ 4 * (10 * M_bdy) * I₀) hinv_bd hB1 j hj
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
  calc delta * |iteratedDeriv j (fun t => (2 * √(2 * t))⁻¹ * B_core t) s₀|
      ≤ 1 * (4 * 1 * (4 * (10 * M_bdy) * I₀)) :=
        mul_le_mul hd1 hB2 (abs_nonneg _) zero_le_one
    _ = 160 * M_bdy * I₀ := by ring

/-- Pointwise `C^2` bound for the outer-tail integral `T_out` in `outer_tail_flat`. -/
private theorem outer_tail_tout_bound {fast slow : ℝ → ℝ}
    {fold height lower upper eta η₀ size b_max small large M_s M_dens B_prop C_hom I₀ : ℝ}
    {delta s₀ a₀ : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (heta_pos : 0 < eta) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ eta)
    (_hsz_pos : 0 < size) (_hbmax_pos : 0 < b_max) (hsmall_pos : 0 < small)
    (hsp_lb : ∀ z, |z| ≤ size → ∀ b : ℝ, |b| ≤ b_max → 0 < b - slow (fold + z))
    (hMs_nn : 0 ≤ M_s)
    (hslope_bd : ∀ d' a' τ y : ℝ,
      0 < d' → d' ≤ 1 → |a'| ≤ b_max → |d' ^ 2 * τ| ≤ eta → |d' * y| ≤ size →
      ∀ β : ℕ, 1 ≤ β → β ≤ 3 →
        |iteratedDeriv β (fun w => -slope fast slow fold (inner d' a') τ w) y| ≤ M_s / d' ^ 2)
    (hMdens_nn : 0 ≤ M_dens)
    (hGdens_sm : ∀ za ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max,
      SmoothAt (fun p : Plane => deriv (density slow p.2) (fold + p.1)) za)
    (hGdens_bd : ∀ za ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max,
      ∀ k ≤ 2, |iteratedDeriv k (fun z => deriv (density slow za.2) (fold + z)) za.1| ≤ M_dens)
    (hB_ge1 : 1 ≤ B_prop) (hB_eq : B_prop = 3 * Real.exp (4 * small))
    (hCh_eq : C_hom = max (max B_prop (B_prop + B_prop ^ 3 * eta * M_s))
      (B_prop + B_prop * eta * M_s * (3 * B_prop * (B_prop + B_prop ^ 3 * eta * M_s) + B_prop ^ 3)))
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs4 : 4 < s₀) (hs_η : s₀ < η₀ / delta ^ 2 / 4)
    (ha_bmax : |a₀| < b_max)
    (hnarrow_sz : delta * wall (eta / delta ^ 2) ≤ size)
    (hstrips : ∀ᶠ a' in 𝓝 a₀, StripData fast slow fold eta delta a' (eta / delta ^ 2))
    (hI₀_nn : 0 ≤ I₀) (hI₀_le1 : I₀ ≤ 1) (hR8_I0 : (1 / delta) ^ 8 * I₀ ≤ 1)
    (_hy₀_sm : SmoothAt (fun t => shot fast slow fold delta (η₀ / delta ^ 2) (t, a₀) (-(η₀ / delta ^ 2))) s₀)
    (hy₀_eq_sm : SmoothAt (fun q : Plane => shot fast slow fold delta (η₀ / delta ^ 2) q (-(η₀ / delta ^ 2))) (s₀, a₀))
    (hy₀_bd : ∀ k, 1 ≤ k → k ≤ 3 →
      |iteratedDeriv k (fun t => shot fast slow fold delta (η₀ / delta ^ 2) (t, a₀) (-(η₀ / delta ^ 2))) s₀| ≤ I₀)
    (hvar_p : VariationBounds fast slow fold delta a₀ (eta / delta ^ 2) s₀ small large
      (shot fast slow fold delta (eta / delta ^ 2) (s₀, a₀))) :
    let cap := eta / delta ^ 2
    let cap₀ := η₀ / delta ^ 2
    let R := 1 / delta
    let C_tout := 64 * eta * M_dens * (1 + C_hom) ^ 2 * C_hom
    ∃ Tfn : ℝ → ℝ, ContDiffAt ℝ 2 Tfn s₀ ∧
      ((fun t => (2 * √(2 * t))⁻¹ *
        ∫ v in (-cap)..(-cap₀),
          densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
            sensitivity fast slow fold delta a₀ cap t v) =ᶠ[𝓝 s₀] Tfn) ∧
      ∀ j ≤ 2, |iteratedDeriv j Tfn s₀| ≤ C_tout * R ^ 10 * I₀ := by
  intro cap cap₀ R C_tout
  let G_dens : Plane → ℝ := fun za => deriv (density slow za.2) (fold + za.1)
  let C_h1 : ℝ := B_prop
  let C_h2 : ℝ := B_prop + B_prop ^ 3 * eta * M_s
  let C_h3 : ℝ := B_prop + B_prop * eta * M_s * (3 * B_prop * C_h2 + B_prop ^ 3)
  have hCh1_le : C_h1 ≤ C_hom := by rw [hCh_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCh2_le : C_h2 ≤ C_hom := by rw [hCh_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hCh3_le : C_h3 ≤ C_hom := by rw [hCh_eq]; exact le_max_right _ _
  have hCh_nn : 0 ≤ C_hom := by linarith only [hB_ge1, hCh1_le]
  have hR1 : 1 ≤ R := (one_le_div hd).mpr hd1
  have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
  have hcap₀_le : cap₀ ≤ cap := div_le_div_of_nonneg_right hη₀_le (sq_nonneg delta)
  have hL_nn : 0 ≤ cap - cap₀ := by linarith only [hcap₀_le]
  have hs_cap₀_0 : s₀ ∈ Ioo (0 : ℝ) cap₀ := ⟨by linarith only [hs4], by linarith only [hs_η, hs4]⟩
  have hs_cap_0 : s₀ ∈ Ioo (0 : ℝ) cap := ⟨by linarith only [hs4], by linarith only [hs_η, hs4, hcap₀_le]⟩
  have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
  have harc_p := shot_spec shape control hbox_a0 (Ioo_subset_Icc_self hs_cap_0)
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 (by linarith only [hs4] : 1 ≤ s₀)
  -- Smooth outer flow `w(q, τ) = shot ... cap q (-cap₀ - τ)` for `τ ∈ [0, cap - cap₀]`
  let zone : Set ScalarRead.Variable := {pt | 0 < pt.1.2 - slow (fold + delta * pt.2.2)}
  let rhsSR : ScalarRead.Variable → ℝ := fun pt =>
    -slope fast slow fold (inner delta pt.1.2) (-cap₀ - pt.2.1) pt.2.2
  have hzone_open : IsOpen zone :=
    isOpen_lt continuous_const (continuous_fst.snd.sub (control.smooth.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_snd.snd))))
  have hrhs_cd : ContDiffOn ℝ ∞ rhsSR zone := by
    intro pt hpt
    have hpos : 0 < pt.1.2 - slow (fold + delta * pt.2.2) := hpt
    have := shape.phi_smooth; have := control.smooth
    unfold rhsSR slope numerator speed inner
    exact (show ContDiffAt ℝ ∞ _ pt by fun_prop (disch := exact hpos.ne')).contDiffWithinAt
  let rawPath : Plane → ℝ → ℝ := fun q τ => shot fast slow fold delta cap q (-cap₀ - τ)
  have hinit_eq : (fun q : Plane => rawPath q 0) =ᶠ[𝓝 (s₀, a₀)]
      fun q => shot fast slow fold delta cap₀ q (-cap₀) := by
    filter_upwards [(continuousAt_fst (p := (s₀, a₀))).eventually (isOpen_Ioo.mem_nhds hs_cap₀_0),
      (continuousAt_snd (p := (s₀, a₀))).eventually hstrips] with q hq hqs
    dsimp only [rawPath]; rw [sub_zero]
    exact shot_eq_of_cap_le shape control hqs.box hcap₀_pos.le hcap₀_le hq
      (left_mem_Icc.mpr (by linarith only [hcap₀_pos]))
  have hfam : ∀ᶠ q : Plane in 𝓝 (s₀, a₀),
      ContDiffAt ℝ ∞ id q ∧ ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q ∧
      ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), (q, τ, rawPath q τ) ∈ zone ∧
        HasDerivAt (rawPath q) (rhsSR (q, τ, rawPath q τ)) τ := by
    have hinit_sm_ev : ∀ᶠ q : Plane in 𝓝 (s₀, a₀), ContDiffAt ℝ ∞ (fun input : Plane => rawPath input 0) q :=
      (hy₀_eq_sm.congr hinit_eq.symm).eventually.mono fun q hq => hq.self
    filter_upwards [(continuousAt_fst (p := (s₀, a₀))).eventually (isOpen_Ioo.mem_nhds hs_cap_0),
      (continuousAt_snd (p := (s₀, a₀))).abs.tendsto.eventually (Iio_mem_nhds ha_bmax),
      hinit_sm_ev,
      (continuousAt_snd (p := (s₀, a₀))).eventually hstrips] with q hq hqa hq_sm hqs
    have harc := shot_spec shape control hqs.box (Ioo_subset_Icc_self hq)
    refine ⟨contDiffAt_id, hq_sm, fun τ hτ => ?_⟩
    have hdep : cap₀ + τ ∈ Icc 0 cap := ⟨by linarith only [hcap₀_pos, hτ.1], by linarith only [hτ.2]⟩
    have hlvl : -cap₀ - τ ∈ Icc (-cap) 0 := ⟨by linarith only [hdep.2], by linarith only [hdep.1]⟩
    have hbd : |delta * rawPath q τ| ≤ size := by
      have hp := harc.above (cap₀ + τ) hdep
      rw [show -(cap₀ + τ) = -cap₀ - τ by ring] at hp
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hdep.2)) hd.le).trans hnarrow_sz
    refine ⟨hsp_lb _ hbd q.2 hqa.le, ?_⟩
    have hlin : HasDerivAt (fun x : ℝ => -cap₀ - x) (-1) τ := by
      simpa using (hasDerivAt_id' τ).const_sub (-cap₀)
    simpa only [Function.comp_def, rhsSR, rawPath, mul_neg_one] using (harc.equation (-cap₀ - τ) hlvl).comp τ hlin
  obtain ⟨w, hw_eq, hw_sm⟩ := smooth_scalar_ode_read hzone_open hrhs_cd (left_mem_Icc.mpr hL_nn)
    (base := (s₀, a₀)) (params := id) (paths := rawPath) hfam
  let u : ℝ × ℝ → ℝ := fun tτ => w ((tτ.1, a₀), tτ.2)
  let G_ode : ℝ × ℝ → ℝ := fun τy => -slope fast slow fold (inner delta a₀) (-cap₀ - τy.1) τy.2
  have hu_sm : ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), SmoothAt u (s₀, τ) := fun τ hτ =>
    (hw_sm τ hτ).comp (f := fun tτ : ℝ × ℝ => ((tτ.1, a₀), tτ.2))
      (((SmoothAt.of_contDiff contDiff_fst).prodMk (SmoothAt.const a₀ _)).prodMk
        (SmoothAt.of_contDiff contDiff_snd))
  have hu_eq_shot (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap - cap₀)) :
      u (s₀, τ) = shot fast slow fold delta cap (s₀, a₀) (-cap₀ - τ) :=
    (hw_eq.self_of_nhds τ hτ).1
  have hu_zy (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap - cap₀)) : |delta * u (s₀, τ)| ≤ size := by
    rw [hu_eq_shot τ hτ]
    have hdep : cap₀ + τ ∈ Icc 0 cap := ⟨by linarith only [hcap₀_pos, hτ.1], by linarith only [hτ.2]⟩
    have hp := harc_p.above (cap₀ + τ) hdep
    rw [show -(cap₀ + τ) = -cap₀ - τ by ring] at hp
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hdep.2)) hd.le).trans hnarrow_sz
  have hG_sm : ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), SmoothAt G_ode (τ, u (s₀, τ)) := by
    intro τ hτ
    have hpos : 0 < a₀ - slow (fold + delta * u (s₀, τ)) := hsp_lb _ (hu_zy τ hτ) a₀ ha_bmax.le
    have hopen : IsOpen {x : ℝ × ℝ | 0 < a₀ - slow (fold + delta * x.2)} :=
      isOpen_lt continuous_const (continuous_const.sub (control.smooth.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_snd))))
    have := shape.phi_smooth; have := control.smooth
    filter_upwards [hopen.mem_nhds hpos] with x hx
    unfold G_ode slope numerator speed inner
    exact show ContDiffAt ℝ ∞ _ x by fun_prop (disch := exact hx.ne')
  have hode_u : ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), ∀ᶠ t in 𝓝 s₀,
      HasDerivAt (fun x => u (t, x)) (G_ode (τ, u (t, τ))) τ := fun τ hτ =>
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hw_eq).mono fun t ht => (ht τ hτ).2
  have hker_u : ∀ τ₁ ∈ Icc (0 : ℝ) (cap - cap₀), ∀ τ₂ ∈ Icc τ₁ (cap - cap₀),
      Real.exp (∫ σ in τ₁..τ₂, deriv (fun y => G_ode (σ, y)) (u (s₀, σ))) ≤ B_prop := by
    intro τ₁ hτ₁ τ₂ hτ₂
    have hdep1 : cap₀ + τ₁ ∈ Icc 0 cap := ⟨by linarith only [hcap₀_pos, hτ₁.1], by linarith only [hτ₁.2]⟩
    have hdep2 : cap₀ + τ₂ ∈ Icc 0 cap := ⟨by linarith only [hcap₀_pos, hτ₁.1, hτ₂.1], by linarith only [hτ₂.2]⟩
    have hcongr : (∫ σ in τ₁..τ₂, deriv (fun y => G_ode (σ, y)) (u (s₀, σ))) =
        ∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta a₀ (shot fast slow fold delta cap (s₀, a₀)) (-cap₀ + (-1) * σ) := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le hτ₂.1]; intro σ hσ
      have hσ0 : σ ∈ Icc (0 : ℝ) (cap - cap₀) := ⟨hτ₁.1.trans hσ.1, hσ.2.trans hτ₂.2⟩
      have hrl : -cap₀ - σ = -cap₀ + (-1) * σ := by ring
      dsimp only [G_ode]
      rw [hrl, hu_eq_shot σ hσ0, hrl]
      exact (deriv.neg (f := slope fast slow fold (inner delta a₀) (-cap₀ + (-1) * σ))).trans (by simp [linearRate])
    rw [hcongr]
    have hchg := intervalIntegral.smul_integral_comp_mul_add (a := τ₁) (b := τ₂)
      (f := linearRate fast slow fold delta a₀ (shot fast slow fold delta cap (s₀, a₀))) (-1) (-cap₀)
    simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul] at hchg
    rw [show (∫ σ in τ₁..τ₂, (-1) * linearRate fast slow fold delta a₀ (shot fast slow fold delta cap (s₀, a₀)) (-cap₀ + (-1) * σ)) =
        ∫ level in (-cap₀ + (-1) * τ₁)..(-cap₀ + (-1) * τ₂),
          linearRate fast slow fold delta a₀ (shot fast slow fold delta cap (s₀, a₀)) level by
      simpa only [add_comm] using hchg]
    rw [show -cap₀ + (-1) * τ₁ = -(cap₀ + τ₁) by ring, show -cap₀ + (-1) * τ₂ = -(cap₀ + τ₂) by ring]
    have hout : Outward s₀ (cap₀ + τ₁) (cap₀ + τ₂) :=
      Or.inl ⟨by linarith only [hs_η, hs4, hτ₁.1], by linarith only [hτ₂.1]⟩
    exact (hvar_p.propagation _ hdep1 _ hdep2 hout).trans (by
      rw [hB_eq]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith only [abs_nonneg (depthPower (cap₀ + τ₂) - depthPower (cap₀ + τ₁)), hsmall_pos])))
  have hbG_u : ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), ∀ β : ℕ, 1 ≤ β → β ≤ 3 →
      |iteratedDeriv β (fun y => G_ode (τ, y)) (u (s₀, τ))| ≤ M_s / delta ^ 2 := by
    intro τ hτ β hβ1 hβ3
    have hτ_bd : |delta ^ 2 * (-cap₀ - τ)| ≤ eta := by
      have : 0 ≤ cap₀ + τ := by linarith only [hcap₀_pos, hτ.1]
      rw [show -cap₀ - τ = -(cap₀ + τ) by ring, mul_neg, abs_neg,
        abs_of_nonneg (mul_nonneg (sq_nonneg delta) this)]
      have hle : cap₀ + τ ≤ cap := by linarith only [hτ.2]
      calc delta ^ 2 * (cap₀ + τ) ≤ delta ^ 2 * cap := mul_le_mul_of_nonneg_left hle (sq_nonneg delta)
        _ = eta := mul_div_cancel₀ eta (pow_ne_zero 2 hd.ne')
    exact hslope_bd delta a₀ (-cap₀ - τ) (u (s₀, τ)) hd hd1 ha_bmax.le hτ_bd (hu_zy τ hτ) β hβ1 hβ3
  have hbInit_u : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |iteratedDeriv k (fun t => u (t, 0)) s₀| ≤ I₀ := by
    intro k hk1 hk3
    have heq : (fun t => u (t, 0)) =ᶠ[𝓝 s₀]
        fun t => shot fast slow fold delta cap₀ (t, a₀) (-cap₀) :=
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hw_eq.and hinit_eq)).mono fun t ⟨h1, h2⟩ =>
        (h1 0 (left_mem_Icc.mpr hL_nn)).1.trans h2
    rw [heq.iteratedDeriv_eq k]; exact hy₀_bd k hk1 hk3
  have hL_R : cap - cap₀ ≤ eta * R ^ 2 := by
    have hle : cap - cap₀ ≤ eta / delta ^ 2 := by linarith only [hcap₀_pos]
    have : eta / delta ^ 2 = eta * R ^ 2 := by unfold R; rw [one_div_pow, one_div, div_eq_mul_inv]
    linarith only [hle, this]
  have hM_le : M_s / delta ^ 2 ≤ M_s * R ^ 2 := by
    have : (delta ^ 2)⁻¹ = R ^ 2 := by dsimp only [R]; rw [one_div_pow, one_div]
    rw [div_eq_mul_inv, this]
  have hhom := homogeneous_ode_deriv_le3 hL_nn hB_ge1 (by positivity : 0 ≤ M_s / delta ^ 2)
    hI₀_nn hI₀_le1 hu_sm hG_sm hode_u hker_u hbG_u hbInit_u
  have hhom_bd : ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀), ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |iteratedDeriv k (fun t => u (t, τ)) s₀| ≤ C_hom * R ^ 8 * I₀ := by
    intro τ hτ k hk1 hk3
    have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
    have hR8 : 1 ≤ R ^ 8 := one_le_pow₀ hR1
    have hC2_le : B_prop + B_prop ^ 3 * (cap - cap₀) * (M_s / delta ^ 2) ≤ C_h2 * R ^ 4 := by
      calc _ ≤ B_prop + B_prop ^ 3 * (eta * R ^ 2) * (M_s * R ^ 2) := by gcongr
        _ = B_prop + B_prop ^ 3 * eta * M_s * R ^ 4 := by ring
        _ ≤ B_prop * R ^ 4 + B_prop ^ 3 * eta * M_s * R ^ 4 := by nlinarith only [hB_ge1, hR4]
        _ = C_h2 * R ^ 4 := by unfold C_h2; ring
    have h := hhom τ hτ
    match k with
    | 1 =>
      refine h.1.trans (mul_le_mul_of_nonneg_right ?_ hI₀_nn)
      calc B_prop ≤ C_hom := hCh1_le
        _ ≤ C_hom * R ^ 8 := le_mul_of_one_le_right hCh_nn hR8
    | 2 =>
      refine h.2.1.trans (mul_le_mul_of_nonneg_right ?_ hI₀_nn)
      exact (hC2_le.trans (mul_le_mul hCh2_le (pow_le_pow_right₀ hR1 (by omega)) (by positivity) hCh_nn))
    | 3 =>
      refine h.2.2.trans (mul_le_mul_of_nonneg_right ?_ hI₀_nn)
      calc _ ≤ B_prop + B_prop * (eta * R ^ 2) * (M_s * R ^ 2) *
              (3 * B_prop * (C_h2 * R ^ 4) + B_prop ^ 3 * R ^ 4) := by
            have hB3 : B_prop ^ 3 ≤ B_prop ^ 3 * R ^ 4 := le_mul_of_one_le_right (by positivity) hR4
            gcongr
        _ = B_prop + B_prop * eta * M_s * (3 * B_prop * C_h2 + B_prop ^ 3) * R ^ 8 := by ring
        _ ≤ B_prop * R ^ 8 + B_prop * eta * M_s * (3 * B_prop * C_h2 + B_prop ^ 3) * R ^ 8 := by
            nlinarith only [hB_ge1, hR8]
        _ = C_h3 * R ^ 8 := by unfold C_h3; ring
        _ ≤ C_hom * R ^ 8 := mul_le_mul_of_nonneg_right hCh3_le (by positivity)
    | _ + 4 => omega
  -- Integral identity and `C^2` bound for `T_out`
  let intFn : ℝ × ℝ → ℝ := fun tτ => G_dens (delta * u (tτ.1, tτ.2), a₀) * (-deriv (fun x => u (x, tτ.2)) tτ.1)
  have hTout_eq : (fun t => (2 * √(2 * t))⁻¹ *
      ∫ v in (-cap)..(-cap₀),
        densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
          sensitivity fast slow fold delta a₀ cap t v) =ᶠ[𝓝 s₀]
      fun t => (2 * √(2 * t))⁻¹ * ∫ τ in (0 : ℝ)..(cap - cap₀), intFn (t, τ) := by
    have hwt_ev : ∀ᶠ t in 𝓝 s₀, ∀ᶠ x in 𝓝 t, ∀ τ ∈ Icc (0 : ℝ) (cap - cap₀),
        u (x, τ) = shot fast slow fold delta cap (x, a₀) (-cap₀ - τ) :=
      (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hw_eq).mono fun x hx τ hτ => (hx τ hτ).1).eventually_nhds
    filter_upwards [hwt_ev] with t hwt
    congr 1
    have hcov := intervalIntegral.integral_comp_sub_left
      (fun v => densityRate slow fold delta a₀ (shot fast slow fold delta cap (t, a₀)) v *
        sensitivity fast slow fold delta a₀ cap t v) (-cap₀) (a := (0 : ℝ)) (b := cap - cap₀)
    have hlim1 : -cap₀ - (cap - cap₀) = -cap := by ring
    have hlim2 : -cap₀ - 0 = -cap₀ := by ring
    rw [hlim1, hlim2] at hcov; rw [← hcov]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hL_nn] at hτ
    have hwt' : ∀ᶠ x in 𝓝 t, u (x, τ) = shot fast slow fold delta cap (x, a₀) (-cap₀ - τ) :=
      hwt.mono fun x hx => hx τ hτ
    dsimp only [intFn, densityRate, G_dens, sensitivity]
    rw [← Filter.Eventually.self_of_nhds hwt', ← Filter.EventuallyEq.deriv_eq hwt']
  have hint_sm (τ : ℝ) (hτ : τ ∈ uIcc (0 : ℝ) (cap - cap₀)) : SmoothAt intFn (s₀, τ) := by
    rw [uIcc_of_le hL_nn] at hτ
    have hG_s := hGdens_sm (delta * u (s₀, τ), a₀) ⟨abs_le.mp (hu_zy τ hτ), abs_le.mp ha_bmax.le⟩
    have h1 : SmoothAt (fun tτ : ℝ × ℝ => G_dens (delta * u tτ, a₀)) (s₀, τ) :=
      hG_s.comp (f := fun tτ : ℝ × ℝ => (delta * u tτ, a₀))
        (((SmoothAt.const delta _).mul (hu_sm τ hτ)).prodMk (SmoothAt.const a₀ _))
    have h2 : SmoothAt (fun tτ : ℝ × ℝ => -deriv (fun x => u (x, tτ.2)) tτ.1) (s₀, τ) := by
      have heq_d : (fun tτ : ℝ × ℝ => -deriv (fun x => u (x, tτ.2)) tτ.1) =
          fun tτ => -dirDeriv [(1 : ℝ)] (fun x => u (x, tτ.2)) tτ.1 := rfl
      rw [heq_d]; exact (dirDeriv_time_smooth (vs := [(1 : ℝ)]) (hu_sm τ hτ)).neg
    exact h1.mul h2
  have hI_sm : SmoothAt (fun t => ∫ τ in (0 : ℝ)..(cap - cap₀), intFn (t, τ)) s₀ :=
    integral_smooth hint_sm
  have hI_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => ∫ τ in (0 : ℝ)..(cap - cap₀), intFn (t, τ)) s₀| ≤
        (eta * R ^ 2) * (16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀)) := by
    rw [← dirDeriv_replicate_one_eq_iteratedDeriv hI_sm j, dirDeriv_integral hint_sm]
    have hpt_bd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (cap - cap₀)) :
        |dirDeriv (List.replicate j (1 : ℝ)) (fun t => intFn (t, τ)) s₀| ≤
          16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀) := by
      have hsm_t : SmoothAt (fun t => intFn (t, τ)) s₀ :=
        (hint_sm τ (by rwa [uIcc_of_le hL_nn])).comp (f := fun t : ℝ => (t, τ))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ s₀))
      rw [dirDeriv_replicate_one_eq_iteratedDeriv hsm_t j]
      have hdu_sm : SmoothAt (fun t => -deriv (fun x => u (x, τ)) t) s₀ :=
        ((hu_sm τ hτ).comp (f := fun t : ℝ => (t, τ))
          ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ s₀))).deriv.neg
      have hdu_bd (r : ℕ) (hr : r ≤ 2) :
          |iteratedDeriv r (fun t => -deriv (fun x => u (x, τ)) t) s₀| ≤ C_hom * R ^ 8 * I₀ := by
        change |iteratedDeriv r (-deriv (fun x => u (x, τ))) s₀| ≤ C_hom * R ^ 8 * I₀
        rw [iteratedDeriv_neg, abs_neg]
        have heq : iteratedDeriv r (deriv (fun x => u (x, τ))) s₀ =
            iteratedDeriv (r + 1) (fun x => u (x, τ)) s₀ :=
          (congrFun (iteratedDeriv_succ' (n := r) (f := fun x => u (x, τ))) s₀).symm
        rw [heq]; exact hhom_bd τ hτ (r + 1) (by omega) (by omega)
      have hgd_sm : SmoothAt (fun t => G_dens (delta * u (t, τ), a₀)) s₀ :=
        (hGdens_sm (delta * u (s₀, τ), a₀) ⟨abs_le.mp (hu_zy τ hτ), abs_le.mp ha_bmax.le⟩).comp
          (f := fun t : ℝ => (delta * u (t, τ), a₀))
          (((SmoothAt.const delta _).mul ((hu_sm τ hτ).comp (f := fun t : ℝ => (t, τ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ s₀)))).prodMk (SmoothAt.const a₀ _))
      have hgd_bd (r : ℕ) (hr : r ≤ 2) :
          |iteratedDeriv r (fun t => G_dens (delta * u (t, τ), a₀)) s₀| ≤
            4 * M_dens * (1 + C_hom * R ^ 8 * I₀) ^ 2 := by
        have hmem_za : (delta * u (s₀, τ), a₀) ∈ Icc (-size) size ×ˢ Icc (-b_max) b_max :=
          ⟨abs_le.mp (hu_zy τ hτ), abs_le.mp ha_bmax.le⟩
        let H1 : ℝ → ℝ := fun z => G_dens (z, a₀)
        have hH1_sm : SmoothAt H1 (delta * u (s₀, τ)) :=
          (hGdens_sm _ hmem_za).comp (f := fun z : ℝ => (z, a₀))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ _))
        have hdu_1 : SmoothAt (fun t => delta * u (t, τ)) s₀ :=
          (SmoothAt.const delta _).mul ((hu_sm τ hτ).comp (f := fun t : ℝ => (t, τ))
            ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const τ s₀)))
        have hH1_b (m : ℕ) (hm : m ≤ 2) : |iteratedDeriv m H1 (delta * u (s₀, τ))| ≤ M_dens :=
          hGdens_bd _ hmem_za m hm
        have hdz_b (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
            |iteratedDeriv m (fun t => delta * u (t, τ)) s₀| ≤ C_hom * R ^ 8 * I₀ := by
          rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
          exact (mul_le_mul hd1 (hhom_bd τ hτ m hm1 (by omega)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        set W : ℝ := C_hom * R ^ 8 * I₀
        have hW_nn : 0 ≤ W := by positivity
        match r with
        | 0 =>
          rw [iteratedDeriv_zero]
          have h0 := hH1_b 0 (by omega); rw [iteratedDeriv_zero] at h0
          have h1W : 1 ≤ (1 + W) ^ 2 := one_le_pow₀ (by linarith only [hW_nn])
          exact h0.trans (by nlinarith only [hMdens_nn, h1W])
        | 1 =>
          have h1 := hH1_b 1 (by omega); rw [iteratedDeriv_one] at h1
          have hg1 := hdz_b 1 le_rfl (by omega); rw [iteratedDeriv_one] at hg1
          have hder1 : deriv (fun t => H1 (delta * u (t, τ))) s₀ =
              deriv H1 (delta * u (s₀, τ)) * deriv (fun t => delta * u (t, τ)) s₀ := by
            simpa only [Function.comp_def] using
              ((hH1_sm.self.differentiableAt (by simp)).hasDerivAt.comp s₀
                (hdu_1.self.differentiableAt (by simp)).hasDerivAt).deriv
          rw [iteratedDeriv_one, hder1, abs_mul]
          calc |deriv H1 (delta * u (s₀, τ))| * |deriv (fun t => delta * u (t, τ)) s₀|
              ≤ M_dens * W := mul_le_mul h1 hg1 (abs_nonneg _) hMdens_nn
            _ ≤ 4 * M_dens * (1 + W) ^ 2 := by nlinarith only [hMdens_nn, hW_nn, sq_nonneg W]
        | 2 =>
          have hd1_ev : deriv (fun t => H1 (delta * u (t, τ))) =ᶠ[𝓝 s₀]
              fun t => deriv H1 (delta * u (t, τ)) * deriv (fun x => delta * u (x, τ)) t :=
            ((hdu_1.self.continuousAt.tendsto.eventually hH1_sm.eventually).and hdu_1.eventually).mono fun t ⟨h1, h2⟩ => by
              simpa only [Function.comp_def] using
                ((h1.self.differentiableAt (by simp)).hasDerivAt.comp t
                  (h2.self.differentiableAt (by simp)).hasDerivAt).deriv
          have hd2 := ((hH1_sm.deriv.self.differentiableAt (by simp)).hasDerivAt.comp s₀
            (hdu_1.self.differentiableAt (by simp)).hasDerivAt).fun_mul
            (hdu_1.deriv.self.differentiableAt (by simp)).hasDerivAt
          have hd2d : deriv (fun t => deriv H1 (delta * u (t, τ)) * deriv (fun x => delta * u (x, τ)) t) s₀ =
              deriv (deriv H1) (delta * u (s₀, τ)) * deriv (fun x => delta * u (x, τ)) s₀ *
                deriv (fun x => delta * u (x, τ)) s₀ +
              deriv H1 (delta * u (s₀, τ)) * deriv (deriv (fun x => delta * u (x, τ))) s₀ := by
            simpa only [Function.comp_def] using hd2.deriv
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, hd2d]
          have h1 := hH1_b 1 (by omega); rw [iteratedDeriv_one] at h1
          have h2 := hH1_b 2 (by omega); rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
          have hg1 := hdz_b 1 le_rfl (by omega); rw [iteratedDeriv_one] at hg1
          have hg2 := hdz_b 2 (by omega) le_rfl; rw [iteratedDeriv_succ, iteratedDeriv_one] at hg2
          calc |deriv (deriv H1) (delta * u (s₀, τ)) * deriv (fun x => delta * u (x, τ)) s₀ *
                  deriv (fun x => delta * u (x, τ)) s₀ +
                  deriv H1 (delta * u (s₀, τ)) * deriv (deriv (fun x => delta * u (x, τ))) s₀|
              ≤ |deriv (deriv H1) (delta * u (s₀, τ))| * |deriv (fun x => delta * u (x, τ)) s₀| *
                  |deriv (fun x => delta * u (x, τ)) s₀| +
                  |deriv H1 (delta * u (s₀, τ))| * |deriv (deriv (fun x => delta * u (x, τ))) s₀| := by
                refine (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul])
            _ ≤ M_dens * W * W + M_dens * W := by gcongr
            _ ≤ 4 * M_dens * (1 + W) ^ 2 := by nlinarith only [hMdens_nn, hW_nn, sq_nonneg W]
        | _ + 3 => omega
      have hprod := iteratedDeriv_mul_le2_cd (hgd_sm.self.of_le (by simp)) (hdu_sm.self.of_le (by simp))
        (by positivity : 0 ≤ 4 * M_dens * (1 + C_hom * R ^ 8 * I₀) ^ 2)
        (by positivity : 0 ≤ C_hom * R ^ 8 * I₀) hgd_bd hdu_bd j hj
      have hW_le : C_hom * R ^ 8 * I₀ ≤ C_hom := by
        calc C_hom * R ^ 8 * I₀ = C_hom * (R ^ 8 * I₀) := by ring
          _ ≤ C_hom * 1 := mul_le_mul_of_nonneg_left hR8_I0 hCh_nn
          _ = C_hom := mul_one _
      calc |iteratedDeriv j (fun t => intFn (t, τ)) s₀|
          ≤ 4 * (4 * M_dens * (1 + C_hom * R ^ 8 * I₀) ^ 2) * (C_hom * R ^ 8 * I₀) := hprod
        _ ≤ 4 * (4 * M_dens * (1 + C_hom) ^ 2) * (C_hom * R ^ 8 * I₀) := by gcongr
        _ = 16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀) := by ring
    have hcont : ContinuousOn (fun τ => dirDeriv (List.replicate j (1 : ℝ)) (fun t => intFn (t, τ)) s₀)
        (Icc (0 : ℝ) (cap - cap₀)) := fun τ hτ =>
      (dirDeriv_time_smooth (vs := List.replicate j (1 : ℝ))
        (hint_sm τ (by rwa [uIcc_of_le hL_nn]))).self.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id) |>.continuousWithinAt
    refine (intervalIntegral.abs_integral_le_integral_abs hL_nn).trans ?_
    calc (∫ τ in (0 : ℝ)..(cap - cap₀), |dirDeriv (List.replicate j (1 : ℝ)) (fun t => intFn (t, τ)) s₀|)
        ≤ ∫ _ in (0 : ℝ)..(cap - cap₀), 16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀) :=
          intervalIntegral.integral_mono_on hL_nn
            (hcont.abs.intervalIntegrable_of_Icc hL_nn) intervalIntegrable_const hpt_bd
      _ = (cap - cap₀) * (16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ (eta * R ^ 2) * (16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀)) :=
          mul_le_mul_of_nonneg_right hL_R (by positivity)
  refine ⟨fun t => (2 * √(2 * t))⁻¹ * ∫ τ in (0 : ℝ)..(cap - cap₀), intFn (t, τ),
    (hinv_sm.self.of_le (by simp)).mul (hI_sm.self.of_le (by simp)), hTout_eq, fun j hj => ?_⟩
  have hmul := iteratedDeriv_mul_le2_cd (hinv_sm.self.of_le (by simp)) (hI_sm.self.of_le (by simp))
    zero_le_one (by positivity : 0 ≤ (eta * R ^ 2) * (16 * M_dens * (1 + C_hom) ^ 2 * (C_hom * R ^ 8 * I₀)))
    hinv_bd hI_bd j hj
  exact hmul.trans_eq (by unfold C_tout; ring)

/-- Outer-tail exponential flatness at fixed `a₀`: on `escaping`,
`frozenApproachAvg - (frozenSplitAvg + frozenExitCorr) = O(exp(-c / delta^3))` through 2 `logOp` derivatives. -/
theorem Assembled.outer_tail_flat {fast slow : ℝ → ℝ}
    {fold height lower upper coeff : ℝ} {order : ℕ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∃ η₀ > 0, η₀ ≤ s.cutEta sb fac route.eta ∧
      ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
        let delta := data.1
        let s₀ := data.2
        let a₀ := biasAt laps delta s₀
        let cap := route.eta / delta ^ 2
        let cap₀ := η₀ / delta ^ 2
        ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a₀) s₀ ∧
        ContDiffAt ℝ 2 (Route.frozenExitCorr s delta a₀ cap) s₀ ∧
        ∀ k ≤ 2,
          |logOp^[k] (fun t => route.frozenApproachAvg delta a₀ t -
            Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t) s₀| ≤
            C * Real.exp (-(c / delta ^ 3)) := by
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  obtain ⟨margin_ch, hmargin_ch, _, _, hch⟩ := crossing_higher shape control units
  let η₀ : ℝ := min (s.cutEta sb fac route.eta) margin_ch
  have hη₀_pos : 0 < η₀ := lt_min (s.cutEta_pos sb fac heta_pos) hmargin_ch
  have hη₀_cut : η₀ ≤ s.cutEta sb fac route.eta := min_le_left _ _
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hη₀_dMax : η₀ ≤ s.dMax / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hη₀_dB : η₀ ≤ fac.dB / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hη₀_dDrop : η₀ ≤ s.dDrop / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨C₀, hC₀_nn, c₀, hc₀_pos, N₀, hch₀⟩ := hch η₀ ⟨hη₀_pos, min_le_right _ _⟩
  let size : ℝ := 4 * √route.eta
  have hsz_pos : 0 < size := by unfold size; positivity
  have hsz_lt : size < -fold := by
    have := built.passage.entrance.narrow; unfold size; linarith [Real.sqrt_pos_of_pos heta_pos]
  obtain ⟨b_max, hbmax_pos, hbmax_le, hsp_lb⟩ := neg_slow_band_pos shape control units hsz_pos hsz_lt
  obtain ⟨low, hlow_pos, high, hhigh_pos, hbend⟩ := bend_bounds shape ⟨hsz_pos, hsz_lt⟩
  let small : ℝ := low / 32
  let large : ℝ := 6 * high
  have hsmall_pos : 0 < small := by unfold small; positivity
  obtain ⟨C_p, _, hprec⟩ := frozenSplitAvg_precision_pointwise s sb fac shape control units hsmall_pos sb.sp_lb
  let B_prop : ℝ := 3 * Real.exp (4 * small)
  have hB_ge1 : 1 ≤ B_prop := by
    unfold B_prop
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * Real.exp (4 * small) := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by norm_num)
  obtain ⟨M_s, hMs_nn, hslope_bd⟩ := outer_tail_slope_bound shape control hsz_pos heta_pos hbmax_pos.le hsp_lb
  obtain ⟨M_dens, hMdens_nn, hGdens_sm, hGdens_bd⟩ := outer_tail_Gdens_bound control hsz_pos hbmax_pos hsp_lb
  let G_bdy : Plane → ℝ := fun za =>
    (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) η₀ za.2
  have hGbdy_cd : ContDiff ℝ 4 G_bdy :=
    (contDiff_snd.sub ((control.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).mul
      ((s.E_a_cd.of_le (Nat.cast_le.mpr (by omega : 4 ≤ 2 * order + 11))).comp
        (((contDiff_const.sub ((shape.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).prodMk
          contDiff_const).prodMk contDiff_snd))
  obtain ⟨M_bdy, hMbdy_nn, hGbdy_bd⟩ := compact_plane_c2_bound s.rx_pos.le s.aMax_pos.le hGbdy_cd
  let G_ex : Plane → ℝ := fun za =>
    (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) 0 za.2
  have hGex_cd : ContDiff ℝ 4 G_ex :=
    (contDiff_snd.sub ((control.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).mul
      ((s.E_a_cd.of_le (Nat.cast_le.mpr (by omega : 4 ≤ 2 * order + 11))).comp
        (((contDiff_const.sub ((shape.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).prodMk
          contDiff_const).prodMk contDiff_snd))
  let C_h2 : ℝ := B_prop + B_prop ^ 3 * route.eta * M_s
  let C_hom : ℝ := max (max B_prop C_h2) (B_prop + B_prop * route.eta * M_s * (3 * B_prop * C_h2 + B_prop ^ 3))
  let C_bdy : ℝ := 160 * M_bdy
  let C_tout : ℝ := 64 * route.eta * M_dens * (1 + C_hom) ^ 2 * C_hom
  let N_tot : ℕ := 14
  let K_pre : ℝ := 4 * (route.eta / 4) ^ 2 * (C_bdy + C_tout) * C₀
  let C_fin : ℝ := max (K_pre * ((2 * (N_tot + 1 : ℝ)) / c₀) ^ N_tot) 1
  have hCh_nn : 0 ≤ C_hom := by
    have : B_prop ≤ C_hom := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [hB_ge1, this]
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hd2_le_η₀ : ∀ᶠ data : Plane in escaping, data.1 ^ 2 ≤ η₀ := by
    have ht : Tendsto (fun data : Plane => data.1 ^ 2) escaping (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2)
    exact ht.eventually (Iic_mem_nhds hη₀_pos)
  have hR8_I0_le1 : ∀ᶠ data : Plane in escaping, (1 / data.1) ^ 8 * (C₀ * Real.exp (-(c₀ / data.1 ^ 3))) ≤ 1 := by
    have h1 := ((Central.exp_flat hc₀_pos 8).comp built.scale.cube).const_mul C₀
    simp only [Function.comp_apply, mul_zero] at h1
    have ht : Tendsto (fun data : Plane => (1 / data.1) ^ 8 * (C₀ * Real.exp (-(c₀ / data.1 ^ 3)))) escaping (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [built.scale.positive] with data hd; positivity
      · filter_upwards [built.scale.positive, hd_le1] with data hd hd1
        have hp : (1 / data.1) ^ 8 ≤ (1 / data.1 ^ 3) ^ 8 := by
          rw [one_div_pow, one_div_pow, ← pow_mul]
          exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
        calc (1 / data.1) ^ 8 * (C₀ * Real.exp (-(c₀ / data.1 ^ 3)))
            ≤ (1 / data.1 ^ 3) ^ 8 * (C₀ * Real.exp (-(c₀ / data.1 ^ 3))) :=
              mul_le_mul_of_nonneg_right hp (by positivity)
          _ = C₀ * (Real.exp (-(c₀ / data.1 ^ 3)) / (data.1 ^ 3) ^ 8) := by rw [one_div_pow]; ring
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  have hs_gt4 : ∀ᶠ data : Plane in escaping, 4 < data.2 := built.scale.recedes.eventually_gt_atTop 4
  have hs_lt_η₀ : ∀ᶠ data : Plane in escaping, data.2 < η₀ / data.1 ^ 2 / 4 := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < η₀ / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < η₀ / 4)))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hlt]
  let a_cap : ℝ := min (min sb.a_0 fac.aB) (min s.aMax b_max)
  have ha_cap_pos : 0 < a_cap := lt_min (lt_min sb.a_0_pos fac.aB_pos) (lt_min s.aMax_pos hbmax_pos)
  have ha_lt_cap : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| < a_cap :=
    built.passage.entrance.escape.biasSmall.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds ha_cap_pos)
  refine ⟨η₀, hη₀_pos, hη₀_cut, C_fin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), c₀ / 2, half_pos hc₀_pos, ?_⟩
  filter_upwards [built.scale.positive, hd_le1, hd2_le_η₀, hR8_I0_le1, hs_gt4, hs_lt_η₀, ha_lt_cap,
    built.near_strips shape control units]
    with data hd hd1 hd2_η hR8_I0 hs4 hs_η ha_lt hstrips
  let delta := data.1; let s₀ := data.2; let a₀ := biasAt laps delta s₀
  let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2; let R : ℝ := 1 / delta
  let I₀ : ℝ := C₀ * Real.exp (-(c₀ / delta ^ 3))
  have hI₀_nn : 0 ≤ I₀ := by positivity
  have hR1 : 1 ≤ R := (one_le_div hd).mpr hd1
  have hI0_le1 : I₀ ≤ 1 := (le_mul_of_one_le_left hI₀_nn (one_le_pow₀ hR1)).trans hR8_I0
  have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
  have hcap₀_le : cap₀ ≤ cap := div_le_div_of_nonneg_right (by linarith only [hη₀_half, heta_pos]) (sq_nonneg delta)
  have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
  have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox_a0.of_le hcap₀_pos.le hcap₀_le
  have hnarrow_rx_lt : delta * wall cap₀ < min (min sb.r_0 fac.rxB) (min s.rx 1) :=
    s.cutEta_wall_lt sb fac hη₀_cut hd hd2_η
  have hnarrow_rx : delta * wall cap₀ < s.rx := hnarrow_rx_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hnarrow_sz : delta * wall cap ≤ size := by
    apply le_of_sq_le_sq _ hsz_pos.le
    rw [mul_pow, wall_sq (div_nonneg heta_pos.le (sq_nonneg delta))]
    have : delta ^ 2 * (9 * (1 + route.eta / delta ^ 2)) = 9 * (delta ^ 2 + route.eta) := by
      calc delta ^ 2 * (9 * (1 + route.eta / delta ^ 2))
          = 9 * (delta ^ 2 * 1 + delta ^ 2 * (route.eta / delta ^ 2)) := by ring
        _ = 9 * (delta ^ 2 + route.eta) := by rw [mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    rw [this]; unfold size; rw [mul_pow, Real.sq_sqrt heta_pos.le]; linarith only [hd2_η, hη₀_half, heta_pos]
  have ha_aMax : |a₀| ≤ s.aMax := ha_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_bmax : |a₀| < b_max := ha_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha_q : |a₀| < 1 / 4 := ha_bmax.trans_le hbmax_le
  have hs_cap₀_0 : s₀ ∈ Ioo (0 : ℝ) cap₀ := ⟨by linarith only [hs4], by linarith only [hs_η, hs4]⟩
  have hs_cap_0 : s₀ ∈ Ioo (0 : ℝ) cap := ⟨by linarith only [hs4], by linarith only [hs_η, hs4, hcap₀_le]⟩
  have hdp_drop : delta ^ 2 * cap₀ ≤ s.dDrop := by
    have : delta ^ 2 * cap₀ = η₀ := mul_div_cancel₀ η₀ (pow_ne_zero 2 hd.ne')
    rw [this]; linarith only [hη₀_dDrop, s.dMax_pos.trans_le s.dMax_le_dDrop]
  have hdp_min : delta ^ 2 * cap₀ ≤ min fac.dB s.dMax := by
    have : delta ^ 2 * cap₀ = η₀ := mul_div_cancel₀ η₀ (pow_ne_zero 2 hd.ne')
    rw [this]; exact le_min (by linarith only [hη₀_dB, fac.dB_pos]) (by linarith only [hη₀_dMax, s.dMax_pos])
  have hvb₀ : VariationBounds fast slow fold delta a₀ cap₀ s₀ small large
      (shot fast slow fold delta cap₀ (s₀, a₀)) :=
    VariationBounds.of_bend shape control hbox_a0 hcap₀_pos.le hcap₀_le hlow_pos hhigh_pos hbend hd
      ((mul_le_mul_of_nonneg_left (wall_mono hcap₀_le) hd.le).trans hnarrow_sz)
      (by linarith only [hs4]) hs_cap₀_0.2
  have hsplit_cd : ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a₀) s₀ :=
    (hprec delta a₀ cap₀ s₀ hd hd1 (le_min (ha_lt.le.trans (min_le_left _ _)) ha_q.le)
      (le_min (hnarrow_rx_lt.le.trans (min_le_left _ _))
        (hnarrow_rx_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
      hdp_min ⟨hs4, hs_η⟩ hbox₀ hvb₀).1
  have hc0 := hch₀ delta hd hd1 hd2_η s₀ ⟨by linarith only [hs4], hs_η⟩ a₀ ha_q
  let y₀ : ℝ → ℝ := fun t => shot fast slow fold delta cap₀ (t, a₀) (-cap₀)
  have hy₀_sm : SmoothAt y₀ s₀ :=
    hc0.1.comp (f := fun t : ℝ => (t, a₀)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))
  have hy₀_bd (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : |iteratedDeriv k y₀ s₀| ≤ I₀ := by
    rw [← partialXY_zero_eq_iteratedDeriv hc0.1 k]; exact hc0.2.2.2.2.2.2.1 k 0 hk1 (by omega)
  have hex_sm_0 : SmoothAt (fun t : ℝ => exitDatum fast slow fold delta a₀ cap t) s₀ :=
    (hc0.2.1.comp (f := fun t : ℝ => (t, a₀))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))).congr
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs_cap₀_0) fun t ht =>
        (shot_eq_of_cap_le shape control hbox_a0 hcap₀_pos.le hcap₀_le ht
          (right_mem_Icc.mpr (by linarith only [hcap₀_pos]))).symm)
  have htr_sm_0 : SmoothAt (fun t : ℝ => transmitted fast slow fold delta a₀ cap t) s₀ :=
    (hc0.2.2.1.comp (f := fun t : ℝ => (t, a₀))
      ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))).congr
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs_cap₀_0) fun t ht =>
        (sensitivity_eq_of_cap_le shape control hbox_a0 hcap₀_pos.le hcap₀_le ht
          (right_mem_Icc.mpr (by linarith only [hcap₀_pos]))).symm)
  have hinv_sm := (iteratedDeriv_inv_sqrt2_le2 (by linarith only [hs4] : 1 ≤ s₀)).1
  have hfex_cd : ContDiffAt ℝ 2 (Route.frozenExitCorr s delta a₀ cap) s₀ := by
    have heq : Route.frozenExitCorr s delta a₀ cap =
        fun t => (delta * transmitted fast slow fold delta a₀ cap t * (2 * √(2 * t))⁻¹) *
          G_ex (delta * exitDatum fast slow fold delta a₀ cap t, a₀) := by
      funext t; unfold Route.frozenExitCorr bareFactor G_ex; field_simp [hd.ne']
    rw [heq]
    exact ((contDiffAt_const.mul (htr_sm_0.self.of_le (by simp))).mul (hinv_sm.self.of_le (by simp))).mul
      ((hGex_cd.of_le (by norm_num)).contDiffAt.comp s₀
        ((contDiffAt_const.mul (hex_sm_0.self.of_le (by simp))).prodMk contDiffAt_const))
  have harc_p := shot_spec shape control hbox_a0 (Ioo_subset_Icc_self hs_cap_0)
  have hvar_p : VariationBounds fast slow fold delta a₀ cap s₀ small large
      (shot fast slow fold delta cap (s₀, a₀)) :=
    harc_p.estimates hbox_a0 shape control (by linarith only [hs4]) hs_cap_0.2
      ⟨harc_p.response_profile hbox_a0 shape control hlow_pos hhigh_pos hbend (by rwa [abs_of_pos hd]),
       harc_p.drift_continuous control, fun _ h => harc_p.drift_bounds hbox_a0 h⟩
  obtain ⟨Bfn, hBfn_cd, hBfn_eq, hBfn_bd⟩ := outer_tail_bcut_bound s shape control hd hd1 (by linarith only [hs4])
    hcap₀_pos hs_cap₀_0 ha_aMax hnarrow_rx hbox₀ hy₀_sm hI₀_nn hI0_le1 hy₀_bd hMbdy_nn hGbdy_cd hGbdy_bd
  obtain ⟨Tfn, hTfn_cd, hTfn_eq, hTfn_bd⟩ := outer_tail_tout_bound shape control heta_pos hη₀_pos
    (by linarith only [hη₀_half, heta_pos]) hsz_pos hbmax_pos hsmall_pos hsp_lb hMs_nn hslope_bd
    hMdens_nn hGdens_sm hGdens_bd hB_ge1 rfl rfl hd hd1 hs4 hs_η ha_bmax hnarrow_sz hstrips
    hI₀_nn hI0_le1 hR8_I0 hy₀_sm hc0.1 hy₀_bd hvar_p
  refine ⟨hsplit_cd, hfex_cd, fun k hk => ?_⟩
  have hsplit_eq := frozenApproachAvg_split_eq s shape control hd hcap₀_pos hcap₀_le
    hs_cap₀_0 hnarrow_rx hdp_drop ha_aMax hbox_a0
  have htot_eq : (fun t => route.frozenApproachAvg delta a₀ t -
      Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t) =ᶠ[𝓝 s₀]
      fun t => Tfn t - Bfn t :=
    Filter.EventuallyEq.trans (by exact hsplit_eq) (hTfn_eq.sub hBfn_eq)
  have hdiff_cd : ContDiffAt ℝ 2 (fun t => route.frozenApproachAvg delta a₀ t -
      Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t) s₀ :=
    (hTfn_cd.sub hBfn_cd).congr_of_eventuallyEq htot_eq
  have hdiff_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => route.frozenApproachAvg delta a₀ t -
        Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t) s₀| ≤
        (C_bdy + C_tout) * R ^ 10 * I₀ := by
    rw [htot_eq.iteratedDeriv_eq j,
      show (fun t => Tfn t - Bfn t) = Tfn - Bfn from rfl,
      iteratedDeriv_sub (hTfn_cd.of_le (Nat.cast_le.mpr hj)) (hBfn_cd.of_le (Nat.cast_le.mpr hj))]
    have hR10 : 1 ≤ R ^ 10 := one_le_pow₀ hR1
    calc _ ≤ |iteratedDeriv j Tfn s₀| + |iteratedDeriv j Bfn s₀| := abs_sub _ _
      _ ≤ C_tout * R ^ 10 * I₀ + C_bdy * I₀ := add_le_add (hTfn_bd j hj) (hBfn_bd j hj)
      _ ≤ C_tout * R ^ 10 * I₀ + C_bdy * R ^ 10 * I₀ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hR10) hI₀_nn)
      _ = (C_bdy + C_tout) * R ^ 10 * I₀ := by ring
  have hlog := logOp_bound_of_iteratedDeriv_cd hdiff_cd (by linarith only [hs4]) hdiff_bd hk
  have h1s_sq : (1 + s₀) ^ 2 ≤ 4 * (route.eta / 4) ^ 2 * R ^ 4 := by
    have h1 : 1 + s₀ ≤ 2 * s₀ := by linarith only [hs4]
    have hs_R : s₀ ≤ (route.eta / 4) * R ^ 2 := by
      calc s₀ ≤ η₀ / delta ^ 2 / 4 := hs_η.le
        _ ≤ route.eta / delta ^ 2 / 4 :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hη₀_half, heta_pos]) (sq_nonneg delta)) (by norm_num)
        _ = (route.eta / 4) * R ^ 2 := by
          change route.eta / delta ^ 2 / 4 = (route.eta / 4) * (1 / delta) ^ 2; rw [one_div_pow]; ring
    calc (1 + s₀) ^ 2 ≤ (2 * s₀) ^ 2 := pow_le_pow_left₀ (by linarith only [hs4]) h1 2
      _ ≤ (2 * ((route.eta / 4) * R ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith only [hs4]) (by linarith only [hs_R]) 2
      _ = 4 * (route.eta / 4) ^ 2 * R ^ 4 := by ring
  have habs := delta_inv_pow_mul_exp_le_pv N_tot hc₀_pos hd hd1
  have hCbdy_nn : 0 ≤ C_bdy := mul_nonneg (by norm_num) hMbdy_nn
  have hCtout_nn : 0 ≤ C_tout :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) heta_pos.le) hMdens_nn) (sq_nonneg _)) hCh_nn
  have hKpre_nn : 0 ≤ K_pre :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg hCbdy_nn hCtout_nn)) hC₀_nn
  have hstep_eq : (4 * (route.eta / 4) ^ 2 * R ^ 4) * ((C_bdy + C_tout) * R ^ 10 * I₀) =
      K_pre * (R ^ N_tot * Real.exp (-(c₀ / delta ^ 3))) := by
    have hR14 : R ^ 4 * R ^ 10 = R ^ N_tot := by rw [← pow_add]
    calc (4 * (route.eta / 4) ^ 2 * R ^ 4) * ((C_bdy + C_tout) * R ^ 10 * I₀)
        = (4 * (route.eta / 4) ^ 2 * (C_bdy + C_tout)) * (R ^ 4 * R ^ 10) * (C₀ * Real.exp (-(c₀ / delta ^ 3))) := by ring
      _ = (4 * (route.eta / 4) ^ 2 * (C_bdy + C_tout) * C₀) * (R ^ N_tot * Real.exp (-(c₀ / delta ^ 3))) := by
          rw [hR14]; ring
  have h1s_le := mul_le_mul_of_nonneg_right h1s_sq
    (mul_nonneg (mul_nonneg (add_nonneg hCbdy_nn hCtout_nn) (pow_nonneg (by linarith only [hR1]) 10)) hI₀_nn)
  have habs_le := mul_le_mul_of_nonneg_left habs hKpre_nn
  have hfin_le : (K_pre * ((2 * (N_tot + 1 : ℝ)) / c₀) ^ N_tot) * Real.exp (-(c₀ / 2 / delta ^ 3)) ≤
      C_fin * Real.exp (-(c₀ / 2 / delta ^ 3)) :=
    mul_le_mul_of_nonneg_right (le_max_left (K_pre * ((2 * (N_tot + 1 : ℝ)) / c₀) ^ N_tot) 1)
      (Real.exp_pos (-(c₀ / 2 / delta ^ 3))).le
  calc |logOp^[k] (fun t => route.frozenApproachAvg delta a₀ t -
          Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t) s₀|
      ≤ (1 + s₀) ^ 2 * ((C_bdy + C_tout) * R ^ 10 * I₀) := hlog
    _ ≤ (4 * (route.eta / 4) ^ 2 * R ^ 4) * ((C_bdy + C_tout) * R ^ 10 * I₀) := h1s_le
    _ = K_pre * (R ^ N_tot * Real.exp (-(c₀ / delta ^ 3))) := hstep_eq
    _ ≤ K_pre * (((2 * (N_tot + 1 : ℝ)) / c₀) ^ N_tot * Real.exp (-(c₀ / 2 / delta ^ 3))) := habs_le
    _ = (K_pre * ((2 * (N_tot + 1 : ℝ)) / c₀) ^ N_tot) * Real.exp (-(c₀ / 2 / delta ^ 3)) := (mul_assoc _ _ _).symm
    _ ≤ C_fin * Real.exp (-(c₀ / 2 / delta ^ 3)) := hfin_le

/-- Difference bound through order 2 for `t ↦ G (f₁ t, g₁ t) - G (f₀ t, g₀ t)` when `f₁ s₀ = f₀ s₀` and `g₁ s₀ = g₀ s₀`. -/
private theorem iteratedDeriv_comp_pair_diff_le2_cd {G : Plane → ℝ} {f₁ f₀ g₁ g₀ : ℝ → ℝ}
    {s₀ M Y E : ℝ}
    (hG : ContDiffAt ℝ 3 G (f₀ s₀, g₀ s₀))
    (hf₁ : ContDiffAt ℝ 2 f₁ s₀) (hf₀ : ContDiffAt ℝ 2 f₀ s₀)
    (hg₁ : ContDiffAt ℝ 2 g₁ s₀) (hg₀ : ContDiffAt ℝ 2 g₀ s₀)
    (hf_eq : f₁ s₀ = f₀ s₀) (hg_eq : g₁ s₀ = g₀ s₀)
    (hM : 0 ≤ M) (hY : 1 ≤ Y) (hE : 0 ≤ E)
    (hG1 : ∀ v : Plane, ‖v‖ = 1 → |fderiv ℝ G (f₀ s₀, g₀ s₀) v| ≤ M)
    (hG2 : ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fun q => fderiv ℝ G q w) (f₀ s₀, g₀ s₀) v| ≤ M)
    (hd₁ : |deriv f₁ s₀| ≤ Y ∧ |deriv f₀ s₀| ≤ Y ∧ |deriv g₁ s₀| ≤ Y ∧ |deriv g₀ s₀| ≤ Y)
    (hdiff : ∀ r, 1 ≤ r → r ≤ 2 →
      |iteratedDeriv r (fun t => f₁ t - f₀ t) s₀| ≤ E ∧ |iteratedDeriv r (fun t => g₁ t - g₀ t) s₀| ≤ E) :
    ∀ j ≤ 2, |iteratedDeriv j (fun t => G (f₁ t, g₁ t) - G (f₀ t, g₀ t)) s₀| ≤ 10 * M * Y * E := by
  let p₁ : ℝ → Plane := fun t => (f₁ t, g₁ t)
  let p₀ : ℝ → Plane := fun t => (f₀ t, g₀ t)
  have hp_eq : p₁ s₀ = p₀ s₀ := Prod.ext hf_eq hg_eq
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hG' : ContDiffAt ℝ 3 G (p₀ s₀) := hG
  have hd_pair (H : Plane → ℝ) (hH : ContDiffAt ℝ 1 H (p₀ s₀))
      (f g : ℝ → ℝ) (hf : ContDiffAt ℝ 1 f s₀) (hg : ContDiffAt ℝ 1 g s₀)
      (hp : (f s₀, g s₀) = p₀ s₀) :
      HasDerivAt (fun t => H (f t, g t))
        (fderiv ℝ H (p₀ s₀) (1, 0) * deriv f s₀ + fderiv ℝ H (p₀ s₀) (0, 1) * deriv g s₀) s₀ := by
    have hH_fg : ContDiffAt ℝ 1 H (f s₀, g s₀) := hp.symm ▸ hH
    have h1 := (hH_fg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s₀
      ((hf.differentiableAt one_ne_zero).hasDerivAt.prodMk (hg.differentiableAt one_ne_zero).hasDerivAt)
    refine h1.congr_deriv ?_
    have hsp : ((deriv f s₀, deriv g s₀) : Plane) = deriv f s₀ • (1, 0) + deriv g s₀ • (0, 1) := by ext <;> simp
    rw [hp, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hd_diff_lin (H : Plane → ℝ) (hH : ContDiffAt ℝ 1 H (p₀ s₀))
      (hHb : ∀ v : Plane, ‖v‖ = 1 → |fderiv ℝ H (p₀ s₀) v| ≤ M) :
      |deriv (fun t => H (p₁ t) - H (p₀ t)) s₀| ≤ 2 * M * E := by
    have h1 := hd_pair H hH f₁ g₁ (hf₁.of_le (by norm_num)) (hg₁.of_le (by norm_num)) hp_eq
    have h0 := hd_pair H hH f₀ g₀ (hf₀.of_le (by norm_num)) (hg₀.of_le (by norm_num)) rfl
    have heq_sub : deriv (fun t => H (p₁ t) - H (p₀ t)) s₀ =
        fderiv ℝ H (p₀ s₀) (1, 0) * (deriv f₁ s₀ - deriv f₀ s₀) +
        fderiv ℝ H (p₀ s₀) (0, 1) * (deriv g₁ s₀ - deriv g₀ s₀) := by
      rw [(h1.fun_sub h0).deriv]; ring
    have hf1d : |deriv f₁ s₀ - deriv f₀ s₀| ≤ E := by
      have h := (hdiff 1 le_rfl (by omega)).1
      rwa [iteratedDeriv_one, deriv_fun_sub (hf₁.differentiableAt (by norm_num)) (hf₀.differentiableAt (by norm_num))] at h
    have hg1d : |deriv g₁ s₀ - deriv g₀ s₀| ≤ E := by
      have h := (hdiff 1 le_rfl (by omega)).2
      rwa [iteratedDeriv_one, deriv_fun_sub (hg₁.differentiableAt (by norm_num)) (hg₀.differentiableAt (by norm_num))] at h
    rw [heq_sub]
    calc _ ≤ |fderiv ℝ H (p₀ s₀) (1, 0)| * |deriv f₁ s₀ - deriv f₀ s₀| +
              |fderiv ℝ H (p₀ s₀) (0, 1)| * |deriv g₁ s₀ - deriv g₀ s₀| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ M * E + M * E := add_le_add (mul_le_mul (hHb _ he1) hf1d (abs_nonneg _) hM)
            (mul_le_mul (hHb _ he2) hg1d (abs_nonneg _) hM)
      _ = 2 * M * E := by ring
  have hcomp_ev (f g : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀)
      (hp : (f s₀, g s₀) = p₀ s₀) :
      deriv (fun t => G (f t, g t)) =ᶠ[𝓝 s₀]
        fun t => fderiv ℝ G (f t, g t) (1, 0) * deriv f t + fderiv ℝ G (f t, g t) (0, 1) * deriv g t := by
    have hcont : ContinuousAt (fun t => (f t, g t)) s₀ := hf.continuousAt.prodMk hg.continuousAt
    have hG_fg : ContDiffAt ℝ 3 G (f s₀, g s₀) := hp.symm ▸ hG'
    filter_upwards [hcont.tendsto.eventually (hG_fg.eventually (by norm_num)),
      hf.eventually (by norm_num), hg.eventually (by norm_num)] with t hGt hft hgt
    have h1 := (hGt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hft.differentiableAt (by norm_num)).hasDerivAt.prodMk (hgt.differentiableAt (by norm_num)).hasDerivAt)
    have hsp : ((deriv f t, deriv g t) : Plane) = deriv f t • (1, 0) + deriv g t • (0, 1) := by ext <;> simp
    change deriv (G ∘ fun x => (f x, g x)) t = _
    rw [h1.deriv, hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hcd_d1 {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f s₀) : DifferentiableAt ℝ (deriv f) s₀ := by
    have heq : deriv f = fun t => fderiv ℝ f t 1 := by funext t; rw [fderiv_eq_smul_deriv, one_smul]
    rw [heq]; exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hME : 0 ≤ M * E := mul_nonneg hM hE
  intro j hj
  match j with
  | 0 =>
    rw [iteratedDeriv_zero]
    change |G (p₁ s₀) - G (p₀ s₀)| ≤ _
    rw [hp_eq, sub_self, abs_zero]
    positivity
  | 1 =>
    rw [iteratedDeriv_one]
    exact (hd_diff_lin G (hG.of_le (by norm_num)) hG1).trans (by nlinarith only [hME, hY])
  | 2 =>
    have hfd_w (w : Plane) : ContDiffAt ℝ 2 (fun q => fderiv ℝ G q w) (p₀ s₀) :=
      (hG.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    let G1 : Plane → ℝ := fun q => fderiv ℝ G q (1, 0)
    let G2 : Plane → ℝ := fun q => fderiv ℝ G q (0, 1)
    have hdeq : deriv (fun t => G (p₁ t) - G (p₀ t)) =ᶠ[𝓝 s₀]
        fun t => (G1 (p₁ t) - G1 (p₀ t)) * deriv f₁ t + G1 (p₀ t) * (deriv f₁ t - deriv f₀ t) +
          ((G2 (p₁ t) - G2 (p₀ t)) * deriv g₁ t + G2 (p₀ t) * (deriv g₁ t - deriv g₀ t)) := by
      have hG_p1 : ContDiffAt ℝ 3 G (p₁ s₀) := hp_eq.symm ▸ hG'
      filter_upwards [hcomp_ev f₁ g₁ hf₁ hg₁ hp_eq, hcomp_ev f₀ g₀ hf₀ hg₀ rfl,
        hf₁.eventually (by norm_num), hf₀.eventually (by norm_num),
        hg₁.eventually (by norm_num), hg₀.eventually (by norm_num),
        (hf₁.continuousAt.prodMk hg₁.continuousAt).tendsto.eventually (hG_p1.eventually (by norm_num)),
        (hf₀.continuousAt.prodMk hg₀.continuousAt).tendsto.eventually (hG'.eventually (by norm_num))]
        with t h1 h0 hf1t hf0t hg1t hg0t hG1t hG0t
      have hd1_t := (hG1t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hf1t.differentiableAt (by norm_num)).hasDerivAt.prodMk (hg1t.differentiableAt (by norm_num)).hasDerivAt)
      have hd0_t := (hG0t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hf0t.differentiableAt (by norm_num)).hasDerivAt.prodMk (hg0t.differentiableAt (by norm_num)).hasDerivAt)
      change deriv (fun y => (G ∘ fun x => (f₁ x, g₁ x)) y - (G ∘ fun x => (f₀ x, g₀ x)) y) t = _
      rw [deriv_fun_sub hd1_t.differentiableAt hd0_t.differentiableAt]
      dsimp only [Function.comp_def] at h1 h0 ⊢
      rw [h1, h0]
      dsimp only [G1, G2, p₁, p₀]; ring
    have hd_sub_g (H : Plane → ℝ) (hH : ContDiffAt ℝ 1 H (p₀ s₀)) :
        HasDerivAt (fun t => H (p₁ t) - H (p₀ t)) (deriv (fun t => H (p₁ t) - H (p₀ t)) s₀) s₀ :=
      ((hd_pair H hH f₁ g₁ (hf₁.of_le (by norm_num)) (hg₁.of_le (by norm_num)) hp_eq).fun_sub
        (hd_pair H hH f₀ g₀ (hf₀.of_le (by norm_num)) (hg₀.of_le (by norm_num)) rfl)).differentiableAt.hasDerivAt
    have hd_G10 := hd_pair G1 ((hfd_w (1, 0)).of_le (by norm_num)) f₀ g₀ (hf₀.of_le (by norm_num)) (hg₀.of_le (by norm_num)) rfl
    have hd_G20 := hd_pair G2 ((hfd_w (0, 1)).of_le (by norm_num)) f₀ g₀ (hf₀.of_le (by norm_num)) (hg₀.of_le (by norm_num)) rfl
    have hD2_val := (((hd_sub_g G1 ((hfd_w (1, 0)).of_le (by norm_num))).fun_mul (hcd_d1 hf₁).hasDerivAt).fun_add
      (hd_G10.fun_mul ((hcd_d1 hf₁).hasDerivAt.fun_sub (hcd_d1 hf₀).hasDerivAt))).fun_add
      (((hd_sub_g G2 ((hfd_w (0, 1)).of_le (by norm_num))).fun_mul (hcd_d1 hg₁).hasDerivAt).fun_add
        (hd_G20.fun_mul ((hcd_d1 hg₁).hasDerivAt.fun_sub (hcd_d1 hg₀).hasDerivAt)))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq, hD2_val.deriv]
    simp only [hp_eq, sub_self, zero_mul, add_zero]
    have hG1d_b := hd_diff_lin G1 ((hfd_w (1, 0)).of_le (by norm_num)) (fun v hv => hG2 v (1, 0) hv he1)
    have hG2d_b := hd_diff_lin G2 ((hfd_w (0, 1)).of_le (by norm_num)) (fun v hv => hG2 v (0, 1) hv he2)
    have hG10_b : |fderiv ℝ G1 (p₀ s₀) (1, 0) * deriv f₀ s₀ + fderiv ℝ G1 (p₀ s₀) (0, 1) * deriv g₀ s₀| ≤ 2 * M * Y := by
      calc _ ≤ |fderiv ℝ G1 (p₀ s₀) (1, 0)| * |deriv f₀ s₀| + |fderiv ℝ G1 (p₀ s₀) (0, 1)| * |deriv g₀ s₀| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M * Y + M * Y := add_le_add (mul_le_mul (hG2 _ _ he1 he1) hd₁.2.1 (abs_nonneg _) hM)
              (mul_le_mul (hG2 _ _ he2 he1) hd₁.2.2.2 (abs_nonneg _) hM)
        _ = 2 * M * Y := by ring
    have hG20_b : |fderiv ℝ G2 (p₀ s₀) (1, 0) * deriv f₀ s₀ + fderiv ℝ G2 (p₀ s₀) (0, 1) * deriv g₀ s₀| ≤ 2 * M * Y := by
      calc _ ≤ |fderiv ℝ G2 (p₀ s₀) (1, 0)| * |deriv f₀ s₀| + |fderiv ℝ G2 (p₀ s₀) (0, 1)| * |deriv g₀ s₀| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M * Y + M * Y := add_le_add (mul_le_mul (hG2 _ _ he1 he2) hd₁.2.1 (abs_nonneg _) hM)
              (mul_le_mul (hG2 _ _ he2 he2) hd₁.2.2.2 (abs_nonneg _) hM)
        _ = 2 * M * Y := by ring
    have hf1_sub : |deriv f₁ s₀ - deriv f₀ s₀| ≤ E := by
      have h := (hdiff 1 le_rfl (by omega)).1
      rwa [iteratedDeriv_one, deriv_fun_sub (hf₁.differentiableAt (by norm_num)) (hf₀.differentiableAt (by norm_num))] at h
    have hg1_sub : |deriv g₁ s₀ - deriv g₀ s₀| ≤ E := by
      have h := (hdiff 1 le_rfl (by omega)).2
      rwa [iteratedDeriv_one, deriv_fun_sub (hg₁.differentiableAt (by norm_num)) (hg₀.differentiableAt (by norm_num))] at h
    have hsub_ev (f g : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀) :
        deriv (fun t => f t - g t) =ᶠ[𝓝 s₀] fun t => deriv f t - deriv g t :=
      ((hf.eventually (by norm_num)).and (hg.eventually (by norm_num))).mono fun t ⟨hft, hgt⟩ =>
        deriv_fun_sub (hft.differentiableAt (by norm_num)) (hgt.differentiableAt (by norm_num))
    have hf2_sub : |deriv (deriv f₁) s₀ - deriv (deriv f₀) s₀| ≤ E := by
      have h := (hdiff 2 (by omega) le_rfl).1
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hsub_ev f₁ f₀ hf₁ hf₀).deriv_eq,
        deriv_fun_sub (hcd_d1 hf₁) (hcd_d1 hf₀)] at h
      exact h
    have hg2_sub : |deriv (deriv g₁) s₀ - deriv (deriv g₀) s₀| ≤ E := by
      have h := (hdiff 2 (by omega) le_rfl).2
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hsub_ev g₁ g₀ hg₁ hg₀).deriv_eq,
        deriv_fun_sub (hcd_d1 hg₁) (hcd_d1 hg₀)] at h
      exact h
    have h1 := mul_le_mul hG1d_b hd₁.1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hG10_b hf1_sub (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul (hG1 _ he1) hf2_sub (abs_nonneg _) hM
    have h4 := mul_le_mul hG2d_b hd₁.2.2.1 (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul hG20_b hg1_sub (abs_nonneg _) (by positivity)
    have h6 := mul_le_mul (hG1 _ he2) hg2_sub (abs_nonneg _) hM
    calc _ ≤ (|deriv (fun t => G1 (p₁ t) - G1 (p₀ t)) s₀| * |deriv f₁ s₀| +
              (|fderiv ℝ G1 (p₀ s₀) (1, 0) * deriv f₀ s₀ + fderiv ℝ G1 (p₀ s₀) (0, 1) * deriv g₀ s₀| * |deriv f₁ s₀ - deriv f₀ s₀| +
                |G1 (p₀ s₀)| * |deriv (deriv f₁) s₀ - deriv (deriv f₀) s₀|)) +
             (|deriv (fun t => G2 (p₁ t) - G2 (p₀ t)) s₀| * |deriv g₁ s₀| +
              (|fderiv ℝ G2 (p₀ s₀) (1, 0) * deriv f₀ s₀ + fderiv ℝ G2 (p₀ s₀) (0, 1) * deriv g₀ s₀| * |deriv g₁ s₀ - deriv g₀ s₀| +
                |G2 (p₀ s₀)| * |deriv (deriv g₁) s₀ - deriv (deriv g₀) s₀|)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          · refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (2 * M * E * Y + (2 * M * Y * E + M * E)) + (2 * M * E * Y + (2 * M * Y * E + M * E)) := by
          linarith only [h1, h2, h3, h4, h5, h6]
      _ = 8 * M * Y * E + 2 * M * E := by ring
      _ ≤ 10 * M * Y * E := by nlinarith only [hME, hY]
  | _ + 3 => omega

/-- Freezing `biasAt laps delta t` to `a₀ = biasAt laps delta s₀` inside `Route.exitCorr` is exponentially flat
through 2 `logOp` derivatives. -/
theorem Assembled.exitCorr_freeze_flat {fast slow : ℝ → ℝ}
    {fold height lower upper coeff : ℝ} {order : ℕ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
      let delta := data.1
      let s₀ := data.2
      let a₀ := biasAt laps delta s₀
      let cap := route.eta / delta ^ 2
      ContDiffAt ℝ 2 (Route.exitCorr s route laps delta) s₀ ∧
      ContDiffAt ℝ 2 (Route.frozenExitCorr s delta a₀ cap) s₀ ∧
      ∀ k ≤ 2,
        |logOp^[k] (Route.exitCorr s route laps delta) s₀ -
         logOp^[k] (Route.frozenExitCorr s delta a₀ cap) s₀| ≤
          C * Real.exp (-(c / delta ^ 3)) := by
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  obtain ⟨small, hsmall, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  let G_ex : Plane → ℝ := fun za =>
    (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) 0 za.2
  have hGex_cd : ContDiff ℝ 4 G_ex :=
    (contDiff_snd.sub ((control.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).mul
      ((s.E_a_cd.of_le (Nat.cast_le.mpr (by omega : 4 ≤ 2 * order + 11))).comp
        (((contDiff_const.sub ((shape.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).prodMk
          contDiff_const).prodMk contDiff_snd))
  obtain ⟨M_ex, hMex_nn, hGex_bd⟩ := compact_plane_c2_bound s.rx_pos.le s.aMax_pos.le hGex_cd
  let η₀ : ℝ := s.cutEta sb fac route.eta
  have hη₀_pos : 0 < η₀ := s.cutEta_pos sb fac heta_pos
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  let K_z : ℝ := 1 + 10 * C_cr
  let K_fr : ℝ := 1 + 1032 * C_cr
  let K_tot : ℝ := 4 * (route.eta / 4) ^ 2 * (4 * (4128 * C_cr) * (10 * M_ex * K_z ^ 2) +
    4 * (4 * C_cr) * (10 * M_ex * K_z * K_fr)) * C_a
  let N_tot : ℕ := 3 * N_cr + 4
  let C_fin : ℝ := max (K_tot * ((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot) 1
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hd2_le_η₀ : ∀ᶠ data : Plane in escaping, data.1 ^ 2 ≤ η₀ := by
    have ht : Tendsto (fun data : Plane => data.1 ^ 2) escaping (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2)
    exact ht.eventually (Iic_mem_nhds hη₀_pos)
  have hs_ge1 : ∀ᶠ data : Plane in escaping, 1 ≤ data.2 := built.scale.recedes.eventually_ge_atTop 1
  have hs_lt_η₀ : ∀ᶠ data : Plane in escaping, data.2 < η₀ / data.1 ^ 2 := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < η₀ :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually (nhdsWithin_le_nhds (Iio_mem_nhds hη₀_pos))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hlt]
  have hs_lt_eta : ∀ᶠ data : Plane in escaping, data.2 < route.eta / (4 * data.1 ^ 2) := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (by positivity : 0 < 4 * data.1 ^ 2)]; linarith only [hlt]
  have ha_aMax : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| ≤ s.aMax :=
    Filter.Eventually.mono
      (built.passage.entrance.escape.biasSmall.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds s.aMax_pos))
      fun _ h => le_of_lt h
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have h1 := ((Central.exp_flat hc_a 0).comp built.scale.cube).const_mul C_a
    simp only [Function.comp_apply, pow_zero, div_one, mul_zero] at h1
    exact h1.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), c_a / 2, half_pos hc_a, ?_⟩
  filter_upwards [hcr_ev, ha_ev, built.scale.positive, hd_le1, hd2_le_η₀, hs_ge1, hs_lt_η₀, hs_lt_eta,
    ha_aMax, hCa_exp, built.near_strips shape control units]
    with data hcr ha hd hd1 hd2_η hs1 hs_η hs_eta ha_max hEa1 hstrips
  let delta := data.1; let s₀ := data.2; let a : ℝ → ℝ := biasAt laps delta; let a₀ : ℝ := a s₀
  let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2; let R : ℝ := 1 / delta
  let E_a : ℝ := C_a * Real.exp (-(c_a / delta ^ 3))
  have hR1 : 1 ≤ R := (one_le_div hd).mpr hd1
  have hEa_nn : 0 ≤ E_a := by positivity
  have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
  have hcap₀_le : cap₀ ≤ cap := div_le_div_of_nonneg_right (by linarith only [hη₀_half, heta_pos]) (sq_nonneg delta)
  have hs_cap₀ : s₀ ∈ Ioo (0 : ℝ) cap₀ := ⟨by linarith only [hs1], hs_η⟩
  have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
  have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox_a0.of_le hcap₀_pos.le hcap₀_le
  have hnarrow_rx : delta * wall cap₀ < s.rx :=
    (s.cutEta_wall_lt sb fac le_rfl hd hd2_η).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmem_ex : (delta * exitDatum fast slow fold delta a₀ cap s₀, a₀) ∈
      Icc (-s.rx) s.rx ×ˢ Icc (-s.aMax) s.aMax := by
    have heq0 : exitDatum fast slow fold delta a₀ cap s₀ = exitDatum fast slow fold delta a₀ cap₀ s₀ :=
      shot_eq_of_cap_le shape control hbox_a0 hcap₀_pos.le hcap₀_le hs_cap₀
        (right_mem_Icc.mpr (by linarith only [hcap₀_pos]))
    have hp := (shot_spec shape control hbox₀ (Ioo_subset_Icc_self hs_cap₀)).above 0
      (left_mem_Icc.mpr hcap₀_pos.le)
    rw [neg_zero] at hp
    have hzx : |delta * exitDatum fast slow fold delta a₀ cap s₀| ≤ s.rx := by
      rw [heq0, abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hcap₀_pos.le)) hd.le).trans hnarrow_rx.le
    exact ⟨abs_le.mp hzx, abs_le.mp ha_max⟩
  let trFn : Plane → ℝ := fun q => transmitted fast slow fold delta q.2 cap q.1
  let exFn : Plane → ℝ := fun q => exitDatum fast slow fold delta q.2 cap q.1
  have htr_m_sm : SmoothAt (fun t => trFn (t, a t)) s₀ :=
    hcr.2.2.1.comp (f := fun t => (t, a t)) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have htr_f_sm : SmoothAt (fun t => trFn (t, a₀)) s₀ :=
    hcr.2.2.1.comp (f := fun t => (t, a₀)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))
  have hex_m_sm : SmoothAt (fun t => exFn (t, a t)) s₀ :=
    hcr.2.1.comp (f := fun t => (t, a t)) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have hex_f_sm : SmoothAt (fun t => exFn (t, a₀)) s₀ :=
    hcr.2.1.comp (f := fun t => (t, a₀)) ((SmoothAt.of_contDiff contDiff_id).prodMk (SmoothAt.const a₀ s₀))
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  let B_m : ℝ → ℝ := fun t => delta * trFn (t, a t) * (2 * √(2 * t))⁻¹
  let B_f : ℝ → ℝ := fun t => delta * trFn (t, a₀) * (2 * √(2 * t))⁻¹
  let H_m : ℝ → ℝ := fun t => G_ex (delta * exFn (t, a t), a t)
  let H_f : ℝ → ℝ := fun t => G_ex (delta * exFn (t, a₀), a₀)
  have hBm_cd : ContDiffAt ℝ 2 B_m s₀ :=
    ((contDiffAt_const.mul (htr_m_sm.self.of_le (by simp))).mul (hinv_sm.self.of_le (by simp)))
  have hBf_cd : ContDiffAt ℝ 2 B_f s₀ :=
    ((contDiffAt_const.mul (htr_f_sm.self.of_le (by simp))).mul (hinv_sm.self.of_le (by simp)))
  have hHm_cd : ContDiffAt ℝ 2 H_m s₀ :=
    (hGex_cd.of_le (by norm_num)).contDiffAt.comp s₀
      ((contDiffAt_const.mul (hex_m_sm.self.of_le (by simp))).prodMk (ha.1.self.of_le (by simp)))
  have hHf_cd : ContDiffAt ℝ 2 H_f s₀ :=
    (hGex_cd.of_le (by norm_num)).contDiffAt.comp s₀
      ((contDiffAt_const.mul (hex_f_sm.self.of_le (by simp))).prodMk contDiffAt_const)
  have hcm_eq : Route.exitCorr s route laps delta = fun t => B_m t * H_m t := by
    funext t; unfold Route.exitCorr Route.frozenExitCorr bareFactor B_m H_m trFn exFn G_ex a; field_simp [hd.ne']; dsimp only [cap]
  have hcf_eq : Route.frozenExitCorr s delta a₀ cap = fun t => B_f t * H_f t := by
    funext t; unfold Route.frozenExitCorr bareFactor B_f H_f trFn exFn G_ex; field_simp [hd.ne']
  refine ⟨by rw [hcm_eq]; exact hBm_cd.mul hHm_cd, by rw [hcf_eq]; exact hBf_cd.mul hHf_cd, fun k hk => ?_⟩
  have htr_fr (r : ℕ) (hr : r ≤ 2) : |iteratedDeriv r (fun t => trFn (t, a t) - trFn (t, a₀)) s₀| ≤
      1032 * C_cr * R ^ N_cr * E_a := by
    have htr_pbd (i j : ℕ) (_ : 1 ≤ i + j) (h2 : i + j ≤ 3) : |partialXY i j trFn (s₀, a₀)| ≤ 8 * C_cr * R ^ N_cr := by
      have hb := hcr.2.2.2.2.2.2.2.1 (partialList i j) (by rw [partialList_length]; omega)
      rw [prodNorm_partialList, mul_one] at hb
      have hexp1 : Real.exp (-(small / 2 * depthPower s₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have hdp_nn : 0 ≤ depthPower s₀ := mul_nonneg (by linarith only [hs1]) (Real.sqrt_nonneg _)
        nlinarith only [hsmall, hdp_nn])
      exact hb.trans (by
        calc C_cr * R ^ N_cr * Real.exp (-(small / 2 * depthPower s₀))
            ≤ C_cr * R ^ N_cr * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ ≤ 8 * C_cr * R ^ N_cr := by nlinarith only [show 0 ≤ C_cr * R ^ N_cr by positivity])
    match r with
    | 0 => simp [iteratedDeriv_zero, a₀]; positivity
    | 1 =>
      exact (iteratedDeriv_freeze_bias hcr.2.2.1 ha.1 rfl (by positivity : 0 ≤ 8 * C_cr * R ^ N_cr)
        hEa_nn hEa1 htr_pbd ha.2 (k := 1) (by omega)).trans_eq (by ring)
    | 2 =>
      exact (iteratedDeriv_freeze_bias hcr.2.2.1 ha.1 rfl (by positivity : 0 ≤ 8 * C_cr * R ^ N_cr)
        hEa_nn hEa1 htr_pbd ha.2 (k := 2) (by omega)).trans_eq (by ring)
    | _ + 3 => omega
  have hex_fr (r : ℕ) (hr : r ≤ 2) : |iteratedDeriv r (fun t => exFn (t, a t) - exFn (t, a₀)) s₀| ≤
      1032 * C_cr * R ^ N_cr * E_a := by
    match r with
    | 0 => simp [iteratedDeriv_zero, a₀]; positivity
    | 1 =>
      have h := iteratedDeriv_freeze_bias hcr.2.1 ha.1 rfl (by positivity : 0 ≤ 8 * C_cr * R ^ N_cr)
        hEa_nn hEa1 (fun i j h1 h2 => by
          have hb := (hcr.2.2.2.2.2.1 (partialList i j) (by rw [partialList_length]; omega)
            (by rw [partialList_length]; omega)).2.1
          rw [prodNorm_partialList, mul_one] at hb
          exact hb.trans (by nlinarith only [show 0 ≤ C_cr * R ^ N_cr by positivity])) ha.2 (k := 1) (by omega)
      exact h.trans_eq (by ring)
    | 2 =>
      have h := iteratedDeriv_freeze_bias hcr.2.1 ha.1 rfl (by positivity : 0 ≤ 8 * C_cr * R ^ N_cr)
        hEa_nn hEa1 (fun i j h1 h2 => by
          have hb := (hcr.2.2.2.2.2.1 (partialList i j) (by rw [partialList_length]; omega)
            (by rw [partialList_length]; omega)).2.1
          rw [prodNorm_partialList, mul_one] at hb
          exact hb.trans (by nlinarith only [show 0 ≤ C_cr * R ^ N_cr by positivity])) ha.2 (k := 2) (by omega)
      exact h.trans_eq (by ring)
    | _ + 3 => omega
  have hBm_sub_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j (fun t => B_m t - B_f t) s₀| ≤
      4128 * C_cr * R ^ N_cr * E_a := by
    have heq : (fun t => B_m t - B_f t) = fun t => delta * ((trFn (t, a t) - trFn (t, a₀)) * (2 * √(2 * t))⁻¹) := by
      funext t; dsimp only [B_m, B_f]; ring
    rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
    have hmul := iteratedDeriv_mul_le2_cd ((htr_m_sm.self.of_le (by simp)).sub (htr_f_sm.self.of_le (by simp)))
      (hinv_sm.self.of_le (by simp)) (by positivity) zero_le_one htr_fr hinv_bd j hj
    calc delta * _ ≤ 1 * (4 * (1032 * C_cr * R ^ N_cr * E_a) * 1) := mul_le_mul hd1 hmul (abs_nonneg _) zero_le_one
      _ = 4128 * C_cr * R ^ N_cr * E_a := by ring
  have hBf_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j B_f s₀| ≤ 4 * C_cr * R ^ N_cr := by
    have heq : B_f = fun t => delta * (trFn (t, a₀) * (2 * √(2 * t))⁻¹) := by funext t; dsimp only [B_f]; ring
    rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
    have htr_p (r : ℕ) (hr : r ≤ 2) : |iteratedDeriv r (fun t => trFn (t, a₀)) s₀| ≤ C_cr * R ^ N_cr := by
      rw [← partialXY_zero_eq_iteratedDeriv hcr.2.2.1 r]
      have hb := hcr.2.2.2.2.2.2.2.1 (partialList r 0) (by rw [partialList_length]; omega)
      rw [prodNorm_partialList, mul_one] at hb
      exact hb.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        have hdp_nn : 0 ≤ depthPower s₀ := mul_nonneg (by linarith only [hs1]) (Real.sqrt_nonneg _)
        nlinarith only [hsmall, hdp_nn])))
    have hmul := iteratedDeriv_mul_le2_cd (htr_f_sm.self.of_le (by simp)) (hinv_sm.self.of_le (by simp))
      (by positivity) zero_le_one htr_p hinv_bd j hj
    calc delta * _ ≤ 1 * (4 * (C_cr * R ^ N_cr) * 1) := mul_le_mul hd1 hmul (abs_nonneg _) zero_le_one
      _ = 4 * C_cr * R ^ N_cr := by ring
  have hdz_bd (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
      |iteratedDeriv r (fun t => delta * exFn (t, a t)) s₀| ≤ K_z * R ^ N_cr := by
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
    have h := iteratedDeriv_comp_pair_pos_le2 (f := fun t => t) (g := a) hcr.2.1
      (SmoothAt.of_contDiff contDiff_id) ha.1 (by positivity : 0 ≤ C_cr * R ^ N_cr) le_rfl
      (fun i l h1 h2 => by
        have hb := (hcr.2.2.2.2.2.1 (partialList i l) (by rw [partialList_length]; omega)
          (by rw [partialList_length]; omega)).2.1
        rwa [prodNorm_partialList, mul_one] at hb)
      (fun m hm1 hm2 => ⟨by
        match m with
        | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
        | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'']; simp,
        (ha.2 m hm1 (by omega)).trans hEa1⟩) hr1 hr2
    calc delta * _ ≤ 1 * (10 * (C_cr * R ^ N_cr) * 1 ^ 2) := mul_le_mul hd1 h (abs_nonneg _) zero_le_one
      _ ≤ K_z * R ^ N_cr := by unfold K_z; nlinarith only [pow_nonneg (by positivity : 0 ≤ R) N_cr]
  have hdz0_bd : |deriv (fun t => delta * exFn (t, a₀)) s₀| ≤ K_z * R ^ N_cr := by
    rw [show (fun t => delta * exFn (t, a₀)) = fun t => delta * exFn (t, a₀) from rfl,
      deriv_const_mul delta (hex_f_sm.self.differentiableAt (by simp)), abs_mul, abs_of_pos hd]
    have h1 : |deriv (fun t => exFn (t, a₀)) s₀| ≤ C_cr * R ^ N_cr := by
      rw [← iteratedDeriv_one, ← partialXY_zero_eq_iteratedDeriv hcr.2.1 1]
      have hb := (hcr.2.2.2.2.2.1 (partialList 1 0) (by rw [partialList_length])
        (by rw [partialList_length]; omega)).2.1
      rwa [prodNorm_partialList, mul_one] at hb
    calc delta * _ ≤ 1 * (C_cr * R ^ N_cr) := mul_le_mul hd1 h1 (abs_nonneg _) zero_le_one
      _ ≤ K_z * R ^ N_cr := by unfold K_z; nlinarith only [pow_nonneg (by positivity : 0 ≤ R) N_cr, hC_cr]
  have hKz_ge1 : 1 ≤ K_z * R ^ N_cr := by unfold K_z; nlinarith only [one_le_pow₀ hR1 (n := N_cr), hC_cr]
  have hHm_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j H_m s₀| ≤ 10 * M_ex * (K_z * R ^ N_cr) ^ 2 := by
    have h0 := hGex_bd _ hmem_ex
    exact iteratedDeriv_comp_pair_le2_cd_simple (hGex_cd.of_le (by norm_num)).contDiffAt
      (contDiffAt_const.mul (hex_m_sm.self.of_le (by simp))) (ha.1.self.of_le (by simp))
      hMex_nn hKz_ge1 h0.1 h0.2.1 h0.2.2 hdz_bd
      (fun r hr1 hr2 => ((ha.2 r hr1 (by omega)).trans hEa1).trans hKz_ge1) j hj
  have hHm_sub_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => H_m t - H_f t) s₀| ≤
        10 * M_ex * (K_z * R ^ N_cr) * (K_fr * R ^ N_cr * E_a) := by
    have h0 := hGex_bd _ hmem_ex
    exact iteratedDeriv_comp_pair_diff_le2_cd (hGex_cd.of_le (by norm_num)).contDiffAt
      (contDiffAt_const.mul (hex_m_sm.self.of_le (by simp)))
      (contDiffAt_const.mul (hex_f_sm.self.of_le (by simp)))
      (ha.1.self.of_le (by simp)) contDiffAt_const rfl rfl
      hMex_nn hKz_ge1 (by positivity) h0.2.1 h0.2.2
      ⟨by simpa only [iteratedDeriv_one] using hdz_bd 1 le_rfl (by omega), hdz0_bd,
       by simpa only [iteratedDeriv_one] using ((ha.2 1 le_rfl (by omega)).trans hEa1).trans hKz_ge1,
       by simp; positivity⟩
      (fun r hr1 hr2 => ⟨by
          have heq : (fun t => delta * exFn (t, a t) - delta * exFn (t, a₀)) =
              fun t => delta * (exFn (t, a t) - exFn (t, a₀)) := by funext t; ring
          rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
          calc delta * _ ≤ 1 * (1032 * C_cr * R ^ N_cr * E_a) :=
                mul_le_mul hd1 (hex_fr r hr2) (abs_nonneg _) zero_le_one
            _ ≤ K_fr * R ^ N_cr * E_a := by unfold K_fr; nlinarith only [pow_nonneg (by positivity : 0 ≤ R) N_cr, hEa_nn],
        by
          have hsub_c : iteratedDeriv r (fun t => a t - a₀) s₀ = iteratedDeriv r a s₀ := by
            change iteratedDeriv r (a - fun _ => a₀) s₀ = _
            rw [iteratedDeriv_sub (ha.1.self.of_le (by simp)) contDiffAt_const]
            have : iteratedDeriv r (fun _ : ℝ => a₀) s₀ = 0 := by
              match r with
              | 1 => simp [iteratedDeriv_one]
              | 2 => simp [iteratedDeriv_succ]
            rw [this, sub_zero]
          rw [hsub_c]
          calc |iteratedDeriv r a s₀| ≤ 1 * E_a := by rw [one_mul]; exact ha.2 r hr1 (by omega)
            _ ≤ K_fr * R ^ N_cr * E_a :=
                mul_le_mul_of_nonneg_right (by unfold K_fr; nlinarith only [one_le_pow₀ hR1 (n := N_cr), hC_cr]) hEa_nn⟩)
      j hj
  rw [← logOp_iter_sub_cd (by rw [hcm_eq]; exact hBm_cd.mul hHm_cd) (by rw [hcf_eq]; exact hBf_cd.mul hHf_cd) hk]
  have hdiff_cd : ContDiffAt ℝ 2 (fun t => Route.exitCorr s route laps delta t - Route.frozenExitCorr s delta a₀ cap t) s₀ := by
    rw [hcm_eq, hcf_eq]; exact (hBm_cd.mul hHm_cd).sub (hBf_cd.mul hHf_cd)
  have hdiff_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => Route.exitCorr s route laps delta t - Route.frozenExitCorr s delta a₀ cap t) s₀| ≤
        (4 * (4128 * C_cr) * (10 * M_ex * K_z ^ 2) + 4 * (4 * C_cr) * (10 * M_ex * K_z * K_fr)) * R ^ (3 * N_cr) * E_a := by
    have hrew : (fun t => Route.exitCorr s route laps delta t - Route.frozenExitCorr s delta a₀ cap t) =
        fun t => (B_m t - B_f t) * H_m t + B_f t * (H_m t - H_f t) := by
      rw [hcm_eq, hcf_eq]; funext t; ring
    rw [hrew, show (fun t => (B_m t - B_f t) * H_m t + B_f t * (H_m t - H_f t)) =
      (fun t => (B_m t - B_f t) * H_m t) + (fun t => B_f t * (H_m t - H_f t)) from rfl,
      iteratedDeriv_add (((hBm_cd.sub hBf_cd).mul hHm_cd).of_le (Nat.cast_le.mpr hj))
        ((hBf_cd.mul (hHm_cd.sub hHf_cd)).of_le (Nat.cast_le.mpr hj))]
    have hm1 := iteratedDeriv_mul_le2_cd (hBm_cd.sub hBf_cd) hHm_cd (by positivity) (by positivity) hBm_sub_bd hHm_bd j hj
    have hm2 := iteratedDeriv_mul_le2_cd hBf_cd (hHm_cd.sub hHf_cd) (by positivity) (by positivity) hBf_bd hHm_sub_bd j hj
    have hR3 : R ^ N_cr * (R ^ N_cr) ^ 2 = R ^ (3 * N_cr) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have hR3' : R ^ N_cr * R ^ N_cr * R ^ N_cr = R ^ (3 * N_cr) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * (4128 * C_cr * R ^ N_cr * E_a) * (10 * M_ex * (K_z * R ^ N_cr) ^ 2) +
          4 * (4 * C_cr * R ^ N_cr) * (10 * M_ex * (K_z * R ^ N_cr) * (K_fr * R ^ N_cr * E_a)) := add_le_add hm1 hm2
      _ = 4 * (4128 * C_cr) * (10 * M_ex * K_z ^ 2) * (R ^ N_cr * (R ^ N_cr) ^ 2) * E_a +
          4 * (4 * C_cr) * (10 * M_ex * K_z * K_fr) * (R ^ N_cr * R ^ N_cr * R ^ N_cr) * E_a := by ring
      _ = _ := by rw [hR3, hR3']; ring
  have hlog := logOp_bound_of_iteratedDeriv_cd hdiff_cd (by linarith only [hs1]) hdiff_bd hk
  have h1s_sq : (1 + s₀) ^ 2 ≤ 4 * (route.eta / 4) ^ 2 * R ^ 4 := by
    have h1 : 1 + s₀ ≤ 2 * s₀ := by linarith only [hs1]
    have hs_R : s₀ ≤ (route.eta / 4) * R ^ 2 := by
      calc s₀ ≤ route.eta / (4 * delta ^ 2) := hs_eta.le
        _ = (route.eta / 4) * R ^ 2 := by unfold R; rw [one_div_pow]; field_simp [hd.ne']
    calc (1 + s₀) ^ 2 ≤ (2 * s₀) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) h1 2
      _ ≤ (2 * ((route.eta / 4) * R ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) (by linarith only [hs_R]) 2
      _ = 4 * (route.eta / 4) ^ 2 * R ^ 4 := by ring
  have habs := delta_inv_pow_mul_exp_le_pv N_tot hc_a hd hd1
  have hRpow : R ^ 4 * R ^ (3 * N_cr) = R ^ N_tot := by rw [← pow_add]; congr 1; omega
  calc |logOp^[k] (fun t => Route.exitCorr s route laps delta t - Route.frozenExitCorr s delta a₀ cap t) s₀|
      ≤ (1 + s₀) ^ 2 * ((4 * (4128 * C_cr) * (10 * M_ex * K_z ^ 2) +
          4 * (4 * C_cr) * (10 * M_ex * K_z * K_fr)) * R ^ (3 * N_cr) * E_a) := hlog
    _ ≤ (4 * (route.eta / 4) ^ 2 * R ^ 4) * ((4 * (4128 * C_cr) * (10 * M_ex * K_z ^ 2) +
          4 * (4 * C_cr) * (10 * M_ex * K_z * K_fr)) * R ^ (3 * N_cr) * E_a) :=
        mul_le_mul_of_nonneg_right h1s_sq (by positivity)
    _ = K_tot * (R ^ N_tot * Real.exp (-(c_a / delta ^ 3))) := by
        dsimp only [K_tot, E_a]; rw [← hRpow]; ring
    _ ≤ K_tot * (((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot * Real.exp (-(c_a / 2 / delta ^ 3))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (K_tot * ((2 * (N_tot + 1 : ℝ)) / c_a) ^ N_tot) * Real.exp (-(c_a / 2 / delta ^ 3)) := (mul_assoc _ _ _).symm
    _ ≤ C_fin * Real.exp (-(c_a / 2 / delta ^ 3)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Combined exponential flatness: on `escaping`,
`Route.reducedAvg - Route.frozenSplitAvg = O(exp(-c / delta^3))` through 2 `logOp` derivatives. -/
theorem Assembled.reducedAvg_sub_frozenSplitAvg_flat {fast slow : ℝ → ℝ}
    {fold height lower upper coeff : ℝ} {order : ℕ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∃ η₀ > 0, η₀ ≤ s.cutEta sb fac route.eta ∧
      ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
        let delta := data.1
        let s₀ := data.2
        let a₀ := biasAt laps delta s₀
        let cap₀ := η₀ / delta ^ 2
        ContDiffAt ℝ 2 (Route.reducedAvg s route laps delta) s₀ ∧
        ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a₀) s₀ ∧
        ∀ k ≤ 2,
          |logOp^[k] (fun t => Route.reducedAvg s route laps delta t -
            Route.frozenSplitAvg s cap₀ delta a₀ t) s₀| ≤
            C * Real.exp (-(c / delta ^ 3)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, h1⟩ := built.flat_entrance_freeze shape control units
  obtain ⟨η₀, hη₀_pos, hη₀_cut, C₂, hC₂, c₂, hc₂, h2⟩ := Assembled.outer_tail_flat built shape control units s sb fac
  obtain ⟨C₃, hC₃, c₃, hc₃, h3⟩ := Assembled.exitCorr_freeze_flat built shape control units s sb fac
  let c : ℝ := min (min c₁ c₂) c₃
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) hc₃
  refine ⟨η₀, hη₀_pos, hη₀_cut, C₁ + C₂ + C₃, by positivity, c, hc, ?_⟩
  filter_upwards [h1, h2, h3, built.scale.positive] with data hd1 hd2 hd3 hd
  let delta := data.1; let s₀ := data.2; let a₀ := biasAt laps delta s₀
  let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2
  have hred_cd : ContDiffAt ℝ 2 (Route.reducedAvg s route laps delta) s₀ :=
    (hd1.2.2.1.self.of_le (by simp)).sub hd3.1
  have hsplit_cd : ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a₀) s₀ := hd2.1
  refine ⟨hred_cd, hsplit_cd, fun k hk => ?_⟩
  let f₁ : ℝ → ℝ := fun t => route.approachAvg laps delta t - route.frozenApproachAvg delta a₀ t
  let f₂ : ℝ → ℝ := fun t => route.frozenApproachAvg delta a₀ t -
    Route.frozenSplitAvg s cap₀ delta a₀ t - Route.frozenExitCorr s delta a₀ cap t
  let f₃ : ℝ → ℝ := fun t => Route.exitCorr s route laps delta t - Route.frozenExitCorr s delta a₀ cap t
  have hf₁_cd : ContDiffAt ℝ 2 f₁ s₀ := (hd1.2.2.1.self.of_le (by simp)).sub (hd1.2.2.2.1.self.of_le (by simp))
  have hf₂_cd : ContDiffAt ℝ 2 f₂ s₀ := ((hd1.2.2.2.1.self.of_le (by simp)).sub hsplit_cd).sub hd2.2.1
  have hf₃_cd : ContDiffAt ℝ 2 f₃ s₀ := hd3.1.sub hd2.2.1
  have hrew : (fun t => Route.reducedAvg s route laps delta t - Route.frozenSplitAvg s cap₀ delta a₀ t) =
      fun t => (f₁ t + f₂ t) - f₃ t := by
    funext t; unfold Route.reducedAvg; dsimp only [f₁, f₂, f₃]; ring
  rw [hrew, logOp_iter_sub_cd (hf₁_cd.add hf₂_cd) hf₃_cd hk, logOp_iter_add_cd hf₁_cd hf₂_cd hk]
  have hle1 : Real.exp (-(c₁ / delta ^ 3)) ≤ Real.exp (-(c / delta ^ 3)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)))
  have hle2 : Real.exp (-(c₂ / delta ^ 3)) ≤ Real.exp (-(c / delta ^ 3)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)))
  have hle3 : Real.exp (-(c₃ / delta ^ 3)) ≤ Real.exp (-(c / delta ^ 3)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
  have hb1 : |logOp^[k] f₁ s₀| ≤ C₁ * Real.exp (-(c / delta ^ 3)) := by
    have h := hd1.2.2.2.2.2 k hk
    rw [← logOp_iter_sub hd1.2.2.1 hd1.2.2.2.1 hk] at h
    exact h.trans (mul_le_mul_of_nonneg_left hle1 hC₁.le)
  have hb2 : |logOp^[k] f₂ s₀| ≤ C₂ * Real.exp (-(c / delta ^ 3)) :=
    (hd2.2.2 k hk).trans (mul_le_mul_of_nonneg_left hle2 hC₂.le)
  have hb3 : |logOp^[k] f₃ s₀| ≤ C₃ * Real.exp (-(c / delta ^ 3)) := by
    have h := hd3.2.2 k hk
    rw [← logOp_iter_sub_cd hd3.1 hd3.2.1 hk] at h
    exact h.trans (mul_le_mul_of_nonneg_left hle3 hC₃.le)
  calc |logOp^[k] f₁ s₀ + logOp^[k] f₂ s₀ - logOp^[k] f₃ s₀|
      ≤ |logOp^[k] f₁ s₀| + |logOp^[k] f₂ s₀| + |logOp^[k] f₃ s₀| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C₁ * Real.exp (-(c / delta ^ 3)) + C₂ * Real.exp (-(c / delta ^ 3)) + C₃ * Real.exp (-(c / delta ^ 3)) :=
        add_le_add (add_le_add hb1 hb2) hb3
    _ = (C₁ + C₂ + C₃) * Real.exp (-(c / delta ^ 3)) := by ring

end Section3B

end LongestPeriod.Passage

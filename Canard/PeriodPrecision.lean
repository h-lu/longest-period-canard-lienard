module

public import Canard.PeriodVariation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

namespace LongestPeriod.Passage
open LongestPeriod.Higher LongestPeriod.Branch

/-! ### Section 4: `exitCorr_higher`, `hatGain`, and `(5.9)–(5.10)` -/

section Section4

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}

private def exitGainFn (s : FoldSplit fast slow fold height order coeff) : Plane → ℝ :=
  fun za => (za.2 - slow (fold + za.1)) * s.E_a (height - fast (fold + za.1)) 0 za.2

private theorem exitGainFn_cd (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (s : FoldSplit fast slow fold height order coeff) :
    ContDiff ℝ 4 (exitGainFn (fast := fast) (slow := slow) s) :=
  (contDiff_snd.sub ((control.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).mul
    ((s.E_a_cd.of_le (Nat.cast_le.mpr (by omega : 4 ≤ 2 * order + 11))).comp
      (((contDiff_const.sub ((shape.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_fst))).prodMk
        contDiff_const).prodMk contDiff_snd))

/-- Exponential decay of `Route.exitCorr` through 2 `logOp` derivatives on `escaping`. -/
theorem Assembled.exitCorr_higher
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∃ small > 0, ∃ C > 0, ∃ N : ℕ, ∀ᶠ data in escaping,
      let delta := data.1
      let s₀ := data.2
      ContDiffAt ℝ 2 (Route.exitCorr s route laps delta) s₀ ∧
      ∀ k ≤ 2,
        |logOp^[k] (Route.exitCorr s route laps delta) s₀| ≤
          C * (1 / delta) ^ N * Real.exp (-(small / 2 * depthPower s₀)) := by
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  obtain ⟨small, hsmall, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, _, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  have hGex_cd : ContDiff ℝ 4 (exitGainFn (fast := fast) (slow := slow) s) := exitGainFn_cd shape control s
  obtain ⟨M_ex, hMex_nn, hGex_bd⟩ := compact_plane_c2_bound s.rx_pos.le s.aMax_pos.le hGex_cd
  let η₀ : ℝ := s.cutEta sb fac route.eta
  have hη₀_pos : 0 < η₀ := s.cutEta_pos sb fac heta_pos
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  let K_z : ℝ := 1 + 10 * C_cr
  let N_tot : ℕ := 3 * N_cr + 4
  let C_raw : ℝ := 4 * (route.eta / 4) ^ 2 * (4 * (4 * (10 * C_cr)) * (10 * M_ex * K_z ^ 2))
  let C_fin : ℝ := max C_raw 1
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
  refine ⟨small, hsmall, C_fin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), N_tot, ?_⟩
  filter_upwards [hcr_ev, ha_ev, built.scale.positive, hd_le1, hd2_le_η₀, hs_ge1, hs_lt_η₀, hs_lt_eta,
    ha_aMax, hCa_exp, built.near_strips shape control units]
    with data hcr ha hd hd1 hd2_η hs1 hs_η hs_eta ha_max hEa1 hstrips
  let delta := data.1; let s₀ := data.2; let a : ℝ → ℝ := biasAt laps delta; let a₀ : ℝ := a s₀
  let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2; let R : ℝ := 1 / delta
  let E_d : ℝ := Real.exp (-(small / 2 * depthPower s₀))
  have hR1 : 1 ≤ R := (one_le_div hd).mpr hd1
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
  have hex_m_sm : SmoothAt (fun t => exFn (t, a t)) s₀ :=
    hcr.2.1.comp (f := fun t => (t, a t)) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
  have ⟨hinv_sm, hinv_bd⟩ := iteratedDeriv_inv_sqrt2_le2 hs1
  let B_m : ℝ → ℝ := fun t => delta * trFn (t, a t) * (2 * √(2 * t))⁻¹
  let H_m : ℝ → ℝ := fun t => exitGainFn (fast := fast) (slow := slow) s (delta * exFn (t, a t), a t)
  have hBm_cd : ContDiffAt ℝ 2 B_m s₀ :=
    ((contDiffAt_const.mul (htr_m_sm.self.of_le (by simp))).mul (hinv_sm.self.of_le (by simp)))
  have hHm_cd : ContDiffAt ℝ 2 H_m s₀ :=
    (hGex_cd.of_le (by norm_num)).contDiffAt.comp s₀
      ((contDiffAt_const.mul (hex_m_sm.self.of_le (by simp))).prodMk (ha.1.self.of_le (by simp)))
  have hcm_eq : Route.exitCorr s route laps delta = fun t => B_m t * H_m t := by
    funext t; unfold Route.exitCorr Route.frozenExitCorr bareFactor B_m H_m trFn exFn exitGainFn a
    field_simp [hd.ne']; dsimp only [cap]
  refine ⟨by rw [hcm_eq]; exact hBm_cd.mul hHm_cd, fun k hk => ?_⟩
  have htr_bd (r : ℕ) (hr : r ≤ 2) : |iteratedDeriv r (fun t => trFn (t, a t)) s₀| ≤
      10 * C_cr * R ^ N_cr * E_d := by
    have h := iteratedDeriv_comp_pair_le2 (f := fun t => t) (g := a) hcr.2.2.1
      (SmoothAt.of_contDiff contDiff_id) ha.1 (by positivity : 0 ≤ C_cr * R ^ N_cr * E_d) le_rfl
      (fun i l hil => by
        have hb := hcr.2.2.2.2.2.2.2.1 (partialList i l) (by rw [partialList_length]; omega)
        rwa [prodNorm_partialList, mul_one] at hb)
      (fun m hm1 hm2 => ⟨by
        match m with
        | 1 => rw [iteratedDeriv_one, deriv_id'']; norm_num
        | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'']; simp,
        (ha.2 m hm1 (by omega)).trans hEa1⟩) hr
    calc _ ≤ 10 * (C_cr * R ^ N_cr * E_d) * 1 ^ 2 := h
      _ = 10 * C_cr * R ^ N_cr * E_d := by ring
  have hBm_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j B_m s₀| ≤ 4 * (10 * C_cr * R ^ N_cr * E_d) := by
    have heq : B_m = fun t => delta * (trFn (t, a t) * (2 * √(2 * t))⁻¹) := by funext t; dsimp only [B_m]; ring
    rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hd]
    have hmul := iteratedDeriv_mul_le2_cd (htr_m_sm.self.of_le (by simp)) (hinv_sm.self.of_le (by simp))
      (by positivity) zero_le_one htr_bd hinv_bd j hj
    calc delta * _ ≤ 1 * (4 * (10 * C_cr * R ^ N_cr * E_d) * 1) := mul_le_mul hd1 hmul (abs_nonneg _) zero_le_one
      _ = 4 * (10 * C_cr * R ^ N_cr * E_d) := by ring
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
  have hKz_ge1 : 1 ≤ K_z * R ^ N_cr := by unfold K_z; nlinarith only [one_le_pow₀ hR1 (n := N_cr), hC_cr]
  have hHm_bd (j : ℕ) (hj : j ≤ 2) : |iteratedDeriv j H_m s₀| ≤ 10 * M_ex * (K_z * R ^ N_cr) ^ 2 := by
    have h0 := hGex_bd _ hmem_ex
    exact iteratedDeriv_comp_pair_le2_cd_simple (hGex_cd.of_le (by norm_num)).contDiffAt
      (contDiffAt_const.mul (hex_m_sm.self.of_le (by simp))) (ha.1.self.of_le (by simp))
      hMex_nn hKz_ge1 h0.1 h0.2.1 h0.2.2 hdz_bd
      (fun r hr1 hr2 => ((ha.2 r hr1 (by omega)).trans hEa1).trans hKz_ge1) j hj
  have hprod_bd (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (Route.exitCorr s route laps delta) s₀| ≤
        4 * (4 * (10 * C_cr)) * (10 * M_ex * K_z ^ 2) * R ^ (3 * N_cr) * E_d := by
    rw [hcm_eq]
    have hmul := iteratedDeriv_mul_le2_cd hBm_cd hHm_cd (by positivity) (by positivity) hBm_bd hHm_bd j hj
    have hR3 : R ^ N_cr * (R ^ N_cr) ^ 2 = R ^ (3 * N_cr) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    calc _ ≤ 4 * (4 * (10 * C_cr * R ^ N_cr * E_d)) * (10 * M_ex * (K_z * R ^ N_cr) ^ 2) := hmul
      _ = 4 * (4 * (10 * C_cr)) * (10 * M_ex * K_z ^ 2) * (R ^ N_cr * (R ^ N_cr) ^ 2) * E_d := by ring
      _ = _ := by rw [hR3]
  have hlog := logOp_bound_of_iteratedDeriv_cd (by rw [hcm_eq]; exact hBm_cd.mul hHm_cd)
    (by linarith only [hs1]) hprod_bd hk
  have h1s_sq : (1 + s₀) ^ 2 ≤ 4 * (route.eta / 4) ^ 2 * R ^ 4 := by
    have h1 : 1 + s₀ ≤ 2 * s₀ := by linarith only [hs1]
    have hs_R : s₀ ≤ (route.eta / 4) * R ^ 2 := by
      calc s₀ ≤ route.eta / (4 * delta ^ 2) := hs_eta.le
        _ = (route.eta / 4) * R ^ 2 := by unfold R; rw [one_div_pow]; field_simp [hd.ne']
    calc (1 + s₀) ^ 2 ≤ (2 * s₀) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) h1 2
      _ ≤ (2 * ((route.eta / 4) * R ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) (by linarith only [hs_R]) 2
      _ = 4 * (route.eta / 4) ^ 2 * R ^ 4 := by ring
  have hRpow : R ^ 4 * R ^ (3 * N_cr) = R ^ N_tot := by rw [← pow_add]; congr 1; omega
  calc |logOp^[k] (Route.exitCorr s route laps delta) s₀|
      ≤ (1 + s₀) ^ 2 * (4 * (4 * (10 * C_cr)) * (10 * M_ex * K_z ^ 2) * R ^ (3 * N_cr) * E_d) := hlog
    _ ≤ (4 * (route.eta / 4) ^ 2 * R ^ 4) * (4 * (4 * (10 * C_cr)) * (10 * M_ex * K_z ^ 2) * R ^ (3 * N_cr) * E_d) :=
        mul_le_mul_of_nonneg_right h1s_sq (by positivity)
    _ = C_raw * R ^ N_tot * E_d := by dsimp only [C_raw]; rw [← hRpow]; ring
    _ ≤ C_fin * R ^ N_tot * E_d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le

/-- Relative comparison `Route.hatGain / route.rawGain → 1` along `escaping`. -/
theorem Assembled.hatGain_div_rawGain_tendsto_one
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    Tendsto (fun data : Plane =>
      Route.hatGain s route laps data.1 data.2 / route.rawGain laps data.1 data.2)
      escaping (𝓝 1) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have hret_lim := built.remaining_limit shape control units basis
  have hret_pos : 0 < returnGain fast slow fold height basis := returnGain_pos shape control units basis
  have hGex_cd : ContDiff ℝ 4 (exitGainFn (fast := fast) (slow := slow) s) := exitGainFn_cd shape control s
  obtain ⟨M_ex, hMex_nn, hGex_bd⟩ := compact_plane_c2_bound s.rx_pos.le s.aMax_pos.le hGex_cd
  let η₀ : ℝ := s.cutEta sb fac route.eta
  have hη₀_pos : 0 < η₀ := s.cutEta_pos sb fac built.passage.entrance.inside.1
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hd2_le_η₀ : ∀ᶠ data : Plane in escaping, data.1 ^ 2 ≤ η₀ := by
    have ht : Tendsto (fun data : Plane => data.1 ^ 2) escaping (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2)
    exact ht.eventually (Iic_mem_nhds hη₀_pos)
  have hs_gt0 : ∀ᶠ data : Plane in escaping, 0 < data.2 := built.scale.recedes.eventually_gt_atTop 0
  have hs_lt_η₀ : ∀ᶠ data : Plane in escaping, data.2 < η₀ / data.1 ^ 2 := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < η₀ :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually (nhdsWithin_le_nhds (Iio_mem_nhds hη₀_pos))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hlt]
  have ha_aMax : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| ≤ s.aMax :=
    Filter.Eventually.mono
      (built.passage.entrance.escape.biasSmall.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds s.aMax_pos))
      fun _ h => le_of_lt h
  have hq0 : Tendsto (fun data : Plane =>
      Route.exitCorr s route laps data.1 data.2 / route.rawGain laps data.1 data.2)
      escaping (𝓝 0) := by
    have hmaj : Tendsto (fun data : Plane => (data.1 ^ 2 * M_ex) / route.returnSlope laps data)
        escaping (𝓝 0) := by
      have hnum : Tendsto (fun data : Plane => data.1 ^ 2 * M_ex) escaping (𝓝 0) := by
        have h := (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right
          nhdsWithin_le_nhds).pow 2).mul_const M_ex
        simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using h
      have hq := hnum.div hret_lim hret_pos.ne'
      rw [zero_div] at hq
      exact hq.congr fun data => by simp only [Pi.div_apply]; rfl
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [built.rawGain_eq_bare_mul_returnSlope shape control, built.factor_pos shape control,
      hret_lim.eventually_const_lt hret_pos, built.scale.positive, hd2_le_η₀, hs_gt0, hs_lt_η₀,
      ha_aMax, built.near_strips shape control units]
      with data hrg_eq hbare_pos hslope_pos hd hd2_η hs0 hs_η ha_max hstrips
    let delta := data.1; let s₀ := data.2; let a₀ := biasAt laps delta s₀
    let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2
    have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
    have hcap₀_le : cap₀ ≤ cap :=
      div_le_div_of_nonneg_right (by linarith only [hη₀_half, built.passage.entrance.inside.1]) (sq_nonneg delta)
    have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
    have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox_a0.of_le hcap₀_pos.le hcap₀_le
    have hnarrow_rx : delta * wall cap₀ < s.rx :=
      (s.cutEta_wall_lt sb fac le_rfl hd hd2_η).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hmem_ex : (delta * exitDatum fast slow fold delta a₀ cap s₀, a₀) ∈
        Icc (-s.rx) s.rx ×ˢ Icc (-s.aMax) s.aMax := by
      have heq0 : exitDatum fast slow fold delta a₀ cap s₀ = exitDatum fast slow fold delta a₀ cap₀ s₀ :=
        shot_eq_of_cap_le shape control hbox_a0 hcap₀_pos.le hcap₀_le ⟨hs0, hs_η⟩
          (right_mem_Icc.mpr (by linarith only [hcap₀_pos]))
      have hp := (shot_spec shape control hbox₀ (Ioo_subset_Icc_self ⟨hs0, hs_η⟩)).above 0
        (left_mem_Icc.mpr hcap₀_pos.le)
      rw [neg_zero] at hp
      have hzx : |delta * exitDatum fast slow fold delta a₀ cap s₀| ≤ s.rx := by
        rw [heq0, abs_mul, abs_of_pos hd]
        exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hcap₀_pos.le)) hd.le).trans hnarrow_rx.le
      exact ⟨abs_le.mp hzx, abs_le.mp ha_max⟩
    have hbare_ne : route.bare laps data ≠ 0 := hbare_pos.ne'
    have hrat : Route.exitCorr s route laps delta s₀ / route.rawGain laps delta s₀ =
        delta ^ 2 * exitGainFn (fast := fast) (slow := slow) s
          (delta * exitDatum fast slow fold delta a₀ cap s₀, a₀) / route.returnSlope laps data := by
      rw [hrg_eq]
      have hb_eq : route.bare laps data =
          bareFactor fast slow fold delta (biasAt laps delta s₀) (route.eta / delta ^ 2) s₀ := rfl
      rw [hb_eq]
      unfold Route.exitCorr Route.frozenExitCorr exitGainFn
      have hbne' : bareFactor fast slow fold delta (biasAt laps delta s₀) (route.eta / delta ^ 2) s₀ ≠ 0 :=
        hb_eq ▸ hbare_ne
      rw [mul_assoc (delta ^ 2)]
      exact mul_div_mul_left _ _ hbne'
    have hsp_pos : 0 < route.returnSlope laps data := hslope_pos
    rw [Real.norm_eq_abs, hrat, abs_div, abs_of_pos hsp_pos, abs_mul, abs_of_pos (sq_pos_of_pos hd)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hGex_bd _ hmem_ex).1 (sq_nonneg delta)) hsp_pos.le
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hq0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [built.rawGain_pos shape control units] with data hrg_pos
  unfold Route.hatGain
  rw [sub_div, div_self hrg_pos.ne']

/-- Eventual positivity of `Route.hatGain` on `escaping`. -/
theorem Assembled.hatGain_pos
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∀ᶠ data in escaping, 0 < Route.hatGain s route laps data.1 data.2 := by
  have hrat := (Assembled.hatGain_div_rawGain_tendsto_one built shape control units s sb fac).eventually
    (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hrat, built.rawGain_pos shape control units] with data hr hg
  have : 0 < Route.hatGain s route laps data.1 data.2 / route.rawGain laps data.1 data.2 *
      route.rawGain laps data.1 data.2 := mul_pos hr hg
  rwa [div_mul_cancel₀ _ hg.ne'] at this

/-- Logarithmic derivative limit for `Route.hatGain`: both `actionDeriv` and `deriv / √(2*s)` tend to `-1`. -/
theorem Assembled.hatGain_log_deriv
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    Tendsto (fun data : Plane => actionDeriv (Real.log ∘ Route.hatGain s route laps data.1) data.2)
      escaping (𝓝 (-1)) ∧
    Tendsto (fun data : Plane => deriv (Real.log ∘ Route.hatGain s route laps data.1) data.2 / √(2 * data.2))
      escaping (𝓝 (-1)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have hret_lim := built.remaining_limit shape control units basis
  have hret_pos : 0 < returnGain fast slow fold height basis := returnGain_pos shape control units basis
  have hlog_gain := (built.log_gain_limit shape control units).2
  obtain ⟨_, _, C_cr, hC_cr, _, _, N_cr, hcr_ev⟩ := built.crossing_higher_on_atlas shape control units
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
  have hGex_cd : ContDiff ℝ 4 (exitGainFn (fast := fast) (slow := slow) s) := exitGainFn_cd shape control s
  obtain ⟨M_ex, hMex_nn, hGex_bd⟩ := compact_plane_c2_bound s.rx_pos.le s.aMax_pos.le hGex_cd
  let η₀ : ℝ := s.cutEta sb fac route.eta
  have hη₀_pos : 0 < η₀ := s.cutEta_pos sb fac built.passage.entrance.inside.1
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hlog_bare : Tendsto (fun data : Plane =>
      deriv (Real.log ∘ route.bare laps ∘ fun t => (data.1, t)) data.2 / √(2 * data.2)) escaping (𝓝 (-1)) := by
    have hinv_0 : Tendsto (fun data : Plane => (2 * data.2 * √(2 * data.2))⁻¹) escaping (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
          (Real.tendsto_sqrt_atTop.comp (built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
    have hlim := (built.closed_log_limit shape control units).sub hinv_0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [escape_near (built.factor_log shape control),
      (built.log_derivative shape control units).moving,
      built.scale.recedes.eventually_gt_atTop 0] with data flog hreg hs
    have hlog_eq : (Real.log ∘ route.bare laps ∘ fun t => (data.1, t)) =ᶠ[𝓝 data.2]
        fun t => onBranch laps route.eta (logTransmission fast slow fold) data.1 t +
          Real.log data.1⁻¹ - Real.log (2 * √(2 * t)) := flog
    have hdiff_s : HasDerivAt (fun t => Real.log (2 * √(2 * t))) (2 * data.2)⁻¹ data.2 := by
      have hsq : HasDerivAt (fun t : ℝ => √(2 * t)) (2 * 1 / (2 * √(2 * data.2))) data.2 :=
        ((hasDerivAt_id data.2).const_mul 2).sqrt (by change 2 * data.2 ≠ 0; linarith)
      have hmul : HasDerivAt (fun t : ℝ => 2 * √(2 * t)) (2 * (2 * 1 / (2 * √(2 * data.2)))) data.2 :=
        hsq.const_mul 2
      exact (hmul.log (by positivity)).congr_deriv (by
        have hpos : 0 < 2 * data.2 := by linarith
        have hsq2 : √(2 * data.2) ^ 2 = 2 * data.2 := Real.sq_sqrt hpos.le
        have hsp := (Real.sqrt_pos_of_pos hpos).ne'
        have h2ne : 2 * data.2 ≠ 0 := hpos.ne'
        field_simp; rw [hsq2])
    have hder : deriv (Real.log ∘ route.bare laps ∘ fun t => (data.1, t)) data.2 =
        deriv (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2 - (2 * data.2)⁻¹ := by
      rw [hlog_eq.deriv_eq]
      exact ((hreg.hasDerivAt.add_const (Real.log data.1⁻¹)).sub hdiff_s).deriv
    rw [hder, sub_div]; congr 1; rw [div_eq_inv_mul, mul_comm, mul_inv]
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
  have ha_aMax : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| ≤ s.aMax :=
    Filter.Eventually.mono
      (built.passage.entrance.escape.biasSmall.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds s.aMax_pos))
      fun _ h => le_of_lt h
  have hflat_exp0 : Tendsto (fun data : Plane =>
      (1 / data.1) ^ N_cr * (C_a * Real.exp (-(c_a / data.1 ^ 3)))) escaping (𝓝 0) := by
    have h1 := ((Central.exp_flat hc_a N_cr).comp built.scale.cube).const_mul C_a
    simp only [Function.comp_apply, mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [built.scale.positive] with data hd; positivity
    · filter_upwards [built.scale.positive, hd_le1] with data hd hd1
      have hp : (1 / data.1) ^ N_cr ≤ (1 / data.1 ^ 3) ^ N_cr := by
        rw [one_div_pow, one_div_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 (by omega))
      calc (1 / data.1) ^ N_cr * (C_a * Real.exp (-(c_a / data.1 ^ 3)))
          ≤ (1 / data.1 ^ 3) ^ N_cr * (C_a * Real.exp (-(c_a / data.1 ^ 3))) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ = C_a * (Real.exp (-(c_a / data.1 ^ 3)) / (data.1 ^ 3) ^ N_cr) := by rw [one_div_pow]; ring
  have hd_tend : Tendsto (fun data : Plane => data.1) escaping (𝓝 0) :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds
  have hG_maj : Tendsto (fun data : Plane =>
      (data.1 ^ 2 * M_ex) *
        |deriv (Real.log ∘ route.bare laps ∘ fun t => (data.1, t)) data.2 / √(2 * data.2) -
         deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)| +
      data.1 ^ 2 * M_ex * (data.1 * onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 +
        (1 + C_cr) * ((1 / data.1) ^ N_cr * (C_a * Real.exp (-(c_a / data.1 ^ 3)))))) escaping (𝓝 0) := by
    have h1 := ((hd_tend.pow 2).mul_const M_ex).mul (hlog_bare.sub hlog_gain).abs
    have h2 := ((hd_tend.pow 2).mul_const M_ex).mul
      ((hd_tend.mul (built.transmission_small shape control units)).add (hflat_exp0.const_mul (1 + C_cr)))
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_self, abs_zero, mul_zero, add_zero] using h1.add h2
  have hcorr_tend : Tendsto (fun data : Plane =>
      deriv (Real.log ∘ Route.hatGain s route laps data.1) data.2 / √(2 * data.2) -
      deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)) escaping (𝓝 0) := by
    have hq_tend : Tendsto (fun data : Plane =>
        Route.exitCorr s route laps data.1 data.2 / route.rawGain laps data.1 data.2) escaping (𝓝 0) := by
      have h1 := Assembled.hatGain_div_rawGain_tendsto_one built shape control units s sb fac
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [built.rawGain_pos shape control units] with data hg
      unfold Route.hatGain; rw [sub_div, div_self hg.ne']; ring
    have hmaj : Tendsto (fun data : Plane =>
        ((route.returnSlope laps data)⁻¹ *
          ((data.1 ^ 2 * M_ex) *
            |deriv (Real.log ∘ route.bare laps ∘ fun t => (data.1, t)) data.2 / √(2 * data.2) -
             deriv (Real.log ∘ route.rawGain laps data.1) data.2 / √(2 * data.2)| +
           data.1 ^ 2 * M_ex * (data.1 * onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 +
             (1 + C_cr) * ((1 / data.1) ^ N_cr * (C_a * Real.exp (-(c_a / data.1 ^ 3))))))) /
        (1 - Route.exitCorr s route laps data.1 data.2 / route.rawGain laps data.1 data.2)) escaping (𝓝 0) := by
      have hq := ((hret_lim.inv₀ hret_pos.ne').mul hG_maj).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_tend) (by norm_num)
      rw [mul_zero, sub_zero, zero_div] at hq
      exact hq.congr fun data => by simp only [Pi.div_apply]; rfl
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [hcr_ev, ha_ev, built.rawGain_eq_bare_mul_returnSlope shape control,
      built.factor_pos shape control, built.transmitted_pos shape control, built.rawGain_pos shape control units,
      built.rawGain_smooth shape control units, hret_lim.eventually_const_lt hret_pos,
      built.scale.positive, hd_le1, hd2_le_η₀, hs_ge1, hs_lt_η₀, ha_aMax,
      built.near_strips shape control units, escape_near built.passage.entrance.escape.interior,
      hq_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with data hcr ha hrg_eq hbare_pos htr_pos hrg_pos hrg_sm hslope_pos hd hd1 hd2_η hs1 hs_η ha_max hstrips hin_n hq_lt1
    let delta := data.1; let s₀ := data.2; let a : ℝ → ℝ := biasAt laps delta; let a₀ : ℝ := a s₀
    let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2; let R : ℝ := 1 / delta
    let bFn : ℝ → ℝ := fun t => route.bare laps (delta, t)
    let gFn : ℝ → ℝ := route.rawGain laps delta
    let exFn : Plane → ℝ := fun q => exitDatum fast slow fold delta q.2 cap q.1
    let GFn : ℝ → ℝ := fun t => delta ^ 2 * exitGainFn (fast := fast) (slow := slow) s (delta * exFn (t, a t), a t)
    let qFn : ℝ → ℝ := fun t => (bFn t / gFn t) * GFn t
    have hR1 : 1 ≤ R := (one_le_div hd).mpr hd1
    have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
    have hcap₀_le : cap₀ ≤ cap :=
      div_le_div_of_nonneg_right (by linarith only [hη₀_half, built.passage.entrance.inside.1]) (sq_nonneg delta)
    have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
    have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox_a0.of_le hcap₀_pos.le hcap₀_le
    have hs_cap₀ : s₀ ∈ Ioo (0 : ℝ) cap₀ := ⟨by linarith only [hs1], hs_η⟩
    have hnarrow_rx : delta * wall cap₀ < s.rx :=
      (s.cutEta_wall_lt sb fac le_rfl hd hd2_η).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hmem_ex : (delta * exFn (s₀, a₀), a₀) ∈ Icc (-s.rx) s.rx ×ˢ Icc (-s.aMax) s.aMax := by
      have heq0 : exFn (s₀, a₀) = exitDatum fast slow fold delta a₀ cap₀ s₀ :=
        shot_eq_of_cap_le shape control hbox_a0 hcap₀_pos.le hcap₀_le hs_cap₀
          (right_mem_Icc.mpr (by linarith only [hcap₀_pos]))
      have hp := (shot_spec shape control hbox₀ (Ioo_subset_Icc_self hs_cap₀)).above 0
        (left_mem_Icc.mpr hcap₀_pos.le)
      rw [neg_zero] at hp
      have hzx : |delta * exFn (s₀, a₀)| ≤ s.rx := by
        rw [heq0, abs_mul, abs_of_pos hd]
        exact (mul_le_mul_of_nonneg_left (hp.trans (wall_mono hcap₀_pos.le)) hd.le).trans hnarrow_rx.le
      exact ⟨abs_le.mp hzx, abs_le.mp ha_max⟩
    have htr_sm : SmoothAt (fun t => transmitted fast slow fold delta (a t) cap t) s₀ :=
      hcr.2.2.1.comp (f := fun t => (t, a t)) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
    have hex_sm : SmoothAt (fun t => exFn (t, a t)) s₀ :=
      hcr.2.1.comp (f := fun t => (t, a t)) ((SmoothAt.of_contDiff contDiff_id).prodMk ha.1)
    have hb_sm : SmoothAt bFn s₀ := by
      have hinv := (iteratedDeriv_inv_sqrt2_le2 hs1).1
      have heq : bFn = fun t => delta⁻¹ * (transmitted fast slow fold delta (a t) cap t * (2 * √(2 * t))⁻¹) := by
        funext t; dsimp only [bFn, Route.bare, onBranch, bareFactor, a, cap, biasAt]; ring
      rw [heq]; exact (SmoothAt.const _ s₀).mul (htr_sm.mul hinv)
    have hg_sm : SmoothAt gFn s₀ := hrg_sm.2.1
    have hG_cd : ContDiffAt ℝ 2 GFn s₀ :=
      contDiffAt_const.mul ((hGex_cd.of_le (by norm_num)).contDiffAt.comp s₀
        ((contDiffAt_const.mul (hex_sm.self.of_le (by simp))).prodMk (ha.1.self.of_le (by simp))))
    have hb_pos : 0 < bFn s₀ := hbare_pos
    have hg_pos : 0 < gFn s₀ := hrg_pos
    have hbg_eq : bFn s₀ / gFn s₀ = (route.returnSlope laps data)⁻¹ := by
      have hbne : route.bare laps data ≠ 0 := hbare_pos.ne'
      change route.bare laps data / route.rawGain laps data.1 data.2 = (route.returnSlope laps data)⁻¹
      rw [hrg_eq, inv_eq_one_div]
      calc route.bare laps data / (route.bare laps data * route.returnSlope laps data)
          = (route.bare laps data * 1) / (route.bare laps data * route.returnSlope laps data) := by rw [mul_one]
        _ = 1 / route.returnSlope laps data := mul_div_mul_left 1 (route.returnSlope laps data) hbne
    have hq_eq_val : qFn s₀ = Route.exitCorr s route laps delta s₀ / gFn s₀ := by
      dsimp only [qFn, GFn, bFn, exFn, a, cap, Route.exitCorr, Route.frozenExitCorr, exitGainFn, Route.bare, onBranch, biasAt]
      ring
    have h1q_pos : 0 < 1 - qFn s₀ := by rw [hq_eq_val]; linarith only [hq_lt1]
    have hhat_eq : Route.hatGain s route laps delta =ᶠ[𝓝 s₀] fun t => gFn t * (1 - qFn t) := by
      filter_upwards [hg_sm.self.continuousAt.eventually_ne hg_pos.ne'] with t hgt
      unfold Route.hatGain
      change route.rawGain laps delta t - Route.exitCorr s route laps delta t =
        route.rawGain laps delta t * (1 - (bFn t / route.rawGain laps delta t) * GFn t)
      have hq_t : bFn t * GFn t = Route.exitCorr s route laps delta t := by
        dsimp only [bFn, GFn, exFn, a, cap, Route.exitCorr, Route.frozenExitCorr, exitGainFn, Route.bare, onBranch, biasAt]
        ring
      have hgt' : route.rawGain laps delta t ≠ 0 := hgt
      calc route.rawGain laps delta t - Route.exitCorr s route laps delta t
          = route.rawGain laps delta t - bFn t * GFn t := by rw [hq_t]
        _ = route.rawGain laps delta t * (1 - (bFn t / route.rawGain laps delta t) * GFn t) := by
            field_simp [hgt']
    have hq_d : DifferentiableAt ℝ qFn s₀ :=
      ((hb_sm.self.differentiableAt (by simp)).div (hg_sm.self.differentiableAt (by simp)) hg_pos.ne').mul
        (hG_cd.differentiableAt (by norm_num))
    have hlog_eq : (Real.log ∘ Route.hatGain s route laps delta) =ᶠ[𝓝 s₀]
        fun t => Real.log (gFn t) + Real.log (1 - qFn t) := by
      filter_upwards [hhat_eq, hg_sm.self.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hg_pos),
        hq_d.continuousAt.tendsto.eventually (Iio_mem_nhds (by linarith only [h1q_pos] : qFn s₀ < 1))]
        with t hht hgt hqt
      change Real.log (Route.hatGain s route laps delta t) = _
      have h1qt : 0 < 1 - qFn t := sub_pos.mpr hqt
      rw [hht, Real.log_mul hgt.ne' h1qt.ne']
    have hd_log : deriv (Real.log ∘ Route.hatGain s route laps delta) s₀ - deriv (Real.log ∘ gFn) s₀ =
        -(deriv qFn s₀ / (1 - qFn s₀)) := by
      rw [hlog_eq.deriv_eq]
      have hd1 := (hg_sm.self.differentiableAt (by simp)).hasDerivAt.log hg_pos.ne'
      have hd2 := ((hasDerivAt_const s₀ (1 : ℝ)).fun_sub hq_d.hasDerivAt).log h1q_pos.ne'
      have hs' := (hd1.fun_add hd2).deriv
      rw [hs', show deriv (Real.log ∘ gFn) s₀ = deriv gFn s₀ / gFn s₀ from hd1.deriv]; ring
    have hd_q : deriv qFn s₀ = (bFn s₀ / gFn s₀) *
        ((deriv (Real.log ∘ bFn) s₀ - deriv (Real.log ∘ gFn) s₀) * GFn s₀ + deriv GFn s₀) := by
      have hdb := hb_sm.self.differentiableAt (by simp)
      have hdg := hg_sm.self.differentiableAt (by simp)
      have hdG := hG_cd.differentiableAt (by norm_num)
      have h1 := ((hdb.hasDerivAt.fun_div hdg.hasDerivAt hg_pos.ne').fun_mul hdG.hasDerivAt).deriv
      have hlb : deriv (Real.log ∘ bFn) s₀ = deriv bFn s₀ / bFn s₀ := (hdb.hasDerivAt.log hb_pos.ne').deriv
      have hlg : deriv (Real.log ∘ gFn) s₀ = deriv gFn s₀ / gFn s₀ := (hdg.hasDerivAt.log hg_pos.ne').deriv
      rw [h1, hlb, hlg]; field_simp [hb_pos.ne', hg_pos.ne']
    have hd_G_bd : |deriv GFn s₀| / √(2 * s₀) ≤
        delta ^ 2 * M_ex * (delta * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
          (1 + C_cr) * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3))))) := by
      have hsq_ge1 : 1 ≤ √(2 * s₀) := Real.one_le_sqrt.mpr (by linarith only [hs1])
      have hfd_Gex := ((hGex_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiable one_ne_zero
        (delta * exFn (s₀, a₀), a₀)).hasFDerivAt
      have hd_z : HasDerivAt (fun t => delta * exFn (t, a t)) (delta * deriv (fun t => exFn (t, a t)) s₀) s₀ :=
        (hex_sm.self.differentiableAt (by simp)).hasDerivAt.const_mul delta
      have hd_comp := (hfd_Gex.comp_hasDerivAt s₀ (hd_z.prodMk (ha.1.self.differentiableAt (by simp)).hasDerivAt)).const_mul (delta ^ 2)
      have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hdg_eq : deriv GFn s₀ = delta ^ 2 *
          (fderiv ℝ (exitGainFn (fast := fast) (slow := slow) s) (delta * exFn (s₀, a₀), a₀) (1, 0) *
            (delta * deriv (fun t => exFn (t, a t)) s₀) +
           fderiv ℝ (exitGainFn (fast := fast) (slow := slow) s) (delta * exFn (s₀, a₀), a₀) (0, 1) *
            deriv a s₀) := by
        rw [show deriv GFn s₀ = _ from hd_comp.deriv]
        have hsp : ((delta * deriv (fun t => exFn (t, a t)) s₀, deriv a s₀) : Plane) =
            (delta * deriv (fun t => exFn (t, a t)) s₀) • (1, 0) + (deriv a s₀) • (0, 1) := by ext <;> simp
        rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hdz_eq : deriv (fun t => exFn (t, a t)) s₀ =
          -transmitted fast slow fold delta a₀ cap s₀ + partialXY 0 1 exFn (s₀, a₀) * deriv a s₀ := by
        have hc := (hcr.2.1.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
          ((hasDerivAt_id' s₀).prodMk (ha.1.self.differentiableAt (by simp)).hasDerivAt)
        have hsp : ((1, deriv a s₀) : Plane) = (1, 0) + deriv a s₀ • (0, 1) := by ext <;> simp
        rw [show deriv (fun t => exFn (t, a t)) s₀ = fderiv ℝ exFn (s₀, a₀) (1, deriv a s₀) from hc.deriv,
          hsp, map_add, map_smul, smul_eq_mul, mul_comm (deriv a s₀)]
        have h10 : fderiv ℝ exFn (s₀, a₀) (1, 0) = -transmitted fast slow fold delta a₀ cap s₀ := by
          have hd_ex := (shot_spec shape control hbox_a0 (Ioo_subset_Icc_self ⟨by linarith only [hs1], hs_η.trans_le hcap₀_le⟩)).shot_diff
            hbox_a0 shape control ⟨by linarith only [hs1], hs_η.trans_le hcap₀_le⟩ (left_mem_Icc.mpr hbox_a0.nonneg)
          rw [neg_zero] at hd_ex
          have hfd_fst : fderiv ℝ exFn (s₀, a₀) (1, 0) = deriv (fun t => exFn (t, a₀)) s₀ :=
            ((hcr.2.1.self.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
              ((hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ a₀))).deriv.symm
          rw [hfd_fst]; change deriv (fun t => shot fast slow fold delta cap (t, a₀) 0) s₀ = _
          rw [hd_ex.deriv]; unfold transmitted sensitivity; rw [hd_ex.deriv, neg_neg]
        rw [h10]; rfl
      have htr_pos' : 0 < transmitted fast slow fold delta a₀ cap s₀ := htr_pos
      have hda1 : |deriv a s₀| ≤ C_a * Real.exp (-(c_a / delta ^ 3)) := by
        rw [← iteratedDeriv_one]; exact ha.2 1 le_rfl (by omega)
      have hex01 : |partialXY 0 1 exFn (s₀, a₀)| ≤ C_cr * R ^ N_cr := by
        have hb := (hcr.2.2.2.2.2.1 (partialList 0 1) (by rw [partialList_length])
          (by rw [partialList_length]; omega)).2.1
        rwa [prodNorm_partialList, mul_one] at hb
      have hdz_abs : |delta * deriv (fun t => exFn (t, a t)) s₀| ≤
          delta * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
          C_cr * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3)))) := by
        rw [hdz_eq, abs_mul, abs_of_pos hd]
        refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_pos htr_pos'])) hd.le).trans ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        calc delta * (|partialXY 0 1 exFn (s₀, a₀)| * |deriv a s₀|)
            ≤ 1 * ((C_cr * R ^ N_cr) * (C_a * Real.exp (-(c_a / delta ^ 3)))) :=
              mul_le_mul hd1 (mul_le_mul hex01 hda1 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = C_cr * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3)))) := by ring
      have h1_da : |deriv a s₀| ≤ 1 * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3)))) := by
        rw [one_mul]
        exact hda1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR1))
      refine (div_le_self (abs_nonneg _) hsq_ge1).trans ?_
      rw [hdg_eq, abs_mul, abs_of_pos (sq_pos_of_pos hd), mul_assoc (delta ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg delta)
      calc _ ≤ |fderiv ℝ (exitGainFn (fast := fast) (slow := slow) s) (delta * exFn (s₀, a₀), a₀) (1, 0)| *
                |delta * deriv (fun t => exFn (t, a t)) s₀| +
               |fderiv ℝ (exitGainFn (fast := fast) (slow := slow) s) (delta * exFn (s₀, a₀), a₀) (0, 1)| *
                |deriv a s₀| :=
            (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)))
        _ ≤ M_ex * |delta * deriv (fun t => exFn (t, a t)) s₀| + M_ex * |deriv a s₀| :=
            add_le_add (mul_le_mul_of_nonneg_right ((hGex_bd _ hmem_ex).2.1 _ he1) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right ((hGex_bd _ hmem_ex).2.1 _ he2) (abs_nonneg _))
        _ ≤ M_ex * (delta * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
              C_cr * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3))))) +
            M_ex * (1 * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3))))) := by gcongr
        _ = M_ex * (delta * onBranch laps route.eta (transmitted fast slow fold) delta s₀ +
              (1 + C_cr) * (R ^ N_cr * (C_a * Real.exp (-(c_a / delta ^ 3))))) := by ring
    have hG_abs : |GFn s₀| ≤ delta ^ 2 * M_ex := by
      dsimp only [GFn]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hd)]
      exact mul_le_mul_of_nonneg_left (hGex_bd _ hmem_ex).1 (sq_nonneg delta)
    have hsp_pos : 0 < route.returnSlope laps data := hslope_pos
    have hsq_pos : 0 < √(2 * s₀) := Real.sqrt_pos_of_pos (by linarith only [hs1])
    rw [Real.norm_eq_abs, ← sub_div,
      show deriv (Real.log ∘ Route.hatGain s route laps delta) s₀ - deriv (Real.log ∘ gFn) s₀ =
        -(deriv qFn s₀ / (1 - qFn s₀)) from hd_log,
      neg_div, abs_neg, abs_div, abs_of_pos hsq_pos, abs_div, abs_of_pos h1q_pos, div_right_comm, hq_eq_val]
    refine div_le_div_of_nonneg_right ?_ (by rw [← hq_eq_val]; exact h1q_pos.le)
    rw [hd_q, abs_mul, hbg_eq, abs_of_pos (inv_pos.mpr hsp_pos), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hsp_pos).le
    rw [← abs_of_pos hsq_pos, ← abs_div, add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_div, abs_of_pos hsq_pos]; exact hd_G_bd))
    rw [abs_of_pos hsq_pos, show (deriv (Real.log ∘ bFn) s₀ - deriv (Real.log ∘ gFn) s₀) * GFn s₀ / √(2 * s₀) =
      GFn s₀ * (deriv (Real.log ∘ bFn) s₀ / √(2 * s₀) - deriv (Real.log ∘ gFn) s₀ / √(2 * s₀)) by
        rw [← sub_div]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hG_abs (abs_nonneg _)
  have hslope_lim : Tendsto (fun data : Plane =>
      deriv (Real.log ∘ Route.hatGain s route laps data.1) data.2 / √(2 * data.2)) escaping (𝓝 (-1)) := by
    have h := hcorr_tend.add hlog_gain
    rw [zero_add] at h; exact h.congr fun data => sub_add_cancel _ _
  refine ⟨hslope_lim.congr' ?_, hslope_lim⟩
  filter_upwards [Assembled.hatGain_pos built shape control units s sb fac,
    built.rawGain_smooth shape control units,
    Assembled.exitCorr_higher built shape control units s sb fac |>.choose_spec.2.choose_spec.2.choose_spec,
    built.scale.recedes.eventually_gt_atTop 0] with data hpos hrg_sm hec hs
  have hcd : DifferentiableAt ℝ (Route.hatGain s route laps data.1) data.2 :=
    ((hrg_sm.2.1.self.of_le (by simp)).sub hec.1).differentiableAt (by norm_num)
  exact (actionDeriv_eq hs ((Real.differentiableAt_log hpos.ne').comp data.2 hcd)).symm

/-- Combined decay bound for `Route.hatGain` through 2 `logOp` derivatives. -/
theorem Assembled.hatGain_higher
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∃ small > 0, ∃ C > 0, ∃ c > 0, ∃ N : ℕ,
      ∀ᶠ data in escaping,
        ContDiffAt ℝ 2 (Route.hatGain s route laps data.1) data.2 ∧
        ∀ k ≤ 2,
          |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤
            C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) +
            C * Real.exp (-(c / data.1 ^ 3)) := by
  obtain ⟨small₁, hs₁, C₁, hC₁, c, hc, N₁, h1⟩ := built.gain_higher shape control units
  obtain ⟨small₂, hs₂, C₂, hC₂, N₂, h2⟩ := Assembled.exitCorr_higher built shape control units s sb fac
  let small := min small₁ small₂
  let N := max N₁ N₂
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  refine ⟨small, lt_min hs₁ hs₂, C₁ + C₂, by positivity, c, hc, N, ?_⟩
  filter_upwards [h1, h2, built.rawGain_smooth shape control units, built.scale.positive, hd_le1,
    built.scale.recedes.eventually_ge_atTop 1] with data hg he hrg_sm hd hd1 hs1
  have hR1 : 1 ≤ 1 / data.1 := (one_le_div hd).mpr hd1
  have hdp_nn : 0 ≤ depthPower data.2 := mul_nonneg (by linarith only [hs1]) (Real.sqrt_nonneg _)
  have hrg_cd : ContDiffAt ℝ 2 (route.rawGain laps data.1) data.2 := hrg_sm.2.1.self.of_le (by simp)
  refine ⟨hrg_cd.sub he.1, fun k hk => ?_⟩
  unfold Route.hatGain
  rw [logOp_iter_sub_cd hrg_cd he.1 hk]
  have he1 : Real.exp (-(small₁ / 2 * depthPower data.2)) ≤ Real.exp (-(small / 2 * depthPower data.2)) :=
    Real.exp_le_exp.mpr (by nlinarith only [min_le_left small₁ small₂, hdp_nn])
  have he2 : Real.exp (-(small₂ / 2 * depthPower data.2)) ≤ Real.exp (-(small / 2 * depthPower data.2)) :=
    Real.exp_le_exp.mpr (by nlinarith only [min_le_right small₁ small₂, hdp_nn])
  have hp1 : (1 / data.1) ^ N₁ ≤ (1 / data.1) ^ N := pow_le_pow_right₀ hR1 (le_max_left _ _)
  have hp2 : (1 / data.1) ^ N₂ ≤ (1 / data.1) ^ N := pow_le_pow_right₀ hR1 (le_max_right _ _)
  calc |logOp^[k] (route.rawGain laps data.1) data.2 - logOp^[k] (Route.exitCorr s route laps data.1) data.2|
      ≤ |logOp^[k] (route.rawGain laps data.1) data.2| + |logOp^[k] (Route.exitCorr s route laps data.1) data.2| :=
        abs_sub _ _
    _ ≤ (C₁ * (1 / data.1) ^ N₁ * Real.exp (-(small₁ / 2 * depthPower data.2)) + C₁ * Real.exp (-(c / data.1 ^ 3))) +
        C₂ * (1 / data.1) ^ N₂ * Real.exp (-(small₂ / 2 * depthPower data.2)) := add_le_add (hg k hk) (he.2 k hk)
    _ ≤ (C₁ * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) + C₁ * Real.exp (-(c / data.1 ^ 3))) +
        C₂ * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) := by gcongr
    _ ≤ (C₁ + C₂) * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) +
        (C₁ + C₂) * Real.exp (-(c / data.1 ^ 3)) := by
        nlinarith only [hC₂, Real.exp_pos (-(c / data.1 ^ 3))]

/-- Superpolynomial decay of `Route.hatGain` for `L * log(1 / delta) ≤ s^(3/2)`. -/
theorem Assembled.hatGain_superpoly
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) (M : ℕ) :
    ∃ L > 0, ∀ᶠ data in escaping,
      L * Real.log (1 / data.1) ≤ depthPower data.2 →
      ∀ k ≤ 2, |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤ data.1 ^ M := by
  obtain ⟨small, hsmall, C, hC, c, hc, N, hgain⟩ := Assembled.hatGain_higher built shape control units s sb fac
  let L : ℝ := 2 * (N + M + 1 : ℝ) / small
  have hsmall_d : ∀ᶠ data : Plane in escaping, 2 * C * data.1 ≤ 1 := by
    have ht : Tendsto (fun data : Plane => 2 * C * data.1) escaping (𝓝 0) := by
      have h := (tendsto_const_nhds (x := 2 * C)).mul built.scale.small
      rwa [mul_zero] at h
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  have hexp_d : ∀ᶠ data : Plane in escaping, Real.exp (-(c / data.1 ^ 3)) ≤ data.1 ^ (M + 1) := by
    have h := (Central.exp_flat hc (M + 1)).comp built.scale.cube
    filter_upwards [h.eventually (Iic_mem_nhds zero_lt_one), built.scale.positive,
      (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))] with data hle hd hd1
    have h1 : Real.exp (-(c / data.1 ^ 3)) ≤ (data.1 ^ 3) ^ (M + 1) :=
      (div_le_one (pow_pos (pow_pos hd 3) _)).mp hle
    exact h1.trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one hd.le hd1 (by omega))
  refine ⟨L, by unfold L; positivity, ?_⟩
  filter_upwards [hgain, built.scale.positive, hsmall_d, hexp_d] with data hg hd hcd hxd hdp k hk
  have h1 : Real.exp (-(small / 2 * depthPower data.2)) ≤ data.1 ^ (N + M + 1) := by
    have harg : -(small / 2 * depthPower data.2) ≤ ((N + M + 1 : ℕ) : ℝ) * Real.log data.1 := by
      have hmul : (N + M + 1 : ℝ) * Real.log (1 / data.1) ≤ small / 2 * depthPower data.2 := by
        have := mul_le_mul_of_nonneg_left hdp (half_pos hsmall).le
        have heq : small / 2 * L = (N + M + 1 : ℝ) := by unfold L; field_simp
        rwa [← mul_assoc, heq] at this
      rw [one_div, Real.log_inv] at hmul; push_cast; linarith only [hmul]
    calc Real.exp (-(small / 2 * depthPower data.2))
        ≤ Real.exp (((N + M + 1 : ℕ) : ℝ) * Real.log data.1) := Real.exp_le_exp.mpr harg
      _ = data.1 ^ (N + M + 1) := by rw [Real.exp_nat_mul, Real.exp_log hd]
  have hterm1 : C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) ≤ C * data.1 ^ (M + 1) := by
    calc _ ≤ C * (1 / data.1) ^ N * data.1 ^ (N + M + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * data.1 ^ (M + 1) := by
        rw [one_div_pow, show N + M + 1 = N + (M + 1) by omega, pow_add]; field_simp [hd.ne']
  have hterm2 : C * Real.exp (-(c / data.1 ^ 3)) ≤ C * data.1 ^ (M + 1) :=
    mul_le_mul_of_nonneg_left hxd hC.le
  calc |logOp^[k] (Route.hatGain s route laps data.1) data.2|
      ≤ C * (1 / data.1) ^ N * Real.exp (-(small / 2 * depthPower data.2)) + C * Real.exp (-(c / data.1 ^ 3)) :=
        hg.2 k hk
    _ ≤ C * data.1 ^ (M + 1) + C * data.1 ^ (M + 1) := add_le_add hterm1 hterm2
    _ = (2 * C * data.1) * data.1 ^ M := by rw [pow_succ]; ring
    _ ≤ 1 * data.1 ^ M := mul_le_mul_of_nonneg_right hcd (pow_pos hd M).le
    _ = data.1 ^ M := one_mul _

/-- Exact decomposition `(5.9)`: `periodHalfSlope = hatGain - reducedAvg` through 2 `logOp` derivatives. -/
theorem Assembled.slope_higher
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms) :
    ∀ᶠ data in escaping,
      (∀ᶠ t in 𝓝 data.2,
        route.periodHalfSlope laps data.1 t =
          Route.hatGain s route laps data.1 t - Route.reducedAvg s route laps data.1 t) ∧
      ContDiffAt ℝ 2 (Route.hatGain s route laps data.1) data.2 ∧
      ContDiffAt ℝ 2 (Route.reducedAvg s route laps data.1) data.2 ∧
      ∀ k ≤ 2,
        logOp^[k] (route.periodHalfSlope laps data.1) data.2 =
          logOp^[k] (Route.hatGain s route laps data.1) data.2 -
          logOp^[k] (Route.reducedAvg s route laps data.1) data.2 := by
  obtain ⟨_, _, _, _, _, _, _, hdec⟩ := Assembled.reducedAvg_sub_frozenSplitAvg_flat built shape control units s sb fac
  filter_upwards [built.slope_decomp_higher shape control units,
    Assembled.hatGain_higher built shape control units s sb fac |>.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec,
    hdec] with data hsd hhg hrd
  have heq : ∀ᶠ t in 𝓝 data.2,
      route.periodHalfSlope laps data.1 t =
        Route.hatGain s route laps data.1 t - Route.reducedAvg s route laps data.1 t :=
    hsd.1.mono fun t ht => by unfold Route.hatGain Route.reducedAvg; linarith only [ht]
  refine ⟨heq, hhg.1, hrd.1, fun k hk => ?_⟩
  rw [(logOp_iter_congr heq k).eq_of_nhds, logOp_iter_sub_cd hhg.1 hrd.1 hk]

end Section4

/-! ### Section 5: Proposition 15 (`(5.11)–(5.12)`, fixed interval, fixed-depth limit) -/

section Section5

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {terms : ℕ → ℝ → ℝ}

/-- Exponential flatness of freezing `a(s') = biasAt laps delta s'` inside `J0_fn` through 2 `logOp` derivatives. -/
private theorem J0_freeze_flat_pv
    (built : Atlas route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (fac : s.FactorData terms) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ data in escaping,
      let delta := data.1
      let s₀ := data.2
      let eps := delta ^ 3
      ContDiffAt ℝ 2 (fun t => s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps) s₀ ∧
      ContDiffAt ℝ 2 (fun t => s.J0_fn (delta ^ 2 * t) (biasAt laps delta s₀) eps) s₀ ∧
      ∀ k ≤ 2,
        |logOp^[k] (fun t => s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps -
          s.J0_fn (delta ^ 2 * t) (biasAt laps delta s₀) eps) s₀| ≤
          C * Real.exp (-(c / delta ^ 3)) := by
  let P := s.periodPoly terms
  obtain ⟨C_a, hCa, c_a, hc_a, ha_ev⟩ := built.flat_bias_higher shape control units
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
  let K_pre : ℝ := 4 * (1 + route.eta) ^ 2 * (16 * M_tot * C_a)
  let C_fin : ℝ := max (K_pre * ((2 * (4 + 1 : ℝ)) / c_a) ^ 4) 1
  have hd_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
    ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
  have hd_le_dB : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < fac.dB :=
    hd_tend.eventually (Iio_mem_nhds fac.dB_pos)
  have hd_le_eta : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < route.eta / 4 :=
    hd_tend.eventually (Iio_mem_nhds (by linarith only [built.passage.entrance.inside.1]))
  have ha_le_aB : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| < fac.aB :=
    built.passage.entrance.escape.biasSmall.abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds fac.aB_pos)
  have hd1_ev : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hCa_exp : ∀ᶠ data : Plane in escaping, C_a * Real.exp (-(c_a / data.1 ^ 3)) ≤ 1 := by
    have h1 := ((Central.exp_flat hc_a 0).comp built.scale.cube).const_mul C_a
    simp only [Function.comp_apply, pow_zero, div_one, mul_zero] at h1
    exact h1.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), c_a / 2, half_pos hc_a, ?_⟩
  filter_upwards [ha_ev, built.scale.positive, built.scale.recedes.eventually_ge_atTop 1,
    hd_le_dB, hd_le_eta, ha_le_aB, hd1_ev, hCa_exp]
    with data ha_fl hd hs1 hdd hdep_lt ha hd1 hCae
  let delta := data.1; let s₀ := data.2; let d := delta ^ 2 * s₀; let eps := delta ^ 3
  let aFn := biasAt laps delta; let a₀ := aFn s₀
  have heps_pos : 0 < eps := pow_pos hd 3
  have heps_le1 : eps ≤ 1 := pow_le_one₀ hd.le hd1
  have hdp : 0 < d := by positivity
  have hD_ev : ∀ᶠ t in 𝓝 s₀, 0 < delta ^ 2 * t ∧ delta ^ 2 * t < fac.dB ∧ |aFn t| < fac.aB := by
    filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩),
      ha_fl.1.self.continuousAt.abs.tendsto.eventually (Iio_mem_nhds ha)] with t h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hD0_ev : ∀ᶠ t in 𝓝 s₀, 0 < delta ^ 2 * t ∧ delta ^ 2 * t < fac.dB ∧ |a₀| < fac.aB :=
    ((continuousAt_const.mul continuousAt_id).eventually (isOpen_Ioo.mem_nhds ⟨hdp, hdd⟩)).mono
      fun _ h1 => ⟨h1.1, h1.2, ha⟩
  have hJ0_cd_at (af : ℝ → ℝ) (hba : ContDiffAt ℝ 2 af s₀)
      (hD : ∀ᶠ t in 𝓝 s₀, 0 < delta ^ 2 * t ∧ delta ^ 2 * t < fac.dB ∧ |af t| < fac.aB) :
      ContDiffAt ℝ 2 (fun t => s.J0_fn (delta ^ 2 * t) (af t) eps) s₀ := by
    have hds : ContDiffAt ℝ 2 (fun t : ℝ => delta ^ 2 * t) s₀ := contDiffAt_const.mul contDiffAt_id
    have hpair : ContDiffAt ℝ 2 (fun t : ℝ => (delta ^ 2 * t, af t)) s₀ := hds.prodMk hba
    have hJ1c := (fac.J1_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    have hJ2c := (fac.J2_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    have hJ3c := (fac.J3_cd.of_le (by norm_num)).contDiffAt.comp s₀ hpair
    by_cases hord : 2 ≤ order
    · exact ((((hds.pow order).mul hJ1c).add (((contDiffAt_const (c := eps)).mul (hds.pow P.mBeta)).mul hJ2c)).add
        (((contDiffAt_const (c := eps)).mul hba).mul hJ3c)).congr_of_eventuallyEq
        (Filter.Eventually.mono hD fun t ⟨h1, h2, h3⟩ => fac.J0_eq_ge2 hord _ _ _ h1.le h2.le h3.le)
    · exact (((hds.pow order).mul hJ1c).add ((contDiffAt_const (c := eps)).mul hJ2c)).congr_of_eventuallyEq
        (Filter.Eventually.mono hD fun t ⟨h1, h2, h3⟩ => fac.J0_eq_le1 (by omega) _ _ _ h1.le h2.le h3.le)
  have hcm_cd := hJ0_cd_at aFn (ha_fl.1.self.of_le (by simp)) hD_ev
  have hcf_cd := hJ0_cd_at (fun _ => a₀) contDiffAt_const hD0_ev
  refine ⟨hcm_cd, hcf_cd, fun k hk => ?_⟩
  let Dfn (F : Plane → ℝ) (t : ℝ) : ℝ := F (delta ^ 2 * t, aFn t) - F (delta ^ 2 * t, a₀)
  have hDfn_cd (F : Plane → ℝ) (hF_cd : ContDiff ℝ 8 F) : ContDiffAt ℝ 2 (Dfn F) s₀ :=
    ((hF_cd.of_le (by norm_num)).contDiffAt.comp s₀
      ((contDiffAt_const.mul contDiffAt_id).prodMk (ha_fl.1.self.of_le (by simp)))).sub
      ((hF_cd.of_le (by norm_num)).contDiffAt.comp s₀
        ((contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const))
  have ha1_bd : |deriv aFn s₀| ≤ C_a * Real.exp (-(c_a / eps)) := by
    simpa only [iteratedDeriv_one] using ha_fl.2 1 (by omega) (by omega)
  have ha2_bd : |iteratedDeriv 2 aFn s₀| ≤ C_a * Real.exp (-(c_a / eps)) :=
    ha_fl.2 2 (by omega) (by omega)
  have hd_mem : d ∈ Icc (-fac.dB) fac.dB := ⟨by linarith only [hdp, fac.dB_pos], hdd.le⟩
  have ha_mem : a₀ ∈ Icc (-fac.aB) fac.aB := abs_le.mp ha.le
  have hbd_tot (j : ℕ) (hj : j ≤ 2) :
      |iteratedDeriv j (fun t => s.J0_fn (delta ^ 2 * t) (aFn t) eps - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀| ≤
        16 * M_tot * C_a * Real.exp (-(c_a / eps)) := by
    by_cases hord : 2 ≤ order
    · have heq_t : (fun t => s.J0_fn (delta ^ 2 * t) (aFn t) eps - s.J0_fn (delta ^ 2 * t) a₀ eps) =ᶠ[𝓝 s₀]
          fun t => (Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) t +
            eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) t) +
            eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) t :=
        hD_ev.mono fun t ⟨h1, h2, h3⟩ => by
          dsimp only [Dfn]; rw [fac.J0_eq_ge2 hord _ _ eps h1.le h2.le h3.le,
            fac.J0_eq_ge2 hord _ _ eps h1.le h2.le ha.le]; ring
      have hc1 := hDfn_cd _ hT1_cd; have hc2 := hDfn_cd _ hT2_cd; have hc3 := hDfn_cd _ hT3_cd
      rw [heq_t.iteratedDeriv_eq j]
      change |iteratedDeriv j ((fun t => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) t +
          eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) t) +
        (fun t => eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) t)) s₀| ≤ _
      rw [iteratedDeriv_add ((hc1.add ((contDiffAt_const (c := eps)).mul hc2)).of_le (Nat.cast_le.mpr hj))
          (((contDiffAt_const (c := eps)).mul hc3).of_le (Nat.cast_le.mpr hj))]
      change |iteratedDeriv j ((Dfn fun q => q.1 ^ order * fac.J1 q.1 q.2) +
          (fun t => eps * Dfn (fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) t)) s₀ +
        iteratedDeriv j (fun t => eps * Dfn (fun q => q.2 * fac.J3 q.1 q.2) t) s₀| ≤ _
      rw [iteratedDeriv_add (hc1.of_le (Nat.cast_le.mpr hj))
          (((contDiffAt_const (c := eps)).mul hc2).of_le (Nat.cast_le.mpr hj)),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have hb1 := plane_freeze_bound hT1_cd ha_fl.1 hd hd1 hP1 (by positivity) hCae ha1_bd ha2_bd
        (hbP1 (d, a₀) hd_mem ha_mem) j hj
      have hb2 := plane_freeze_bound hT2_cd ha_fl.1 hd hd1 hP2 (by positivity) hCae ha1_bd ha2_bd
        (hbP2 (d, a₀) hd_mem ha_mem) j hj
      have hb3 := plane_freeze_bound hT3_cd ha_fl.1 hd hd1 hP3 (by positivity) hCae ha1_bd ha2_bd
        (hbP3 (d, a₀) hd_mem ha_mem) j hj
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos heps_pos]
      have hm2 : eps * |iteratedDeriv j (Dfn fun q => q.1 ^ P.mBeta * fac.J2 q.1 q.2) s₀| ≤
          16 * P2 * C_a * Real.exp (-(c_a / eps)) := by
        have h1 := mul_le_mul_of_nonneg_left hb2 heps_pos.le
        nlinarith only [h1, show 0 ≤ 16 * P2 * C_a * Real.exp (-(c_a / eps)) by positivity, heps_le1]
      have hm3 : eps * |iteratedDeriv j (Dfn fun q => q.2 * fac.J3 q.1 q.2) s₀| ≤
          16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
        have h1 := mul_le_mul_of_nonneg_left hb3 heps_pos.le
        nlinarith only [h1, show 0 ≤ 16 * P3 * C_a * Real.exp (-(c_a / eps)) by positivity, heps_le1]
      have hsum_eq : 16 * M_tot * C_a * Real.exp (-(c_a / eps)) =
          16 * P1 * C_a * Real.exp (-(c_a / eps)) + 16 * P2 * C_a * Real.exp (-(c_a / eps)) +
          16 * P2s * C_a * Real.exp (-(c_a / eps)) + 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
        unfold M_tot; ring
      rw [hsum_eq]; linarith only [hb1, hm2, hm3, show 0 ≤ 16 * P2s * C_a * Real.exp (-(c_a / eps)) by positivity]
    · have heq_t : (fun t => s.J0_fn (delta ^ 2 * t) (aFn t) eps - s.J0_fn (delta ^ 2 * t) a₀ eps) =ᶠ[𝓝 s₀]
          fun t => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) t +
            eps * Dfn (fun q => fac.J2 q.1 q.2) t :=
        hD_ev.mono fun t ⟨h1, h2, h3⟩ => by
          dsimp only [Dfn]; rw [fac.J0_eq_le1 (by omega) _ _ eps h1.le h2.le h3.le,
            fac.J0_eq_le1 (by omega) _ _ eps h1.le h2.le ha.le]; ring
      have hc1 := hDfn_cd _ hT1_cd; have hc2 := hDfn_cd _ hT2s_cd
      rw [heq_t.iteratedDeriv_eq j,
        show (fun t => Dfn (fun q => q.1 ^ order * fac.J1 q.1 q.2) t +
            eps * Dfn (fun q => fac.J2 q.1 q.2) t) =
          (Dfn fun q => q.1 ^ order * fac.J1 q.1 q.2) + (fun t => eps * Dfn (fun q => fac.J2 q.1 q.2) t) from rfl,
        iteratedDeriv_add (hc1.of_le (Nat.cast_le.mpr hj))
          ((contDiffAt_const.mul hc2).of_le (Nat.cast_le.mpr hj)),
        iteratedDeriv_const_mul_field]
      have hb1 := plane_freeze_bound hT1_cd ha_fl.1 hd hd1 hP1 (by positivity) hCae ha1_bd ha2_bd
        (hbP1 (d, a₀) hd_mem ha_mem) j hj
      have hb2 := plane_freeze_bound hT2s_cd ha_fl.1 hd hd1 hP2s (by positivity) hCae ha1_bd ha2_bd
        (hbP2s (d, a₀) hd_mem ha_mem) j hj
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos heps_pos]
      have hm2 : eps * |iteratedDeriv j (Dfn fun q => fac.J2 q.1 q.2) s₀| ≤
          16 * P2s * C_a * Real.exp (-(c_a / eps)) := by
        have h1 := mul_le_mul_of_nonneg_left hb2 heps_pos.le
        nlinarith only [h1, show 0 ≤ 16 * P2s * C_a * Real.exp (-(c_a / eps)) by positivity, heps_le1]
      have hsum_eq : 16 * M_tot * C_a * Real.exp (-(c_a / eps)) =
          16 * P1 * C_a * Real.exp (-(c_a / eps)) + 16 * P2 * C_a * Real.exp (-(c_a / eps)) +
          16 * P2s * C_a * Real.exp (-(c_a / eps)) + 16 * P3 * C_a * Real.exp (-(c_a / eps)) := by
        unfold M_tot; ring
      rw [hsum_eq]; linarith only [hb1, hm2, show 0 ≤ 16 * P2 * C_a * Real.exp (-(c_a / eps)) by positivity,
        show 0 ≤ 16 * P3 * C_a * Real.exp (-(c_a / eps)) by positivity]
  have hlog := logOp_bound_of_iteratedDeriv_cd (hcm_cd.sub hcf_cd) (by linarith only [hs1]) hbd_tot hk
  have h1s_sq : (1 + s₀) ^ 2 ≤ 4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by
    have h1 : 1 + s₀ ≤ 2 * s₀ := by linarith only [hs1]
    have hs_ub : s₀ ≤ (1 + route.eta) * (1 / delta) ^ 2 := by
      have hle1 : s₀ ≤ route.eta / 4 / delta ^ 2 := (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by linarith only [hdep_lt])
      have hle2 : route.eta / 4 ≤ 1 + route.eta := by linarith only [built.passage.entrance.inside.1]
      have heq : route.eta / 4 / delta ^ 2 = (route.eta / 4) * (1 / delta) ^ 2 := by rw [one_div_pow]; field_simp [hd.ne']
      rw [heq] at hle1; exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (by positivity))
    calc (1 + s₀) ^ 2 ≤ (2 * s₀) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) h1 2
      _ ≤ (2 * ((1 + route.eta) * (1 / delta) ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) (by linarith only [hs_ub]) 2
      _ = 4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4 := by ring
  have habs := delta_inv_pow_mul_exp_le_pv 4 hc_a hd hd1
  calc |logOp^[k] (fun t => s.J0_fn (delta ^ 2 * t) (aFn t) eps - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀|
      ≤ (1 + s₀) ^ 2 * (16 * M_tot * C_a * Real.exp (-(c_a / eps))) := hlog
    _ ≤ (4 * (1 + route.eta) ^ 2 * (1 / delta) ^ 4) * (16 * M_tot * C_a * Real.exp (-(c_a / eps))) :=
        mul_le_mul_of_nonneg_right h1s_sq (by positivity)
    _ = K_pre * ((1 / delta) ^ 4 * Real.exp (-(c_a / delta ^ 3))) := by dsimp only [K_pre, eps]; ring
    _ ≤ K_pre * (((2 * (4 + 1 : ℝ)) / c_a) ^ 4 * Real.exp (-(c_a / 2 / delta ^ 3))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (K_pre * ((2 * (4 + 1 : ℝ)) / c_a) ^ 4) * Real.exp (-(c_a / 2 / delta ^ 3)) := (mul_assoc _ _ _).symm
    _ ≤ C_fin * Real.exp (-(c_a / 2 / delta ^ 3)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Proposition 15, eq `(5.11)`: both frozen-`a₀` and moving-`a(s')` forms of
`|D^k (reducedAvg - J0_fn)| ≤ C * V * (√d * τ + τ^2)` on `escaping`. -/
theorem Assembled.precision_higher
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms) :
    let P := s.periodPoly terms
    ∃ C > 0, ∀ᶠ data in escaping,
      let delta := data.1
      let s₀ := data.2
      let d := delta ^ 2 * s₀
      let eps := delta ^ 3
      let a₀ := biasAt laps delta s₀
      ∀ k ≤ 2,
        |logOp^[k] (fun t => Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀| ≤
          C * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) ∧
        |logOp^[k] (fun t => Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps) s₀| ≤
          C * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by
  intro P
  have shape := inputs.shape
  have control := inputs.bias
  have units := inputs.units
  have hc_ne : coeff ≠ 0 := inputs.positive.ne'
  have heta_pos : 0 < route.eta := built.passage.entrance.inside.1
  obtain ⟨η₀, hη₀_pos, hη₀_cut, C_f1, hCf1, c_f1, hcf1, hred_flat⟩ :=
    Assembled.reducedAvg_sub_frozenSplitAvg_flat built shape control units s sb fac
  obtain ⟨C_f2, hCf2, c_f2, hcf2, hJ0_flat⟩ := J0_freeze_flat_pv built shape control units s fac
  have hη₀_dMax : η₀ ≤ s.dMax / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hη₀_dB : η₀ ≤ fac.dB / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hη₀_half : η₀ ≤ route.eta / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  let size : ℝ := 4 * √route.eta
  have hsz_pos : 0 < size := by unfold size; positivity
  have hsz_lt : size < -fold := by
    have hn := built.passage.entrance.narrow
    unfold size; linarith only [hn, Real.sqrt_pos_of_pos heta_pos]
  obtain ⟨low, hlow_pos, high, hhigh_pos, hbend⟩ := bend_bounds shape ⟨hsz_pos, hsz_lt⟩
  let small : ℝ := low / 32
  let large : ℝ := 6 * high
  have hsmall_pos : 0 < small := by unfold small; positivity
  obtain ⟨C_p, hCp_ge1, hprec⟩ :=
    frozenSplitAvg_precision_pointwise s sb fac shape control units hsmall_pos sb.sp_lb
  -- Bias expansion for `eps * |a₀| = O(V)` when `2 ≤ order` and `A₁ ≠ 0`
  have hbias_exp (m : ℕ) :
      (fun data : Plane => biasAt laps data.1 data.2 - Central.partialBias terms m (data.1 ^ 3)) =O[escaping]
        (fun data : Plane => (data.1 ^ 3) ^ (m + 1)) :=
    series.expansion route.corridor (scale := route.scale) built.scale.cube
      (built.runs.mono fun _ run => run.tiny.le) (built.runs.mono fun _ run => run.matches) m
  have hpb_gamma (hG : P.hasGamma) (eps : ℝ) :
      Central.partialBias terms P.pGamma eps =
        Central.convolution terms (P.pGamma - 1) 0 * eps ^ P.pGamma := by
    have hspec := P.pGamma_spec hG
    have hpg1 : 1 ≤ P.pGamma := hspec.1
    have hpg2 : P.pGamma ≤ order - 1 := hspec.2
    unfold Central.partialBias
    rw [show P.pGamma = (P.pGamma - 1) + 1 by omega, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range (P.pGamma - 1), eps ^ (i + 1) * Central.convolution terms i 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hilt : i < P.pGamma - 1 := Finset.mem_range.mp hi
        have hlt : i + 1 < Nat.find hG.2 := by
          have hp_eq : P.pGamma = Nat.find hG.2 := s.periodPoly_pGamma_eq terms hG
          exact lt_of_lt_of_le (Nat.add_lt_add_right hilt 1) (by rw [Nat.sub_add_cancel hpg1, hp_eq])
        have hc0 : Central.convolution terms i 0 = 0 := by
          by_contra hne; exact Nat.find_min hG.2 hlt ⟨by omega, by omega, by simpa using hne⟩
        rw [hc0, mul_zero]
    rw [hzero, zero_add, Nat.add_sub_cancel]; ring
  have hpb_no_gamma (hord : 2 ≤ order) (hA1 : P.A1 ≠ 0) (hG : ¬ P.hasGamma) (eps : ℝ) :
      Central.partialBias terms (order - 1) eps = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hilt : i < order - 1 := Finset.mem_range.mp hi
      have hc0 : Central.convolution terms i 0 = 0 := by
        by_contra hne; exact hG ⟨hA1, i + 1, by omega, by omega, by simpa using hne⟩
      rw [hc0, mul_zero]
  have hEa_ex : ∃ B_a : ℝ, 0 < B_a ∧ ∀ᶠ data : Plane in escaping,
      2 ≤ order → s.A_coeff 1 ≠ 0 →
      data.1 ^ 3 * |biasAt laps data.1 data.2| ≤ B_a * P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) := by
    by_cases hcond : 2 ≤ order ∧ s.A_coeff 1 ≠ 0
    · by_cases hG : P.hasGamma
      · obtain ⟨B, hB⟩ := (hbias_exp P.pGamma).bound
        let B_a := (max B 1 + |Central.convolution terms (P.pGamma - 1) 0|) *
          max (|coeff|⁻¹) (|P.gammaCoeff|⁻¹)
        refine ⟨max B_a 1, lt_max_of_lt_right zero_lt_one, ?_⟩
        have hdepth_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
          ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
            Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
        have hd_le1 := hdepth_tend.eventually (Iic_mem_nhds zero_lt_one)
        have hd_pos := (built.scale.positive.and (built.scale.recedes.eventually_gt_atTop 0)).mono
          fun _ ⟨h1, h2⟩ => mul_pos (sq_pos_of_pos h1) h2
        have heps_le_d : ∀ᶠ data : Plane in escaping, data.1 ^ 3 ≤ data.1 ^ 2 * data.2 := by
          filter_upwards [built.scale.positive, built.scale.recedes.eventually_ge_atTop 1,
            (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
              (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))] with data hd hs1 hd1
          have : data.1 ^ 3 ≤ data.1 ^ 2 := by nlinarith only [sq_nonneg data.1, hd1]
          nlinarith only [this, hs1, sq_nonneg data.1]
        have heps_le1 : ∀ᶠ data : Plane in escaping, data.1 ^ 3 ≤ 1 :=
          ((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
            (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))).and built.scale.positive |>.mono
            fun _ ⟨h1, h2⟩ => pow_le_one₀ h2.le h1
        filter_upwards [hB, built.scale.positive, hd_pos, hd_le1, heps_le_d, heps_le1]
          with data hb hd hdp hd1 hle he1 _ _
        set eps := data.1 ^ 3; set d := data.1 ^ 2 * data.2
        have heps : 0 < eps := pow_pos hd 3
        simp only [Real.norm_eq_abs, abs_of_pos (pow_pos heps _)] at hb
        have htri : |biasAt laps data.1 data.2| ≤
            |biasAt laps data.1 data.2 - Central.partialBias terms P.pGamma eps| +
            |Central.partialBias terms P.pGamma eps| := by
          have := abs_add_le (biasAt laps data.1 data.2 - Central.partialBias terms P.pGamma eps)
            (Central.partialBias terms P.pGamma eps)
          simpa only [sub_add_cancel] using this
        rw [hpb_gamma hG eps, abs_mul, abs_of_pos (pow_pos heps P.pGamma)] at htri
        have ha_bd : |biasAt laps data.1 data.2| ≤
            (max B 1 + |Central.convolution terms (P.pGamma - 1) 0|) * eps ^ P.pGamma := by
          have h1 : eps ^ (P.pGamma + 1) ≤ eps ^ P.pGamma := by rw [pow_succ]; nlinarith only [pow_pos heps P.pGamma, he1]
          have h2 : |biasAt laps data.1 data.2 - Central.convolution terms (P.pGamma - 1) 0 * eps ^ P.pGamma| ≤
              max B 1 * eps ^ P.pGamma := by
            rw [← hpb_gamma hG eps]
            exact hb.trans (mul_le_mul (le_max_left B 1) h1 (pow_pos heps _).le (by positivity))
          linarith only [htri, h2]
        have hgam := P.gamma_term_le_scaleV hc_ne hdp.le hd1 heps.le hle
        calc eps * |biasAt laps data.1 data.2|
            ≤ (max B 1 + |Central.convolution terms (P.pGamma - 1) 0|) * eps ^ (P.pGamma + 1) := by
              rw [pow_succ']; nlinarith only [mul_le_mul_of_nonneg_left ha_bd heps.le]
          _ ≤ B_a * P.scaleV d eps := by
              dsimp only [B_a]
              have := mul_le_mul_of_nonneg_left hgam (by positivity : 0 ≤ max B 1 + |Central.convolution terms (P.pGamma - 1) 0|)
              linarith only [this]
          _ ≤ max B_a 1 * P.scaleV d eps :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (P.scaleV_nonneg hdp.le heps.le)
      · obtain ⟨B, hB⟩ := (hbias_exp (order - 1)).bound
        let B_a := max B 1 * |coeff|⁻¹
        refine ⟨max B_a 1, lt_max_of_lt_right zero_lt_one, ?_⟩
        have hdepth_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
          ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
            Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
        have hd_le1 := hdepth_tend.eventually (Iic_mem_nhds zero_lt_one)
        have heps_le_d : ∀ᶠ data : Plane in escaping, data.1 ^ 3 ≤ data.1 ^ 2 * data.2 := by
          filter_upwards [built.scale.positive, built.scale.recedes.eventually_ge_atTop 1,
            (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
              (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))] with data hd hs1 hd1
          have : data.1 ^ 3 ≤ data.1 ^ 2 := by nlinarith only [sq_nonneg data.1, hd1]
          nlinarith only [this, hs1, sq_nonneg data.1]
        have hd_pos := (built.scale.positive.and (built.scale.recedes.eventually_gt_atTop 0)).mono
          fun _ ⟨h1, h2⟩ => mul_pos (sq_pos_of_pos h1) h2
        filter_upwards [hB, built.scale.positive, hd_pos, hd_le1, heps_le_d] with data hb hd hdp hd1 hle _ _
        set eps := data.1 ^ 3; set d := data.1 ^ 2 * data.2
        have heps : 0 < eps := pow_pos hd 3
        rw [hpb_no_gamma hcond.1 hcond.2 hG eps, sub_zero, show order - 1 + 1 = order by omega] at hb
        simp only [Real.norm_eq_abs, abs_of_pos (pow_pos heps _)] at hb
        have h1 : eps ^ (order + 1) ≤ d ^ order := by
          calc eps ^ (order + 1) ≤ d ^ (order + 1) := pow_le_pow_left₀ heps.le hle _
            _ = d ^ order * d := pow_succ d order
            _ ≤ d ^ order * 1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hdp.le _)
            _ = d ^ order := mul_one _
        have hds := P.d_pow_le_scaleV hc_ne hdp.le heps.le
        calc eps * |biasAt laps data.1 data.2|
            ≤ eps * (B * eps ^ order) := mul_le_mul_of_nonneg_left hb heps.le
          _ = B * eps ^ (order + 1) := by rw [pow_succ]; ring
          _ ≤ max B 1 * eps ^ (order + 1) := mul_le_mul_of_nonneg_right (le_max_left B 1) (pow_pos heps _).le
          _ ≤ max B 1 * d ^ order := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ B_a * P.scaleV d eps := by
              dsimp only [B_a]
              have := mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ max B 1)
              linarith only [this]
          _ ≤ max B_a 1 * P.scaleV d eps :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (P.scaleV_nonneg hdp.le heps.le)
    · exact ⟨1, zero_lt_one, .of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim⟩
  obtain ⟨B_a, hBa_pos, hBa_ev⟩ := hEa_ex
  let K_V : ℝ := |coeff|⁻¹ + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) + B_a
  let C_fin : ℝ := C_p * K_V + 2
  have hC_fin_pos : 0 < C_fin := by positivity
  -- Filter conditions
  have hd_le1 : ∀ᶠ data : Plane in escaping, data.1 ≤ 1 :=
    (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).eventually
      (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  have hd_depth_le1 : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 ≤ 1 :=
    (((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds zero_lt_one)
  have hd2_le_η₀ : ∀ᶠ data : Plane in escaping, data.1 ^ 2 ≤ η₀ := by
    have ht : Tendsto (fun data : Plane => data.1 ^ 2) escaping (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst escaping (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).pow 2)
    exact ht.eventually (Iic_mem_nhds hη₀_pos)
  have hs_gt4 : ∀ᶠ data : Plane in escaping, 4 < data.2 := built.scale.recedes.eventually_gt_atTop 4
  have hs_lt_η₀ : ∀ᶠ data : Plane in escaping, data.2 < η₀ / data.1 ^ 2 / 4 := by
    have hd_lt : ∀ᶠ data : Plane in escaping, data.1 ^ 2 * data.2 < η₀ / 4 :=
      (tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
        Tendsto depthAt escaping (𝓝[>] 0)).eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < η₀ / 4)))
    filter_upwards [hd_lt, built.scale.positive] with data hlt hd
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hlt]
  let a_cap : ℝ := min (min sb.a_0 fac.aB) (1 / 4)
  have ha_cap : ∀ᶠ data : Plane in escaping, |biasAt laps data.1 data.2| ≤ a_cap :=
    have hpos_a : 0 < a_cap := lt_min (lt_min sb.a_0_pos fac.aB_pos) (by norm_num)
    (built.passage.entrance.escape.biasSmall.abs.eventually
      (by rw [abs_zero]; exact Iio_mem_nhds hpos_a)).mono fun _ h => le_of_lt h
  have hexp_abs (C_f c_f : ℝ) (hcf : 0 < c_f) : ∀ᶠ data : Plane in escaping,
      C_f * Real.exp (-(c_f / data.1 ^ 3)) ≤
        P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) * (tau data.2) ^ 2 := by
    have hfl := ((Central.exp_flat hcf (2 * order + 6)).comp built.scale.cube).const_mul
      (C_f * |coeff|⁻¹ * (route.eta / 4) ^ 3)
    simp only [Function.comp_apply, mul_zero] at hfl
    filter_upwards [hfl.eventually (Iic_mem_nhds zero_lt_one), built.scale.positive, hd_le1, hs_gt4, hs_lt_η₀]
      with data hle hd hd1 hs4 hs_η
    set s₀ := data.2; set d := data.1 ^ 2 * s₀; set eps := data.1 ^ 3
    have hs0 : 0 < s₀ := by linarith only [hs4]
    have hV_lb : |coeff| * data.1 ^ (2 * order) ≤ P.scaleV d eps := by
      have hd_lb : data.1 ^ 2 ≤ d := by dsimp only [d]; nlinarith only [hs4, sq_nonneg data.1]
      have hp : (data.1 ^ 2) ^ order ≤ d ^ order := pow_le_pow_left₀ (sq_nonneg data.1) hd_lb order
      rw [← pow_mul] at hp
      have hds := P.d_pow_le_scaleV hc_ne (by positivity : 0 ≤ d) (by positivity : 0 ≤ eps)
      rw [le_inv_mul_iff₀ (abs_pos.mpr hc_ne)] at hds
      exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hds
    have htau_lb : (4 / route.eta) ^ 3 * data.1 ^ 6 ≤ (tau s₀) ^ 2 := by
      have htsq : (tau s₀) ^ 2 = (s₀ ^ 3)⁻¹ := by
        unfold tau
        rw [one_div, inv_pow, mul_pow, Real.sq_sqrt hs0.le]; ring
      rw [htsq]
      have hs_ub : s₀ ≤ (route.eta / 4) / data.1 ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hd)]
        have : s₀ < η₀ / data.1 ^ 2 / 4 := hs_η
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (sq_pos_of_pos hd)] at this
        linarith only [this, hη₀_half, heta_pos]
      have hs3_ub : s₀ ^ 3 ≤ ((route.eta / 4) ^ 3) / data.1 ^ 6 := by
        calc s₀ ^ 3 ≤ ((route.eta / 4) / data.1 ^ 2) ^ 3 := pow_le_pow_left₀ hs0.le hs_ub 3
          _ = (route.eta / 4) ^ 3 / data.1 ^ 6 := by rw [div_pow, ← pow_mul]
      calc (4 / route.eta) ^ 3 * data.1 ^ 6 = ((route.eta / 4) ^ 3 / data.1 ^ 6)⁻¹ := by
            field_simp [heta_pos.ne', hd.ne']
        _ ≤ (s₀ ^ 3)⁻¹ := inv_anti₀ (pow_pos hs0 3) hs3_ub
    have hpow_le : data.1 ^ (3 * (2 * order + 6)) ≤ data.1 ^ (2 * order + 6) :=
      pow_le_pow_of_le_one hd.le hd1 (by omega)
    have hdiv : C_f * |coeff|⁻¹ * (route.eta / 4) ^ 3 * Real.exp (-(c_f / eps)) ≤ (eps) ^ (2 * order + 6) := by
      have hpos : 0 < (eps) ^ (2 * order + 6) := pow_pos (pow_pos hd 3) _
      have h1 := mul_le_mul_of_nonneg_right hle hpos.le
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne'] at h1
      exact h1
    have hstep : C_f * |coeff|⁻¹ * (route.eta / 4) ^ 3 * Real.exp (-(c_f / eps)) ≤ data.1 ^ (2 * order + 6) :=
      hdiv.trans (by dsimp only [eps]; exact (le_of_eq (pow_mul data.1 3 _).symm).trans hpow_le)
    have hpos_c : 0 < |coeff| * (4 / route.eta) ^ 3 := by positivity
    have hscale_lb : |coeff| * (4 / route.eta) ^ 3 * data.1 ^ (2 * order + 6) ≤ P.scaleV d eps * (tau s₀) ^ 2 := by
      calc _ = (|coeff| * data.1 ^ (2 * order)) * ((4 / route.eta) ^ 3 * data.1 ^ 6) := by rw [pow_add]; ring
        _ ≤ P.scaleV d eps * (tau s₀) ^ 2 := mul_le_mul hV_lb htau_lb (by positivity) (P.scaleV_nonneg (by positivity) (by positivity))
    calc C_f * Real.exp (-(c_f / eps))
        = (|coeff| * (4 / route.eta) ^ 3) * (C_f * |coeff|⁻¹ * (route.eta / 4) ^ 3 * Real.exp (-(c_f / eps))) := by
            field_simp [(abs_pos.mpr hc_ne).ne', heta_pos.ne']
      _ ≤ (|coeff| * (4 / route.eta) ^ 3) * data.1 ^ (2 * order + 6) := mul_le_mul_of_nonneg_left hstep hpos_c.le
      _ ≤ P.scaleV d eps * (tau s₀) ^ 2 := hscale_lb
  refine ⟨C_fin, hC_fin_pos, ?_⟩
  filter_upwards [hred_flat, hJ0_flat, hBa_ev, hexp_abs C_f1 c_f1 hcf1, hexp_abs C_f2 c_f2 hcf2,
    built.scale.positive, hd_le1, hd_depth_le1, hd2_le_η₀, hs_gt4, hs_lt_η₀, ha_cap,
    built.near_strips shape control units]
    with data hrf hJf hBa hAbs1 hAbs2 hd hd1 hdd1 hd2_η hs4 hs_η ha_c hstrips
  let delta := data.1; let s₀ := data.2; let d := delta ^ 2 * s₀; let eps := delta ^ 3
  let a₀ := biasAt laps delta s₀; let cap := route.eta / delta ^ 2; let cap₀ := η₀ / delta ^ 2
  have hs0 : 0 < s₀ := by linarith only [hs4]
  have hdp : 0 < d := by positivity
  have heps : 0 < eps := pow_pos hd 3
  have heps_le_d : eps ≤ d := by
    have : delta ^ 3 ≤ delta ^ 2 := by nlinarith only [sq_nonneg delta, hd1]
    nlinarith only [this, hs4, sq_nonneg delta]
  have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
  have hcap₀_le : cap₀ ≤ cap := div_le_div_of_nonneg_right (by linarith only [hη₀_half, heta_pos]) (sq_nonneg delta)
  have hbox_a0 : FoldBox fast slow fold delta a₀ cap := hstrips.self_of_nhds.box
  have hbox₀ : FoldBox fast slow fold delta a₀ cap₀ := hbox_a0.of_le hcap₀_pos.le hcap₀_le
  have hnarrow_rx_lt := s.cutEta_wall_lt sb fac hη₀_cut hd hd2_η
  have hnarrow_sz : delta * wall cap ≤ size := by
    apply le_of_sq_le_sq _ hsz_pos.le
    rw [mul_pow, wall_sq (div_nonneg heta_pos.le (sq_nonneg delta))]
    have : delta ^ 2 * (9 * (1 + route.eta / delta ^ 2)) = 9 * (delta ^ 2 + route.eta) := by
      calc delta ^ 2 * (9 * (1 + route.eta / delta ^ 2))
          = 9 * (delta ^ 2 * 1 + delta ^ 2 * (route.eta / delta ^ 2)) := by ring
        _ = 9 * (delta ^ 2 + route.eta) := by rw [mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    rw [this]; unfold size; rw [mul_pow, Real.sq_sqrt heta_pos.le]; linarith only [hd2_η, hη₀_half, heta_pos]
  have hdp_min : delta ^ 2 * cap₀ ≤ min fac.dB s.dMax := by
    rw [mul_div_cancel₀ η₀ (pow_ne_zero 2 hd.ne')]
    exact le_min (by linarith only [hη₀_dB, fac.dB_pos]) (by linarith only [hη₀_dMax, s.dMax_pos])
  have hvb₀ := VariationBounds.of_bend shape control hbox_a0 hcap₀_pos.le hcap₀_le hlow_pos hhigh_pos hbend hd
    ((mul_le_mul_of_nonneg_left (wall_mono hcap₀_le) hd.le).trans hnarrow_sz)
    (by linarith only [hs4]) (by linarith only [hs_η, hs4])
  have hp := hprec delta a₀ cap₀ s₀ hd hd1 ha_c
    (le_min (hnarrow_rx_lt.le.trans (min_le_left _ _))
      (hnarrow_rx_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
    hdp_min ⟨hs4, hs_η⟩ hbox₀ hvb₀
  have hsq_d : delta * √s₀ = √d := by
    dsimp only [d]; rw [Real.sqrt_mul (sq_nonneg delta), Real.sqrt_sq hd.le]
  have herr_nn : 0 ≤ √d * tau s₀ + (tau s₀) ^ 2 := by unfold tau; positivity
  have htau2_le : (tau s₀) ^ 2 ≤ √d * tau s₀ + (tau s₀) ^ 2 := by
    have : 0 ≤ √d * tau s₀ := mul_nonneg (Real.sqrt_nonneg _) (by unfold tau; positivity)
    linarith only [this]
  have hpref_le : (if 2 ≤ order then d ^ order + eps * d ^ P.mBeta + if s.A_coeff 1 = 0 then 0 else eps * |a₀|
      else d ^ order + eps) ≤ K_V * P.scaleV d eps := by
    have hd_s := P.d_pow_le_scaleV hc_ne hdp.le heps.le
    have hV_nn := P.scaleV_nonneg hdp.le heps.le
    have hB_nn : 0 ≤ max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) := by positivity
    by_cases hord : 2 ≤ order
    · rw [ite_eq_left hord]
      have hb_s := P.beta_term_le_scaleV hc_ne hdp.le hdd1 heps.le heps_le_d
      by_cases hA1 : s.A_coeff 1 = 0
      · rw [ite_eq_left hA1, add_zero]
        dsimp only [K_V]
        calc d ^ order + eps * d ^ P.mBeta
            ≤ |coeff|⁻¹ * P.scaleV d eps + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * P.scaleV d eps := add_le_add hd_s hb_s
          _ ≤ (|coeff|⁻¹ + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) + B_a) * P.scaleV d eps := by
              nlinarith only [hBa_pos, hV_nn]
      · rw [ite_eq_right hA1]
        have ha_s := hBa hord hA1
        dsimp only [K_V]
        calc d ^ order + eps * d ^ P.mBeta + eps * |a₀|
            ≤ |coeff|⁻¹ * P.scaleV d eps + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) * P.scaleV d eps +
                B_a * P.scaleV d eps := add_le_add (add_le_add hd_s hb_s) ha_s
          _ = (|coeff|⁻¹ + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) + B_a) * P.scaleV d eps := by ring
    · rw [ite_eq_right hord]
      have he_s := P.eps_le_scaleV_of_le_one hc_ne (by omega) hdp.le hdd1 heps.le heps_le_d
      dsimp only [K_V]
      calc d ^ order + eps
          ≤ |coeff|⁻¹ * P.scaleV d eps + |coeff|⁻¹ * P.scaleV d eps := add_le_add hd_s he_s
        _ ≤ (|coeff|⁻¹ + max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) + B_a) * P.scaleV d eps := by
            have h1 : |coeff|⁻¹ ≤ max (|coeff|⁻¹) (|P.betaCoeff|⁻¹) := le_max_left _ _
            nlinarith only [h1, hBa_pos, hV_nn]
  dsimp only
  intro k hk
  have hfroz_bd : |logOp^[k] (fun t => Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀| ≤
      (C_p * K_V + 1) * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by
    have hsplit : (fun t => Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) a₀ eps) =
        fun t => (Route.reducedAvg s route laps delta t - Route.frozenSplitAvg s cap₀ delta a₀ t) +
          (Route.frozenSplitAvg s cap₀ delta a₀ t - s.J0_fn (delta ^ 2 * t) a₀ eps) := by funext t; ring
    rw [hsplit, logOp_iter_add_cd (hrf.1.sub hrf.2.1) (hp.1.sub hJf.2.1) hk]
    have h2_bd : |logOp^[k] (fun t => Route.frozenSplitAvg s cap₀ delta a₀ t - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀| ≤
        C_p * K_V * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by
      have h := hp.2 k hk
      rw [hsq_d] at h
      calc |logOp^[k] (fun t => Route.frozenSplitAvg s cap₀ delta a₀ t - s.J0_fn (delta ^ 2 * t) a₀ eps) s₀|
          ≤ C_p * (if 2 ≤ order then d ^ order + eps * d ^ P.mBeta + if s.A_coeff 1 = 0 then 0 else eps * |a₀|
              else d ^ order + eps) * (√d * tau s₀ + (tau s₀) ^ 2) := by
            by_cases hord : 2 ≤ order
            · simpa only [ite_eq_left hord] using h
            · simpa only [ite_eq_right hord] using h
        _ ≤ C_p * (K_V * P.scaleV d eps) * (√d * tau s₀ + (tau s₀) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref_le (by linarith only [hCp_ge1])) herr_nn
        _ = C_p * K_V * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by ring
    have h1_bd : |logOp^[k] (fun t => Route.reducedAvg s route laps delta t - Route.frozenSplitAvg s cap₀ delta a₀ t) s₀| ≤
        P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) :=
      (hrf.2.2 k hk).trans (hAbs1.trans (mul_le_mul_of_nonneg_left htau2_le (P.scaleV_nonneg hdp.le heps.le)))
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) +
            C_p * K_V * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := add_le_add h1_bd h2_bd
      _ = (C_p * K_V + 1) * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by ring
  refine ⟨hfroz_bd.trans (by
      have hnn : 0 ≤ P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := mul_nonneg (P.scaleV_nonneg hdp.le heps.le) herr_nn
      dsimp only [C_fin]; nlinarith only [hnn]), ?_⟩
  have hsplit2 : (fun t => Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps) =
      fun t => (Route.reducedAvg s route laps delta t - s.J0_fn (delta ^ 2 * t) a₀ eps) -
        (s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps - s.J0_fn (delta ^ 2 * t) a₀ eps) := by funext t; ring
  rw [hsplit2, logOp_iter_sub_cd (hrf.1.sub hJf.2.1) (hJf.1.sub hJf.2.1) hk]
  have h3_bd : |logOp^[k] (fun t => s.J0_fn (delta ^ 2 * t) (biasAt laps delta t) eps -
      s.J0_fn (delta ^ 2 * t) a₀ eps) s₀| ≤ P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) :=
    (hJf.2.2 k hk).trans (hAbs2.trans (mul_le_mul_of_nonneg_left htau2_le (P.scaleV_nonneg hdp.le heps.le)))
  calc _ ≤ _ := abs_sub _ _
    _ ≤ (C_p * K_V + 1) * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) +
          P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := add_le_add hfroz_bd h3_bd
    _ = C_fin * P.scaleV d eps * (√d * tau s₀ + (tau s₀) ^ 2) := by dsimp only [C_fin]; ring

/-- Proposition 15 combined (`(5.11)+(5.12)`): precision relative to `J_0`, leading expansion of `J_0`,
and the resulting `o(V)` asymptotic for `reducedAvg - polyPi` through 2 `logOp` derivatives. -/
theorem Assembled.average_leading_higher
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms) :
    let P := s.periodPoly terms
    let a := fun data : Plane => biasAt laps data.1 data.2
    (∃ C > 0, ∀ᶠ data in escaping,
      let d := data.1 ^ 2 * data.2
      let eps := data.1 ^ 3
      ∀ k ≤ 2,
        |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t - s.J0_fn (data.1 ^ 2 * t) (a data) eps) data.2| ≤
          C * P.scaleV d eps * (√d * tau data.2 + (tau data.2) ^ 2) ∧
        |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t - s.J0_fn (data.1 ^ 2 * t) (biasAt laps data.1 t) eps) data.2| ≤
          C * P.scaleV d eps * (√d * tau data.2 + (tau data.2) ^ 2)) ∧
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun t => s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) ∧
    Tendsto (fun data : Plane =>
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
          P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
  intro P a
  have hprec := Assembled.precision_higher built inputs s sb series fac
  have hlead := J0_leading_higher built inputs s terms series fac
  refine ⟨hprec, hlead.1, ?_⟩
  obtain ⟨C_p, hCp, hp_ev⟩ := hprec
  obtain ⟨_, _, _, _, _, _, _, hrf_ev⟩ := Assembled.reducedAvg_sub_frozenSplitAvg_flat built inputs.shape inputs.bias inputs.units s sb fac
  obtain ⟨_, _, _, _, hJf_ev⟩ := J0_freeze_flat_pv built inputs.shape inputs.bias inputs.units s fac
  have hd_tend : Tendsto (fun data : Plane => data.1 ^ 2 * data.2) escaping (𝓝 0) :=
    ((tendsto_comap.mono_left (inf_le_right.trans inf_le_right) :
      Tendsto depthAt escaping (𝓝[>] 0))).mono_right nhdsWithin_le_nhds
  have htau_tend : Tendsto (fun data : Plane => tau data.2) escaping (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (built.scale.recedes.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp built.scale.recedes))).congr
      fun data => by unfold tau; simp [one_div]
  have herr_tend : Tendsto (fun data : Plane =>
      C_p * (√(data.1 ^ 2 * data.2) * tau data.2 + (tau data.2) ^ 2)) escaping (𝓝 0) := by
    have h := (((Real.continuous_sqrt.tendsto 0).comp hd_tend).mul htau_tend |>.add (htau_tend.pow 2)).const_mul C_p
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] using h
  have hsum0 : Tendsto (fun data : Plane =>
      C_p * (√(data.1 ^ 2 * data.2) * tau data.2 + (tau data.2) ^ 2) +
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun t => s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3) -
          P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
      escaping (𝓝 0) := by
    simpa only [add_zero] using herr_tend.add hlead.1
  have hc_ne : coeff ≠ 0 := inputs.positive.ne'
  refine squeeze_zero' ?_ ?_ hsum0
  · filter_upwards [built.scale.positive, built.scale.recedes.eventually_gt_atTop 0] with data hd hs
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by omega : 0 < 3))
      (div_nonneg (abs_nonneg _) (P.scaleV_pos hc_ne (by positivity) (by positivity)).le)
  · filter_upwards [hp_ev, hrf_ev, hJf_ev, built.scale.positive, built.scale.recedes.eventually_gt_atTop 0]
      with data hp hrf hJf hd hs
    have hV_pos : 0 < P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) := P.scaleV_pos hc_ne (by positivity) (by positivity)
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk2 : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
    have hP_cd : ContDiffAt ℝ 2 (fun t => P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2 :=
      ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow order)).add
        (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow P.mBeta))).add contDiffAt_const
    have hsplit : (fun t => Route.reducedAvg s route laps data.1 t - P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) =
        fun t => (Route.reducedAvg s route laps data.1 t - s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3)) +
          (s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3) - P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) := by
      funext t; ring
    rw [hsplit, logOp_iter_add_cd (hrf.1.sub hJf.2.1) (hJf.2.1.sub hP_cd) hk2]
    have htri := div_le_div_of_nonneg_right (abs_add_le
      (logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t - s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3)) data.2)
      (logOp^[k] (fun t => s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3) - P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2))
      hV_pos.le
    rw [add_div] at htri
    refine htri.trans (add_le_add ?_ (Finset.le_sup' (fun k =>
      |logOp^[k] (fun t => s.J0_fn (data.1 ^ 2 * t) (a data) (data.1 ^ 3) -
        P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| / P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) hk))
    rw [div_le_iff₀ hV_pos]
    calc _ ≤ C_p * P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) * (√(data.1 ^ 2 * data.2) * tau data.2 + (tau data.2) ^ 2) :=
          (hp k hk2).1
      _ = C_p * (√(data.1 ^ 2 * data.2) * tau data.2 + (tau data.2) ^ 2) * P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) := by ring

/-- Fixed-interval version of `(5.11)` from Proposition 15: uniform precision on `0 < d ≤ d₀ < η₀ / 4`. -/
theorem precision_fixed_interval
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ η₀ > 0, η₀ ≤ s.cutEta sb fac eta ∧
      ∃ d₀ ∈ Ioo 0 (η₀ / 4), d₀ < eta / 4 ∧
      ∃ a_cap > 0, ∃ C ≥ 1,
        ∀ delta a s' : ℝ,
          0 < delta → delta ≤ 1 → delta ^ 2 ≤ η₀ → |a| ≤ a_cap →
          4 < s' → delta ^ 2 * s' < η₀ / 4 →
          let cap₀ := η₀ / delta ^ 2
          let d := delta ^ 2 * s'
          let eps := delta ^ 3
          let m := (s.periodPoly terms).mBeta
          let err := √d * tau s' + (tau s') ^ 2
          ContDiffAt ℝ 2 (Route.frozenSplitAvg s cap₀ delta a) s' ∧
          ∀ k ≤ 2,
            |logOp^[k] (fun t => Route.frozenSplitAvg s cap₀ delta a t - s.J0_fn (delta ^ 2 * t) a eps) s'| ≤
              if 2 ≤ order then
                C * (d ^ order + eps * d ^ m + if s.A_coeff 1 = 0 then 0 else eps * |a|) * err
              else C * (d ^ order + eps) * err := by
  obtain ⟨margin_fb, hmargin_fb, hfb⟩ := fold_boxes_scaled shape control units
  have hneg_fold : 0 < -fold := neg_pos.mpr shape.negative
  let η₀ : ℝ := min (min (s.cutEta sb fac eta) margin_fb) ((-fold / 6) ^ 2)
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (s.cutEta_pos sb fac heta) hmargin_fb) (by positivity)
  have hη₀_cut : η₀ ≤ s.cutEta sb fac eta := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀_fb : η₀ ≤ margin_fb := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀_fold : η₀ ≤ (-fold / 6) ^ 2 := min_le_right _ _
  have hη₀_half : η₀ ≤ eta / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hη₀_dMax : η₀ ≤ s.dMax / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hη₀_dB : η₀ ≤ fac.dB / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  let size : ℝ := 5 * √η₀
  have hsz_pos : 0 < size := by unfold size; positivity
  have hsz_lt : size < -fold := by
    have hsq : √η₀ ≤ -fold / 6 := by
      calc √η₀ ≤ √((-fold / 6) ^ 2) := Real.sqrt_le_sqrt hη₀_fold
        _ = -fold / 6 := Real.sqrt_sq (by linarith only [hneg_fold])
    unfold size; linarith only [hsq, hneg_fold]
  obtain ⟨low, hlow_pos, high, hhigh_pos, hbend⟩ := bend_bounds shape ⟨hsz_pos, hsz_lt⟩
  let small : ℝ := low / 32
  let large : ℝ := 6 * high
  have hsmall_pos : 0 < small := by unfold small; positivity
  obtain ⟨C_p, hCp_ge1, hprec⟩ :=
    frozenSplitAvg_precision_pointwise s sb fac shape control units hsmall_pos sb.sp_lb
  let d₀ : ℝ := η₀ / 5
  let a_cap : ℝ := min (min sb.a_0 fac.aB) (1 / 4)
  refine ⟨η₀, hη₀_pos, hη₀_cut, d₀, ⟨by unfold d₀; positivity, by unfold d₀; linarith only [hη₀_pos]⟩,
    by unfold d₀; linarith only [hη₀_half, heta], a_cap,
    lt_min (lt_min sb.a_0_pos fac.aB_pos) (by norm_num), C_p, hCp_ge1, ?_⟩
  intro delta a s' hd hd1 hd_sq ha hs4 hs_d
  let cap₀ := η₀ / delta ^ 2
  have hcap₀_pos : 0 < cap₀ := div_pos hη₀_pos (sq_pos_of_pos hd)
  have hbox₀ : FoldBox fast slow fold delta a cap₀ :=
    hfb η₀ ⟨hη₀_pos, hη₀_fb⟩ delta a hd hd_sq (ha.trans (min_le_right _ _))
  have hnarrow_sz : delta * wall cap₀ ≤ size := by
    apply le_of_sq_le_sq _ hsz_pos.le
    rw [mul_pow, wall_sq hcap₀_pos.le]
    have hmul : delta ^ 2 * (9 * (1 + η₀ / delta ^ 2)) = 9 * (delta ^ 2 + η₀) := by
      calc delta ^ 2 * (9 * (1 + η₀ / delta ^ 2))
          = 9 * (delta ^ 2 * 1 + delta ^ 2 * (η₀ / delta ^ 2)) := by ring
        _ = 9 * (delta ^ 2 + η₀) := by rw [mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    rw [hmul]; unfold size; rw [mul_pow, Real.sq_sqrt hη₀_pos.le]; linarith only [hd_sq, hη₀_pos]
  have hs_cap₀ : s' ∈ Ioo 4 (cap₀ / 4) :=
    ⟨hs4, by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (sq_pos_of_pos hd)]; linarith only [hs_d]⟩
  have hvb₀ := VariationBounds.of_bend shape control hbox₀ hcap₀_pos.le le_rfl hlow_pos hhigh_pos hbend hd
    hnarrow_sz (by linarith only [hs4]) (by linarith only [hs_cap₀.2, hs4])
  have hnarrow_rx := (s.cutEta_wall_lt sb fac hη₀_cut hd hd_sq).le
  have hdp_min : delta ^ 2 * cap₀ ≤ min fac.dB s.dMax := by
    rw [mul_div_cancel₀ η₀ (pow_ne_zero 2 hd.ne')]
    exact le_min (by linarith only [hη₀_dB, fac.dB_pos]) (by linarith only [hη₀_dMax, s.dMax_pos])
  have hp := hprec delta a cap₀ s' hd hd1 ha
    (le_min (hnarrow_rx.trans (min_le_left _ _))
      (hnarrow_rx.trans ((min_le_right _ _).trans (min_le_right _ _))))
    hdp_min hs_cap₀ hbox₀ hvb₀
  have hsq_d : delta * √s' = √(delta ^ 2 * s') := by
    rw [Real.sqrt_mul (sq_nonneg delta), Real.sqrt_sq hd.le]
  refine ⟨hp.1, fun k hk => ?_⟩
  have h := hp.2 k hk
  rwa [hsq_d] at h

/-- Fixed-depth limit from Proposition 15: if `d = delta^2 * base → d₁ ∈ (0, d₀]`, `delta → 0⁺`, `bias → 0`,
then `frozenSplitAvg → C(d₁)`. -/
theorem average_fixed_depth_limit
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (fac : s.FactorData terms)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ η₀ > 0, η₀ ≤ s.cutEta sb fac eta ∧
      ∃ d₀ ∈ Ioo 0 (η₀ / 4), d₀ < eta / 4 ∧
      ∀ {ι : Type*} {along : Filter ι} {deltas biases bases : ι → ℝ} {d₁ : ℝ},
        d₁ ∈ Ioc 0 d₀ →
        Tendsto deltas along (𝓝[>] 0) →
        Tendsto biases along (𝓝 0) →
        Tendsto (fun i => (deltas i) ^ 2 * bases i) along (𝓝 d₁) →
        Tendsto (fun i => Route.frozenSplitAvg s (η₀ / (deltas i) ^ 2) (deltas i) (biases i) (bases i))
          along (𝓝 (s.C0 d₁)) := by
  obtain ⟨η₀, hη₀_pos, hη₀_cut, d₀, hd₀_mem, hd₀_eta, a_cap, ha_cap_pos, C, hC_ge1, hfix⟩ :=
    precision_fixed_interval shape control units s sb fac heta
  have hη₀_dDrop : η₀ ≤ s.dDrop / 2 :=
    hη₀_cut.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  refine ⟨η₀, hη₀_pos, hη₀_cut, d₀, hd₀_mem, hd₀_eta, ?_⟩
  intro ι along deltas biases bases d₁ hd₁ hdt hbt hdpt
  have hd_tend : Tendsto deltas along (𝓝 0) := hdt.mono_right nhdsWithin_le_nhds
  have hbase_top : Tendsto bases along atTop := by
    have h1 : Tendsto (fun i => ((deltas i) ^ 2 * bases i) / (deltas i) ^ 2) along atTop :=
      Filter.Tendsto.pos_mul_atTop hd₁.1 hdpt
        (tendsto_inv_nhdsGT_zero.comp (by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hd_tend.pow 2) ?_
          exact (hdt.eventually self_mem_nhdsWithin).mono fun _ h => sq_pos_of_pos h))
    refine h1.congr' ?_
    filter_upwards [hdt.eventually self_mem_nhdsWithin] with i hi
    exact mul_div_cancel_left₀ (bases i) (pow_ne_zero 2 hi.ne')
  have htau_0 : Tendsto (fun i => tau (bases i)) along (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (hbase_top.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hbase_top))).congr
      fun i => by unfold tau; simp [one_div]
  have hdiff_0 : Tendsto (fun i =>
      Route.frozenSplitAvg s (η₀ / (deltas i) ^ 2) (deltas i) (biases i) (bases i) -
      s.J0_fn ((deltas i) ^ 2 * bases i) (biases i) ((deltas i) ^ 3)) along (𝓝 0) := by
    let errFn : ι → ℝ := fun i =>
      let d := (deltas i) ^ 2 * bases i
      let eps := (deltas i) ^ 3
      let m := (s.periodPoly terms).mBeta
      (if 2 ≤ order then C * (d ^ order + eps * d ^ m + if s.A_coeff 1 = 0 then 0 else eps * |biases i|)
       else C * (d ^ order + eps)) * (√d * tau (bases i) + (tau (bases i)) ^ 2)
    have herr_0 : Tendsto errFn along (𝓝 0) := by
      have hfac_t : Tendsto (fun i =>
          if 2 ≤ order then C * (((deltas i) ^ 2 * bases i) ^ order + (deltas i) ^ 3 * ((deltas i) ^ 2 * bases i) ^ (s.periodPoly terms).mBeta +
            if s.A_coeff 1 = 0 then 0 else (deltas i) ^ 3 * |biases i|)
          else C * (((deltas i) ^ 2 * bases i) ^ order + (deltas i) ^ 3)) along
          (𝓝 (C * d₁ ^ order)) := by
        by_cases hord : 2 ≤ order
        · simp only [ite_eq_left hord]
          by_cases hA1 : s.A_coeff 1 = 0
          · simp only [ite_eq_left hA1, add_zero]
            have h := ((hdpt.pow order).add ((hd_tend.pow 3).mul (hdpt.pow (s.periodPoly terms).mBeta))).const_mul C
            simpa only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] using h
          · simp only [ite_eq_right hA1]
            have h := (((hdpt.pow order).add ((hd_tend.pow 3).mul (hdpt.pow (s.periodPoly terms).mBeta))).add
              ((hd_tend.pow 3).mul hbt.abs)).const_mul C
            simpa only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] using h
        · simp only [ite_eq_right hord]
          have h := ((hdpt.pow order).add (hd_tend.pow 3)).const_mul C
          simpa only [zero_pow (by decide : 3 ≠ 0), add_zero] using h
      have htau_p : Tendsto (fun i => √((deltas i) ^ 2 * bases i) * tau (bases i) + (tau (bases i)) ^ 2) along (𝓝 0) := by
        have h := (((Real.continuous_sqrt.tendsto d₁).comp hdpt).mul htau_0).add (htau_0.pow 2)
        simpa only [Function.comp_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h
      simpa only [mul_zero] using hfac_t.mul htau_p
    refine squeeze_zero_norm' ?_ herr_0
    have hd2_le_η₀ : ∀ᶠ i in along, (deltas i) ^ 2 ≤ η₀ :=
      (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hd_tend.pow 2 :
        Tendsto (fun i => (deltas i) ^ 2) along (𝓝 0)).eventually (Iic_mem_nhds hη₀_pos)
    filter_upwards [hdt.eventually self_mem_nhdsWithin, hd_tend.eventually (Iic_mem_nhds zero_lt_one),
      hd2_le_η₀,
      hbt.abs.eventually (by rw [abs_zero]; exact Iic_mem_nhds ha_cap_pos),
      hbase_top.eventually_gt_atTop 4,
      hdpt.eventually (Iio_mem_nhds (hd₁.2.trans_lt hd₀_mem.2))]
      with i hd hd1 hd2 ha hs4 hsd
    have h := (hfix (deltas i) (biases i) (bases i) hd hd1 hd2 ha hs4 hsd).2 0 (by omega)
    rw [Real.norm_eq_abs]; simp only [logOp_zero] at h
    dsimp only [errFn]
    by_cases hord : 2 ≤ order
    · simpa only [ite_eq_left hord] using h
    · simpa only [ite_eq_right hord] using h
  -- Continuity of `J0_fn` gives `J0_fn (d, a, eps) → J0_fn (d₁, 0, 0) = C0 d₁`
  have hJ0_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => s.J0_fn p.1.1 p.1.2 p.2) := by
    have hfam : ContDiff ℝ 1 (fun pv : (ℝ × ℝ) × ℝ =>
        (pv.1.2 * s.E1 (pv.1.1 * pv.2 ^ 2) + s.E2 (pv.1.1 * pv.2 ^ 2)) *
          s.E_a_derivD (pv.1.1 * pv.2 ^ 2) pv.1.1 pv.1.2) :=
      (((contDiff_fst.snd.mul ((s.E1_cd.of_le (Nat.cast_le.mpr (by omega : 1 ≤ 2 * order + 12))).comp
          (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).add
        ((s.E2_cd.of_le (Nat.cast_le.mpr (by omega : 1 ≤ 2 * order + 12))).comp
          (contDiff_fst.fst.mul (contDiff_snd.pow 2)))).mul
        ((s.E_a_derivD_cd.of_le (Nat.cast_le.mpr (by omega : 1 ≤ 2 * order + 10))).comp
          (((contDiff_fst.fst.mul (contDiff_snd.pow 2)).prodMk contDiff_fst.fst).prodMk contDiff_fst.snd)))
    exact ((s.C_a_cd.continuous).comp continuous_fst).add
      ((continuous_snd.div_const 2).mul (hfam.parametric_intervalIntegral.continuous.comp continuous_fst))
  have hJ0_lim : Tendsto (fun i => s.J0_fn ((deltas i) ^ 2 * bases i) (biases i) ((deltas i) ^ 3))
      along (𝓝 (s.C0 d₁)) := by
    have hlim := (hJ0_cont.tendsto ((d₁, 0), 0)).comp
      ((hdpt.prodMk_nhds hbt).prodMk_nhds (by simpa only [zero_pow (by decide : 3 ≠ 0)] using hd_tend.pow 3))
    have hval : s.J0_fn d₁ 0 0 = s.C0 d₁ := by
      unfold FoldSplit.J0_fn
      simp only [zero_div, zero_mul, add_zero]
      exact s.C_a_zero d₁ (by rw [abs_of_pos hd₁.1]; linarith only [hd₁.2, hd₀_mem.2, hη₀_dDrop, s.dMax_pos.trans_le s.dMax_le_dDrop])
    rwa [hval] at hlim
  have hsum := hdiff_0.add hJ0_lim
  rw [zero_add] at hsum
  exact hsum.congr fun i => sub_add_cancel _ _

end Section5

end LongestPeriod.Passage

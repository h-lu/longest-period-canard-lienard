module

public import Canard.PeriodNewton
public import Canard.AllCritical
public import Canard.UniqueCritical

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ContDiff
open LongestPeriod.Higher

namespace LongestPeriod

/-! ### Part 1: Local maxima, coordinate invariance, and 1D window root-counting lemmas -/

/-- A periodic orbit pair `(bias, orbit)` of duration `duration` is a local period maximum
if on some regular continuation curve `curve` the period attains a local maximum at `base`. -/
def LocalMaxPair (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) : Prop :=
  ∃ curve, RegularAt fast slow eps bias orbit duration curve ∧ IsLocalMax curve.periods curve.base

theorem LocalMaxPair.critical {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {orbit : Set Plane}
    (h : LocalMaxPair fast slow eps bias orbit duration) :
    Critical fast slow eps bias orbit duration := by
  obtain ⟨curve, arc, hmax⟩ := h
  exact ⟨curve, arc, hmax.deriv_eq_zero⟩

theorem PeriodChange.localMax_iff {period coord curve : ℝ → ℝ} {point : ℝ}
    (change : PeriodChange period coord curve point) :
    IsLocalMax curve point ↔ IsLocalMax period (coord point) := by
  have hc_sm := change.regular.self_of_nhds
  have hd_ne : deriv coord point ≠ 0 := change.nonzero
  have h1 : ContDiffAt ℝ 1 (deriv coord) point :=
    contDiffAt_deriv_nat (n := 1) (hc_sm.of_le (by simp))
  have hcont_d : ContinuousAt (deriv coord) point := h1.continuousAt
  have hdiff_c : ∀ᶠ x in 𝓝 point, DifferentiableAt ℝ coord x :=
    change.regular.mono fun _ hx => hx.differentiableAt (by simp)
  constructor
  · intro hmax
    have hsign_ev : ∀ᶠ x in 𝓝 point, (0 < deriv coord point → 0 < deriv coord x) ∧
        (deriv coord point < 0 → deriv coord x < 0) := by
      rcases lt_or_gt_of_ne hd_ne with hdn | hdp
      · exact (hcont_d.tendsto.eventually (Iio_mem_nhds hdn)).mono fun _ h =>
          ⟨fun hp => by linarith, fun _ => h⟩
      · exact (hcont_d.tendsto.eventually (Ioi_mem_nhds hdp)).mono fun _ h =>
          ⟨fun _ => h, fun hn => by linarith⟩
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
      (hsign_ev.and (hdiff_c.and (hmax.and change.same)))
    let a := point - r / 2; let b := point + r / 2
    have hmem : ∀ x ∈ Icc a b, dist x point < r := fun x hx => by
      rw [Real.dist_eq, abs_lt]; exact ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
    have hcont : ContinuousOn coord (Icc a b) := fun x hx =>
      (hsub (hmem x hx)).2.1.continuousAt.continuousWithinAt
    have hcov : ∀ y, y ∈ Ioo (min (coord a) (coord b)) (max (coord a) (coord b)) →
        ∃ x ∈ Icc a b, coord x = y := fun y hy => by
      rcases le_or_gt (coord a) (coord b) with hle | hgt
      · rw [min_eq_left hle, max_eq_right hle] at hy
        exact intermediate_value_Icc (by dsimp [a, b]; linarith) hcont ⟨hy.1.le, hy.2.le⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hy
        exact intermediate_value_Icc' (by dsimp [a, b]; linarith) hcont ⟨hy.1.le, hy.2.le⟩
    have hpt_in : coord point ∈ Ioo (min (coord a) (coord b)) (max (coord a) (coord b)) := by
      rcases lt_or_gt_of_ne hd_ne with hdn | hdp
      · have hanti : StrictAntiOn coord (Icc a b) :=
          strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
            (fun x hx => (hsub (hmem x (interior_subset hx))).1.2 hdn)
        have h1 : coord b < coord point :=
          hanti ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ (right_mem_Icc.mpr (by dsimp [a, b]; linarith))
            (by dsimp [b]; linarith)
        have h2 : coord point < coord a :=
          hanti (left_mem_Icc.mpr (by dsimp [a, b]; linarith)) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
            (by dsimp [a]; linarith)
        rw [min_eq_right (h1.trans h2).le, max_eq_left (h1.trans h2).le]; exact ⟨h1, h2⟩
      · have hmono : StrictMonoOn coord (Icc a b) :=
          strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
            (fun x hx => (hsub (hmem x (interior_subset hx))).1.1 hdp)
        have h1 : coord a < coord point :=
          hmono (left_mem_Icc.mpr (by dsimp [a, b]; linarith)) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
            (by dsimp [a]; linarith)
        have h2 : coord point < coord b :=
          hmono ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ (right_mem_Icc.mpr (by dsimp [a, b]; linarith))
            (by dsimp [b]; linarith)
        rw [min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le]; exact ⟨h1, h2⟩
    refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hpt_in) fun y hy => ?_
    obtain ⟨x, hx, hcx⟩ := hcov y hy
    obtain ⟨_, _, hle, hsame⟩ := hsub (hmem x hx)
    have hsame0 : curve point = period (coord point) := change.same.self_of_nhds
    calc period y = period (coord x) := by rw [hcx]
      _ = curve x := hsame.symm
      _ ≤ curve point := hle
      _ = period (coord point) := hsame0
  · intro hmax
    have ht : Tendsto coord (𝓝 point) (𝓝 (coord point)) := hc_sm.continuousAt.tendsto
    filter_upwards [change.same, ht.eventually hmax] with x hsame hle
    calc curve x = period (coord x) := hsame
      _ ≤ period (coord point) := hle
      _ = curve point := change.same.self_of_nhds.symm

theorem SectionChart.localMax_iff {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
    {orbit : Set Plane} {curve : Variation}
    (chart : SectionChart fast slow eps bias orbit duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    LocalMaxPair fast slow eps bias orbit duration ↔ IsLocalMax curve.periods curve.base := by
  constructor
  · rintro ⟨other, arc, hmax⟩
    obtain ⟨coord, center, change, _⟩ := chart.transition shape control arc
    rwa [change.localMax_iff, center] at hmax
  · exact fun hmax => ⟨curve, chart.toRegularAt, hmax⟩

theorem NegativeCurvature.isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hcd : ContDiffAt ℝ 2 f x) (hnc : NegativeCurvature f x) :
    IsLocalMax f x := by
  have hd_neg : deriv (deriv f) x < 0 := hnc.2
  have h1_cd : ContDiffAt ℝ 1 (deriv f) x := by
    have : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) f x := by norm_num; exact hcd
    exact this.derivWithin (by simp)
  have hdd_cont : ContinuousAt (deriv (deriv f)) x :=
    (contDiffAt_deriv_nat (n := 0) h1_cd).continuousAt
  have hdd_neg : ∀ᶠ t in 𝓝 x, deriv (deriv f) t < 0 :=
    hdd_cont.tendsto.eventually (Iio_mem_nhds hd_neg)
  have hdiff_d : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (deriv f) t :=
    (h1_cd.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt one_ne_zero
  have hdiff_f : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hcd.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (hdd_neg.and (hdiff_d.and hdiff_f))
  have hanti_d : StrictAntiOn (deriv f) (Ioo (x - r) (x + r)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1.continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' : t ∈ Ioo (x - r) (x + r) := by rwa [interior_Ioo] at ht
        exact (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)).1)
  have hx_mem : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hle : ∀ t ∈ Ioo (x - r) (x + r), f t ≤ f x := by
    intro t ht
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · have hmono : StrictMonoOn f (Icc t x) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun y hy => (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht.1, hy.1], by linarith [hy.2]⟩)).2.2.continuousAt.continuousWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have := hanti_d ⟨by linarith [ht.1, hy.1], by linarith [hy.2]⟩ hx_mem hy.2
            linarith [hnc.1])
      exact (hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).le
    · exact le_rfl
    · have hanti : StrictAntiOn f (Icc x t) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun y hy => (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [hy.1], by linarith [ht.2, hy.2]⟩)).2.2.continuousAt.continuousWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have := hanti_d hx_mem ⟨by linarith [hy.1], by linarith [ht.2, hy.2]⟩ hy.1
            linarith [hnc.1])
      exact (hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt).le
  exact Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx_mem) hle

theorem PositiveCurvature.not_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hcd : ContDiffAt ℝ 2 f x) (hz : deriv f x = 0) (hdd_pos : 0 < deriv (deriv f) x) :
    ¬ IsLocalMax f x := by
  intro hmax
  have h1_cd : ContDiffAt ℝ 1 (deriv f) x := contDiffAt_deriv_nat (n := 1) (by simpa using hcd)
  have hev := (contDiffAt_deriv_nat (n := 0) h1_cd).continuousAt.tendsto.eventually (Ioi_mem_nhds hdd_pos)
  have hdiff_d := (h1_cd.eventually (by norm_num)).mono fun _ h => h.differentiableAt one_ne_zero
  have hdiff_f := (hcd.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  obtain ⟨r1, hr1, hsub⟩ := Metric.eventually_nhds_iff.mp (hev.and (hdiff_d.and (hdiff_f.and hmax)))
  have hmono_d : StrictMonoOn (deriv f) (Ioo (x - r1) (x + r1)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (hsub (by have ht' := interior_subset ht; simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)).1)
  let t := x + r1 / 2
  have hmono_f : StrictMonoOn f (Icc x t) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w hw => (hsub (by simpa [Real.dist_eq, abs_lt] using ⟨by dsimp [t] at hw; linarith [hw.1], by dsimp [t] at hw; linarith [hw.2]⟩)).2.2.1.continuousAt.continuousWithinAt)
      (fun w hw => by
        rw [interior_Icc] at hw
        have := hmono_d ⟨by linarith, by linarith⟩ ⟨by linarith [hw.1], by dsimp [t] at hw; linarith [hw.2]⟩ hw.1
        linarith)
  have hlt : f x < f t :=
    hmono_f (left_mem_Icc.mpr (by dsimp [t]; linarith)) (right_mem_Icc.mpr (by dsimp [t]; linarith)) (by dsimp [t]; linarith)
  have hle : f t ≤ f x :=
    (hsub (by dsimp [t]; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)).2.2.2
  linarith

/-- Convert `logOp` of order `1` and `2` to ordinary derivatives. -/
theorem logOp_to_deriv1 (f : ℝ → ℝ) (s : ℝ) : logOp f s = s * deriv f s := rfl

theorem logOp_to_deriv2 {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    logOp^[2] f s = s * deriv f s + s ^ 2 * deriv (deriv f) s := by
  have h1 : ContDiffAt ℝ 1 (deriv f) s :=
    contDiffAt_deriv_nat (n := 1) (by simpa using hf)
  have hd : DifferentiableAt ℝ (deriv f) s := h1.differentiableAt one_ne_zero
  have h := (differentiableAt_id.hasDerivAt.mul hd.hasDerivAt).deriv
  have heq : logOp^[2] f s = s * deriv (fun t : ℝ => t * deriv f t) s := rfl
  rw [heq, show (fun t : ℝ => t * deriv f t) = id * deriv f from rfl, h, deriv_id, id_eq]; ring

/-- Simple root window count: on `[a, b]` with `f ∈ C¹`, strict constant sign of `f'`, and
opposite strict endpoint signs, there is a unique zero `u* ∈ (a, b)`, and `f'(u*)` has that sign. -/
theorem simple_window_count {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcd : ∀ u ∈ Icc a b, ContDiffAt ℝ 1 f u)
    (hpos_case : (∀ u ∈ Icc a b, 0 < deriv f u) ∧ f a < 0 ∧ 0 < f b ∨
                 (∀ u ∈ Icc a b, deriv f u < 0) ∧ 0 < f a ∧ f b < 0) :
    ∃! u, u ∈ Icc a b ∧ f u = 0 := by
  have hcont : ContinuousOn f (Icc a b) := fun u hu => (hcd u hu).continuousAt.continuousWithinAt
  rcases hpos_case with ⟨hdp, ha, hb⟩ | ⟨hdn, ha, hb⟩
  · have hmono : StrictMonoOn f (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hcont (fun u hu => hdp u (by rw [interior_Icc] at hu; exact Ioo_subset_Icc_self hu))
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    exact ⟨u, ⟨hu, hz⟩, fun v ⟨hv, hzv⟩ => hmono.injOn hv hu (hzv.trans hz.symm)⟩
  · have hanti : StrictAntiOn f (Icc a b) :=
      strictAntiOn_of_deriv_neg (convex_Icc a b) hcont (fun u hu => hdn u (by rw [interior_Icc] at hu; exact Ioo_subset_Icc_self hu))
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
    exact ⟨u, ⟨hu, hz⟩, fun v ⟨hv, hzv⟩ => hanti.injOn hv hu (hzv.trans hz.symm)⟩

/-- Double root window count with negative endpoint signs `f a < 0 ∧ f b < 0` and `f'' < 0`
on `[a, b]`: exact trichotomy (0 roots, 1 double root with `f' = 0` and `f ≤ 0`, or 2 simple
roots `u₁ < u₂` with `f'(u₁) > 0 > f'(u₂)`). -/
theorem double_window_count_neg_ends {f : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hcd : ∀ u ∈ Icc a b, ContDiffAt ℝ 2 f u)
    (hdd_neg : ∀ u ∈ Icc a b, deriv (deriv f) u < 0)
    (ha_neg : f a < 0) (hb_neg : f b < 0) :
    (∀ u ∈ Icc a b, f u ≠ 0) ∨
    (∃ u0 ∈ Ioo a b, f u0 = 0 ∧ deriv f u0 = 0 ∧
      (∀ u ∈ Icc a b, f u = 0 ↔ u = u0) ∧ ∀ u ∈ Icc a b, f u ≤ 0) ∨
    (∃ u1 ∈ Ioo a b, ∃ u2 ∈ Ioo a b, u1 < u2 ∧
      f u1 = 0 ∧ f u2 = 0 ∧
      (∀ u ∈ Icc a b, f u = 0 ↔ u = u1 ∨ u = u2) ∧
      0 < deriv f u1 ∧ deriv f u2 < 0) := by
  have h1_cd : ∀ u ∈ Icc a b, ContDiffAt ℝ 1 (deriv f) u := fun u hu =>
    contDiffAt_deriv_nat (n := 1) (by simpa using hcd u hu)
  have hcont_f : ContinuousOn f (Icc a b) := fun u hu => (hcd u hu).continuousAt.continuousWithinAt
  have hcont_d : ContinuousOn (deriv f) (Icc a b) := fun u hu => (h1_cd u hu).continuousAt.continuousWithinAt
  have hanti_d : StrictAntiOn (deriv f) (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hcont_d
      (fun u hu => hdd_neg u (by rw [interior_Icc] at hu; exact Ioo_subset_Icc_self hu))
  have hno_three : ∀ x y z, x ∈ Icc a b → y ∈ Icc a b → z ∈ Icc a b →
      x < y → y < z → f x = 0 → f y = 0 → f z = 0 → False := by
    intro x y z hx hy hz hxy hyz hfx hfy hfz
    obtain ⟨c1, hc1, hdc1⟩ := exists_deriv_eq_zero hxy (hcont_f.mono (Icc_subset_Icc hx.1 hy.2)) (hfx.trans hfy.symm)
    obtain ⟨c2, hc2, hdc2⟩ := exists_deriv_eq_zero hyz (hcont_f.mono (Icc_subset_Icc hy.1 hz.2)) (hfy.trans hfz.symm)
    have h1 := hanti_d ⟨hx.1.trans hc1.1.le, hc1.2.le.trans hy.2⟩ ⟨hy.1.trans hc2.1.le, hc2.2.le.trans hz.2⟩
      (hc1.2.trans hc2.1)
    linarith
  by_cases hany : ∃ u ∈ Icc a b, f u = 0
  · obtain ⟨u, hu, hfu⟩ := hany
    have hu_ioo : u ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hu.1 (fun h => by rw [← h] at hfu; linarith),
       lt_of_le_of_ne hu.2 (fun h => by rw [h] at hfu; linarith)⟩
    rcases lt_trichotomy (deriv f u) 0 with hdn | hdz | hdp
    · -- `f'(u) < 0`: `f` goes positive just left of `u`, and `f(a) < 0`, so IVT gives `u1 ∈ (a, u)`.
      have hpos_left : ∃ w ∈ Ioo a u, 0 < f w := by
        have hhd := (hcd u hu).differentiableAt (by norm_num) |>.hasDerivAt
        have hlim := hhd.tendsto_slope_zero_left
        have hev := hlim.eventually (Iio_mem_nhds hdn)
        have hmem : Ioo (a - u) 0 ∈ 𝓝[<] 0 := Ioo_mem_nhdsLT (by linarith [hu_ioo.1])
        obtain ⟨t, ht_neg, ht_ioo⟩ := (hev.and hmem).exists
        refine ⟨u + t, ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩, ?_⟩
        simp only [smul_eq_mul, hfu, sub_zero] at ht_neg
        have : 0 < t⁻¹ * f (u + t) → False := fun h => by linarith
        by_contra hle; push Not at hle
        have hnn : 0 ≤ t⁻¹ * f (u + t) := mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_ioo.2.le) hle
        linarith
      obtain ⟨w, hw, hfw⟩ := hpos_left
      obtain ⟨u1, hu1, hfu1⟩ := intermediate_value_Icc hw.1.le (hcont_f.mono (Icc_subset_Icc le_rfl (hw.2.le.trans hu.2)))
        ⟨ha_neg.le, hfw.le⟩
      have hu1_ioo : u1 ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hu1.1 (fun h => by rw [← h] at hfu1; linarith),
         lt_of_le_of_lt hu1.2 (hw.2.trans hu_ioo.2)⟩
      have hu1_lt : u1 < u := lt_of_le_of_lt hu1.2 hw.2
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hu1_lt (hcont_f.mono (Icc_subset_Icc hu1.1 hu.2)) (hfu1.trans hfu.symm)
      have hcm : c ∈ Icc a b := ⟨hu1.1.trans hc.1.le, hc.2.le.trans hu.2⟩
      right; right
      refine ⟨u1, hu1_ioo, u, hu_ioo, hu1_lt, hfu1, hfu, fun z hz => ?_,
        by linarith [hanti_d (Ioo_subset_Icc_self hu1_ioo) hcm hc.1], hdn⟩
      constructor
      · intro hfz; by_contra hnor; push Not at hnor
        rcases lt_or_gt_of_ne hnor.1 with h1 | h1
        · exact hno_three z u1 u hz (Ioo_subset_Icc_self hu1_ioo) hu h1 hu1_lt hfz hfu1 hfu
        · rcases lt_or_gt_of_ne hnor.2 with h2 | h2
          · exact hno_three u1 z u (Ioo_subset_Icc_self hu1_ioo) hz hu h1 h2 hfu1 hfz hfu
          · exact hno_three u1 u z (Ioo_subset_Icc_self hu1_ioo) hu hz hu1_lt h2 hfu1 hfu hfz
      · rintro (rfl | rfl) <;> assumption
    · right; left
      have huniq : ∀ v ∈ Icc a b, f v = 0 ↔ v = u := by
        intro v hv; constructor
        · intro hfv; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt (hcont_f.mono (Icc_subset_Icc hv.1 hu.2)) (hfv.trans hfu.symm)
            linarith [hanti_d ⟨hv.1.trans hc.1.le, hc.2.le.trans hu.2⟩ hu hc.2]
          · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hgt (hcont_f.mono (Icc_subset_Icc hu.1 hv.2)) (hfu.trans hfv.symm)
            linarith [hanti_d hu ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩ hc.1]
        · rintro rfl; exact hfu
      have hle0 : ∀ v ∈ Icc a b, f v ≤ 0 := by
        intro v hv
        rcases lt_trichotomy v u with hlt | rfl | hgt
        · have hmono : StrictMonoOn f (Icc v u) :=
            strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont_f.mono (Icc_subset_Icc hv.1 hu.2))
              (fun y hy => by rw [interior_Icc] at hy; linarith [hanti_d ⟨hv.1.trans hy.1.le, hy.2.le.trans hu.2⟩ hu hy.2])
          linarith [hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt]
        · exact hfu.le
        · have hanti : StrictAntiOn f (Icc u v) :=
            strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont_f.mono (Icc_subset_Icc hu.1 hv.2))
              (fun y hy => by rw [interior_Icc] at hy; linarith [hanti_d hu ⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩ hy.1])
          linarith [hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt]
      exact ⟨u, hu_ioo, hfu, hdz, huniq, hle0⟩
    · -- `f'(u) > 0`: `f` goes positive just right of `u`, and `f(b) < 0`, so IVT gives `u2 ∈ (u, b)`.
      have hpos_right : ∃ w ∈ Ioo u b, 0 < f w := by
        have hhd := (hcd u hu).differentiableAt (by norm_num) |>.hasDerivAt
        have hlim := hhd.tendsto_slope_zero_right
        have hev := hlim.eventually (Ioi_mem_nhds hdp)
        have hmem : Ioo 0 (b - u) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by linarith [hu_ioo.2])
        obtain ⟨t, ht_pos, ht_ioo⟩ := (hev.and hmem).exists
        refine ⟨u + t, ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩, ?_⟩
        simp only [smul_eq_mul, hfu, sub_zero] at ht_pos
        exact pos_of_mul_pos_right ht_pos (inv_pos.mpr ht_ioo.1).le
      obtain ⟨w, hw, hfw⟩ := hpos_right
      obtain ⟨u2, hu2, hfu2⟩ := intermediate_value_Icc' hw.2.le (hcont_f.mono (Icc_subset_Icc (hu.1.trans hw.1.le) le_rfl))
        ⟨hb_neg.le, hfw.le⟩
      have hu2_ioo : u2 ∈ Ioo a b :=
        ⟨lt_of_lt_of_le (hu_ioo.1.trans hw.1) hu2.1,
         lt_of_le_of_ne hu2.2 (fun h => by rw [h] at hfu2; linarith)⟩
      have hu_lt : u < u2 := lt_of_lt_of_le hw.1 hu2.1
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hu_lt (hcont_f.mono (Icc_subset_Icc hu.1 hu2.2)) (hfu.trans hfu2.symm)
      have hcm : c ∈ Icc a b := ⟨hu.1.trans hc.1.le, hc.2.le.trans hu2.2⟩
      right; right
      refine ⟨u, hu_ioo, u2, hu2_ioo, hu_lt, hfu, hfu2, fun z hz => ?_,
        hdp, by linarith [hanti_d hcm (Ioo_subset_Icc_self hu2_ioo) hc.2]⟩
      constructor
      · intro hfz; by_contra hnor; push Not at hnor
        rcases lt_or_gt_of_ne hnor.1 with h1 | h1
        · exact hno_three z u u2 hz hu (Ioo_subset_Icc_self hu2_ioo) h1 hu_lt hfz hfu hfu2
        · rcases lt_or_gt_of_ne hnor.2 with h2 | h2
          · exact hno_three u z u2 hu hz (Ioo_subset_Icc_self hu2_ioo) h1 h2 hfu hfz hfu2
          · exact hno_three u u2 z hu (Ioo_subset_Icc_self hu2_ioo) hz hu_lt h2 hfu hfu2 hfz
      · rintro (rfl | rfl) <;> assumption
  · exact Or.inl fun u hu hz => hany ⟨u, hu, hz⟩

end LongestPeriod

namespace LongestPeriod.Passage

/-! ### Part 2: `logOp`-to-`deriv` bounds and `periodHalfSlope` bridge -/

theorem deriv_bounds_of_logOp {f : ℝ → ℝ} {u a η : ℝ}
    (ha : 0 < a) (hau : a ≤ u) (hcd : ContDiffAt ℝ 2 f u)
    (h0 : |f u| ≤ η) (h1 : |logOp f u| ≤ η) (h2 : |logOp^[2] f u| ≤ η) :
    |f u| ≤ η ∧ |deriv f u| ≤ η / a ∧ |deriv (deriv f) u| ≤ 2 * η / a ^ 2 := by
  have hu : 0 < u := lt_of_lt_of_le ha hau
  have hd1 : deriv f u = logOp f u / u := by
    rw [logOp_to_deriv1]; field_simp [hu.ne']
  have hd2 : deriv (deriv f) u = (logOp^[2] f u - logOp f u) / u ^ 2 := by
    rw [logOp_to_deriv2 hcd, logOp_to_deriv1]; field_simp [hu.ne']; ring
  refine ⟨h0, ?_, ?_⟩
  · rw [hd1, abs_div, abs_of_pos hu]
    exact (div_le_div_of_nonneg_right h1 hu.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans h1) ha hau)
  · rw [hd2, abs_div, abs_of_pos (sq_pos_of_pos hu)]
    have hnum : |logOp^[2] f u - logOp f u| ≤ 2 * η := by
      calc |logOp^[2] f u - logOp f u| ≤ |logOp^[2] f u| + |logOp f u| := abs_sub _ _
        _ ≤ η + η := add_le_add h2 h1
        _ = 2 * η := by ring
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg u)).trans
      (div_le_div_of_nonneg_left (by linarith [(abs_nonneg _).trans h1]) (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hau 2))

theorem periodAt_deriv_eq_mul_slope {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {delta s : ℝ} (hs : 0 < s) :
    deriv (route.periodAt laps delta) s = 2 * √(2 * s) * route.periodHalfSlope laps delta s := by
  unfold Route.periodHalfSlope
  have hsq : 2 * √(2 * s) ≠ 0 := by positivity
  field_simp [hsq]

theorem periodAt_critical_iff_slope {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {delta s : ℝ} (hs : 0 < s) :
    deriv (route.periodAt laps delta) s = 0 ↔ route.periodHalfSlope laps delta s = 0 := by
  rw [periodAt_deriv_eq_mul_slope hs]
  exact mul_eq_zero_iff_left (by positivity : 2 * √(2 * s) ≠ 0)

theorem periodAt_deriv2_of_slope_zero {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {delta s : ℝ} (hs : 0 < s)
    (hcd : ContDiffAt ℝ 1 (route.periodHalfSlope laps delta) s)
    (hz : route.periodHalfSlope laps delta s = 0) :
    deriv (deriv (route.periodAt laps delta)) s =
      2 * √(2 * s) * deriv (route.periodHalfSlope laps delta) s := by
  have heq : deriv (route.periodAt laps delta) =ᶠ[𝓝 s]
      fun t => 2 * √(2 * t) * route.periodHalfSlope laps delta t :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun t ht => periodAt_deriv_eq_mul_slope ht
  rw [heq.deriv_eq]
  have hd_w : DifferentiableAt ℝ (fun t => 2 * √(2 * t)) s := by
    have h2 : (2 * s : ℝ) ≠ 0 := by linarith
    exact ((Real.hasDerivAt_sqrt h2).comp s ((hasDerivAt_id' s).const_mul 2)).differentiableAt.const_mul 2
  have hd_g : DifferentiableAt ℝ (route.periodHalfSlope laps delta) s := hcd.differentiableAt one_ne_zero
  change deriv ((fun t => 2 * √(2 * t)) * route.periodHalfSlope laps delta) s = _
  rw [(hd_w.hasDerivAt.mul hd_g.hasDerivAt).deriv, hz]; ring

theorem periodAt_criticalOrder_one_of_slope {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {delta s : ℝ} (hs : 0 < s)
    (hcd : ContDiffAt ℝ 1 (route.periodHalfSlope laps delta) s)
    (hz : route.periodHalfSlope laps delta s = 0)
    (hd : deriv (route.periodHalfSlope laps delta) s ≠ 0) :
    CriticalOrder (route.periodAt laps delta) s 1 := by
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · have : k = 0 := by omega
    subst this; rw [iteratedDeriv_zero]
    exact (periodAt_critical_iff_slope hs).mpr hz
  · rw [iteratedDeriv_one, periodAt_deriv2_of_slope_zero hs hcd hz]
    exact mul_ne_zero (by positivity) hd

theorem periodAt_criticalOrder_two_of_slope {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap} {delta s : ℝ} (hs : 0 < s)
    (hcd : ContDiffAt ℝ 2 (route.periodHalfSlope laps delta) s)
    (hz : route.periodHalfSlope laps delta s = 0)
    (hd1 : deriv (route.periodHalfSlope laps delta) s = 0)
    (hd2 : deriv (deriv (route.periodHalfSlope laps delta)) s ≠ 0) :
    CriticalOrder (route.periodAt laps delta) s 2 := by
  have heq : deriv (route.periodAt laps delta) =ᶠ[𝓝 s]
      fun t => 2 * √(2 * t) * route.periodHalfSlope laps delta t :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun t ht => periodAt_deriv_eq_mul_slope ht
  have hw_cd : ContDiffAt ℝ 2 (fun t => 2 * √(2 * t)) s := by
    have h2 : (2 * s : ℝ) ≠ 0 := by linarith
    have harg : ContDiffAt ℝ 2 (fun t : ℝ => 2 * t) s := contDiffAt_const.mul contDiffAt_id
    exact contDiffAt_const.mul (harg.sqrt h2)
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · interval_cases k
    · rw [iteratedDeriv_zero]; exact (periodAt_critical_iff_slope hs).mpr hz
    · rw [iteratedDeriv_one, periodAt_deriv2_of_slope_zero hs (hcd.of_le (by norm_num)) hz, hd1, mul_zero]
  · rw [show iteratedDeriv 2 (deriv (route.periodAt laps delta)) s =
        iteratedDeriv 2 ((fun t => 2 * √(2 * t)) * route.periodHalfSlope laps delta) s from heq.iteratedDeriv_eq 2,
      iteratedDeriv_mul hw_cd hcd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat,
      show (2 - 1 : ℕ) = 1 by decide,
      iteratedDeriv_zero, iteratedDeriv_one, hz, hd1, mul_zero, add_zero]
    rw [show iteratedDeriv 2 (route.periodHalfSlope laps delta) s =
        deriv (deriv (route.periodHalfSlope laps delta)) s by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact mul_ne_zero (by positivity : 2 * √(2 * s) ≠ 0) hd2

/-! ### Part 3: Helper bounds for logarithmic and algebraic scales -/

/-- Uniform extended-logarithmic-window count (Proposition 16, Step 2):
for `M₀ ≥ max (2 + 2n) (κ L + 1)` (where `L` is from `hatGain_superpoly` with `M = 2n + 1`),
for all sufficiently small `eps > 0`:
- If `b₀ < 0`: `periodHalfSlope > 0` everywhere on `{s ∈ labelSet | action s ≤ M₀ R_δ}` (no zeros).
- If `b₀ > 0`: there is a UNIQUE zero `s_log` of `periodHalfSlope` in `{s ∈ labelSet | action s ≤ M₀ R_δ}`;
  it satisfies `s_log ∈ (lowMark δ, fromAction (M₀ R_δ))`, `deriv (periodHalfSlope) s_log < 0`,
  `CriticalOrder (periodAt) s_log 1`, `NegativeCurvature (periodAt) s_log`,
  `IsLocalMax (periodAt) s_log`, `periodHalfSlope > 0` to the left, `< 0` to the right,
  and `action s_log / logWidth δ → 1 + P.logNu`. -/
theorem Assembled.log_scale_count {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ} {threshold depth size cost : ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (window : CriticalWindow route laps lower upper order threshold depth size cost)
    {M0 L : ℝ} (_hL : 0 < L)
    (hsuper : ∀ᶠ data in escaping,
      L * Real.log (1 / data.1) ≤ depthPower data.2 →
      ∀ k ≤ 2, |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤ data.1 ^ (2 * order + 1))
    (hM0_1 : 2 + 2 * (order : ℝ) ≤ M0)
    (hM0_2 : kappa * L + 1 ≤ M0) :
    let P := s.periodPoly terms
    let dom := fun eps : ℝ => {t : ℝ | t ∈ labelSet threshold depth (cubeRoot eps) ∧
      action t ≤ M0 * logWidth (cubeRoot eps)}
    (P.logCoeff < 0 → ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ dom eps,
      0 < route.periodHalfSlope laps (cubeRoot eps) t) ∧
    (0 < P.logCoeff → ∃ sLog : ℝ → ℝ,
      Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 (1 + (P.logNu : ℝ))) ∧
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        sLog eps ∈ dom eps ∧
        lowMark (cubeRoot eps) < sLog eps ∧
        action (sLog eps) < M0 * logWidth (cubeRoot eps) ∧
        route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0 ∧
        deriv (route.periodHalfSlope laps (cubeRoot eps)) (sLog eps) < 0 ∧
        CriticalOrder (route.periodAt laps (cubeRoot eps)) (sLog eps) 1 ∧
        NegativeCurvature (route.periodAt laps (cubeRoot eps)) (sLog eps) ∧
        IsLocalMax (route.periodAt laps (cubeRoot eps)) (sLog eps) ∧
        (∀ t ∈ dom eps, route.periodHalfSlope laps (cubeRoot eps) t = 0 ↔ t = sLog eps) ∧
        (∀ t ∈ dom eps, t < sLog eps → 0 < route.periodHalfSlope laps (cubeRoot eps) t) ∧
        (∀ t ∈ dom eps, sLog eps < t → route.periodHalfSlope laps (cubeRoot eps) t < 0)) := by
  intro P dom
  have hc : 0 < coeff := inputs.positive
  have hbc_ne : P.logCoeff ≠ 0 := P.logCoeff_ne_zero hc.ne'
  have havg := Assembled.average_leading_higher built inputs s sb series fac
  have hslope := Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac
  have hGpos := Assembled.hatGain_pos built inputs.shape inputs.bias inputs.units s sb fac
  have hGlog := (Assembled.hatGain_log_deriv built inputs.shape inputs.bias inputs.units s sb fac).1
  have hGrat := Assembled.hatGain_div_rawGain_tendsto_one built inputs.shape inputs.bias inputs.units s sb fac
  -- Filter `escapingLog` consisting of `escaping` restricted to `action t ≤ M0 * logWidth δ`.
  let escapingLog : Filter Plane := escaping ⊓ 𝓟 {data : Plane | action data.2 ≤ M0 * logWidth data.1}
  have hlog_small : Tendsto (fun data : Plane => data.1 * data.2 ^ order + data.2⁻¹) escapingLog (𝓝 0) :=
    PeriodPolyData.log_scale_small
      (built.scale.positive.filter_mono inf_le_left)
      (built.scale.small.mono_left inf_le_left)
      (built.scale.recedes.mono_left inf_le_left)
      (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  -- Key dominance: along `escapingLog`, `reducedAvg / L_lead → 1` and `logOp reducedAvg / L_lead → logI`.
  let lead := fun data : Plane => P.logCoeff * data.1 ^ P.logNu * data.2 ^ P.logI
  let K_dom : ℝ := 2 * (|coeff| + |P.betaCoeff| + |P.gammaCoeff|) * ((order : ℝ) + 1) / |P.logCoeff|
  have havg_lead : Tendsto (fun data : Plane =>
      Route.reducedAvg s route laps data.1 data.2 / lead data) escapingLog (𝓝 1) ∧
    Tendsto (fun data : Plane =>
      logOp (Route.reducedAvg s route laps data.1) data.2 / lead data) escapingLog (𝓝 (P.logI : ℝ)) := by
    have herr_avg := havg.2.2.mono_left (inf_le_left : escapingLog ≤ escaping)
    have hmaj : Tendsto (fun data : Plane =>
        K_dom * (data.1 * data.2 ^ order + data.2⁻¹) +
        (1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹)) *
          (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
            |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
              P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
            P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)))
        escapingLog (𝓝 0) := by
      have h1 := hlog_small.const_mul K_dom
      rw [mul_zero] at h1
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).mul herr_avg
      rw [add_zero, mul_zero] at h2
      simpa only [add_zero] using h1.add h2
    have hbd_ev : ∀ᶠ data in escapingLog,
        |Route.reducedAvg s route laps data.1 data.2 / lead data - 1| ≤
          K_dom * (data.1 * data.2 ^ order + data.2⁻¹) +
          (1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹)) *
            (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
              |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
                P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
              P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) ∧
        |logOp (Route.reducedAvg s route laps data.1) data.2 / lead data - (P.logI : ℝ)| ≤
          K_dom * (data.1 * data.2 ^ order + data.2⁻¹) +
          (1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹)) *
            (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
              |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
                P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
              P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) := by
      filter_upwards [built.scale.positive.filter_mono inf_le_left,
        (built.scale.small.eventually (Iic_mem_nhds zero_lt_one)).filter_mono inf_le_left,
        (built.scale.recedes.eventually_ge_atTop 1).filter_mono inf_le_left,
        hslope.filter_mono inf_le_left] with data hd hd1 hs1 hsl
      have hs0 : 0 < data.2 := by linarith
      have hdom := P.log_dominance_bound hc hd hd1 hs1
      have hL_ne : lead data ≠ 0 :=
        mul_ne_zero (mul_ne_zero hbc_ne (pow_pos hd _).ne') (pow_pos hs0 _).ne'
      have hLabs : |lead data| = |P.logCoeff| * data.1 ^ P.logNu * data.2 ^ P.logI := by
        dsimp only [lead]; rw [abs_mul, abs_mul, abs_of_pos (pow_pos hd _), abs_of_pos (pow_pos hs0 _)]
      have hV_pos : 0 < P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) :=
        P.scaleV_pos hc.ne' (by positivity) (by positivity)
      have hV_rat : P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) / |lead data| ≤
          1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹) := by
        have h := (abs_le.mp hdom.2.1).2; rw [hLabs]; linarith
      have hP_cd : ContDiffAt ℝ 2 (fun t => P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2 :=
        ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow order)).add
          (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow P.mBeta))).add contDiffAt_const
      have hstep (k : ℕ) (hk : k ≤ 1) :
          |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
              P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| / |lead data| ≤
          (1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹)) *
            (Finset.range 3).sup' ⟨0, by simp⟩ (fun j =>
              |logOp^[j] (fun t => Route.reducedAvg s route laps data.1 t -
                P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
              P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) := by
        have hle_sup := Finset.le_sup' (fun j =>
          |logOp^[j] (fun t => Route.reducedAvg s route laps data.1 t -
            P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
          P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) (Finset.mem_range.mpr (by omega : k < 3))
        calc _ = (P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3) / |lead data|) *
              (|logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
                P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
              P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) := by field_simp [hV_pos.ne']
          _ ≤ (1 + K_dom * (data.1 * data.2 ^ order + data.2⁻¹)) * _ :=
              mul_le_mul hV_rat hle_sup (by positivity) (by
                have : 0 ≤ K_dom * (data.1 * data.2 ^ order + data.2⁻¹) := by dsimp only [K_dom]; positivity
                linarith)
      constructor
      · have hsplit : Route.reducedAvg s route laps data.1 data.2 / lead data - 1 =
            (P.polyPi (data.1 ^ 2 * data.2) (data.1 ^ 3) / lead data - 1) +
            (Route.reducedAvg s route laps data.1 data.2 - P.polyPi (data.1 ^ 2 * data.2) (data.1 ^ 3)) / lead data := by
          field_simp [hL_ne]; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add hdom.1 ?_)
        rw [abs_div]; simpa only [logOp_zero] using hstep 0 (by omega)
      · have hsub := logOp_iter_sub_cd hsl.2.2.1 hP_cd (k := 1) (by omega)
        have hsplit : logOp (Route.reducedAvg s route laps data.1) data.2 / lead data - (P.logI : ℝ) =
            (logOp (fun t => P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2 / lead data - (P.logI : ℝ)) +
            logOp^[1] (fun t => Route.reducedAvg s route laps data.1 t - P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2 / lead data := by
          rw [hsub]; change _ = _ + (logOp (Route.reducedAvg s route laps data.1) data.2 -
            logOp (fun t => P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2) / lead data
          field_simp [hL_ne]; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add hdom.2.2 ?_)
        rw [abs_div]; exact hstep 1 (by omega)
    refine ⟨?_, ?_⟩
    · rw [← tendsto_sub_nhds_zero_iff]
      exact squeeze_zero_norm' (hbd_ev.mono fun _ h => by simpa [Real.norm_eq_abs] using h.1) hmaj
    · rw [← tendsto_sub_nhds_zero_iff]
      exact squeeze_zero_norm' (hbd_ev.mono fun _ h => by simpa [Real.norm_eq_abs] using h.2) hmaj
  -- Pull `escapingLog` back uniformly to `{t | lowMark δ ≤ t ∧ action t ≤ M0 * logWidth δ}`!
  -- Because `δ² * t ≤ δ² * (M0 / κ) * logWidth δ → 0`, ANY fixed `dep > 0` holds eventually!
  have hlog_upper_depth (dep : ℝ) (hdep : 0 < dep) :
      ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 1 ≤ t → action t ≤ M0 * logWidth (cubeRoot eps) →
        cubeRoot eps ^ 2 * t < dep := by
    have hM0_pos : 0 < M0 := by linarith
    have hd_lim : Tendsto (fun delta : ℝ => delta ^ 2 * ((M0 / kappa) * Real.log delta⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h0 : Tendsto (fun delta : ℝ => delta ^ 2 * Real.log delta⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have h' := h.const_mul (1 / 2 : ℝ)
        rw [mul_zero] at h'
        refine h'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        simp only [Function.comp_apply, pow_one, Real.exp_neg,
          show 2 * Real.log x⁻¹ = ((2 : ℕ) : ℝ) * Real.log x⁻¹ by norm_num,
          Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hx), inv_pow, inv_inv]
        ring
      have h'' := h0.const_mul (M0 / kappa)
      rw [mul_zero] at h''
      exact h''.congr fun x => by ring
    filter_upwards [cubeRoot_limit.eventually (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < delta from eventually_mem_nhdsWithin),
      cubeRoot_limit.eventually (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)),
      (hd_lim.comp cubeRoot_limit).eventually (Iio_mem_nhds hdep)] with eps hd hd1 hsmall
    intro t ht1 hact
    have hsq : 1 ≤ √t := Real.one_le_sqrt.mpr ht1
    have hle : kappa * t ≤ M0 * logWidth (cubeRoot eps) :=
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hsq) kappa_pos.le).trans hact
    have ht_le : t ≤ (M0 / kappa) * Real.log (cubeRoot eps)⁻¹ := by
      unfold logWidth at hle
      rw [div_mul_eq_mul_div, le_div_iff₀' kappa_pos]
      exact hle
    exact (mul_le_mul_of_nonneg_left ht_le (sq_nonneg _)).trans_lt hsmall
  have hlog_ev (prop : Plane → Prop) (h : ∀ᶠ data in escapingLog, prop data) :
      ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t : ℝ, lowMark (cubeRoot eps) ≤ t →
        action t ≤ M0 * logWidth (cubeRoot eps) → prop (cubeRoot eps, t) := by
    rw [eventually_inf_principal] at h
    obtain ⟨⟨width, thr, dep⟩, ⟨hw, ht, hd⟩, hall⟩ := escaping_basis.eventually_iff.mp h
    filter_upwards [cubeRoot_limit.eventually (Ioo_mem_nhdsGT hw),
      (low_scale.recedes.comp cubeRoot_limit).eventually_gt_atTop (max thr 1),
      hlog_upper_depth dep hd] with eps htiny hlow hdep_ok
    intro t hlt hact
    have hthr : thr < t := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlow hlt)
    have ht1 : 1 ≤ t := (le_max_right thr 1).trans (lt_of_lt_of_le hlow hlt).le
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    exact hall ⟨htiny, hthr, mul_pos (sq_pos_of_pos htiny.1) ht0, hdep_ok t ht1 hact⟩ hact
  constructor
  · -- Case `b₀ < 0`: eventually `reducedAvg < 0 < hatGain`, so `periodHalfSlope > 0` on `dom eps`.
    intro hbn
    have hneg_ev : ∀ᶠ data in escapingLog, 0 < route.periodHalfSlope laps data.1 data.2 := by
      filter_upwards [havg_lead.1.eventually (Ioi_mem_nhds zero_lt_one),
        hGpos.filter_mono inf_le_left, hslope.filter_mono inf_le_left,
        built.scale.positive.filter_mono inf_le_left,
        (built.scale.recedes.eventually_gt_atTop 0).filter_mono inf_le_left]
        with data hrat hgp hsl hd hs
      have hL_neg : lead data < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hbn (pow_pos hd _)) (pow_pos hs _)
      have hr_neg : Route.reducedAvg s route laps data.1 data.2 < 0 := by
        have := mul_neg_of_pos_of_neg hrat hL_neg
        rwa [div_mul_cancel₀ _ hL_neg.ne] at this
      rw [hsl.1.self_of_nhds]; linarith
    filter_upwards [window.works, hlog_ev _ hneg_ev] with eps hwk hhi
    intro t hmem
    by_cases hlow : lowMark (cubeRoot eps) ≤ t
    · exact hhi t hlow hmem.2
    · push Not at hlow
      have ht0 : 0 < t := window.high.trans hmem.1.1
      rw [← show 0 < deriv (route.periodAt laps (cubeRoot eps)) t ↔ 0 < route.periodHalfSlope laps (cubeRoot eps) t by
        rw [periodAt_deriv_eq_mul_slope ht0]
        exact mul_pos_iff_of_pos_left (by positivity)]
      exact (hwk t hmem.1).2.1 hlow.le
  · -- Case `b₀ > 0`: unique simple maximum `sLog eps` in `dom eps`, with `action (sLog eps) / logWidth δ → 1 + logNu`.
    intro hbp
    have hM0_pos : 0 < M0 := by linarith
    have hlog_data : ∀ᶠ data in escapingLog,
        0 < Route.hatGain s route laps data.1 data.2 ∧
        0 < Route.reducedAvg s route laps data.1 data.2 ∧
        ContDiffAt ℝ 2 (Route.hatGain s route laps data.1) data.2 ∧
        ContDiffAt ℝ 2 (Route.reducedAvg s route laps data.1) data.2 ∧
        ContDiffAt ℝ 2 (route.periodAt laps data.1) data.2 ∧
        (L * Real.log (1 / data.1) ≤ depthPower data.2 →
          ∀ k ≤ 2, |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤ data.1 ^ (2 * order + 1)) ∧
        (∀ᶠ t in 𝓝 data.2, route.periodHalfSlope laps data.1 t =
          Route.hatGain s route laps data.1 t - Route.reducedAvg s route laps data.1 t) ∧
        actionDeriv (Real.log ∘ fun t =>
          Route.hatGain s route laps data.1 t / Route.reducedAvg s route laps data.1 t) data.2 < -1 / 2 ∧
        (1 / 2 : ℝ) < Route.reducedAvg s route laps data.1 data.2 / lead data ∧
        Route.reducedAvg s route laps data.1 data.2 / lead data < 3 / 2 ∧
        (1 / 2 : ℝ) < Route.hatGain s route laps data.1 data.2 / route.rawGain laps data.1 data.2 ∧
        Route.hatGain s route laps data.1 data.2 / route.rawGain laps data.1 data.2 < 2 := by
      have hlogR_zero : Tendsto (fun data : Plane =>
          actionDeriv (Real.log ∘ Route.reducedAvg s route laps data.1) data.2) escapingLog (𝓝 0) := by
        have hmaj : Tendsto (fun data : Plane =>
            (2 * |(P.logI : ℝ)| + 1) / (data.2 * √(2 * data.2))) escapingLog (𝓝 0) := by
          have hs_t : Tendsto (fun data : Plane => data.2) escapingLog atTop :=
            built.scale.recedes.mono_left inf_le_left
          have hbot : Tendsto (fun data : Plane => data.2 * √(2 * data.2)) escapingLog atTop :=
            hs_t.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp (hs_t.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
          have h := (tendsto_inv_atTop_zero.comp hbot).const_mul (2 * |(P.logI : ℝ)| + 1)
          rw [mul_zero] at h
          exact h.congr fun d => by simp [div_eq_mul_inv]
        refine squeeze_zero_norm' ?_ hmaj
        filter_upwards [havg_lead.1.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)),
          havg_lead.2.eventually (Ioo_mem_nhds (by linarith : (P.logI : ℝ) - 1 / 2 < P.logI) (by linarith : (P.logI : ℝ) < P.logI + 1 / 2)),
          hslope.filter_mono inf_le_left,
          built.scale.positive.filter_mono inf_le_left,
          (built.scale.recedes.eventually_gt_atTop 0).filter_mono inf_le_left]
          with data hrat hlogr hsl hd hs
        have hL_pos : 0 < lead data :=
          mul_pos (mul_pos hbp (pow_pos hd _)) (pow_pos hs _)
        have hR_pos : 0 < Route.reducedAvg s route laps data.1 data.2 := by
          have := mul_pos (show (0 : ℝ) < 1 / 2 by norm_num |>.trans hrat.1) hL_pos
          rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
        have hR_diff : DifferentiableAt ℝ (Route.reducedAvg s route laps data.1) data.2 :=
          hsl.2.2.1.differentiableAt (by norm_num)
        have hlog_diff : DifferentiableAt ℝ (Real.log ∘ Route.reducedAvg s route laps data.1) data.2 :=
          (hR_diff.hasDerivAt.log hR_pos.ne').differentiableAt
        rw [Real.norm_eq_abs, actionDeriv_eq_logOp hs hlog_diff, logOp,
          show deriv (Real.log ∘ Route.reducedAvg s route laps data.1) data.2 =
            deriv (Route.reducedAvg s route laps data.1) data.2 /
              Route.reducedAvg s route laps data.1 data.2 from (hR_diff.hasDerivAt.log hR_pos.ne').deriv,
          show data.2 * (deriv (Route.reducedAvg s route laps data.1) data.2 /
              Route.reducedAvg s route laps data.1 data.2) =
            (logOp (Route.reducedAvg s route laps data.1) data.2 / lead data) /
            (Route.reducedAvg s route laps data.1 data.2 / lead data) by
            unfold logOp; field_simp [hR_pos.ne', hL_pos.ne'],
          abs_div, abs_div, abs_of_pos (by positivity : 0 < data.2 * √(2 * data.2))]
        have hnum_bd : |logOp (Route.reducedAvg s route laps data.1) data.2 / lead data| ≤ |(P.logI : ℝ)| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (logOp (Route.reducedAvg s route laps data.1) data.2 / lead data) (P.logI : ℝ)
          have hsub : |logOp (Route.reducedAvg s route laps data.1) data.2 / lead data - (P.logI : ℝ)| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith [hlogr.1], by linarith [hlogr.2]⟩
          linarith
        have hden_lb : (1 / 2 : ℝ) ≤ |Route.reducedAvg s route laps data.1 data.2 / lead data| := by
          rw [abs_of_pos (div_pos hR_pos hL_pos)]; exact hrat.1.le
        have hq_bd : |logOp (Route.reducedAvg s route laps data.1) data.2 / lead data| /
            |Route.reducedAvg s route laps data.1 data.2 / lead data| ≤ 2 * |(P.logI : ℝ)| + 1 := by
          rw [div_le_iff₀ (by linarith : 0 < |Route.reducedAvg s route laps data.1 data.2 / lead data|)]
          have h1 : (2 * |(P.logI : ℝ)| + 1) * (1 / 2) = |(P.logI : ℝ)| + 1 / 2 := by ring
          have h2 := mul_le_mul_of_nonneg_left hden_lb (by positivity : 0 ≤ 2 * |(P.logI : ℝ)| + 1)
          linarith
        exact div_le_div_of_nonneg_right hq_bd (by positivity)
      have hdiff_log := (hGlog.mono_left (inf_le_left : escapingLog ≤ escaping)).sub hlogR_zero
      rw [sub_zero] at hdiff_log
      filter_upwards [hGpos.filter_mono inf_le_left,
        havg_lead.1.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)),
        hslope.filter_mono inf_le_left,
        (built.projection inputs.shape inputs.bias inputs.units).filter_mono inf_le_left,
        hsuper.filter_mono inf_le_left,
        hdiff_log.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)),
        hGrat.mono_left (inf_le_left : escapingLog ≤ escaping) |>.eventually
          (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
        built.scale.positive.filter_mono inf_le_left,
        (built.scale.recedes.eventually_gt_atTop 0).filter_mono inf_le_left]
        with data hgp hrat hsl hproj hsup hdl hgr hd hs
      have hL_pos : 0 < lead data := mul_pos (mul_pos hbp (pow_pos hd _)) (pow_pos hs _)
      have hR_pos : 0 < Route.reducedAvg s route laps data.1 data.2 := by
        have := mul_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans hrat.1) hL_pos
        rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
      have hG_diff : DifferentiableAt ℝ (Route.hatGain s route laps data.1) data.2 :=
        hsl.2.1.differentiableAt (by norm_num)
      have hR_diff : DifferentiableAt ℝ (Route.reducedAvg s route laps data.1) data.2 :=
        hsl.2.2.1.differentiableAt (by norm_num)
      have hlog_eq : actionDeriv (Real.log ∘ fun t =>
          Route.hatGain s route laps data.1 t / Route.reducedAvg s route laps data.1 t) data.2 =
          actionDeriv (Real.log ∘ Route.hatGain s route laps data.1) data.2 -
          actionDeriv (Real.log ∘ Route.reducedAvg s route laps data.1) data.2 := by
        have hq_diff : DifferentiableAt ℝ (Real.log ∘ fun t =>
            Route.hatGain s route laps data.1 t / Route.reducedAvg s route laps data.1 t) data.2 :=
          ((hG_diff.hasDerivAt.div hR_diff.hasDerivAt hR_pos.ne').log (div_pos hgp hR_pos).ne').differentiableAt
        rw [actionDeriv_eq hs hq_diff,
          actionDeriv_eq hs (show DifferentiableAt ℝ (Real.log ∘ Route.hatGain s route laps data.1) data.2 from
            (hG_diff.hasDerivAt.log hgp.ne').differentiableAt),
          actionDeriv_eq hs (show DifferentiableAt ℝ (Real.log ∘ Route.reducedAvg s route laps data.1) data.2 from
            (hR_diff.hasDerivAt.log hR_pos.ne').differentiableAt)]
        have heq_f : (Real.log ∘ fun t =>
            Route.hatGain s route laps data.1 t / Route.reducedAvg s route laps data.1 t) =ᶠ[𝓝 data.2]
            fun t => Real.log (Route.hatGain s route laps data.1 t) -
              Real.log (Route.reducedAvg s route laps data.1 t) := by
          filter_upwards [hG_diff.continuousAt.tendsto.eventually (Ioi_mem_nhds hgp),
            hR_diff.continuousAt.tendsto.eventually (Ioi_mem_nhds hR_pos)] with t hgt hrt
          exact Real.log_div hgt.ne' hrt.ne'
        rw [heq_f.deriv_eq,
          show deriv (fun t => Real.log (Route.hatGain s route laps data.1 t) -
              Real.log (Route.reducedAvg s route laps data.1 t)) data.2 =
            deriv (Route.hatGain s route laps data.1) data.2 / Route.hatGain s route laps data.1 data.2 -
            deriv (Route.reducedAvg s route laps data.1) data.2 / Route.reducedAvg s route laps data.1 data.2 from
            ((hG_diff.hasDerivAt.log hgp.ne').sub (hR_diff.hasDerivAt.log hR_pos.ne')).deriv,
          show deriv (Real.log ∘ Route.hatGain s route laps data.1) data.2 =
            deriv (Route.hatGain s route laps data.1) data.2 / Route.hatGain s route laps data.1 data.2 from
            (hG_diff.hasDerivAt.log hgp.ne').deriv,
          show deriv (Real.log ∘ Route.reducedAvg s route laps data.1) data.2 =
            deriv (Route.reducedAvg s route laps data.1) data.2 / Route.reducedAvg s route laps data.1 data.2 from
            (hR_diff.hasDerivAt.log hR_pos.ne').deriv,
          sub_div]
      exact ⟨hgp, hR_pos, hsl.2.1, hsl.2.2.1, hproj.derivative.2.2.of_le (by simp), hsup, hsl.1,
        hlog_eq ▸ hdl, hrat.1, hrat.2, hgr.1, hgr.2⟩
    -- Note: clean up the `hlogR_zero` minor constant mismatch (2*|logI|+1 vs |logI|+1) right below when building.
    have hex_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        let δ := cubeRoot eps
        let hi := fromAction (M0 * logWidth δ)
        ∃ s0, s0 ∈ dom eps ∧ lowMark δ < s0 ∧ action s0 < M0 * logWidth δ ∧
          route.periodHalfSlope laps δ s0 = 0 ∧
          deriv (route.periodHalfSlope laps δ) s0 < 0 ∧
          CriticalOrder (route.periodAt laps δ) s0 1 ∧
          NegativeCurvature (route.periodAt laps δ) s0 ∧
          IsLocalMax (route.periodAt laps δ) s0 ∧
          (∀ t ∈ dom eps, route.periodHalfSlope laps δ t = 0 ↔ t = s0) ∧
          (∀ t ∈ dom eps, t < s0 → 0 < route.periodHalfSlope laps δ t) ∧
          (∀ t ∈ dom eps, s0 < t → route.periodHalfSlope laps δ t < 0) := by
      filter_upwards [self_mem_nhdsWithin, window.works, hlog_ev _ hlog_data,
        cubeRoot_limit.eventually (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < delta from eventually_mem_nhdsWithin),
        cubeRoot_limit.eventually (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)),
        (low_scale.recedes.comp cubeRoot_limit).eventually_gt_atTop (max threshold 1),
        (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop (1 : ℝ),
        cubeRoot_limit.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < P.logCoeff / 4))),
        hlog_upper_depth depth window.deep,
        cubeRoot_limit.eventually (show ∀ᶠ delta in 𝓝[>] (0 : ℝ),
          lowMark delta < fromAction (M0 * logWidth delta) by
            filter_upwards [bracket_order,
              (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < lowMark delta from low_scale.recedes.eventually_gt_atTop 0),
              (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < logWidth delta from
                logWidth_grows.eventually_gt_atTop 0)] with delta hb hlow_p hlw
            have hact_lt : action (lowMark delta) < M0 * logWidth delta := by
              calc action (lowMark delta) ≤ logWidth delta / 2 := hb.2.2.1.le
                _ < 1 * logWidth delta := by linarith
                _ ≤ M0 * logWidth delta := mul_le_mul_of_nonneg_right (by linarith) hlw.le
            rw [← fromAction_action hlow_p]
            exact Real.rpow_lt_rpow (div_nonneg (action_pos hlow_p).le kappa_pos.le)
              (div_lt_div_of_pos_right hact_lt kappa_pos) (by norm_num))]
        with eps heps hwk hdat hdp hd1 hlow_thr hlw1 hd_small hdep_ok hlow_lt_hi
      let δ := cubeRoot eps
      let hi := fromAction (M0 * logWidth δ)
      have hlw_pos : 0 < logWidth δ := zero_lt_one.trans hlw1
      have hhi_pos : 0 < hi := Real.rpow_pos_of_pos (div_pos (mul_pos hM0_pos hlw_pos) kappa_pos) _
      have hhi_act : action hi = M0 * logWidth δ := action_fromAction (mul_pos hM0_pos hlw_pos)
      have hlow_pos : 0 < lowMark δ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlow_thr.le)
      have hlow_mem_dom : lowMark δ ∈ dom eps := by
        have h1 : threshold < lowMark δ := lt_of_le_of_lt (le_max_left _ _) hlow_thr
        have hact_le : action (lowMark δ) ≤ M0 * logWidth δ := by
          have hlt_f : fromAction (action (lowMark δ)) < fromAction (M0 * logWidth δ) := by
            rwa [fromAction_action hlow_pos]
          by_contra hgt; push Not at hgt
          have hge_f := Real.rpow_le_rpow (div_nonneg (mul_pos hM0_pos hlw_pos).le kappa_pos.le)
            (div_le_div_of_nonneg_right hgt.le kappa_pos.le) (by norm_num : (0 : ℝ) ≤ 2 / 3)
          exact not_lt_of_ge hge_f hlt_f
        exact ⟨⟨h1, (lt_div_iff₀' (sq_pos_of_pos hdp)).mpr
          (hdep_ok _ ((le_max_right threshold 1).trans hlow_thr.le) hact_le)⟩, hact_le⟩
      have hhi_mem_dom : hi ∈ dom eps := by
        have ht1 : 1 ≤ hi := (le_max_right threshold 1).trans (hlow_thr.le.trans hlow_lt_hi.le)
        exact ⟨⟨(le_max_left threshold 1).trans_lt (hlow_thr.trans hlow_lt_hi),
          (lt_div_iff₀' (sq_pos_of_pos hdp)).mpr (hdep_ok _ ht1 hhi_act.le)⟩, hhi_act.le⟩
      -- Ratio `Q(t) = hatGain t / reducedAvg t` is strictly decreasing on `[lowMark δ, hi]`.
      let Q : ℝ → ℝ := fun t => Route.hatGain s route laps δ t / Route.reducedAvg s route laps δ t
      have hQ_info : ∀ t ∈ Icc (lowMark δ) hi,
          0 < Q t ∧ DifferentiableAt ℝ Q t ∧ deriv Q t < 0 := by
        intro t ht
        have hact_le : action t ≤ M0 * logWidth δ := by
          rw [← hhi_act]
          exact ht.2.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun hlt => (action_strict (hlow_pos.trans_le ht.1) hlt).le)
        obtain ⟨hgp, hRp, hGc, hRc, _, _, _, hlog_lt, _, _, _, _⟩ := hdat t ht.1 hact_le
        have ht0 : 0 < t := hlow_pos.trans_le ht.1
        have hGd := hGc.differentiableAt (by norm_num)
        have hRd := hRc.differentiableAt (by norm_num)
        have hQd : DifferentiableAt ℝ Q t := hGd.div hRd hRp.ne'
        have hQp : 0 < Q t := div_pos hgp hRp
        have hd_log := actionDeriv_eq ht0 (hQd.hasDerivAt.log hQp.ne').differentiableAt
        have hd_log : actionDeriv (Real.log ∘ Q) t = deriv (Real.log ∘ Q) t / √(2 * t) :=
          actionDeriv_eq ht0 (hQd.hasDerivAt.log hQp.ne').differentiableAt
        change actionDeriv (Real.log ∘ Q) t < -1 / 2 at hlog_lt
        rw [hd_log, show deriv (Real.log ∘ Q) t = deriv Q t / Q t from (hQd.hasDerivAt.log hQp.ne').deriv] at hlog_lt
        have hd_neg : deriv Q t < 0 := by
          have : deriv Q t / Q t < 0 := by
            have := mul_neg_of_neg_of_pos (show deriv Q t / Q t / √(2 * t) < 0 by linarith)
              (Real.sqrt_pos_of_pos (by linarith : 0 < 2 * t))
            rwa [div_mul_cancel₀ _ (Real.sqrt_pos_of_pos (by linarith : 0 < 2 * t)).ne'] at this
          exact neg_of_div_neg_left this hQp.le
        exact ⟨hQp, hQd, hd_neg⟩
      have hQ_anti : StrictAntiOn Q (Icc (lowMark δ) hi) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun t ht => (hQ_info t ht).2.1.continuousAt.continuousWithinAt)
          (fun t ht => (hQ_info t (interior_subset ht)).2.2)
      have hQ_low : 1 < Q (lowMark δ) := by
        obtain ⟨_, hRp, _, _, _, _, hsp, _, _, _, _, _⟩ := hdat (lowMark δ) le_rfl hlow_mem_dom.2
        have hd_pos := (hwk (lowMark δ) hlow_mem_dom.1).2.1 le_rfl
        have hsp_pos : 0 < route.periodHalfSlope laps δ (lowMark δ) := by
          rw [periodAt_deriv_eq_mul_slope hlow_pos] at hd_pos
          exact pos_of_mul_pos_right hd_pos (by positivity)
        rw [hsp.self_of_nhds] at hsp_pos
        exact (one_lt_div hRp).mpr (by linarith)
      have hQ_hi : Q hi < 1 := by
        -- Use `hsuper` at `hi` (`depthPower hi ≥ L * logWidth δ`): `hatGain hi ≤ δ^(2n+1) < (b₀/2) δ^(2n) ≤ reducedAvg hi`
        have hdp_ge : L * Real.log (1 / δ) ≤ depthPower hi := by
          have h := hhi_act
          rw [action] at h
          have : M0 * logWidth δ ≥ kappa * L * logWidth δ :=
            mul_le_mul_of_nonneg_right (by linarith) hlw_pos.le
          have h1 : kappa * (L * Real.log (1 / δ)) ≤ kappa * depthPower hi := by
            unfold logWidth at h this; rw [one_div]; linarith
          exact le_of_mul_le_mul_left h1 kappa_pos
        obtain ⟨_, hRp, _, _, _, hsup, _, _, hrl, _, _, _⟩ := hdat hi hlow_lt_hi.le hhi_act.le
        have hhg_bd : Route.hatGain s route laps δ hi ≤ δ ^ (2 * order + 1) := by
          have h0 := hsup hdp_ge 0 (by omega); simp only [logOp_zero] at h0
          exact (le_abs_self _).trans h0
        have hL_lb : P.logCoeff * δ ^ (2 * order) ≤ lead (δ, hi) := by
          dsimp only [lead]
          have h1 : δ ^ (2 * order) ≤ δ ^ P.logNu := pow_le_pow_of_le_one hdp.le hd1.le P.logNu_le
          have h2 : 1 ≤ hi ^ P.logI := one_le_pow₀ ((le_max_right threshold 1).trans (hlow_thr.le.trans hlow_lt_hi.le))
          calc P.logCoeff * δ ^ (2 * order)
              ≤ P.logCoeff * δ ^ P.logNu := mul_le_mul_of_nonneg_left h1 hbp.le
            _ ≤ P.logCoeff * δ ^ P.logNu * hi ^ P.logI := le_mul_of_one_le_right (by positivity) h2
        have hR_lb : P.logCoeff / 2 * δ ^ (2 * order) < Route.reducedAvg s route laps δ hi := by
          have hL_pos : 0 < lead (δ, hi) := lt_of_lt_of_le (by positivity) hL_lb
          have h1 := (lt_div_iff₀ hL_pos).mp hrl
          calc P.logCoeff / 2 * δ ^ (2 * order) = (1 / 2) * (P.logCoeff * δ ^ (2 * order)) := by ring
            _ ≤ (1 / 2) * lead (δ, hi) := by gcongr
            _ < Route.reducedAvg s route laps δ hi := h1
        have hsmall_pow : δ ^ (2 * order + 1) < P.logCoeff / 2 * δ ^ (2 * order) := by
          rw [pow_succ]
          nlinarith [pow_pos hdp (2 * order)]
        exact (div_lt_one hRp).mpr (by linarith)
      obtain ⟨s0, hs0_icc, hQ_s0⟩ := intermediate_value_Icc' hlow_lt_hi.le
        (fun t ht => (hQ_info t ht).2.1.continuousAt.continuousWithinAt) ⟨hQ_hi.le, hQ_low.le⟩
      have hs0_gt : lowMark δ < s0 :=
        lt_of_le_of_ne hs0_icc.1 fun h => by rw [← h] at hQ_s0; linarith
      have hs0_lt : s0 < hi :=
        lt_of_le_of_ne hs0_icc.2 fun h => by rw [h] at hQ_s0; linarith
      have hs0_act_lt : action s0 < M0 * logWidth δ := by
        rw [← hhi_act]; exact action_strict (hlow_pos.trans hs0_gt) hs0_lt
      have hs0_dom : s0 ∈ dom eps :=
        ⟨⟨(le_max_left threshold 1).trans_lt (hlow_thr.trans hs0_gt),
          (lt_div_iff₀' (sq_pos_of_pos hdp)).mpr
            (hdep_ok s0 ((le_max_right threshold 1).trans (hlow_thr.le.trans hs0_gt.le)) hs0_act_lt.le)⟩,
          hs0_act_lt.le⟩
      obtain ⟨hgp0, hRp0, hGc0, hRc0, hper_cd2, _, hsp0, _, _, _, _, _⟩ := hdat s0 hs0_gt.le hs0_act_lt.le
      have hG_eq_R : Route.hatGain s route laps δ s0 = Route.reducedAvg s route laps δ s0 := by
        exact (div_eq_one_iff_eq hRp0.ne').mp hQ_s0
      have hsl_zero : route.periodHalfSlope laps δ s0 = 0 := by
        rw [hsp0.self_of_nhds, hG_eq_R, sub_self]
      have hsl_cd2 : ContDiffAt ℝ 2 (route.periodHalfSlope laps δ) s0 :=
        (hGc0.sub hRc0).congr_of_eventuallyEq hsp0
      have hd_sl_neg : deriv (route.periodHalfSlope laps δ) s0 < 0 := by
        have hfac : route.periodHalfSlope laps δ =ᶠ[𝓝 s0]
            fun t => Route.reducedAvg s route laps δ t * (Q t - 1) := by
          filter_upwards [hsp0, (hRc0.differentiableAt (by norm_num)).continuousAt.tendsto.eventually
            (Ioi_mem_nhds hRp0)] with t ht hRt
          dsimp only [Q, δ]; rw [ht]; field_simp [hRt.ne']
        rw [hfac.deriv_eq]
        have hd := ((hRc0.differentiableAt (by norm_num)).hasDerivAt.mul
          ((hQ_info s0 hs0_icc).2.1.hasDerivAt.sub_const 1)).deriv
        change deriv (Route.reducedAvg s route laps δ * fun t => Q t - 1) s0 < 0
        rw [hd, hQ_s0, sub_self, mul_zero, zero_add]
        exact mul_neg_of_pos_of_neg hRp0 (hQ_info s0 hs0_icc).2.2
      have hcrit1 : CriticalOrder (route.periodAt laps δ) s0 1 :=
        periodAt_criticalOrder_one_of_slope (hlow_pos.trans hs0_gt) (hsl_cd2.of_le (by norm_num))
          hsl_zero hd_sl_neg.ne
      have hnc : NegativeCurvature (route.periodAt laps δ) s0 :=
        ⟨(periodAt_critical_iff_slope (hlow_pos.trans hs0_gt)).mpr hsl_zero, by
          rw [periodAt_deriv2_of_slope_zero (hlow_pos.trans hs0_gt) (hsl_cd2.of_le (by norm_num)) hsl_zero]
          exact mul_neg_of_pos_of_neg (by have : 0 < s0 := hlow_pos.trans hs0_gt; positivity) hd_sl_neg⟩
      have hsign_lt : ∀ t ∈ dom eps, t < s0 → 0 < route.periodHalfSlope laps δ t := by
        intro t ht hts
        by_cases hlow : lowMark δ ≤ t
        · obtain ⟨_, hRt, _, _, _, _, hst, _, _, _, _, _⟩ := hdat t hlow ht.2
          have hQt : 1 < Q t := hQ_s0 ▸ hQ_anti ⟨hlow, hts.le.trans hs0_icc.2⟩ hs0_icc hts
          rw [hst.self_of_nhds]; linarith [(one_lt_div hRt).mp hQt]
        · push Not at hlow
          have ht0 : 0 < t := window.high.trans ht.1.1
          have hd_p := (hwk t ht.1).2.1 hlow.le
          rw [periodAt_deriv_eq_mul_slope ht0] at hd_p
          exact pos_of_mul_pos_right hd_p (by positivity)
      have hsign_gt : ∀ t ∈ dom eps, s0 < t → route.periodHalfSlope laps δ t < 0 := by
        intro t ht hst
        have hlow : lowMark δ ≤ t := hs0_gt.le.trans hst.le
        have hthi : t ≤ hi := by
          by_contra hgt; push Not at hgt
          have := action_strict hhi_pos hgt
          rw [hhi_act] at this; linarith [ht.2]
        obtain ⟨_, hRt, _, _, _, _, hsp, _, _, _, _, _⟩ := hdat t hlow ht.2
        have hQt : Q t < 1 := hQ_s0 ▸ hQ_anti hs0_icc ⟨hlow, hthi⟩ hst
        rw [hsp.self_of_nhds]; linarith [(div_lt_one hRt).mp hQt]
      refine ⟨s0, hs0_dom, hs0_gt, hs0_act_lt, hsl_zero, hd_sl_neg, hcrit1, hnc,
        hnc.isLocalMax hper_cd2, fun t ht => ?_, hsign_lt, hsign_gt⟩
      constructor
      · intro hzt; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hsign_lt t ht hlt).ne' hzt
        · exact (hsign_gt t ht hgt).ne hzt
      · rintro rfl; exact hsl_zero
    let sLog : ℝ → ℝ := fun eps => if h : ∃ s0, s0 ∈ dom eps ∧ lowMark (cubeRoot eps) < s0 ∧
        action s0 < M0 * logWidth (cubeRoot eps) ∧
        route.periodHalfSlope laps (cubeRoot eps) s0 = 0 ∧
        deriv (route.periodHalfSlope laps (cubeRoot eps)) s0 < 0 ∧
        CriticalOrder (route.periodAt laps (cubeRoot eps)) s0 1 ∧
        NegativeCurvature (route.periodAt laps (cubeRoot eps)) s0 ∧
        IsLocalMax (route.periodAt laps (cubeRoot eps)) s0 ∧
        (∀ t ∈ dom eps, route.periodHalfSlope laps (cubeRoot eps) t = 0 ↔ t = s0) ∧
        (∀ t ∈ dom eps, t < s0 → 0 < route.periodHalfSlope laps (cubeRoot eps) t) ∧
        (∀ t ∈ dom eps, s0 < t → route.periodHalfSlope laps (cubeRoot eps) t < 0)
      then h.choose else 1
    have hsLog_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        sLog eps ∈ dom eps ∧ lowMark (cubeRoot eps) < sLog eps ∧
        action (sLog eps) < M0 * logWidth (cubeRoot eps) ∧
        route.periodHalfSlope laps (cubeRoot eps) (sLog eps) = 0 ∧
        deriv (route.periodHalfSlope laps (cubeRoot eps)) (sLog eps) < 0 ∧
        CriticalOrder (route.periodAt laps (cubeRoot eps)) (sLog eps) 1 ∧
        NegativeCurvature (route.periodAt laps (cubeRoot eps)) (sLog eps) ∧
        IsLocalMax (route.periodAt laps (cubeRoot eps)) (sLog eps) ∧
        (∀ t ∈ dom eps, route.periodHalfSlope laps (cubeRoot eps) t = 0 ↔ t = sLog eps) ∧
        (∀ t ∈ dom eps, t < sLog eps → 0 < route.periodHalfSlope laps (cubeRoot eps) t) ∧
        (∀ t ∈ dom eps, sLog eps < t → route.periodHalfSlope laps (cubeRoot eps) t < 0) :=
      hex_ev.mono fun eps h => by dsimp only [sLog]; rw [dite_eq_left h]; exact h.choose_spec
    -- Asymptotic `action (sLog eps) / logWidth δ → 1 + P.logNu` via `built.factor_order`.
    refine ⟨sLog, ?_, hsLog_ev⟩
    have hscale_log : Scale (𝓝[>] (0 : ℝ)) cubeRoot sLog := by
      refine ⟨cubeRoot_limit.eventually eventually_mem_nhdsWithin,
        tendsto_atTop_mono' _ (hsLog_ev.mono fun _ h => h.2.1.le) (low_scale.recedes.comp cubeRoot_limit), ?_⟩
      refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
      · filter_upwards [cubeRoot_limit.eventually eventually_mem_nhdsWithin,
          (low_scale.recedes.comp cubeRoot_limit).eventually_gt_atTop 0, hsLog_ev] with eps hdp _ h
        exact ha.trans (mul_pos (sq_pos_of_pos hdp) (window.high.trans h.1.1.1))
      · filter_upwards [hlog_upper_depth b hb, hsLog_ev,
          (low_scale.recedes.comp cubeRoot_limit).eventually_ge_atTop 1] with eps hok h hlow
        exact hok (sLog eps) (hlow.trans h.2.1.le) h.2.2.1.le
    obtain ⟨basis⟩ := Airy.basis_exists
    have hret := (built.remaining_limit inputs.shape inputs.bias inputs.units basis).comp hscale_log.toward
    have hret_pos : 0 < returnGain fast slow fold height basis := returnGain_pos inputs.shape inputs.bias inputs.units basis
    have hfact := (built.factor_order inputs.shape inputs.bias inputs.units).comp hscale_log.toward
    have hGeq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        Route.hatGain s route laps (cubeRoot eps) (sLog eps) =
        Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) :=
      hsLog_ev.and (hscale_log.toward.eventually hslope) |>.mono fun eps ⟨h, hsl⟩ => by
        have := h.2.2.2.1; rw [hsl.1.self_of_nhds] at this; linarith
    have hlog_bare_rat : Tendsto (fun eps =>
        (Real.log (route.bare laps (cubeRoot eps, sLog eps)) - logWidth (cubeRoot eps)) /
        logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 (-(1 + (P.logNu : ℝ)))) := by
      have hlogR_rat : Tendsto (fun eps =>
          Real.log (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps)) / logWidth (cubeRoot eps))
          (𝓝[>] 0) (𝓝 (-(P.logNu : ℝ))) := by
        have h1 : Tendsto (fun eps =>
            (Real.log (P.logCoeff) - (P.logNu : ℝ) * logWidth (cubeRoot eps) +
              (P.logI : ℝ) * Real.log (sLog eps)) / logWidth (cubeRoot eps))
            (𝓝[>] 0) (𝓝 (-(P.logNu : ℝ))) := by
          have hc0 := tendsto_const_nhds (x := Real.log P.logCoeff) |>.div_atTop (logWidth_grows.comp cubeRoot_limit)
          have hlog_s : Tendsto (fun eps => Real.log (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 0) := by
            have hmaj : Tendsto (fun eps => Real.log ((M0 / kappa) * logWidth (cubeRoot eps)) /
                logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 0) := by
              have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
                by
                  have hl := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
                  refine hl.congr fun x => ?_
                  rw [Real.rpow_one]
              have h2 := hdiv.comp
                ((logWidth_grows.comp cubeRoot_limit).const_mul_atTop (div_pos hM0_pos kappa_pos))
              have h3 := h2.const_mul (M0 / kappa)
              rw [mul_zero] at h3
              refine h3.congr fun eps => ?_
              have hne : M0 / kappa ≠ 0 := (div_pos hM0_pos kappa_pos).ne'
              change (M0 / kappa) * (Real.log ((M0 / kappa) * logWidth (cubeRoot eps)) /
                ((M0 / kappa) * logWidth (cubeRoot eps))) =
                Real.log ((M0 / kappa) * logWidth (cubeRoot eps)) / logWidth (cubeRoot eps)
              field_simp [hne, kappa_pos.ne']
            refine squeeze_zero' ?_ ?_ hmaj
            · filter_upwards [(low_scale.recedes.comp cubeRoot_limit).eventually_ge_atTop 1, hsLog_ev,
                (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps hlow h hlw
              exact div_nonneg (Real.log_nonneg (hlow.trans h.2.1.le)) hlw.le
            · filter_upwards [(low_scale.recedes.comp cubeRoot_limit).eventually_ge_atTop 1, hsLog_ev,
                (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps hlow h hlw
              have hs1 : 1 ≤ sLog eps := hlow.trans h.2.1.le
              have hs_le : sLog eps ≤ (M0 / kappa) * logWidth (cubeRoot eps) := by
                have hle : kappa * sLog eps ≤ M0 * logWidth (cubeRoot eps) := by
                  have hsq : 1 ≤ √(sLog eps) := Real.one_le_sqrt.mpr hs1
                  calc kappa * sLog eps ≤ kappa * (sLog eps * √(sLog eps)) :=
                        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hsq) kappa_pos.le
                    _ = action (sLog eps) := rfl
                    _ ≤ M0 * logWidth (cubeRoot eps) := h.2.2.1.le
                rw [div_mul_eq_mul_div, le_div_iff₀' kappa_pos]; exact hle
              exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hs_le) hlw.le
          have hs_term := hlog_s.const_mul (P.logI : ℝ)
          rw [mul_zero] at hs_term
          have hsum := (hc0.sub (tendsto_const_nhds (x := (P.logNu : ℝ)))).add hs_term
          rw [zero_sub, add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [(logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps hlw
          dsimp only [Function.comp_apply] at hlw ⊢
          field_simp [hlw.ne']
        have hrat_to_log : Tendsto (fun eps =>
            Real.log (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) /
              lead (cubeRoot eps, sLog eps))) (𝓝[>] 0) (𝓝 0) := by
          have h := havg_lead.1.comp (tendsto_inf.mpr ⟨hscale_log.toward,
            tendsto_principal.mpr (hsLog_ev.mono fun _ h => h.2.2.1.le)⟩)
          have hl := h.log one_ne_zero
          rw [Real.log_one] at hl
          exact hl
        have hterm0 := hrat_to_log.div_atTop (logWidth_grows.comp cubeRoot_limit)
        have hsum := h1.add hterm0
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [hsLog_ev,
          cubeRoot_limit.eventually (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < delta from eventually_mem_nhdsWithin),
          (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0,
          hscale_log.toward.eventually hslope,
          (havg_lead.1.comp (tendsto_inf.mpr ⟨hscale_log.toward,
            tendsto_principal.mpr (hsLog_ev.mono fun _ h => h.2.2.1.le)⟩)).eventually (Ioi_mem_nhds zero_lt_one)]
          with eps h hdp hlw hsl hrat
        have hs0 : 0 < sLog eps := window.high.trans h.1.1.1
        have hLp : 0 < lead (cubeRoot eps, sLog eps) := mul_pos (mul_pos hbp (pow_pos hdp _)) (pow_pos hs0 _)
        have hRp : 0 < Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) := by
          have := mul_pos hrat hLp; dsimp only [Function.comp_apply] at this; rwa [div_mul_cancel₀ _ hLp.ne'] at this
        have hlogL : Real.log (lead (cubeRoot eps, sLog eps)) =
            Real.log P.logCoeff - (P.logNu : ℝ) * logWidth (cubeRoot eps) + (P.logI : ℝ) * Real.log (sLog eps) := by
          dsimp only [lead]; unfold logWidth
          rw [Real.log_mul (mul_pos hbp (pow_pos hdp _)).ne' (pow_pos hs0 _).ne',
            Real.log_mul hbp.ne' (pow_pos hdp _).ne', Real.log_pow, Real.log_pow, Real.log_inv]
          ring
        rw [← hlogL]; change Real.log (lead (cubeRoot eps, sLog eps)) / logWidth (cubeRoot eps) +
            Real.log (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps) /
              lead (cubeRoot eps, sLog eps)) / logWidth (cubeRoot eps) = _
        rw [← add_div, ← Real.log_mul hLp.ne' (div_pos hRp hLp).ne', mul_div_cancel₀ _ hLp.ne']
      have hG_rat := hGrat.comp hscale_log.toward
      have hraw_eq := hscale_log.toward.eventually (built.rawGain_eq_bare_mul_returnSlope inputs.shape inputs.bias)
      have hconst_log : Tendsto (fun eps =>
          (Real.log (Route.hatGain s route laps (cubeRoot eps) (sLog eps) /
              route.rawGain laps (cubeRoot eps) (sLog eps)) +
           Real.log (route.returnSlope laps (cubeRoot eps, sLog eps))) /
          logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 0) :=
        ((hG_rat.log one_ne_zero).add (hret.log hret_pos.ne')).div_atTop (logWidth_grows.comp cubeRoot_limit)
      have hsum := (hlogR_rat.sub hconst_log).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [show (-(P.logNu : ℝ) - 0) - 1 = -(1 + (P.logNu : ℝ)) by ring] at hsum
      refine hsum.congr' ?_
      filter_upwards [hsLog_ev, hGeq, hraw_eq,
        hscale_log.toward.eventually (built.factor_pos inputs.shape inputs.bias),
        hG_rat.eventually (Ioi_mem_nhds zero_lt_one),
        hret.eventually (Ioi_mem_nhds hret_pos),
        (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0]
        with eps h hgeq hraw hbp' hgr hsp hlw
      have hlog_eq : Real.log (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps)) -
          (Real.log (Route.hatGain s route laps (cubeRoot eps) (sLog eps) /
              route.rawGain laps (cubeRoot eps) (sLog eps)) +
           Real.log (route.returnSlope laps (cubeRoot eps, sLog eps))) =
          Real.log (route.bare laps (cubeRoot eps, sLog eps)) := by
        have hrw : Route.hatGain s route laps (cubeRoot eps) (sLog eps) =
            (Route.hatGain s route laps (cubeRoot eps) (sLog eps) /
              route.rawGain laps (cubeRoot eps) (sLog eps)) *
            route.returnSlope laps (cubeRoot eps, sLog eps) *
            route.bare laps (cubeRoot eps, sLog eps) := by
          have hrg_ne : route.rawGain laps (cubeRoot eps) (sLog eps) ≠ 0 := by
            rw [hraw]; exact mul_ne_zero (ne_of_gt hbp') (ne_of_gt hsp)
          rw [mul_assoc, mul_comm (route.returnSlope laps (cubeRoot eps, sLog eps)), ← hraw, div_mul_cancel₀ _ hrg_ne]
        have h1 := congrArg Real.log hrw
        dsimp only [Function.comp_apply] at hgr hsp hbp'
        have hbp'' : 0 < route.bare laps (cubeRoot eps, sLog eps) := hbp'
        have hsp'' : 0 < route.returnSlope laps (cubeRoot eps, sLog eps) := hsp
        rw [Real.log_mul (mul_pos hgr hsp'').ne' hbp''.ne', Real.log_mul hgr.ne' hsp''.ne'] at h1
        rw [← hgeq, h1]; ring
      change Real.log (Route.reducedAvg s route laps (cubeRoot eps) (sLog eps)) / logWidth (cubeRoot eps) -
          (Real.log (Route.hatGain s route laps (cubeRoot eps) (sLog eps) /
              route.rawGain laps (cubeRoot eps) (sLog eps)) +
           Real.log (route.returnSlope laps (cubeRoot eps, sLog eps))) / logWidth (cubeRoot eps) - 1 =
          (Real.log (route.bare laps (cubeRoot eps, sLog eps)) - logWidth (cubeRoot eps)) / logWidth (cubeRoot eps)
      rw [← sub_div, hlog_eq]; dsimp only [Function.comp_apply] at hlw; field_simp [hlw.ne']
    have hres := hlog_bare_rat.div hfact (by norm_num : (-1 : ℝ) ≠ 0)
    rw [div_neg, div_one, neg_neg] at hres
    refine hres.congr' ?_
    filter_upwards [hsLog_ev, (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0,
      hfact.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with eps h hlw hfn
    have hact_p : 0 < action (sLog eps) := action_pos (window.high.trans h.1.1.1)
    dsimp only [Function.comp_apply] at hlw hfn ⊢
    have hnum_ne : Real.log (route.bare laps (cubeRoot eps, sLog eps)) - logWidth (cubeRoot eps) ≠ 0 := by
      intro hz
      have heq_b : onBranch laps route.eta (bareFactor fast slow fold) (cubeRoot eps) (sLog eps) =
          route.bare laps (cubeRoot eps, sLog eps) := rfl
      have heq_lw : Real.log (cubeRoot eps)⁻¹ = logWidth (cubeRoot eps) := rfl
      rw [heq_b, heq_lw, hz, zero_div] at hfn; linarith
    have heq_b : onBranch laps route.eta (bareFactor fast slow fold) (cubeRoot eps) (sLog eps) =
        route.bare laps (cubeRoot eps, sLog eps) := rfl
    have heq_lw : Real.log (cubeRoot eps)⁻¹ = logWidth (cubeRoot eps) := rfl
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [heq_b, heq_lw]
    field_simp [hlw.ne', hact_p.ne', hnum_ne]

end LongestPeriod.Passage

/-! ### Part 4: Algebraic edge windows, subsequence exclusion, Proposition 16, and Section 6.2 -/

namespace LongestPeriod.Passage

/-- A small helper: `3 * e.hAlpha < 2 * order + 1` for every relevant Newton edge. -/
theorem NewtonEdge.three_hAlpha_lt {order : ℕ} {coeff : ℝ} {P : PeriodPolyData order coeff}
    (e : NewtonEdge order coeff P) : 3 * e.hAlpha < (2 * order + 1 : ℝ) := by
  have h1 : e.hAlpha ≤ e.alpha * (order : ℝ) := by
    cases h : e.has1 with
    | true => exact (e.h1_eq h).symm.le
    | false => exact (e.h1_gt h).le
  have h2 : e.alpha * (order : ℝ) ≤ (2 / 3 : ℝ) * (order : ℝ) :=
    mul_le_mul_of_nonneg_right e.alpha_lt.le (Nat.cast_nonneg _)
  linarith

/-- Uniform `C²` convergence on a compact interval `[u₁, u₂] ⊂ (0, ∞)` of
`u ↦ periodHalfSlope (ε^α u / δ²) / ε^{h_α}` to `-e.poly u` (equation `(6.5)`). -/
theorem Assembled.edge_window_C2 {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    {u1 u2 : ℝ} (hu1 : 0 < u1) (hu12 : u1 ≤ u2) :
    let g : ℝ → ℝ → ℝ := fun eps u =>
      route.periodHalfSlope laps (cubeRoot eps) (eps ^ e.alpha * u / cubeRoot eps ^ 2) / eps ^ e.hAlpha
    ∀ η > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc u1 u2,
      ContDiffAt ℝ 2 (g eps) u ∧
      |g eps u + e.poly u| ≤ η ∧
      |deriv (g eps) u + deriv e.poly u| ≤ η ∧
      |deriv (deriv (g eps)) u + deriv (deriv e.poly) u| ≤ η := by
  intro g η hη
  let P := s.periodPoly terms
  have hc : 0 < coeff := inputs.positive
  have hslope := Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac
  have havg := (Assembled.average_leading_higher built inputs s sb series fac).2.2
  obtain ⟨L, hL, hsuper⟩ := Assembled.hatGain_superpoly built inputs.shape inputs.bias inputs.units s sb fac (2 * order + 1)
  have hM0_gap : 0 < (2 * order + 1 : ℝ) - 3 * e.hAlpha := by linarith [e.three_hAlpha_lt]
  -- Maximum of `e.scalePoly` on `[u1, u2]`.
  let M_sc : ℝ := |coeff| * u2 ^ order + |P.betaCoeff| * u2 ^ P.mBeta + |P.gammaCoeff|
  let M_sc2 : ℝ := |coeff| * ((order : ℝ) ^ 2 + 1) * u2 ^ order +
    |P.betaCoeff| * ((P.mBeta : ℝ) ^ 2 + 1) * u2 ^ P.mBeta + |P.gammaCoeff|
  have hu2_pos : 0 < u2 := hu1.trans_le hu12
  have hMsc_nn : 0 ≤ M_sc := by dsimp [M_sc]; positivity
  have hMsc2_nn : 0 ≤ M_sc2 := by dsimp [M_sc2]; positivity
  have hMsc_add_pos : 0 < M_sc + 1 := by linarith
  let η_log : ℝ := η * min (u1 ^ 2 / 2) (min u1 1)
  have hη_log_pos : 0 < η_log := by
    dsimp [η_log]; exact mul_pos hη (lt_min (by positivity) (lt_min hu1 zero_lt_one))
  -- Combine `hslope`, `hsuper`, `havg` into a single `escaping` event.
  have hcomb : ∀ᶠ data in escaping,
      (∀ᶠ t in 𝓝 data.2, route.periodHalfSlope laps data.1 t =
        Route.hatGain s route laps data.1 t - Route.reducedAvg s route laps data.1 t) ∧
      ContDiffAt ℝ 2 (Route.hatGain s route laps data.1) data.2 ∧
      ContDiffAt ℝ 2 (Route.reducedAvg s route laps data.1) data.2 ∧
      (∀ k ≤ 2, logOp^[k] (route.periodHalfSlope laps data.1) data.2 =
        logOp^[k] (Route.hatGain s route laps data.1) data.2 -
        logOp^[k] (Route.reducedAvg s route laps data.1) data.2) ∧
      (L * Real.log (1 / data.1) ≤ depthPower data.2 →
        ∀ k ≤ 2, |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤ data.1 ^ (2 * order + 1)) ∧
      (Finset.range 3).sup' ⟨0, by simp⟩ (fun k =>
        |logOp^[k] (fun t => Route.reducedAvg s route laps data.1 t -
          P.polyPi (data.1 ^ 2 * t) (data.1 ^ 3)) data.2| /
        P.scaleV (data.1 ^ 2 * data.2) (data.1 ^ 3)) ≤ η_log / (3 * (M_sc + 1)) := by
    filter_upwards [hslope, hsuper,
      havg.eventually (Iic_mem_nhds (by dsimp [M_sc]; positivity : 0 < η_log / (3 * (M_sc + 1))))]
      with data hsl hsup hav
    exact ⟨hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2, hsup, hav⟩
  obtain ⟨⟨width, thr, dep⟩, ⟨hw, ht, hd⟩, hall⟩ := escaping_basis.eventually_iff.mp hcomb
  -- Compute gap from `edge_polyPi_C2` at `eps = 1` (gap doesn't depend on `eps`).
  have hgap_pos : 0 < min (if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha)
      (min (if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1)
           (if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1)) :=
    (e.edge_polyPi_C2 zero_lt_one le_rfl hu1 hu12).1
  let gap := min (if e.has1 then 1 else e.alpha * (order : ℝ) - e.hAlpha)
    (min (if e.has2 then 1 else if P.hasBeta then 1 + e.alpha * (P.mBeta : ℝ) - e.hAlpha else 1)
         (if e.has3 then 1 else if P.hasGamma then (P.pGamma + 1 : ℝ) - e.hAlpha else 1))
  -- Limits showing `eps^α u / δ²` stays inside the wedge and satisfies `depthPower ≥ L * log(1/δ)`.
  have hpow_neg : 0 < 2 / 3 - e.alpha := by linarith [e.alpha_lt]
  have hs_low_top : Tendsto (fun eps : ℝ => eps ^ e.alpha * u1 / cubeRoot eps ^ 2) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun eps : ℝ => eps ^ (-(2 / 3 - e.alpha)) * u1) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_atTop hpow_neg).comp tendsto_inv_nhdsGT_zero).atTop_mul_const hu1 |>.congr' <|
        Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => by
          dsimp only [Function.comp_apply]
          rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]
    refine h1.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
    dsimp only; rw [cubeRoot]
    rw [← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
      mul_div_right_comm, ← Real.rpow_sub heps]
    congr 2; ring
  have hd_hi_zero : Tendsto (fun eps : ℝ => eps ^ e.alpha * u2) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const u2
    rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
    exact h.congr fun _ => rfl
  have hdp_big : ∀ᶠ eps in 𝓝[>] (0 : ℝ), L * Real.log (1 / cubeRoot eps) ≤
      depthPower (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) := by
    have hpos_exp : 0 < (3 / 2 : ℝ) * (2 / 3 - e.alpha) := by linarith
    have hrat : Tendsto (fun eps : ℝ => L * Real.log (1 / cubeRoot eps) /
        depthPower (eps ^ e.alpha * u1 / cubeRoot eps ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hmaj : Tendsto (fun eps : ℝ => (L / (3 * u1 ^ (3 / 2 : ℝ))) *
          (Real.log eps⁻¹ / (eps⁻¹) ^ ((3 / 2 : ℝ) * (2 / 3 - e.alpha)))) (𝓝[>] 0) (𝓝 0) := by
        have hl := isLittleO_log_rpow_atTop hpos_exp
        have h := (hl.tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero).const_mul (L / (3 * u1 ^ (3 / 2 : ℝ)))
        rw [mul_zero] at h
        exact h.congr fun _ => rfl
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [self_mem_nhdsWithin,
          cubeRoot_limit.eventually (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)),
          cubeRoot_limit.eventually (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from eventually_mem_nhdsWithin)]
          with eps (heps : 0 < eps) hd1 hdp
        have hln : 0 ≤ Real.log (1 / cubeRoot eps) := Real.log_nonneg (one_le_div hdp |>.mpr hd1.le)
        exact div_nonneg (mul_nonneg hL.le hln) (by unfold depthPower; positivity)
      · filter_upwards [self_mem_nhdsWithin,
          cubeRoot_limit.eventually (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from eventually_mem_nhdsWithin)]
          with eps (heps : 0 < eps) hdp
        have hlog_eq : Real.log (1 / cubeRoot eps) = Real.log eps⁻¹ / 3 := by
          rw [cubeRoot, one_div, Real.log_inv, Real.log_rpow heps, Real.log_inv]; ring
        have hdp_eq : depthPower (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) =
            u1 ^ (3 / 2 : ℝ) * (eps⁻¹) ^ ((3 / 2 : ℝ) * (2 / 3 - e.alpha)) := by
          have hs_p : 0 < eps ^ e.alpha * u1 / cubeRoot eps ^ 2 := by positivity
          have hs_eq : eps ^ e.alpha * u1 / cubeRoot eps ^ 2 = u1 * (eps⁻¹) ^ (2 / 3 - e.alpha) := by
            rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
              mul_div_right_comm, ← Real.rpow_sub heps, Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]
            ring_nf
          unfold depthPower
          rw [show (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) * √(eps ^ e.alpha * u1 / cubeRoot eps ^ 2) =
              (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) ^ (3 / 2 : ℝ) by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_p, Real.rpow_one, ← Real.sqrt_eq_rpow],
            hs_eq, Real.mul_rpow hu1.le (Real.rpow_pos_of_pos (inv_pos.mpr heps) _).le,
            ← Real.rpow_mul (inv_pos.mpr heps).le, mul_comm (2 / 3 - e.alpha)]
        rw [hlog_eq, hdp_eq]
        exact le_of_eq (by ring)
    filter_upwards [hrat.eventually (Iic_mem_nhds zero_lt_one), self_mem_nhdsWithin] with eps hle (heps : 0 < eps)
    have hs_p : 0 < eps ^ e.alpha * u1 / cubeRoot eps ^ 2 := by
      have : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      positivity
    have hdp_pos : 0 < depthPower (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) := by
      unfold depthPower; positivity
    exact (div_le_one hdp_pos).mp hle
  have hgap_small : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps ^ gap * M_sc ≤ 1 ∧
      eps ^ gap * M_sc2 ≤ η_log / 3 := by
    have ht : Tendsto (fun eps : ℝ => eps ^ gap) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 gap (Or.inr hgap_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      rw [Real.zero_rpow hgap_pos.ne'] at h
      exact h.congr fun _ => rfl
    have ht1 : Tendsto (fun eps : ℝ => eps ^ gap * M_sc) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const M_sc
    have ht2 : Tendsto (fun eps : ℝ => eps ^ gap * M_sc2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const M_sc2
    exact (ht1.eventually (Iic_mem_nhds zero_lt_one)).and (ht2.eventually (Iic_mem_nhds (by positivity)))
  have hG_small : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      cubeRoot eps ^ (2 * order + 1) / eps ^ e.hAlpha ≤ η_log / 3 := by
    have ht : Tendsto (fun eps : ℝ => eps ^ (((2 * order + 1 : ℝ) - 3 * e.hAlpha) / 3)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (((2 * order + 1 : ℝ) - 3 * e.hAlpha) / 3)
        (Or.inr (by positivity))).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      rw [Real.zero_rpow (by positivity)] at h
      exact h.congr fun _ => rfl
    filter_upwards [self_mem_nhdsWithin, ht.eventually (Iic_mem_nhds (by positivity : 0 < η_log / 3))]
      with eps (heps : 0 < eps) hle
    have heq : cubeRoot eps ^ (2 * order + 1) / eps ^ e.hAlpha =
        eps ^ (((2 * order + 1 : ℝ) - 3 * e.hAlpha) / 3) := by
      rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹), ← Real.rpow_mul heps.le, ← Real.rpow_sub heps]
      congr 1; push_cast; ring
    rwa [heq]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    cubeRoot_limit.eventually (Ioo_mem_nhdsGT hw),
    hs_low_top.eventually_gt_atTop (max thr 1),
    hd_hi_zero.eventually (Iio_mem_nhds hd),
    hdp_big, hgap_small, hG_small]
    with eps (heps : 0 < eps) heps1 htiny hlow hhi hdp_ok ⟨hgs1, hgs2⟩ hGs
  intro u hu
  let δ := cubeRoot eps
  have hδ_pos : 0 < δ := htiny.1
  let c_sc : ℝ := eps ^ e.alpha / δ ^ 2
  have hc_pos : 0 < c_sc := by positivity
  let t_u : ℝ := c_sc * u
  have htu_eq : t_u = eps ^ e.alpha * u / δ ^ 2 := by dsimp [t_u, c_sc]; ring
  have htu_ge : eps ^ e.alpha * u1 / δ ^ 2 ≤ t_u := by
    rw [htu_eq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.1 (by positivity)) (sq_nonneg _)
  have htu_gt : thr < t_u := (le_max_left thr 1).trans_lt (hlow.trans_le htu_ge)
  have htu_pos : 0 < t_u := (lt_of_lt_of_le (by linarith [le_max_right thr 1]) (hlow.le.trans htu_ge))
  have hd_u_eq : δ ^ 2 * t_u = eps ^ e.alpha * u := by rw [htu_eq]; field_simp [hδ_pos.ne']
  have hd_u_lt : δ ^ 2 * t_u < dep := by
    rw [hd_u_eq]
    exact (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_lt hhi
  have hdata := hall (x := (δ, t_u)) ⟨htiny, htu_gt, mul_pos (sq_pos_of_pos hδ_pos) htu_pos, hd_u_lt⟩
  obtain ⟨hsp_ev, hGc, hRc, hsub_log, hsup, hav⟩ := hdata
  have hdp_u : L * Real.log (1 / δ) ≤ depthPower t_u := by
    refine hdp_ok.trans ?_
    unfold depthPower
    exact mul_le_mul htu_ge (Real.sqrt_le_sqrt htu_ge) (Real.sqrt_nonneg _) htu_pos.le
  have hsl_cd : ContDiffAt ℝ 2 (route.periodHalfSlope laps δ) t_u :=
    (hGc.sub hRc).congr_of_eventuallyEq hsp_ev
  have hg_cd : ContDiffAt ℝ 2 (g eps) u := by
    have hcomp : ContDiffAt ℝ 2 (fun v => route.periodHalfSlope laps δ (c_sc * v) / eps ^ e.hAlpha) u :=
      (hsl_cd.comp u (contDiffAt_const.mul contDiffAt_id)).div_const _
    refine hcomp.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp [g, c_sc, δ]; ring_nf
  have hsum_cd : ContDiffAt ℝ 2 (fun v => g eps v + e.poly v) u :=
    hg_cd.add (e.poly_contDiff.of_le (by simp) |>.contDiffAt)
  -- Bound `|logOp^[k] (g eps + e.poly) u| ≤ η_log` for `k ≤ 2`.
  have hlog_bd : ∀ k ≤ 2, |logOp^[k] (fun v => g eps v + e.poly v) u| ≤ η_log := by
    intro k hk
    have hP_cd : ContDiffAt ℝ 2 (fun v => P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) u :=
      ((((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow order)).add
        (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow P.mBeta))).add
        contDiffAt_const).div_const _)
    have hred_cd : ContDiffAt ℝ 2 (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha) u :=
      (hRc.comp u (contDiffAt_const.mul contDiffAt_id)).div_const _
    have hhat_cd : ContDiffAt ℝ 2 (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) u :=
      (hGc.comp u (contDiffAt_const.mul contDiffAt_id)).div_const _
    have hpoly_cd : ContDiffAt ℝ 2 e.poly u := e.poly_contDiff.of_le (by simp) |>.contDiffAt
    have hsplit : (fun v => g eps v + e.poly v) =ᶠ[𝓝 u]
        fun v => (Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) -
          (Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
            P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) -
          (P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v) := by
      have harg_t : Tendsto (fun v : ℝ => c_sc * v) (𝓝 u) (𝓝 t_u) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      filter_upwards [harg_t.eventually hsp_ev] with v hv
      dsimp only [g]
      rw [show eps ^ e.alpha * v / δ ^ 2 = c_sc * v by dsimp [c_sc]; ring, hv]
      ring
    have heq_logOp : logOp^[k] (fun v => g eps v + e.poly v) u =
        logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) u -
        logOp^[k] (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
            P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) u -
        logOp^[k] (fun v => P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v) u := by
      rw [(logOp_iter_congr hsplit k).eq_of_nhds,
        logOp_iter_sub_cd (hhat_cd.sub (hred_cd.sub hP_cd)) (hP_cd.sub hpoly_cd) hk,
        logOp_iter_sub_cd hhat_cd (hred_cd.sub hP_cd) hk]
    rw [heq_logOp]
    have h1 : |logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) u| ≤ η_log / 3 := by
      have hmul : logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) u =
          logOp^[k] (Route.hatGain s route laps δ) t_u / eps ^ e.hAlpha := by
        have hcomp_eq : logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v)) u =
            logOp^[k] (Route.hatGain s route laps δ) t_u :=
          logOp_iter_comp_mul_const c_sc (hGc.of_le (by exact_mod_cast hk)) (k := k)
        calc logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) u
            = logOp^[k] (fun v => (eps ^ e.hAlpha)⁻¹ * Route.hatGain s route laps δ (c_sc * v)) u := by
                rw [show (fun v => Route.hatGain s route laps δ (c_sc * v) / eps ^ e.hAlpha) =
                  fun v => (eps ^ e.hAlpha)⁻¹ * Route.hatGain s route laps δ (c_sc * v) by funext v; ring]
          _ = (eps ^ e.hAlpha)⁻¹ * logOp^[k] (fun v => Route.hatGain s route laps δ (c_sc * v)) u :=
                logOp_iter_const_mul_cd _ (hGc.comp u (contDiffAt_const.mul contDiffAt_id)) hk
          _ = (eps ^ e.hAlpha)⁻¹ * logOp^[k] (Route.hatGain s route laps δ) t_u := by rw [hcomp_eq]
          _ = logOp^[k] (Route.hatGain s route laps δ) t_u / eps ^ e.hAlpha := by ring
      rw [hmul, abs_div, abs_of_pos (Real.rpow_pos_of_pos heps _)]
      exact (div_le_div_of_nonneg_right (hsup hdp_u k hk) (Real.rpow_pos_of_pos heps _).le).trans hGs
    have h2 : |logOp^[k] (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
        P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) u| ≤ η_log / 3 := by
      have hmul : logOp^[k] (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
          P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) u =
          logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u /
            eps ^ e.hAlpha := by
        have hP_t : ContDiffAt ℝ 2 (fun t => P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u :=
          ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow order)).add
            (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).pow P.mBeta))).add contDiffAt_const
        have hfn_eq : (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
            P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) =
            fun v => (eps ^ e.hAlpha)⁻¹ *
              ((fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) (c_sc * v)) := by
          funext v; dsimp only
          have h1' : δ ^ 2 * (c_sc * v) = eps ^ e.alpha * v := by dsimp [c_sc]; field_simp [hδ_pos.ne']
          have h2' : δ ^ 3 = eps := cubeRoot_cube heps
          rw [h1', h2']; ring
        have hcomp_eq :
            logOp^[k] (fun v => (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) (c_sc * v)) u =
            logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u :=
          logOp_iter_comp_mul_const c_sc ((hRc.sub hP_t).of_le (by exact_mod_cast hk)) (k := k)
        calc logOp^[k] (fun v => Route.reducedAvg s route laps δ (c_sc * v) / eps ^ e.hAlpha -
                P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha) u
            = logOp^[k] (fun v => (eps ^ e.hAlpha)⁻¹ *
                ((fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) (c_sc * v))) u := by
                rw [hfn_eq]
          _ = (eps ^ e.hAlpha)⁻¹ * logOp^[k] (fun v =>
                (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) (c_sc * v)) u :=
                logOp_iter_const_mul_cd _ ((hRc.sub hP_t).comp u (contDiffAt_const.mul contDiffAt_id)) hk
          _ = (eps ^ e.hAlpha)⁻¹ * logOp^[k] (fun t =>
                Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u := by rw [hcomp_eq]
          _ = logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u /
                eps ^ e.hAlpha := by ring
      rw [hmul, abs_div, abs_of_pos (Real.rpow_pos_of_pos heps _)]
      have hV_pos : 0 < P.scaleV (δ ^ 2 * t_u) (δ ^ 3) := P.scaleV_pos hc.ne' (by positivity) (by positivity)
      have hV_bd : P.scaleV (eps ^ e.alpha * u) eps / eps ^ e.hAlpha ≤ M_sc + 1 := by
        have hedge := (e.edge_polyPi_C2 heps heps1.le hu1 hu12).2 u hu k hk
        have hsp_le : e.scalePoly u ≤ M_sc := by
          unfold NewtonEdge.scalePoly; dsimp only [M_sc]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · split_ifs
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu1.trans_le hu.1).le hu.2 order) (abs_nonneg _)
            · positivity
          · split_ifs
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu1.trans_le hu.1).le hu.2 P.mBeta) (abs_nonneg _)
            · positivity
          · split_ifs
            · exact le_rfl
            · positivity
        have hsub := (abs_le.mp hedge.2).2
        linarith
      have hle_sup := Finset.le_sup' (fun j =>
        |logOp^[j] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u| /
        P.scaleV (δ ^ 2 * t_u) (δ ^ 3)) (Finset.mem_range.mpr (by omega : k < 3))
      have hd_eq2 : δ ^ 3 = eps := cubeRoot_cube heps
      calc |logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u| / eps ^ e.hAlpha
          = (P.scaleV (eps ^ e.alpha * u) eps / eps ^ e.hAlpha) *
            (|logOp^[k] (fun t => Route.reducedAvg s route laps δ t - P.polyPi (δ ^ 2 * t) (δ ^ 3)) t_u| /
              P.scaleV (δ ^ 2 * t_u) (δ ^ 3)) := by rw [hd_u_eq, hd_eq2] at hV_pos ⊢; field_simp [hV_pos.ne']
        _ ≤ (M_sc + 1) * (η_log / (3 * (M_sc + 1))) :=
            mul_le_mul hV_bd (hle_sup.trans hav) (by positivity) hMsc_add_pos.le
        _ = η_log / 3 := by field_simp [hMsc_add_pos.ne']
    have h3 : |logOp^[k] (fun v => P.polyPi (eps ^ e.alpha * v) eps / eps ^ e.hAlpha - e.poly v) u| ≤ η_log / 3 :=
      ((e.edge_polyPi_C2 heps heps1.le hu1 hu12).2 u hu k hk).1.trans hgs2
    calc _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ η_log / 3 + η_log / 3 + η_log / 3 := add_le_add (add_le_add h1 h2) h3
      _ = η_log := by ring
  have hdb := deriv_bounds_of_logOp hu1 hu.1 hsum_cd
    (by simpa only [logOp_zero] using hlog_bd 0 (by omega))
    (by exact hlog_bd 1 (by omega))
    (hlog_bd 2 (by omega))
  have hd1_eq : deriv (fun v => g eps v + e.poly v) u = deriv (g eps) u + deriv e.poly u :=
    ((hg_cd.differentiableAt (by simp)).hasDerivAt.add
      (e.poly_contDiff.differentiable (by simp) u).hasDerivAt).deriv
  have hd2_eq : deriv (deriv (fun v => g eps v + e.poly v)) u =
      deriv (deriv (g eps)) u + deriv (deriv e.poly) u := by
    have heq_d : deriv (fun v => g eps v + e.poly v) =ᶠ[𝓝 u] fun v => deriv (g eps) v + deriv e.poly v := by
      filter_upwards [hg_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with v hv
      exact ((hv.differentiableAt (by simp)).hasDerivAt.add
        (e.poly_contDiff.differentiable (by simp) v).hasDerivAt).deriv
    rw [heq_d.deriv_eq]
    have hg1 : ContDiffAt ℝ 1 (deriv (g eps)) u := contDiffAt_deriv_nat (n := 1) (by simpa using hg_cd)
    have hp1 : DifferentiableAt ℝ (deriv e.poly) u :=
      (contDiff_infty_iff_deriv.mp e.poly_contDiff).2.differentiable (by simp) u
    exact ((hg1.differentiableAt one_ne_zero).hasDerivAt.add hp1.hasDerivAt).deriv
  have hmin1 : min (u1 ^ 2 / 2) (min u1 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hmin2 : min (u1 ^ 2 / 2) (min u1 1) ≤ u1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : min (u1 ^ 2 / 2) (min u1 1) ≤ u1 ^ 2 / 2 := min_le_left _ _
  have hη_le1 : η_log ≤ η := by
    calc η_log = η * min (u1 ^ 2 / 2) (min u1 1) := rfl
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hmin1 hη.le
      _ = η := mul_one η
  have hη_le2 : η_log ≤ η * u1 := mul_le_mul_of_nonneg_left hmin2 hη.le
  have hη_le3 : 2 * η_log ≤ η * u1 ^ 2 := by
    calc 2 * η_log = 2 * (η * min (u1 ^ 2 / 2) (min u1 1)) := rfl
      _ ≤ 2 * (η * (u1 ^ 2 / 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin3 hη.le) (by norm_num)
      _ = η * u1 ^ 2 := by ring
  refine ⟨hg_cd, hdb.1.trans hη_le1, ?_, ?_⟩
  · rw [← hd1_eq]; exact hdb.2.1.trans ((div_le_iff₀ hu1).mpr hη_le2)
  · rw [← hd2_eq]; exact hdb.2.2.trans ((div_le_iff₀ (sq_pos_of_pos hu1)).mpr hη_le3)

end LongestPeriod.Passage

namespace LongestPeriod.Passage

/-- Convert `deriv` of the rescaled function `g(u) = periodHalfSlope (ε^α u / δ²) / ε^{h_α}`
into `deriv` of `periodHalfSlope` at `s = ε^α u / δ²`. -/
theorem deriv_rescale_slope {fast slow : ℝ → ℝ} {fold height : ℝ}
    {route : Route fast slow fold height} {laps : Plane → Lap}
    {eps α hα u : ℝ} (heps : 0 < eps) :
    let δ := cubeRoot eps
    let c_sc := eps ^ α / δ ^ 2
    let g := fun v => route.periodHalfSlope laps δ (eps ^ α * v / δ ^ 2) / eps ^ hα
    deriv g u = (c_sc / eps ^ hα) * deriv (route.periodHalfSlope laps δ) (c_sc * u) := by
  intro δ c_sc g
  have h1 : g = fun v => (eps ^ hα)⁻¹ * route.periodHalfSlope laps δ (c_sc * v) := by
    funext v; dsimp only [g, c_sc]; rw [div_eq_inv_mul, mul_div_right_comm]
  rw [h1]
  have hd_arg : HasDerivAt (fun v : ℝ => c_sc * v) c_sc u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul c_sc
  by_cases hdiff : DifferentiableAt ℝ (route.periodHalfSlope laps δ) (c_sc * u)
  · have h := ((hdiff.hasDerivAt.comp u hd_arg).const_mul (eps ^ hα)⁻¹).deriv
    change deriv (fun v => (eps ^ hα)⁻¹ * (route.periodHalfSlope laps δ ∘ HMul.hMul c_sc) v) u = _ at h
    rw [show (fun v => (eps ^ hα)⁻¹ * route.periodHalfSlope laps δ (c_sc * v)) =
      fun v => (eps ^ hα)⁻¹ * (route.periodHalfSlope laps δ ∘ HMul.hMul c_sc) v from rfl, h]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun v => (eps ^ hα)⁻¹ * route.periodHalfSlope laps δ (c_sc * v)) u := by
      intro hc
      have hδ : 0 < δ := Real.rpow_pos_of_pos heps _
      have hc_ne : c_sc ≠ 0 := by dsimp [c_sc]; positivity
      have he_ne : (eps ^ hα)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos heps _).ne'
      have harg_d : DifferentiableAt ℝ (fun w : ℝ => c_sc⁻¹ * w) (c_sc * u) :=
        differentiableAt_id.const_mul c_sc⁻¹
      have hc' : DifferentiableAt ℝ (fun v => (eps ^ hα)⁻¹ * route.periodHalfSlope laps δ (c_sc * v)) (c_sc⁻¹ * (c_sc * u)) := by
        rwa [inv_mul_cancel_left₀ hc_ne]
      have h2 : DifferentiableAt ℝ (fun w => eps ^ hα * ((eps ^ hα)⁻¹ *
          route.periodHalfSlope laps δ (c_sc * (c_sc⁻¹ * w)))) (c_sc * u) :=
        (hc'.comp (c_sc * u) harg_d).const_mul (eps ^ hα)
      refine hdiff (h2.congr_of_eventuallyEq (.of_forall fun w => ?_))
      field_simp [hc_ne, (Real.rpow_pos_of_pos heps hα).ne']
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff, mul_zero]

/-- On any compact interval `[u₁, u₂]` containing a simple root `u₀` of `e.poly` (with `e.poly'`
strictly nonzero and opposite endpoint signs), for all small `eps > 0` there is a unique zero
`s*` of `periodHalfSlope` with `d(s*) / eps^α ∈ [u₁, u₂]`, it is simple (`CriticalOrder = 1`),
and its second derivative has the opposite sign of `e.poly'(u₀)`. -/
theorem Assembled.alg_simple_root_count {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    {u0 r : ℝ} (_hu0 : 0 < u0) (_hr : 0 < r) (hru : r < u0)
    (hz0 : e.poly u0 = 0) (hd_ne : deriv e.poly u0 ≠ 0) :
    ∀ ρ ∈ Ioo 0 r, ∃ r0 ∈ Ioo 0 ρ, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let δ := cubeRoot eps
      ∃ s1, δ ^ 2 * s1 / eps ^ e.alpha ∈ Ioo (u0 - r0) (u0 + r0) ∧
        route.periodHalfSlope laps δ s1 = 0 ∧
        CriticalOrder (route.periodAt laps δ) s1 1 ∧
        (0 < deriv e.poly u0 →
          deriv (route.periodHalfSlope laps δ) s1 < 0 ∧
          NegativeCurvature (route.periodAt laps δ) s1 ∧
          IsLocalMax (route.periodAt laps δ) s1) ∧
        (deriv e.poly u0 < 0 →
          0 < deriv (route.periodHalfSlope laps δ) s1 ∧
          0 < deriv (deriv (route.periodAt laps δ)) s1 ∧
          ¬ IsLocalMax (route.periodAt laps δ) s1) ∧
        ∀ t, δ ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) →
          (route.periodHalfSlope laps δ t = 0 ↔ t = s1) := by
  intro ρ hρ
  have h1_cd : Continuous (deriv e.poly) :=
    (contDiff_infty_iff_deriv.mp e.poly_contDiff).2.continuous
  have hpos_sign : ∀ᶠ u in 𝓝 u0,
      (0 < deriv e.poly u0 → deriv e.poly u0 / 2 < deriv e.poly u) ∧
      (deriv e.poly u0 < 0 → deriv e.poly u < deriv e.poly u0 / 2) := by
    rcases lt_or_gt_of_ne hd_ne with hdn | hdp
    · exact (h1_cd.continuousAt.tendsto.eventually (Iio_mem_nhds (by linarith : deriv e.poly u0 < deriv e.poly u0 / 2))).mono
        fun _ h => ⟨fun hp => by linarith, fun _ => h⟩
    · exact (h1_cd.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith : deriv e.poly u0 / 2 < deriv e.poly u0))).mono
        fun _ h => ⟨fun _ => h, fun hn => by linarith⟩
  obtain ⟨r', hr', hr'_sub⟩ := Metric.eventually_nhds_iff.mp hpos_sign
  let r0 := min (ρ / 2) (r' / 2)
  have hr0_pos : 0 < r0 := lt_min (half_pos hρ.1) (half_pos hr')
  have hr0_lt : r0 < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ.1)
  have hu1_pos : 0 < u0 - r0 := by linarith [hρ.2, hru]
  have ha_lt_b : u0 - r0 < u0 + r0 := by linarith
  have hmem_r' : ∀ u ∈ Icc (u0 - r0) (u0 + r0), dist u u0 < r' := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1, min_le_right (ρ / 2) (r' / 2)], by linarith [hu.2, min_le_right (ρ / 2) (r' / 2)]⟩
  have hdiff_p : Differentiable ℝ e.poly := e.poly_contDiff.differentiable (by simp)
  -- Determine strict opposite endpoint signs of `e.poly` on `[u0 - r0, u0 + r0]`.
  let endMin := min |e.poly (u0 - r0)| |e.poly (u0 + r0)|
  have hdp_bd : ∀ u ∈ Icc (u0 - r0) (u0 + r0),
      (0 < deriv e.poly u0 → deriv e.poly u0 / 2 < deriv e.poly u) ∧
      (deriv e.poly u0 < 0 → deriv e.poly u < deriv e.poly u0 / 2) :=
    fun u hu => hr'_sub (hmem_r' u hu)
  have hend_sign : (0 < deriv e.poly u0 → e.poly (u0 - r0) < 0 ∧ 0 < e.poly (u0 + r0)) ∧
      (deriv e.poly u0 < 0 → 0 < e.poly (u0 - r0) ∧ e.poly (u0 + r0) < 0) := by
    constructor
    · intro hdp
      have hmono : StrictMonoOn e.poly (Icc (u0 - r0) (u0 + r0)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff_p.continuous.continuousOn
          (fun u hu => by linarith [(hdp_bd u (interior_subset hu)).1 hdp])
      exact ⟨by rw [← hz0]; exact hmono (left_mem_Icc.mpr ha_lt_b.le) ⟨by linarith, by linarith⟩ (by linarith),
             by rw [← hz0]; exact hmono ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr ha_lt_b.le) (by linarith)⟩
    · intro hdn
      have hanti : StrictAntiOn e.poly (Icc (u0 - r0) (u0 + r0)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff_p.continuous.continuousOn
          (fun u hu => by linarith [(hdp_bd u (interior_subset hu)).2 hdn])
      exact ⟨by rw [← hz0]; exact hanti (left_mem_Icc.mpr ha_lt_b.le) ⟨by linarith, by linarith⟩ (by linarith),
             by rw [← hz0]; exact hanti ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr ha_lt_b.le) (by linarith)⟩
  have hend_pos : 0 < endMin := by
    dsimp [endMin]; rcases lt_or_gt_of_ne hd_ne with hdn | hdp
    · exact lt_min (abs_pos.mpr (hend_sign.2 hdn).1.ne') (abs_pos.mpr (hend_sign.2 hdn).2.ne)
    · exact lt_min (abs_pos.mpr (hend_sign.1 hdp).1.ne) (abs_pos.mpr (hend_sign.1 hdp).2.ne')
  let η : ℝ := min (|deriv e.poly u0| / 4) (endMin / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos hend_pos)
  refine ⟨r0, ⟨hr0_pos, hr0_lt⟩, ?_⟩
  have hC2 := Assembled.edge_window_C2 built inputs s sb series fac e hu1_pos ha_lt_b.le η hη_pos
  have hproj_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (u0 - r0) (u0 + r0),
      ContDiffAt ℝ 2 (route.periodAt laps (cubeRoot eps)) (eps ^ e.alpha * u / cubeRoot eps ^ 2) := by
    obtain ⟨⟨width, thr, dep⟩, ⟨hw, ht, hd⟩, hall⟩ :=
      escaping_basis.eventually_iff.mp (built.projection inputs.shape inputs.bias inputs.units)
    have hpow_neg : 0 < 2 / 3 - e.alpha := by linarith [e.alpha_lt]
    have hs_low : Tendsto (fun eps : ℝ => eps ^ e.alpha * (u0 - r0) / cubeRoot eps ^ 2) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun eps : ℝ => eps ^ (-(2 / 3 - e.alpha)) * (u0 - r0)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop hpow_neg).comp tendsto_inv_nhdsGT_zero).atTop_mul_const hu1_pos |>.congr' <|
          Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => by
            dsimp only [Function.comp_apply]
            rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]
      refine h1.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
      dsimp only; rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
        mul_div_right_comm, ← Real.rpow_sub heps]; congr 2; ring
    have hd_hi : Tendsto (fun eps : ℝ => eps ^ e.alpha * (u0 + r0)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const (u0 + r0)
      rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
      exact h.congr fun _ => rfl
    filter_upwards [self_mem_nhdsWithin, cubeRoot_limit.eventually (Ioo_mem_nhdsGT hw),
      hs_low.eventually_gt_atTop (max thr 1), hd_hi.eventually (Iio_mem_nhds hd)]
      with eps (heps : 0 < eps) htiny hlow hhi u hu
    have hge : eps ^ e.alpha * (u0 - r0) / cubeRoot eps ^ 2 ≤ eps ^ e.alpha * u / cubeRoot eps ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.1 (Real.rpow_pos_of_pos heps _).le) (sq_nonneg _)
    have ht_gt : thr < eps ^ e.alpha * u / cubeRoot eps ^ 2 := (le_max_left thr 1).trans_lt (hlow.trans_le hge)
    have ht_p : 0 < eps ^ e.alpha * u / cubeRoot eps ^ 2 := by linarith [le_max_right thr 1, hlow.le.trans hge]
    have hd_lt : depthAt (cubeRoot eps, eps ^ e.alpha * u / cubeRoot eps ^ 2) < dep := by
      unfold depthAt; rw [show cubeRoot eps ^ 2 * (eps ^ e.alpha * u / cubeRoot eps ^ 2) = eps ^ e.alpha * u by
        field_simp [htiny.1.ne']]
      exact (mul_le_mul_of_nonneg_left hu.2 (Real.rpow_pos_of_pos heps _).le).trans_lt hhi
    exact (hall (x := (cubeRoot eps, eps ^ e.alpha * u / cubeRoot eps ^ 2))
      ⟨htiny, ht_gt, mul_pos (sq_pos_of_pos htiny.1) ht_p, hd_lt⟩).derivative.2.2.of_le (by simp)
  filter_upwards [self_mem_nhdsWithin, hC2, hproj_ev] with eps (heps : 0 < eps) hc2 hper
  let δ := cubeRoot eps
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos heps _
  let g := fun u => route.periodHalfSlope laps δ (eps ^ e.alpha * u / δ ^ 2) / eps ^ e.hAlpha
  have hη1 : η ≤ |deriv e.poly u0| / 4 := min_le_left _ _
  have hη2 : η ≤ endMin / 2 := min_le_right _ _
  have hsc_case : (∀ u ∈ Icc (u0 - r0) (u0 + r0), 0 < deriv g u) ∧ g (u0 - r0) < 0 ∧ 0 < g (u0 + r0) ∨
                   (∀ u ∈ Icc (u0 - r0) (u0 + r0), deriv g u < 0) ∧ 0 < g (u0 - r0) ∧ g (u0 + r0) < 0 := by
    rcases lt_or_gt_of_ne hd_ne with hdn | hdp
    · left
      have h1 : ∀ u ∈ Icc (u0 - r0) (u0 + r0), 0 < deriv g u := fun u hu => by
        have hbd := (hc2 u hu).2.2.1; have hp := (hdp_bd u hu).2 hdn
        rw [abs_of_neg hdn] at hη1; linarith [(abs_le.mp hbd).1]
      have ha : g (u0 - r0) < 0 := by
        have hbd := (hc2 (u0 - r0) (left_mem_Icc.mpr ha_lt_b.le)).2.1
        have hp := (hend_sign.2 hdn).1
        have hle : endMin ≤ e.poly (u0 - r0) := (min_le_left _ _).trans_eq (abs_of_pos hp)
        linarith [(abs_le.mp hbd).2]
      have hb : 0 < g (u0 + r0) := by
        have hbd := (hc2 (u0 + r0) (right_mem_Icc.mpr ha_lt_b.le)).2.1
        have hp := (hend_sign.2 hdn).2
        have hle : endMin ≤ -e.poly (u0 + r0) := (min_le_right _ _).trans_eq (abs_of_neg hp)
        linarith [(abs_le.mp hbd).1]
      exact ⟨h1, ha, hb⟩
    · right
      have h1 : ∀ u ∈ Icc (u0 - r0) (u0 + r0), deriv g u < 0 := fun u hu => by
        have hbd := (hc2 u hu).2.2.1; have hp := (hdp_bd u hu).1 hdp
        rw [abs_of_pos hdp] at hη1; linarith [(abs_le.mp hbd).2]
      have ha : 0 < g (u0 - r0) := by
        have hbd := (hc2 (u0 - r0) (left_mem_Icc.mpr ha_lt_b.le)).2.1
        have hp := (hend_sign.1 hdp).1
        have hle : endMin ≤ -e.poly (u0 - r0) := (min_le_left _ _).trans_eq (abs_of_neg hp)
        linarith [(abs_le.mp hbd).1]
      have hb : g (u0 + r0) < 0 := by
        have hbd := (hc2 (u0 + r0) (right_mem_Icc.mpr ha_lt_b.le)).2.1
        have hp := (hend_sign.1 hdp).2
        have hle : endMin ≤ e.poly (u0 + r0) := (min_le_right _ _).trans_eq (abs_of_pos hp)
        linarith [(abs_le.mp hbd).2]
      exact ⟨h1, ha, hb⟩
  obtain ⟨u1, ⟨hu1_icc, hgu1⟩, hu1_uniq⟩ :=
    simple_window_count ha_lt_b (fun u hu => (hc2 u hu).1.of_le (by norm_num)) hsc_case
  have hu1_ioo : u1 ∈ Ioo (u0 - r0) (u0 + r0) := by
    refine ⟨lt_of_le_of_ne hu1_icc.1 ?_, lt_of_le_of_ne hu1_icc.2 ?_⟩
    · intro h; rw [← h] at hgu1; rcases hsc_case with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> linarith
    · intro h; rw [h] at hgu1; rcases hsc_case with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;> linarith
  let s1 := eps ^ e.alpha * u1 / δ ^ 2
  have hu1_p : 0 < u1 := hu1_pos.trans_le hu1_icc.1
  have hs1_pos : 0 < s1 := by dsimp [s1]; positivity
  have hu1_eq : δ ^ 2 * s1 / eps ^ e.alpha = u1 := by dsimp [s1]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
  have hsl_z : route.periodHalfSlope laps δ s1 = 0 := by
    have := (div_eq_zero_iff.mp hgu1).resolve_right (Real.rpow_pos_of_pos heps e.hAlpha).ne'
    exact this
  have hresc := deriv_rescale_slope (route := route) (laps := laps) (α := e.alpha) (hα := e.hAlpha) (u := u1) heps
  have hsl_cd1 : ContDiffAt ℝ 1 (route.periodHalfSlope laps δ) s1 := by
    have h' : ContDiffAt ℝ 2 (fun w => eps ^ e.hAlpha * g (δ ^ 2 / eps ^ e.alpha * w)) s1 := by
      have hg_s1 : ContDiffAt ℝ 2 g (δ ^ 2 / eps ^ e.alpha * s1) := by
        have he : δ ^ 2 / eps ^ e.alpha * s1 = u1 := by dsimp [s1]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
        rw [he]; exact (hc2 u1 hu1_icc).1
      exact contDiffAt_const.mul (hg_s1.comp s1 (contDiffAt_const.mul contDiffAt_id))
    refine (h'.of_le (by norm_num)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    dsimp [g]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne', (Real.rpow_pos_of_pos heps e.hAlpha).ne']
  have hfac_pos : 0 < (eps ^ e.alpha / δ ^ 2) / eps ^ e.hAlpha := by positivity
  have hdg_eq : deriv g u1 = ((eps ^ e.alpha / δ ^ 2) / eps ^ e.hAlpha) * deriv (route.periodHalfSlope laps δ) s1 := by
    have : eps ^ e.alpha / δ ^ 2 * u1 = s1 := by dsimp [s1]; ring
    simpa [g, δ, this] using hresc
  have hd_sl_ne : deriv (route.periodHalfSlope laps δ) s1 ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hdg_eq
    rcases hsc_case with ⟨hdp, _, _⟩ | ⟨hdn, _, _⟩
    · linarith [hdp u1 hu1_icc]
    · linarith [hdn u1 hu1_icc]
  refine ⟨s1, by rwa [hu1_eq], hsl_z,
    periodAt_criticalOrder_one_of_slope hs1_pos hsl_cd1 hsl_z hd_sl_ne, ?_, ?_, ?_⟩
  · intro hdp
    have hdg_neg : deriv g u1 < 0 := by
      have hbd := (hc2 u1 hu1_icc).2.2.1; have hp := (hdp_bd u1 hu1_icc).1 hdp
      rw [abs_of_pos hdp] at hη1; linarith [(abs_le.mp hbd).2]
    have hd_sl_neg : deriv (route.periodHalfSlope laps δ) s1 < 0 := by
      nlinarith [hdg_eq, hfac_pos, hdg_neg]
    have hnc : NegativeCurvature (route.periodAt laps δ) s1 :=
      ⟨(periodAt_critical_iff_slope hs1_pos).mpr hsl_z, by
        rw [periodAt_deriv2_of_slope_zero hs1_pos hsl_cd1 hsl_z]
        exact mul_neg_of_pos_of_neg (by positivity : 0 < 2 * √(2 * s1)) hd_sl_neg⟩
    exact ⟨hd_sl_neg, hnc, hnc.isLocalMax (hper u1 hu1_icc)⟩
  · intro hdn
    have hdg_pos : 0 < deriv g u1 := by
      have hbd := (hc2 u1 hu1_icc).2.2.1; have hp := (hdp_bd u1 hu1_icc).2 hdn
      rw [abs_of_neg hdn] at hη1; linarith [(abs_le.mp hbd).1]
    have hd_sl_pos : 0 < deriv (route.periodHalfSlope laps δ) s1 := by
      nlinarith [hdg_eq, hfac_pos, hdg_pos]
    have hdd_pos : 0 < deriv (deriv (route.periodAt laps δ)) s1 := by
      rw [periodAt_deriv2_of_slope_zero hs1_pos hsl_cd1 hsl_z]
      exact mul_pos (by positivity : 0 < 2 * √(2 * s1)) hd_sl_pos
    have hnot_max : ¬ IsLocalMax (route.periodAt laps δ) s1 :=
      PositiveCurvature.not_isLocalMax (hper u1 hu1_icc) ((periodAt_critical_iff_slope hs1_pos).mpr hsl_z) hdd_pos
    exact ⟨hd_sl_pos, hdd_pos, hnot_max⟩
  · intro t ht; constructor
    · intro hzt
      have hut : g (δ ^ 2 * t / eps ^ e.alpha) = 0 := by
        dsimp only [g]
        rw [show eps ^ e.alpha * (δ ^ 2 * t / eps ^ e.alpha) / δ ^ 2 = t by
          field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne'], hzt, zero_div]
      have heq_u := hu1_uniq (δ ^ 2 * t / eps ^ e.alpha) ⟨ht, hut⟩
      dsimp only [s1]
      rw [← heq_u]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
    · rintro rfl; exact hsl_z

end LongestPeriod.Passage

namespace LongestPeriod.Passage

/-- On a small closed interval `[u₀ - r₀, u₀ + r₀] ⊂ (0, ∞)` around a double root `u₀` of a
trinomial active edge `e` (`e.poly u₀ = 0`, `e.poly' u₀ = 0`, `e.poly'' u₀ > 0`, unique root),
for all small `eps > 0` the zeros of `periodHalfSlope` with `d(t) / eps^α ∈ [u₀ - r₀, u₀ + r₀]`
satisfy the exact trichotomy:
- 0 zeros;
- 1 double zero `s₀` (`CriticalOrder = 2`, `¬ IsLocalMax`);
- 2 simple zeros `s₁ < s₂` (`CriticalOrder = 1` at both, `s₁` a strict local min, `s₂` a
  strict nondegenerate local max with `NegativeCurvature`). -/
theorem Assembled.alg_double_root_count {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (e : NewtonEdge order coeff (s.periodPoly terms))
    {u0 r : ℝ} (_hu0 : 0 < u0) (_hr : 0 < r) (hru : r < u0)
    (hz0 : e.poly u0 = 0) (hd1_z : deriv e.poly u0 = 0) (hd2_p : 0 < deriv (deriv e.poly) u0)
    (_huniq : ∀ u > 0, e.poly u = 0 ↔ u = u0) (hpos_left : ∀ u ∈ Ioo 0 u0, 0 < e.poly u) :
    ∀ ρ ∈ Ioo 0 r, ∃ r0 ∈ Ioo 0 ρ, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let δ := cubeRoot eps
      (∀ t, δ ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) →
        route.periodHalfSlope laps δ t ≠ 0) ∨
      (∃ s0, δ ^ 2 * s0 / eps ^ e.alpha ∈ Ioo (u0 - r0) (u0 + r0) ∧
        route.periodHalfSlope laps δ s0 = 0 ∧
        CriticalOrder (route.periodAt laps δ) s0 2 ∧
        ¬ IsLocalMax (route.periodAt laps δ) s0 ∧
        ∀ t, δ ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) →
          (route.periodHalfSlope laps δ t = 0 ↔ t = s0)) ∨
      (∃ s1 s2, δ ^ 2 * s1 / eps ^ e.alpha ∈ Ioo (u0 - r0) (u0 + r0) ∧
        δ ^ 2 * s2 / eps ^ e.alpha ∈ Ioo (u0 - r0) (u0 + r0) ∧
        s1 < s2 ∧
        route.periodHalfSlope laps δ s1 = 0 ∧
        route.periodHalfSlope laps δ s2 = 0 ∧
        CriticalOrder (route.periodAt laps δ) s1 1 ∧
        CriticalOrder (route.periodAt laps δ) s2 1 ∧
        0 < deriv (deriv (route.periodAt laps δ)) s1 ∧
        ¬ IsLocalMax (route.periodAt laps δ) s1 ∧
        NegativeCurvature (route.periodAt laps δ) s2 ∧
        IsLocalMax (route.periodAt laps δ) s2 ∧
        ∀ t, δ ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) →
          (route.periodHalfSlope laps δ t = 0 ↔ t = s1 ∨ t = s2)) := by
  intro ρ hρ
  have h1_cd : ContDiff ℝ ∞ (deriv e.poly) := (contDiff_infty_iff_deriv.mp e.poly_contDiff).2
  have h2_c : Continuous (deriv (deriv e.poly)) := (contDiff_infty_iff_deriv.mp h1_cd).2.continuous
  have hev_dd := h2_c.continuousAt.tendsto.eventually (Ioi_mem_nhds (half_lt_self hd2_p))
  obtain ⟨r', hr', hr'_sub⟩ := Metric.eventually_nhds_iff.mp hev_dd
  let r0 := min (ρ / 2) (r' / 2)
  have hr0_pos : 0 < r0 := lt_min (half_pos hρ.1) (half_pos hr')
  have hr0_lt : r0 < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ.1)
  have hu1_pos : 0 < u0 - r0 := by linarith [hρ.2, hru]
  have ha_lt_b : u0 - r0 < u0 + r0 := by linarith
  have hmem_r' : ∀ u ∈ Icc (u0 - r0) (u0 + r0), dist u u0 < r' := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1, min_le_right (ρ / 2) (r' / 2)], by linarith [hu.2, min_le_right (ρ / 2) (r' / 2)]⟩
  have hdd_lb : ∀ u ∈ Icc (u0 - r0) (u0 + r0), deriv (deriv e.poly) u0 / 2 < deriv (deriv e.poly) u :=
    fun u hu => hr'_sub (hmem_r' u hu)
  have ha_pos : 0 < e.poly (u0 - r0) := hpos_left (u0 - r0) ⟨hu1_pos, by linarith⟩
  have hb_pos : 0 < e.poly (u0 + r0) := by
    have hdiff_d : Differentiable ℝ (deriv e.poly) := h1_cd.differentiable (by simp)
    have hdiff_p : Differentiable ℝ e.poly := e.poly_contDiff.differentiable (by simp)
    have hmono_d : StrictMonoOn (deriv e.poly) (Icc u0 (u0 + r0)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff_d.continuous.continuousOn
        (fun u hu => by
          have := hdd_lb u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩
          linarith)
    have hmono_p : StrictMonoOn e.poly (Icc u0 (u0 + r0)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff_p.continuous.continuousOn
        (fun u hu => by
          have := hmono_d (left_mem_Icc.mpr (by linarith)) (interior_subset hu) (by rw [interior_Icc] at hu; exact hu.1)
          linarith)
    rw [← hz0]; exact hmono_p (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  let η : ℝ := min (deriv (deriv e.poly) u0 / 4) (min (e.poly (u0 - r0) / 2) (e.poly (u0 + r0) / 2))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (half_pos ha_pos) (half_pos hb_pos))
  refine ⟨r0, ⟨hr0_pos, hr0_lt⟩, ?_⟩
  have hC2 := Assembled.edge_window_C2 built inputs s sb series fac e hu1_pos ha_lt_b.le η hη_pos
  have hproj_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (u0 - r0) (u0 + r0),
      ContDiffAt ℝ 2 (route.periodAt laps (cubeRoot eps)) (eps ^ e.alpha * u / cubeRoot eps ^ 2) := by
    obtain ⟨⟨width, thr, dep⟩, ⟨hw, ht, hd⟩, hall⟩ :=
      escaping_basis.eventually_iff.mp (built.projection inputs.shape inputs.bias inputs.units)
    have hpow_neg : 0 < 2 / 3 - e.alpha := by linarith [e.alpha_lt]
    have hs_low : Tendsto (fun eps : ℝ => eps ^ e.alpha * (u0 - r0) / cubeRoot eps ^ 2) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun eps : ℝ => eps ^ (-(2 / 3 - e.alpha)) * (u0 - r0)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop hpow_neg).comp tendsto_inv_nhdsGT_zero).atTop_mul_const hu1_pos |>.congr' <|
          Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => by
            dsimp only [Function.comp_apply]
            rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]
      refine h1.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
      dsimp only; rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
        mul_div_right_comm, ← Real.rpow_sub heps]; ring_nf
    have hd_hi : Tendsto (fun eps : ℝ => eps ^ e.alpha * (u0 + r0)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const (u0 + r0)
      rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
      exact h.congr fun _ => rfl
    filter_upwards [self_mem_nhdsWithin, cubeRoot_limit.eventually (Ioo_mem_nhdsGT hw),
      hs_low.eventually_gt_atTop (max thr 1), hd_hi.eventually (Iio_mem_nhds hd)]
      with eps (heps : 0 < eps) htiny hlow hhi u hu
    have hge : eps ^ e.alpha * (u0 - r0) / cubeRoot eps ^ 2 ≤ eps ^ e.alpha * u / cubeRoot eps ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.1 (Real.rpow_pos_of_pos heps _).le) (sq_nonneg _)
    have ht_gt : thr < eps ^ e.alpha * u / cubeRoot eps ^ 2 := (le_max_left thr 1).trans_lt (hlow.trans_le hge)
    have ht_p : 0 < eps ^ e.alpha * u / cubeRoot eps ^ 2 := by linarith [le_max_right thr 1, hlow.le.trans hge]
    have hd_lt : depthAt (cubeRoot eps, eps ^ e.alpha * u / cubeRoot eps ^ 2) < dep := by
      unfold depthAt; rw [show cubeRoot eps ^ 2 * (eps ^ e.alpha * u / cubeRoot eps ^ 2) = eps ^ e.alpha * u by
        field_simp [htiny.1.ne']]
      exact (mul_le_mul_of_nonneg_left hu.2 (Real.rpow_pos_of_pos heps _).le).trans_lt hhi
    exact (hall (x := (cubeRoot eps, eps ^ e.alpha * u / cubeRoot eps ^ 2))
      ⟨htiny, ht_gt, mul_pos (sq_pos_of_pos htiny.1) ht_p, hd_lt⟩).derivative.2.2.of_le (by simp)
  filter_upwards [self_mem_nhdsWithin, hC2, hproj_ev] with eps (heps : 0 < eps) hc2 hper
  let δ := cubeRoot eps
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos heps _
  let c_sc := eps ^ e.alpha / δ ^ 2
  have hc_pos : 0 < c_sc := by positivity
  let g := fun u => route.periodHalfSlope laps δ (eps ^ e.alpha * u / δ ^ 2) / eps ^ e.hAlpha
  have hdd_g_neg : ∀ u ∈ Icc (u0 - r0) (u0 + r0), deriv (deriv g) u < 0 := fun u hu => by
    have hbd := (hc2 u hu).2.2.2; have hp := hdd_lb u hu
    have hη1 : η ≤ deriv (deriv e.poly) u0 / 4 := min_le_left _ _
    linarith [(abs_le.mp hbd).2]
  have hga_neg : g (u0 - r0) < 0 := by
    have hbd := (hc2 (u0 - r0) (left_mem_Icc.mpr ha_lt_b.le)).2.1
    have hη2 : η ≤ e.poly (u0 - r0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(abs_le.mp hbd).2]
  have hgb_neg : g (u0 + r0) < 0 := by
    have hbd := (hc2 (u0 + r0) (right_mem_Icc.mpr ha_lt_b.le)).2.1
    have hη3 : η ≤ e.poly (u0 + r0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_le.mp hbd).2]
  have hsl_cd2_of (u : ℝ) (hu : u ∈ Icc (u0 - r0) (u0 + r0)) :
      ContDiffAt ℝ 2 (route.periodHalfSlope laps δ) (eps ^ e.alpha * u / δ ^ 2) := by
    let su := eps ^ e.alpha * u / δ ^ 2
    have h' : ContDiffAt ℝ 2 (fun w => eps ^ e.hAlpha * g (δ ^ 2 / eps ^ e.alpha * w)) su := by
      have hg_s : ContDiffAt ℝ 2 g (δ ^ 2 / eps ^ e.alpha * su) := by
        have he : δ ^ 2 / eps ^ e.alpha * su = u := by
          dsimp [su]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
        rw [he]; exact (hc2 u hu).1
      exact contDiffAt_const.mul (hg_s.comp su (contDiffAt_const.mul contDiffAt_id))
    refine h'.congr_of_eventuallyEq (.of_forall fun w => ?_)
    dsimp [g]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne', (Real.rpow_pos_of_pos heps e.hAlpha).ne']
  have hresc_d (u : ℝ) : deriv g u = (c_sc / eps ^ e.hAlpha) * deriv (route.periodHalfSlope laps δ) (c_sc * u) :=
    deriv_rescale_slope heps
  have hresc_d2 (u : ℝ) (hu : u ∈ Icc (u0 - r0) (u0 + r0)) :
      deriv (deriv g) u = (c_sc ^ 2 / eps ^ e.hAlpha) *
        deriv (deriv (route.periodHalfSlope laps δ)) (c_sc * u) := by
    have heq_d : deriv g = fun v => (c_sc / eps ^ e.hAlpha) * deriv (route.periodHalfSlope laps δ) (c_sc * v) :=
      funext hresc_d
    rw [heq_d]
    have hsl2 := hsl_cd2_of u hu
    rw [show eps ^ e.alpha * u / δ ^ 2 = c_sc * u by dsimp [c_sc]; ring] at hsl2
    have hd1 : DifferentiableAt ℝ (deriv (route.periodHalfSlope laps δ)) (c_sc * u) :=
      (contDiffAt_deriv_nat (n := 1) (by simpa using hsl2)).differentiableAt one_ne_zero
    have harg : HasDerivAt (fun v : ℝ => c_sc * v) c_sc u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul c_sc
    have h := ((hd1.hasDerivAt.comp u harg).const_mul (c_sc / eps ^ e.hAlpha)).deriv
    change deriv (fun v => (c_sc / eps ^ e.hAlpha) * (deriv (route.periodHalfSlope laps δ) ∘ HMul.hMul c_sc) v) u = _ at h
    rw [show (fun v => (c_sc / eps ^ e.hAlpha) * deriv (route.periodHalfSlope laps δ) (c_sc * v)) =
      fun v => (c_sc / eps ^ e.hAlpha) * (deriv (route.periodHalfSlope laps δ) ∘ HMul.hMul c_sc) v from rfl, h]
    ring
  rcases double_window_count_neg_ends ha_lt_b (fun u hu => (hc2 u hu).1) hdd_g_neg hga_neg hgb_neg with
    hno | ⟨u', hu'_ioo, hgu', hdgu', huniq_u, hle0⟩ |
      ⟨u1, hu1_ioo, u2, hu2_ioo, hu12, hgu1, hgu2, huniq_u, hdgu1, hdgu2⟩
  · left; intro t ht hzt
    refine hno (δ ^ 2 * t / eps ^ e.alpha) ht ?_
    change route.periodHalfSlope laps δ (eps ^ e.alpha * (δ ^ 2 * t / eps ^ e.alpha) / δ ^ 2) / eps ^ e.hAlpha = 0
    rw [show eps ^ e.alpha * (δ ^ 2 * t / eps ^ e.alpha) / δ ^ 2 = t by
      field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne'], hzt, zero_div]
  · right; left
    let s0 := eps ^ e.alpha * u' / δ ^ 2
    have hu'_pos : 0 < u' := hu1_pos.trans hu'_ioo.1
    have hu'_eq : δ ^ 2 * s0 / eps ^ e.alpha = u' := by
      dsimp [s0]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
    have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
    have hsl_z : route.periodHalfSlope laps δ s0 = 0 :=
      (div_eq_zero_iff.mp hgu').resolve_right (Real.rpow_pos_of_pos heps e.hAlpha).ne'
    have hfac1 : 0 < c_sc / eps ^ e.hAlpha := by positivity
    have hfac2 : 0 < c_sc ^ 2 / eps ^ e.hAlpha := by positivity
    have hd_sl_z : deriv (route.periodHalfSlope laps δ) s0 = 0 := by
      have h := hresc_d u'; rw [show c_sc * u' = s0 by dsimp [c_sc, s0]; ring, hdgu'] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hfac1.ne'
    have hdd_sl_ne : deriv (deriv (route.periodHalfSlope laps δ)) s0 ≠ 0 := by
      have h := hresc_d2 u' (Ioo_subset_Icc_self hu'_ioo)
      rw [show c_sc * u' = s0 by dsimp [c_sc, s0]; ring] at h
      intro hz; rw [hz, mul_zero] at h; linarith [hdd_g_neg u' (Ioo_subset_Icc_self hu'_ioo)]
    -- `periodAt` is strictly decreasing on `[eps^α*(u0-r0)/δ², s0]`, so `s0` is NOT a local max!
    have hnot_max : ¬ IsLocalMax (route.periodAt laps δ) s0 := by
      intro hmax
      obtain ⟨r1, hr1, hsub⟩ := Metric.eventually_nhds_iff.mp hmax
      let sa_pt := eps ^ e.alpha * (u0 - r0) / δ ^ 2
      have hlt_a : sa_pt < s0 := div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hu'_ioo.1 (Real.rpow_pos_of_pos heps _)) (sq_pos_of_pos hδ_pos)
      have hcont_l : ContinuousOn (route.periodAt laps δ) (Icc sa_pt s0) := by
        intro w hw
        have hu_w : δ ^ 2 * w / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) := by
          constructor
          · rw [le_div_iff₀ (Real.rpow_pos_of_pos heps _)]
            have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hw.1; linarith
          · have : δ ^ 2 * w / eps ^ e.alpha ≤ u' := by
              rw [div_le_iff₀ (Real.rpow_pos_of_pos heps _)]
              have := (le_div_iff₀ (sq_pos_of_pos hδ_pos)).mp hw.2; linarith
            linarith [hu'_ioo.2]
        have heq_w : eps ^ e.alpha * (δ ^ 2 * w / eps ^ e.alpha) / δ ^ 2 = w := by
          field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
        have hp := hper (δ ^ 2 * w / eps ^ e.alpha) hu_w; rw [heq_w] at hp
        exact hp.continuousAt.continuousWithinAt
      have hanti_l : StrictAntiOn (route.periodAt laps δ) (Icc sa_pt s0) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont_l fun w hw => ?_
        rw [interior_Icc] at hw
        have hu_gt : u0 - r0 < δ ^ 2 * w / eps ^ e.alpha := by
          rw [lt_div_iff₀ (Real.rpow_pos_of_pos heps _)]
          have := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hw.1; linarith
        have hu_lt : δ ^ 2 * w / eps ^ e.alpha < u' := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos heps _)]
          have := (lt_div_iff₀ (sq_pos_of_pos hδ_pos)).mp hw.2; linarith
        have hu_icc : δ ^ 2 * w / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) :=
          ⟨hu_gt.le, by linarith [hu'_ioo.2]⟩
        have hgn : g (δ ^ 2 * w / eps ^ e.alpha) < 0 :=
          lt_of_le_of_ne (hle0 _ hu_icc) (fun hz => hu_lt.ne ((huniq_u _ hu_icc).mp hz))
        have hsp_n : route.periodHalfSlope laps δ w < 0 := by
          dsimp only [g] at hgn
          rw [show eps ^ e.alpha * (δ ^ 2 * w / eps ^ e.alpha) / δ ^ 2 = w by
            field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']] at hgn
          exact ((div_neg_iff.mp hgn).resolve_left (fun h => by linarith [h.2, Real.rpow_pos_of_pos heps e.hAlpha])).1
        have hw_pos : 0 < w := lt_of_lt_of_le (by dsimp [sa_pt]; positivity) hw.1.le
        rw [periodAt_deriv_eq_mul_slope hw_pos]
        exact mul_neg_of_pos_of_neg (by positivity) hsp_n
      let wl := max sa_pt (s0 - r1 / 2)
      have hwl_lt : wl < s0 := max_lt hlt_a (by linarith)
      have hgt_l : route.periodAt laps δ s0 < route.periodAt laps δ wl :=
        hanti_l ⟨le_max_left _ _, hwl_lt.le⟩ (right_mem_Icc.mpr hlt_a.le) hwl_lt
      have hle_l : route.periodAt laps δ wl ≤ route.periodAt laps δ s0 := hsub (by
        rw [Real.dist_eq, abs_lt]
        have hwl_ge : s0 - r1 / 2 ≤ wl := le_max_right _ _
        exact ⟨by linarith, by linarith⟩)
      linarith
    refine ⟨s0, by rwa [hu'_eq], hsl_z,
      periodAt_criticalOrder_two_of_slope hs0_pos (hsl_cd2_of u' (Ioo_subset_Icc_self hu'_ioo)) hsl_z hd_sl_z hdd_sl_ne,
      hnot_max, fun t ht => ⟨fun hzt => ?_, fun h => h ▸ hsl_z⟩⟩
    have hut : g (δ ^ 2 * t / eps ^ e.alpha) = 0 := by
      dsimp only [g]
      rw [show eps ^ e.alpha * (δ ^ 2 * t / eps ^ e.alpha) / δ ^ 2 = t by
        field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne'], hzt, zero_div]
    have heq_u := (huniq_u _ ht).mp hut
    dsimp only [s0, δ]; rw [← heq_u]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
    exact (mul_div_cancel_right₀ t hδ_pos.ne').symm
  · right; right
    let s1 := eps ^ e.alpha * u1 / δ ^ 2
    let s2 := eps ^ e.alpha * u2 / δ ^ 2
    have hu1_ioo_pos : 0 < u1 := hu1_pos.trans hu1_ioo.1
    have hu2_ioo_pos : 0 < u2 := hu1_pos.trans hu2_ioo.1
    have hu1_eq : δ ^ 2 * s1 / eps ^ e.alpha = u1 := by dsimp [s1]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
    have hu2_eq : δ ^ 2 * s2 / eps ^ e.alpha = u2 := by dsimp [s2]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']
    have hs1_pos : 0 < s1 := by dsimp [s1]; positivity
    have hs2_pos : 0 < s2 := by dsimp [s2]; positivity
    have hs12 : s1 < s2 := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hu12 (Real.rpow_pos_of_pos heps _)) (sq_pos_of_pos hδ_pos)
    have hsl1_z : route.periodHalfSlope laps δ s1 = 0 :=
      (div_eq_zero_iff.mp hgu1).resolve_right (Real.rpow_pos_of_pos heps e.hAlpha).ne'
    have hsl2_z : route.periodHalfSlope laps δ s2 = 0 :=
      (div_eq_zero_iff.mp hgu2).resolve_right (Real.rpow_pos_of_pos heps e.hAlpha).ne'
    have hfac1 : 0 < c_sc / eps ^ e.hAlpha := by positivity
    have hd1_pos : 0 < deriv (route.periodHalfSlope laps δ) s1 := by
      have h := hresc_d u1; rw [show c_sc * u1 = s1 by dsimp [c_sc, s1]; ring] at h; nlinarith
    have hd2_neg : deriv (route.periodHalfSlope laps δ) s2 < 0 := by
      have h := hresc_d u2; rw [show c_sc * u2 = s2 by dsimp [c_sc, s2]; ring] at h; nlinarith
    have hdd1_pos : 0 < deriv (deriv (route.periodAt laps δ)) s1 := by
      rw [periodAt_deriv2_of_slope_zero hs1_pos ((hsl_cd2_of u1 (Ioo_subset_Icc_self hu1_ioo)).of_le (by norm_num)) hsl1_z]
      exact mul_pos (by positivity : 0 < 2 * √(2 * s1)) hd1_pos
    have hnc2 : NegativeCurvature (route.periodAt laps δ) s2 :=
      ⟨(periodAt_critical_iff_slope hs2_pos).mpr hsl2_z, by
        rw [periodAt_deriv2_of_slope_zero hs2_pos ((hsl_cd2_of u2 (Ioo_subset_Icc_self hu2_ioo)).of_le (by norm_num)) hsl2_z]
        exact mul_neg_of_pos_of_neg (by positivity : 0 < 2 * √(2 * s2)) hd2_neg⟩
    refine ⟨s1, s2, by rwa [hu1_eq], by rwa [hu2_eq], hs12, hsl1_z, hsl2_z,
      periodAt_criticalOrder_one_of_slope hs1_pos ((hsl_cd2_of u1 (Ioo_subset_Icc_self hu1_ioo)).of_le (by norm_num)) hsl1_z hd1_pos.ne',
      periodAt_criticalOrder_one_of_slope hs2_pos ((hsl_cd2_of u2 (Ioo_subset_Icc_self hu2_ioo)).of_le (by norm_num)) hsl2_z hd2_neg.ne,
      hdd1_pos, PositiveCurvature.not_isLocalMax (hper u1 (Ioo_subset_Icc_self hu1_ioo))
        ((periodAt_critical_iff_slope hs1_pos).mpr hsl1_z) hdd1_pos,
      hnc2, hnc2.isLocalMax (hper u2 (Ioo_subset_Icc_self hu2_ioo)),
      fun t ht => ⟨fun hzt => by
        have hut : g (δ ^ 2 * t / eps ^ e.alpha) = 0 := by
          dsimp only [g]
          rw [show eps ^ e.alpha * (δ ^ 2 * t / eps ^ e.alpha) / δ ^ 2 = t by
            field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne'], hzt, zero_div]
        rcases (huniq_u _ ht).mp hut with heq_u | heq_u
        · left; dsimp only [s1]; rw [← heq_u]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']; ring
        · right; dsimp only [s2]; rw [← heq_u]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos heps e.alpha).ne']; ring,
        by rintro (rfl | rfl) <;> assumption⟩⟩

/-- Subsequence exclusion on algebraic scales: for all sufficiently small `eps > 0`, every
critical label `t ∈ labelSet` with `action t > M₀ * logWidth δ` satisfies
`|δ² * t / eps^e.alpha - u₀| < r` for some active edge `e ∈ P.activeEdges` and positive root
`u₀ > 0` of `e.poly`. -/
theorem Assembled.alg_cluster_to_active_roots {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ} {threshold depth size cost : ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (window : CriticalWindow route laps lower upper order threshold depth size cost)
    {M0 L : ℝ} (_hL : 0 < L)
    (hsuper : ∀ᶠ data in escaping,
      L * Real.log (1 / data.1) ≤ depthPower data.2 →
      ∀ k ≤ 2, |logOp^[k] (Route.hatGain s route laps data.1) data.2| ≤ data.1 ^ (2 * order + 1))
    (hM0_2 : kappa * L + 1 ≤ M0)
    (r : ℝ) (hr : 0 < r) :
    let P := s.periodPoly terms
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
      M0 * logWidth (cubeRoot eps) < action t →
      route.periodHalfSlope laps (cubeRoot eps) t = 0 →
      ∃ e ∈ P.activeEdges, ∃ u0 > 0, e.poly u0 = 0 ∧
        |cubeRoot eps ^ 2 * t / eps ^ e.alpha - u0| < r := by
  intro P
  by_contra hnot
  have hfreq : ∃ᶠ eps in 𝓝[>] (0 : ℝ), ∃ t ∈ labelSet threshold depth (cubeRoot eps),
      M0 * logWidth (cubeRoot eps) < action t ∧
      route.periodHalfSlope laps (cubeRoot eps) t = 0 ∧
      ∀ e ∈ P.activeEdges, ∀ u0 > 0, e.poly u0 = 0 →
        r ≤ |cubeRoot eps ^ 2 * t / eps ^ e.alpha - u0| := by
    rw [Filter.not_eventually] at hnot
    refine hnot.mono fun eps he => ?_
    push Not at he; exact he
  -- Extract a sequence `eps_k ∈ (0, 1/(k+1))` and labels `t_k`.
  have hex_seq : ∀ k : ℕ, ∃ eps t, 0 < eps ∧ eps < 1 / ((k : ℝ) + 1) ∧
      t ∈ labelSet threshold depth (cubeRoot eps) ∧
      M0 * logWidth (cubeRoot eps) < action t ∧
      route.periodHalfSlope laps (cubeRoot eps) t = 0 ∧
      ∀ e ∈ P.activeEdges, ∀ u0 > 0, e.poly u0 = 0 →
        r ≤ |cubeRoot eps ^ 2 * t / eps ^ e.alpha - u0| := fun k => by
    have hmem : Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨eps, ⟨t, ht⟩, h0, h1⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨eps, t, h0, h1, ht⟩
  let epsSeq : ℕ → ℝ := fun k => (hex_seq k).choose
  let tSeq : ℕ → ℝ := fun k => (hex_seq k).choose_spec.choose
  have hspec (k : ℕ) := (hex_seq k).choose_spec.choose_spec
  have heps_pos : ∀ k, 0 < epsSeq k := fun k => (hspec k).1
  have heps_nhds : Tendsto epsSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (squeeze_zero (fun k => (hspec k).1.le) (fun k => (hspec k).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (.of_forall heps_pos)
  have hscale : Scale atTop (cubeRoot ∘ epsSeq) tSeq :=
    window.scale heps_nhds (.of_forall fun k => (hspec k).2.2.1)
      (.of_forall fun k => (periodAt_critical_iff_slope (window.high.trans (hspec k).2.2.1.1)).mpr (hspec k).2.2.2.2.1)
  have hδ_pos : ∀ k, 0 < cubeRoot (epsSeq k) := fun k => Real.rpow_pos_of_pos (heps_pos k) _
  have hδ_0 : Tendsto (fun k => cubeRoot (epsSeq k)) atTop (𝓝 0) :=
    (cubeRoot_limit.comp heps_nhds).mono_right nhdsWithin_le_nhds
  have hslope_seq := hscale.toward.eventually (Assembled.slope_higher built inputs.shape inputs.bias inputs.units s sb fac)
  have hsup_seq := hscale.toward.eventually hsuper
  have havg_seq := (Assembled.average_leading_higher built inputs s sb series fac).2.2.comp hscale.toward
  have hcancel : Tendsto (fun k =>
      P.polyPi (cubeRoot (epsSeq k) ^ 2 * tSeq k) (cubeRoot (epsSeq k) ^ 3) /
      P.scaleV (cubeRoot (epsSeq k) ^ 2 * tSeq k) (cubeRoot (epsSeq k) ^ 3)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun k =>
        cubeRoot (epsSeq k) / coeff +
        (Finset.range 3).sup' ⟨0, by simp⟩ (fun j =>
          |logOp^[j] (fun t => Route.reducedAvg s route laps (cubeRoot (epsSeq k)) t -
            P.polyPi (cubeRoot (epsSeq k) ^ 2 * t) (cubeRoot (epsSeq k) ^ 3)) (tSeq k)| /
          P.scaleV (cubeRoot (epsSeq k) ^ 2 * tSeq k) (cubeRoot (epsSeq k) ^ 3))) atTop (𝓝 0) := by
      have hsum := (hδ_0.div_const coeff).add havg_seq
      rw [zero_div, add_zero] at hsum
      exact hsum
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [hslope_seq, hsup_seq,
      hscale.recedes.eventually_ge_atTop 1,
      (logWidth_grows.comp (cubeRoot_limit.comp heps_nhds)).eventually_gt_atTop 0]
      with k hsl hsup ht1 hlw
    let δk := cubeRoot (epsSeq k)
    have hδp : 0 < δk := hδ_pos k
    have hcp : 0 < coeff := inputs.positive
    dsimp only [Function.comp_apply] at hsl hsup hlw
    have hdp_ge : L * Real.log (1 / δk) ≤ depthPower (tSeq k) := by
      have hact : M0 * logWidth δk ≤ action (tSeq k) := (hspec k).2.2.2.1.le
      rw [action] at hact
      have h1 : kappa * (L * Real.log (1 / δk)) ≤ kappa * depthPower (tSeq k) := by
        unfold logWidth at hact; rw [one_div]
        have hlw_k : 0 < Real.log δk⁻¹ := hlw
        have : kappa * L * Real.log δk⁻¹ ≤ M0 * Real.log δk⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hlw_k.le
        have hmul : (kappa * L) * Real.log δk⁻¹ = kappa * (L * Real.log δk⁻¹) := by ring
        linarith
      exact le_of_mul_le_mul_left h1 kappa_pos
    have hred_eq : Route.reducedAvg s route laps δk (tSeq k) =
        Route.hatGain s route laps δk (tSeq k) := by
      have hz : route.periodHalfSlope laps δk (tSeq k) = 0 := (hspec k).2.2.2.2.1
      rw [hsl.1.self_of_nhds] at hz; linarith
    have hG_bd : |Route.reducedAvg s route laps δk (tSeq k)| ≤ δk ^ (2 * order + 1) := by
      rw [hred_eq]; exact hsup hdp_ge 0 (by omega)
    have hdk_pos : 0 < δk ^ 2 * tSeq k := mul_pos (sq_pos_of_pos hδp) (by linarith)
    have hVk_pos : 0 < P.scaleV (δk ^ 2 * tSeq k) (δk ^ 3) :=
      P.scaleV_pos hcp.ne' hdk_pos (pow_pos hδp 3).le
    have hVk_lb : coeff * δk ^ (2 * order) ≤ P.scaleV (δk ^ 2 * tSeq k) (δk ^ 3) := by
      have h1 : coeff * (δk ^ 2 * tSeq k) ^ order ≤ P.scaleV (δk ^ 2 * tSeq k) (δk ^ 3) := by
        unfold PeriodPolyData.scaleV; rw [abs_of_pos hcp]
        linarith [mul_nonneg (mul_nonneg (abs_nonneg P.betaCoeff) (pow_pos hδp 3).le)
          (pow_nonneg hdk_pos.le P.mBeta),
          mul_nonneg (abs_nonneg P.gammaCoeff) (pow_nonneg (pow_pos hδp 3).le (P.pGamma + 1))]
      have h2 : δk ^ (2 * order) ≤ (δk ^ 2 * tSeq k) ^ order := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_mul_of_one_le_right (sq_nonneg _) ht1) order
      exact (mul_le_mul_of_nonneg_left h2 hcp.le).trans h1
    have htri : |P.polyPi (δk ^ 2 * tSeq k) (δk ^ 3)| ≤
        |Route.reducedAvg s route laps δk (tSeq k)| +
        |Route.reducedAvg s route laps δk (tSeq k) - P.polyPi (δk ^ 2 * tSeq k) (δk ^ 3)| := by
      calc |P.polyPi (δk ^ 2 * tSeq k) (δk ^ 3)|
          = |Route.reducedAvg s route laps δk (tSeq k) -
              (Route.reducedAvg s route laps δk (tSeq k) - P.polyPi (δk ^ 2 * tSeq k) (δk ^ 3))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hVk_pos]
    refine (div_le_div_of_nonneg_right htri hVk_pos.le).trans ?_
    rw [add_div]
    refine add_le_add ?_ (Finset.le_sup' (fun j =>
      |logOp^[j] (fun t => Route.reducedAvg s route laps δk t - P.polyPi (δk ^ 2 * t) (δk ^ 3)) (tSeq k)| /
      P.scaleV (δk ^ 2 * tSeq k) (δk ^ 3)) (Finset.mem_range.mpr (by omega : 0 < 3)))
    calc |Route.reducedAvg s route laps δk (tSeq k)| / P.scaleV (δk ^ 2 * tSeq k) (δk ^ 3)
        ≤ δk ^ (2 * order + 1) / (coeff * δk ^ (2 * order)) :=
          div_le_div₀ (by positivity) hG_bd (by positivity) hVk_lb
      _ = δk / coeff := by rw [pow_succ]; field_simp [hcp.ne', (pow_pos hδp (2 * order)).ne']
  obtain ⟨e, u0, φ, hu0, hz, hφ, hlim⟩ :=
    P.polyPi_cancel_to_edge inputs.positive hδ_pos hscale.recedes hδ_0 hcancel
  obtain ⟨e', he'_mem, he'_a, _, hc1, hc2, hc3⟩ := P.activeEdges_complete e
  have hz' : e'.poly u0 = 0 := by
    unfold NewtonEdge.poly at hz ⊢; rwa [hc1, hc2, hc3]
  have hclose : ∀ᶠ k in atTop, |cubeRoot (epsSeq (φ k)) ^ 2 * tSeq (φ k) / epsSeq (φ k) ^ e'.alpha - u0| < r := by
    have hlim' : Tendsto (fun k => cubeRoot (epsSeq (φ k)) ^ 2 * tSeq (φ k) / epsSeq (φ k) ^ e'.alpha) atTop (𝓝 u0) := by
      refine hlim.congr fun k => ?_
      rw [cubeRoot_cube (heps_pos (φ k)), he'_a]
    exact hlim'.eventually (Metric.ball_mem_nhds u0 hr) |>.mono fun k hk => by
      simpa [Metric.mem_ball, Real.dist_eq] using hk
  obtain ⟨k, hk⟩ := hclose.exists
  linarith [(hspec (φ k)).2.2.2.2.2 e' he'_mem u0 hu0 hz']

end LongestPeriod.Passage

/-! ### Part 5: `Assembled.label_critical_count` and `Assembled.critical_count` (Proposition 16 & Section 6.2) -/

namespace LongestPeriod.Passage

/-- Exhaustive description of all critical labels on `labelSet threshold depth (cubeRoot eps)`
for sufficiently small `eps > 0` (Proposition 16 & Section 6.2). -/
structure LabelCriticalSummary {fast slow : ℝ → ℝ} {fold height : ℝ} {order : ℕ} {coeff : ℝ}
    (route : Route fast slow fold height) (laps : Plane → Lap)
    (P : PeriodPolyData order coeff) (threshold depth : ℝ) : Prop where
  /-- Total critical multiplicity on `labelSet` is at most `3`, and there are `1` or `2` local maxima. -/
  count : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
    let δ := cubeRoot eps
    let S := labelSet threshold depth δ
    let crit := {t : ℝ | t ∈ S ∧ deriv (route.periodAt laps δ) t = 0}
    let maxs := {t : ℝ | t ∈ S ∧ IsLocalMax (route.periodAt laps δ) t}
    (∃ L : List (ℝ × ℕ),
      (∀ t ∈ crit, ∃ m, (t, m) ∈ L) ∧
      (∀ p ∈ L, p.1 ∈ crit ∧ (p.2 = 1 ∨ p.2 = 2) ∧ CriticalOrder (route.periodAt laps δ) p.1 p.2) ∧
      L.Nodup ∧ (L.map Prod.snd).sum ≤ 3) ∧
    (∀ t ∈ maxs, NegativeCurvature (route.periodAt laps δ) t ∧ CriticalOrder (route.periodAt laps δ) t 1) ∧
    ((∃ t1 ∈ maxs, ∀ t ∈ maxs, t = t1) ∨
     (∃ t1 ∈ maxs, ∃ t2 ∈ maxs, t1 < t2 ∧ ∀ t ∈ maxs, t = t1 ∨ t = t2))
  /-- Whenever two local maxima can occur, the log maximum `sLog` exists (`b₀ > 0`) and
  the second maximum `sDeep` lies on an active edge `e` satisfying `two_maxima_structure`,
  with the exact scale information for Section 7 (`PeakOrdering`). -/
  two_max_structure : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
    let δ := cubeRoot eps
    let S := labelSet threshold depth δ
    ∀ t1 ∈ S, ∀ t2 ∈ S, t1 < t2 →
      IsLocalMax (route.periodAt laps δ) t1 →
      IsLocalMax (route.periodAt laps δ) t2 →
      0 < P.logCoeff ∧
      2 ≤ order ∧ P.hasBeta ∧ P.hasGamma ∧ 0 < P.mBeta ∧ P.mBeta < order ∧
      P.betaCoeff < 0 ∧ 0 < P.gammaCoeff ∧ 3 * P.pGamma < 2 * P.mBeta ∧
      P.logI = 0 ∧ P.logJ = P.pGamma + 1 ∧ P.logNu = 3 * (P.pGamma + 1) ∧
      P.logCoeff = P.gammaCoeff ∧ P.mBeta ≤ P.pGamma * (order - P.mBeta) ∧
      ∃ e ∈ P.activeEdges, e.has1 = true ∧ e.has2 = true ∧
        e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
        e.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) ∧
        ∃ u0 > 0, e.poly u0 = 0 ∧ (0 < deriv e.poly u0 ∨ deriv e.poly u0 = 0)
  /-- Exact `log` maximum localization when `0 < P.logCoeff`. -/
  log_max : 0 < P.logCoeff →
    ∃ sLog : ℝ → ℝ,
      Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 (1 + (P.logNu : ℝ))) ∧
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        let δ := cubeRoot eps
        sLog eps ∈ labelSet threshold depth δ ∧
        lowMark δ < sLog eps ∧
        route.periodHalfSlope laps δ (sLog eps) = 0 ∧
        deriv (route.periodHalfSlope laps δ) (sLog eps) < 0 ∧
        CriticalOrder (route.periodAt laps δ) (sLog eps) 1 ∧
        NegativeCurvature (route.periodAt laps δ) (sLog eps) ∧
        IsLocalMax (route.periodAt laps δ) (sLog eps)
  /-- Whenever `0 < P.logCoeff` and `e ∈ P.activeEdges` has a simple root `u0 > 0` with
  `0 < deriv e.poly u0`, a second (deeper) local maximum `sDeep` exists with `δ² sDeep / eps^e.alpha → u0`. -/
  edge_max : ∀ e ∈ P.activeEdges, ∀ u0 > 0, e.poly u0 = 0 → 0 < deriv e.poly u0 →
    ∃ sDeep : ℝ → ℝ,
      Tendsto (fun eps => cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 u0) ∧
      ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        let δ := cubeRoot eps
        sDeep eps ∈ labelSet threshold depth δ ∧
        route.periodHalfSlope laps δ (sDeep eps) = 0 ∧
        deriv (route.periodHalfSlope laps δ) (sDeep eps) < 0 ∧
        CriticalOrder (route.periodAt laps δ) (sDeep eps) 1 ∧
        NegativeCurvature (route.periodAt laps δ) (sDeep eps) ∧
        IsLocalMax (route.periodAt laps δ) (sDeep eps)
  /-- If `P.logCoeff < 0`, no critical point has `action t ≤ (2 + 2n) * logWidth δ`. -/
  no_log_crit : P.logCoeff < 0 →
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
      action t ≤ (2 + 2 * (order : ℝ)) * logWidth (cubeRoot eps) →
      deriv (route.periodAt laps (cubeRoot eps)) t ≠ 0
  /-- Every algebraic critical point clusters at a positive root of some active edge. -/
  alg_cluster : ∀ r > 0,
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
      (2 + 2 * (order : ℝ)) * logWidth (cubeRoot eps) < action t →
      deriv (route.periodAt laps (cubeRoot eps)) t = 0 →
      0 < P.logCoeff ∧ action t / logWidth (cubeRoot eps) ≤ 2 + 2 * (order : ℝ) ∨
      ∃ e ∈ P.activeEdges, ∃ u0 > 0, e.poly u0 = 0 ∧
        |cubeRoot eps ^ 2 * t / eps ^ e.alpha - u0| < r

/-- Complete Proposition 16 + Section 6.2 classification on a `CriticalWindow`. -/
theorem Assembled.label_critical_count {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {terms : ℕ → ℝ → ℝ} {threshold depth size cost : ℝ}
    (built : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (s : FoldSplit fast slow fold height order coeff)
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (series : Central.Series fast slow route.cut terms)
    (fac : s.FactorData terms)
    (window : CriticalWindow route laps lower upper order threshold depth size cost) :
    LabelCriticalSummary route laps (s.periodPoly terms) threshold depth := by
  let P := s.periodPoly terms
  have hc : 0 < coeff := inputs.positive
  have hbc_ne : P.logCoeff ≠ 0 := P.logCoeff_ne_zero hc.ne'
  obtain ⟨L, hL, hsuper⟩ :=
    Assembled.hatGain_superpoly built inputs.shape inputs.bias inputs.units s sb fac (2 * order + 1)
  let M0 := max (2 + 2 * (order : ℝ)) (kappa * L + 1)
  have hM0_1 : 2 + 2 * (order : ℝ) ≤ M0 := le_max_left _ _
  have hM0_2 : kappa * L + 1 ≤ M0 := le_max_right _ _
  have hlog := Assembled.log_scale_count built inputs s sb series fac window hL hsuper hM0_1 hM0_2
  have hclus := fun r hr =>
    Assembled.alg_cluster_to_active_roots built inputs s sb series fac window hL hsuper hM0_2 r hr
  have hrb := P.activeEdges_root_bound hc
  -- Helper: any `s_alg` with `d(s_alg) / eps^α ∈ [u1, u2]` (`u1 > 0, α < 2/3`) eventually lies in `labelSet` and has `action > M0 * logWidth δ`.
  have hin_alg (e : NewtonEdge order coeff P) {u1 u2 : ℝ} (hu1 : 0 < u1) :
      ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        cubeRoot eps ^ 2 * t / eps ^ e.alpha ∈ Icc u1 u2 →
        t ∈ labelSet threshold depth (cubeRoot eps) ∧ M0 * logWidth (cubeRoot eps) < action t := by
    have hpow_neg : 0 < 2 / 3 - e.alpha := by linarith [e.alpha_lt]
    have hs_low : Tendsto (fun eps : ℝ => eps ^ e.alpha * u1 / cubeRoot eps ^ 2) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun eps : ℝ => eps ^ (-(2 / 3 - e.alpha)) * u1) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop hpow_neg).comp tendsto_inv_nhdsGT_zero).atTop_mul_const hu1 |>.congr' <|
          Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => by
            dsimp only [Function.comp_apply]
            rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]
      refine h1.congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun eps (heps : 0 < eps) => ?_
      dsimp only; rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
        mul_div_right_comm, ← Real.rpow_sub heps]; ring_nf
    have hd_hi : Tendsto (fun eps : ℝ => eps ^ e.alpha * u2) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 e.alpha (Or.inr e.alpha_pos.le)).tendsto.comp
        (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const u2
      rw [Real.zero_rpow e.alpha_pos.ne', zero_mul] at h
      exact h.congr fun _ => rfl
    have hM0_pos : 0 < M0 := by linarith
    have hact_big : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        M0 * logWidth (cubeRoot eps) < action (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) := by
      have hpos_exp : 0 < (3 / 2 : ℝ) * (2 / 3 - e.alpha) := by linarith
      have hrat : Tendsto (fun eps : ℝ => M0 * logWidth (cubeRoot eps) /
          action (eps ^ e.alpha * u1 / cubeRoot eps ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hmaj : Tendsto (fun eps : ℝ => (M0 / (3 * kappa * u1 ^ (3 / 2 : ℝ))) *
            (Real.log eps⁻¹ / (eps⁻¹) ^ ((3 / 2 : ℝ) * (2 / 3 - e.alpha)))) (𝓝[>] 0) (𝓝 0) := by
          have hl := isLittleO_log_rpow_atTop hpos_exp
          have h := (hl.tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero).const_mul (M0 / (3 * kappa * u1 ^ (3 / 2 : ℝ)))
          rw [mul_zero] at h
          exact h.congr fun _ => rfl
        refine squeeze_zero' ?_ ?_ hmaj
        · filter_upwards [self_mem_nhdsWithin,
            (logWidth_grows.comp cubeRoot_limit).eventually_gt_atTop 0] with eps (heps : 0 < eps) hlw
          have hdp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
          have ht_p : 0 < eps ^ e.alpha * u1 / cubeRoot eps ^ 2 := by positivity
          exact div_nonneg (mul_nonneg hM0_pos.le hlw.le) (action_pos ht_p).le
        · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
          have hdp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
          have ht_p : 0 < eps ^ e.alpha * u1 / cubeRoot eps ^ 2 := by positivity
          have hlog_eq : logWidth (cubeRoot eps) = Real.log eps⁻¹ / 3 := by
            unfold logWidth; rw [cubeRoot, ← Real.inv_rpow heps.le, Real.log_rpow (inv_pos.mpr heps)]; ring
          have hs_eq : eps ^ e.alpha * u1 / cubeRoot eps ^ 2 = u1 * (eps⁻¹) ^ (2 / 3 - e.alpha) := by
            rw [cubeRoot, ← Real.rpow_natCast (eps ^ (3 : ℝ)⁻¹) 2, ← Real.rpow_mul heps.le,
              mul_div_right_comm, ← Real.rpow_sub heps, Real.inv_rpow heps.le, ← Real.rpow_neg heps.le]; ring_nf
          rw [hlog_eq, action_power ht_p, hs_eq,
            Real.mul_rpow hu1.le (Real.rpow_pos_of_pos (inv_pos.mpr heps) _).le,
            ← Real.rpow_mul (inv_pos.mpr heps).le]
          exact le_of_eq (by
            have hkappa : kappa ≠ 0 := kappa_pos.ne'
            have hu1r : u1 ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
            rw [show (2 / 3 - e.alpha) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * (2 / 3 - e.alpha) by ring]
            field_simp [hkappa, hu1r])
      filter_upwards [hrat.eventually (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with eps hlt (heps : 0 < eps)
      have hdp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      have ht_p : 0 < eps ^ e.alpha * u1 / cubeRoot eps ^ 2 := by positivity
      exact (div_lt_one (action_pos ht_p)).mp hlt
    filter_upwards [self_mem_nhdsWithin, hs_low.eventually_gt_atTop (max threshold 1),
      hd_hi.eventually (Iio_mem_nhds window.deep), hact_big]
      with eps (heps : 0 < eps) hlow hhi hact_b t ht
    have hdp : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    have ht_ge : eps ^ e.alpha * u1 / cubeRoot eps ^ 2 ≤ t := by
      have h := (le_div_iff₀ (Real.rpow_pos_of_pos heps _)).mp ht.1
      rw [div_le_iff₀ (sq_pos_of_pos hdp)]; linarith
    have ht_le : t ≤ eps ^ e.alpha * u2 / cubeRoot eps ^ 2 := by
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos heps _)).mp ht.2
      rw [le_div_iff₀ (sq_pos_of_pos hdp)]; linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [le_max_right threshold 1]) (hlow.le.trans ht_ge)
    have ht_mem : t ∈ labelSet threshold depth (cubeRoot eps) :=
      ⟨(le_max_left threshold 1).trans_lt (hlow.trans_le ht_ge),
        (lt_div_iff₀' (sq_pos_of_pos hdp)).mpr <| by
          have := mul_le_mul_of_nonneg_left ht_le (sq_nonneg (cubeRoot eps))
          rw [mul_div_cancel₀ _ (sq_pos_of_pos hdp).ne'] at this
          exact this.trans_lt hhi⟩
    have hact_le : action (eps ^ e.alpha * u1 / cubeRoot eps ^ 2) ≤ action t :=
      ht_ge.eq_or_lt.elim (fun h => h ▸ le_rfl)
        (fun hlt => (action_strict (lt_of_lt_of_le (by linarith [le_max_right threshold 1]) hlow.le) hlt).le)
    exact ⟨ht_mem, hact_b.trans_le hact_le⟩
  -- Helper: when `P.logCoeff > 0`, `sLog eps` exists and `action (sLog eps) / logWidth δ → 1 + P.logNu`.
  have hlog_max : 0 < P.logCoeff →
      ∃ sLog : ℝ → ℝ,
        Tendsto (fun eps => action (sLog eps) / logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 (1 + (P.logNu : ℝ))) ∧
        ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          let δ := cubeRoot eps
          sLog eps ∈ labelSet threshold depth δ ∧
          lowMark δ < sLog eps ∧
          route.periodHalfSlope laps δ (sLog eps) = 0 ∧
          deriv (route.periodHalfSlope laps δ) (sLog eps) < 0 ∧
          CriticalOrder (route.periodAt laps δ) (sLog eps) 1 ∧
          NegativeCurvature (route.periodAt laps δ) (sLog eps) ∧
          IsLocalMax (route.periodAt laps δ) (sLog eps) := fun hbp => by
    obtain ⟨sLog, hlim, hev⟩ := hlog.2 hbp
    exact ⟨sLog, hlim, hev.mono fun eps h => ⟨h.1.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩⟩
  -- Helper: for any simple root `u0` of an active edge `e` with `0 < deriv e.poly u0`, construct `sDeep`.
  have hedge_max : ∀ e ∈ P.activeEdges, ∀ u0 > 0, e.poly u0 = 0 → 0 < deriv e.poly u0 →
      ∃ sDeep : ℝ → ℝ,
        Tendsto (fun eps => cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha) (𝓝[>] 0) (𝓝 u0) ∧
        ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          let δ := cubeRoot eps
          sDeep eps ∈ labelSet threshold depth δ ∧
          route.periodHalfSlope laps δ (sDeep eps) = 0 ∧
          deriv (route.periodHalfSlope laps δ) (sDeep eps) < 0 ∧
          CriticalOrder (route.periodAt laps δ) (sDeep eps) 1 ∧
          NegativeCurvature (route.periodAt laps δ) (sDeep eps) ∧
          IsLocalMax (route.periodAt laps δ) (sDeep eps) := by
    intro e _ u0 hu0 hz0 hdp
    have hseq : ∀ k : ℕ, ∃ r0 ∈ Ioo 0 (min (u0 / 2) (1 / ((k : ℝ) + 1))),
        ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ s1,
          cubeRoot eps ^ 2 * s1 / eps ^ e.alpha ∈ Ioo (u0 - r0) (u0 + r0) ∧
          route.periodHalfSlope laps (cubeRoot eps) s1 = 0 ∧
          deriv (route.periodHalfSlope laps (cubeRoot eps)) s1 < 0 ∧
          CriticalOrder (route.periodAt laps (cubeRoot eps)) s1 1 ∧
          NegativeCurvature (route.periodAt laps (cubeRoot eps)) s1 ∧
          IsLocalMax (route.periodAt laps (cubeRoot eps)) s1 := fun k => by
      have hρ : min (u0 / 2) (1 / ((k : ℝ) + 1)) ∈ Ioo 0 (u0 * 3 / 4) :=
        ⟨lt_min (half_pos hu0) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
      obtain ⟨r0, hr0, hev⟩ :=
        Assembled.alg_simple_root_count built inputs s sb series fac e hu0
          (by linarith : 0 < u0 * 3 / 4) (by linarith) hz0 hdp.ne' _ hρ
      refine ⟨r0, hr0, hev.mono fun eps ⟨s1, hin, hz, hc1, hpos, _, _⟩ => ?_⟩
      obtain ⟨hdn, hnc, hmax⟩ := hpos hdp
      exact ⟨s1, hin, hz, hdn, hc1, hnc, hmax⟩
    obtain ⟨rBase, hrBase, hbase_ev⟩ :=
      Assembled.alg_simple_root_count built inputs s sb series fac e hu0
        (half_pos hu0) (half_lt_self hu0) hz0 hdp.ne' (u0 / 4) ⟨by linarith, by linarith⟩
    have hmem_base := hin_alg e (u1 := u0 - rBase) (u2 := u0 + rBase) (by linarith [hrBase.2])
    let sDeep : ℝ → ℝ := fun eps =>
      if h : ∃ s1, cubeRoot eps ^ 2 * s1 / eps ^ e.alpha ∈ Ioo (u0 - rBase) (u0 + rBase) ∧
          route.periodHalfSlope laps (cubeRoot eps) s1 = 0 ∧
          deriv (route.periodHalfSlope laps (cubeRoot eps)) s1 < 0 ∧
          CriticalOrder (route.periodAt laps (cubeRoot eps)) s1 1 ∧
          NegativeCurvature (route.periodAt laps (cubeRoot eps)) s1 ∧
          IsLocalMax (route.periodAt laps (cubeRoot eps)) s1
      then h.choose else 1
    have hsDeep_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        cubeRoot eps ^ 2 * sDeep eps / eps ^ e.alpha ∈ Ioo (u0 - rBase) (u0 + rBase) ∧
        sDeep eps ∈ labelSet threshold depth (cubeRoot eps) ∧
        route.periodHalfSlope laps (cubeRoot eps) (sDeep eps) = 0 ∧
        deriv (route.periodHalfSlope laps (cubeRoot eps)) (sDeep eps) < 0 ∧
        CriticalOrder (route.periodAt laps (cubeRoot eps)) (sDeep eps) 1 ∧
        NegativeCurvature (route.periodAt laps (cubeRoot eps)) (sDeep eps) ∧
        IsLocalMax (route.periodAt laps (cubeRoot eps)) (sDeep eps) := by
      filter_upwards [hbase_ev, hmem_base] with eps ⟨s1, hin, hz, hc1, hpos, _, _⟩ hmb
      obtain ⟨hdn, hnc, hmax⟩ := hpos hdp
      have hex : ∃ s1, cubeRoot eps ^ 2 * s1 / eps ^ e.alpha ∈ Ioo (u0 - rBase) (u0 + rBase) ∧
          route.periodHalfSlope laps (cubeRoot eps) s1 = 0 ∧
          deriv (route.periodHalfSlope laps (cubeRoot eps)) s1 < 0 ∧
          CriticalOrder (route.periodAt laps (cubeRoot eps)) s1 1 ∧
          NegativeCurvature (route.periodAt laps (cubeRoot eps)) s1 ∧
          IsLocalMax (route.periodAt laps (cubeRoot eps)) s1 := ⟨s1, hin, hz, hdn, hc1, hnc, hmax⟩
      have hsp := hex.choose_spec
      have heq : sDeep eps = hex.choose := by dsimp only [sDeep]; rw [dite_eq_left hex]
      rw [heq]
      exact ⟨hsp.1, (hmb _ (Ioo_subset_Icc_self hsp.1)).1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    refine ⟨sDeep, ?_, hsDeep_ev.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    obtain ⟨r0, hr0, hev⟩ :=
      Assembled.alg_simple_root_count built inputs s sb series fac e hu0
        (half_pos hu0) (half_lt_self hu0) hz0 hdp.ne' (min (min rBase ρ) (u0 / 4))
        ⟨lt_min (lt_min hrBase.1 hρ) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    filter_upwards [hbase_ev, hev, hsDeep_ev] with eps ⟨_, _, _, _, _, _, hb_uniq⟩ ⟨s1, hin1, hz1, _⟩ hsd
    have h1_in_base : cubeRoot eps ^ 2 * s1 / eps ^ e.alpha ∈ Icc (u0 - rBase) (u0 + rBase) := by
      have : r0 < rBase := hr0.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hin1.1], by linarith [hin1.2]⟩
    have heq : sDeep eps = s1 := by
      have hs1_eq := (hb_uniq s1 h1_in_base).mp hz1
      have hsd_eq := (hb_uniq (sDeep eps) (Ioo_subset_Icc_self hsd.1)).mp hsd.2.2.1
      exact hsd_eq.trans hs1_eq.symm
    rw [heq, Real.dist_eq, abs_lt]
    have : r0 < ρ := hr0.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hin1.1], by linarith [hin1.2]⟩
  -- Build the common finite-root-window count & structure!
  have hno_log : P.logCoeff < 0 →
      ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
        action t ≤ (2 + 2 * (order : ℝ)) * logWidth (cubeRoot eps) →
        deriv (route.periodAt laps (cubeRoot eps)) t ≠ 0 := fun hbn => by
    filter_upwards [hlog.1 hbn] with eps hpos t ht hact
    have hact_m : action t ≤ M0 * logWidth (cubeRoot eps) := by
      by_cases hlw : 0 ≤ logWidth (cubeRoot eps)
      · exact hact.trans (mul_le_mul_of_nonneg_right hM0_1 hlw)
      · have hact_p : 0 < action t := action_pos (window.high.trans ht.1)
        have : (2 + 2 * (order : ℝ)) * logWidth (cubeRoot eps) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hlw)
        linarith
    exact ((periodAt_critical_iff_slope (window.high.trans ht.1)).not.mpr (hpos t ⟨ht, hact_m⟩).ne')
  have halg_clus : ∀ r > 0,
      ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
        (2 + 2 * (order : ℝ)) * logWidth (cubeRoot eps) < action t →
        deriv (route.periodAt laps (cubeRoot eps)) t = 0 →
        0 < P.logCoeff ∧ action t / logWidth (cubeRoot eps) ≤ 2 + 2 * (order : ℝ) ∨
        ∃ e ∈ P.activeEdges, ∃ u0 > 0, e.poly u0 = 0 ∧
          |cubeRoot eps ^ 2 * t / eps ^ e.alpha - u0| < r := fun r hr => by
    by_cases hbp : 0 < P.logCoeff
    · obtain ⟨sLog, hlim, hev_l⟩ := hlog.2 hbp
      have hnu_lt : 1 + (P.logNu : ℝ) < 2 + 2 * (order : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr P.logNu_le
        push_cast at h; linarith
      filter_upwards [hclus r hr, hev_l,
        hlim.eventually (Iic_mem_nhds hnu_lt)]
        with eps hcl hsl hle_nu t ht _ hzt
      have hsl_z := (periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt
      by_cases hle : action t ≤ M0 * logWidth (cubeRoot eps)
      · left; refine ⟨hbp, ?_⟩
        rw [(hsl.2.2.2.2.2.2.2.2.1 t ⟨ht, hle⟩).mp hsl_z]
        exact hle_nu
      · right; exact hcl t ht (lt_of_not_ge hle) hsl_z
    · have hbn : P.logCoeff < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hbc_ne
      filter_upwards [hclus r hr, hlog.1 hbn] with eps hcl hno t ht _ hzt
      have hsl_z := (periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt
      by_cases hle : action t ≤ M0 * logWidth (cubeRoot eps)
      · exact ((hno t ⟨ht, hle⟩).ne' hsl_z).elim
      · right; exact hcl t ht (lt_of_not_ge hle) hsl_z
  -- Helper: deduce `e.alpha` and `e.hAlpha` from `e.has1 = true ∧ e.has2 = true` and `hB`.
  have hedge_12_params (e : NewtonEdge order coeff P) (h1 : e.has1 = true) (h2 : e.has2 = true) :
      e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
      e.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) := by
    have hB := (e.h2_eq h2).1
    have hm := P.mBeta_add_two_le_of_hasBeta hB
    have ha1 := e.h1_eq h1; have ha2 := (e.h2_eq h2).2
    have hdiff_eq : ((order - P.mBeta : ℕ) : ℝ) = (order : ℝ) - (P.mBeta : ℝ) := Nat.cast_sub (by omega)
    have hdiff_pos : 0 < ((order - P.mBeta : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < order - P.mBeta)
    have hα : e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) := by
      rw [eq_div_iff hdiff_pos.ne', hdiff_eq]; linarith
    refine ⟨hα, ?_⟩
    rw [← ha1, hα]; ring
  -- Helper to assemble the `two_max_structure` conclusion from `two_maxima_structure`.
  have hmk_two (hbp : 0 < P.logCoeff) (e : NewtonEdge order coeff P) (he_mem : e ∈ P.activeEdges)
      (u0 : ℝ) (hu0 : 0 < u0) (hz0 : e.poly u0 = 0) (hup : 0 < deriv e.poly u0 ∨ deriv e.poly u0 = 0) :
      0 < P.logCoeff ∧
      2 ≤ order ∧ P.hasBeta ∧ P.hasGamma ∧ 0 < P.mBeta ∧ P.mBeta < order ∧
      P.betaCoeff < 0 ∧ 0 < P.gammaCoeff ∧ 3 * P.pGamma < 2 * P.mBeta ∧
      P.logI = 0 ∧ P.logJ = P.pGamma + 1 ∧ P.logNu = 3 * (P.pGamma + 1) ∧
      P.logCoeff = P.gammaCoeff ∧ P.mBeta ≤ P.pGamma * (order - P.mBeta) ∧
      ∃ e' ∈ P.activeEdges, e'.has1 = true ∧ e'.has2 = true ∧
        e'.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
        e'.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) ∧
        ∃ u' > 0, e'.poly u' = 0 ∧ (0 < deriv e'.poly u' ∨ deriv e'.poly u' = 0) := by
    have htw := P.two_maxima_structure hc hbp e u0 hu0 hz0 hup
    have ⟨he1, he2⟩ : e.has1 = true ∧ e.has2 = true := by
      have htwo := e.two_terms
      have hrc := e.roots_classified hc
      by_cases hall : e.has1 = true ∧ e.has2 = true ∧ e.has3 = true
      · exact ⟨hall.1, hall.2.1⟩
      · rcases hrc.2 hall with hn | ⟨u', _, _, hall', hdn', _, h2s⟩
        · exact (hn u0 hu0 hz0).elim
        · have heq : u0 = u' := (hall' u0 hu0).mp hz0
          subst heq
          cases h1 : e.has1 <;> cases h2 : e.has2 <;> cases h3 : e.has3 <;>
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at htwo hall
          · omega
          · omega
          · omega
          · exfalso; nlinarith [h2s h1, hup.resolve_right hdn', htw.2.2.2.2.2.1]
          · omega
          · exfalso
            have hγn : P.gammaCoeff < 0 := by
              unfold NewtonEdge.poly at hz0; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, add_zero] at hz0
              nlinarith [pow_pos hu0 order]
            linarith [htw.2.2.2.2.2.2.1]
          · exact ⟨rfl, rfl⟩
          · exact (hall ⟨trivial, trivial, trivial⟩).elim
    obtain ⟨hα, hh⟩ := hedge_12_params e he1 he2
    exact ⟨hbp, htw.1, htw.2.1, htw.2.2.1, htw.2.2.2.1, htw.2.2.2.2.1,
      htw.2.2.2.2.2.1, htw.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.2.1,
      htw.2.2.2.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.2.2.2.1, htw.2.2.2.2.2.2.2.2.2.2.2.1,
      htw.2.2.2.2.2.2.2.2.2.2.2.2, e, he_mem, he1, he2, hα, hh, u0, hu0, hz0, hup⟩
  -- Helper: prove `count ∧ two_max_structure` jointly from the finite case split on `P.activeEdges`.
  let countProp (eps : ℝ) : Prop :=
    let δ := cubeRoot eps
    let S := labelSet threshold depth δ
    let crit := {t : ℝ | t ∈ S ∧ deriv (route.periodAt laps δ) t = 0}
    let maxs := {t : ℝ | t ∈ S ∧ IsLocalMax (route.periodAt laps δ) t}
    (∃ L : List (ℝ × ℕ),
      (∀ t ∈ crit, ∃ m, (t, m) ∈ L) ∧
      (∀ p ∈ L, p.1 ∈ crit ∧ (p.2 = 1 ∨ p.2 = 2) ∧ CriticalOrder (route.periodAt laps δ) p.1 p.2) ∧
      L.Nodup ∧ (L.map Prod.snd).sum ≤ 3) ∧
    (∀ t ∈ maxs, NegativeCurvature (route.periodAt laps δ) t ∧ CriticalOrder (route.periodAt laps δ) t 1) ∧
    ((∃ t1 ∈ maxs, ∀ t ∈ maxs, t = t1) ∨
     (∃ t1 ∈ maxs, ∃ t2 ∈ maxs, t1 < t2 ∧ ∀ t ∈ maxs, t = t1 ∨ t = t2))
  let twoProp (eps : ℝ) : Prop :=
    let δ := cubeRoot eps
    let S := labelSet threshold depth δ
    ∀ t1 ∈ S, ∀ t2 ∈ S, t1 < t2 →
      IsLocalMax (route.periodAt laps δ) t1 →
      IsLocalMax (route.periodAt laps δ) t2 →
      0 < P.logCoeff ∧
      2 ≤ order ∧ P.hasBeta ∧ P.hasGamma ∧ 0 < P.mBeta ∧ P.mBeta < order ∧
      P.betaCoeff < 0 ∧ 0 < P.gammaCoeff ∧ 3 * P.pGamma < 2 * P.mBeta ∧
      P.logI = 0 ∧ P.logJ = P.pGamma + 1 ∧ P.logNu = 3 * (P.pGamma + 1) ∧
      P.logCoeff = P.gammaCoeff ∧ P.mBeta ≤ P.pGamma * (order - P.mBeta) ∧
      ∃ e ∈ P.activeEdges, e.has1 = true ∧ e.has2 = true ∧
        e.alpha = 1 / ((order - P.mBeta : ℕ) : ℝ) ∧
        e.hAlpha = (order : ℝ) / ((order - P.mBeta : ℕ) : ℝ) ∧
        ∃ u0 > 0, e.poly u0 = 0 ∧ (0 < deriv e.poly u0 ∨ deriv e.poly u0 = 0)
  have hcount_and_two : ∀ᶠ eps in 𝓝[>] (0 : ℝ), countProp eps ∧ twoProp eps := by
    obtain ⟨best, hbest⟩ := window.choose_maximum
    have hlog_part : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        let δ := cubeRoot eps
        let S := labelSet threshold depth δ
        (P.logCoeff < 0 ∧ ∀ t ∈ S, action t ≤ M0 * logWidth δ →
          deriv (route.periodAt laps δ) t ≠ 0) ∨
        (0 < P.logCoeff ∧ ∃ s0 ∈ S, action s0 < M0 * logWidth δ ∧
          deriv (route.periodAt laps δ) s0 = 0 ∧
          CriticalOrder (route.periodAt laps δ) s0 1 ∧
          NegativeCurvature (route.periodAt laps δ) s0 ∧
          IsLocalMax (route.periodAt laps δ) s0 ∧
          ∀ t ∈ S, action t ≤ M0 * logWidth δ →
            (deriv (route.periodAt laps δ) t = 0 ↔ t = s0)) := by
      rcases lt_or_gt_of_ne hbc_ne with hbn | hbp
      · exact (hlog.1 hbn).mono fun eps hp => Or.inl ⟨hbn, fun t ht ha =>
          (periodAt_critical_iff_slope (window.high.trans ht.1)).not.mpr (hp t ⟨ht, ha⟩).ne'⟩
      · obtain ⟨sLog, _, hev⟩ := hlog.2 hbp
        exact hev.mono fun eps h => Or.inr ⟨hbp, sLog eps, h.1.1, h.2.2.1,
          (periodAt_critical_iff_slope (window.high.trans h.1.1.1)).mpr h.2.2.2.1,
          h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun t ht ha => by
            rw [periodAt_critical_iff_slope (window.high.trans ht.1)]
            exact h.2.2.2.2.2.2.2.2.1 t ⟨ht, ha⟩⟩
    -- Reusable helper: 0 algebraic critical points.
    have h0_alg (hno_alg : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
        M0 * logWidth (cubeRoot eps) < action t → deriv (route.periodAt laps (cubeRoot eps)) t ≠ 0) :
        ∀ᶠ eps in 𝓝[>] (0 : ℝ), countProp eps ∧ twoProp eps := by
      filter_upwards [hlog_part, hno_alg, hbest] with eps hlp hna hbm
      rcases hlp with ⟨_, hno_l⟩ | ⟨_, s0, hs0_S, _, hz0, hc1, hnc, hmx, huniq⟩
      · exfalso; by_cases ha : action (best eps) ≤ M0 * logWidth (cubeRoot eps)
        · exact hno_l _ hbm.1 ha hbm.local_max.deriv_eq_zero
        · exact hna _ hbm.1 (lt_of_not_ge ha) hbm.local_max.deriv_eq_zero
      · have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 := fun t ht => by
          by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
          · exact huniq t ht ha
          · exact ⟨fun hz => (hna t ht (lt_of_not_ge ha) hz).elim, fun he => by subst he; exact hz0⟩
        exact ⟨⟨⟨[(s0, 1)], fun t ⟨ht, hz⟩ => ⟨1, by simp [(hall_z t ht).mp hz]⟩,
          fun p hp => by simp at hp; subst hp; exact ⟨⟨hs0_S, hz0⟩, Or.inl rfl, hc1⟩,
          by simp, by simp⟩,
          fun t ⟨ht, hmt⟩ => by rw [(hall_z t ht).mp hmt.deriv_eq_zero]; exact ⟨hnc, hc1⟩,
          Or.inl ⟨s0, ⟨hs0_S, hmx⟩, fun t ⟨ht, hmt⟩ => (hall_z t ht).mp hmt.deriv_eq_zero⟩⟩,
          fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
            rw [(hall_z t1 ht1).mp hm1.deriv_eq_zero, (hall_z t2 ht2).mp hm2.deriv_eq_zero] at hlt
            exact (lt_irrefl _ hlt).elim⟩
    -- Reusable helper: 1 simple algebraic root `(e, u0)`.
    have h1_simple (e : NewtonEdge order coeff P) (he_mem : e ∈ P.activeEdges)
        (u0 : ℝ) (hu0 : 0 < u0) (hz0 : e.poly u0 = 0) (hd_ne : deriv e.poly u0 ≠ 0)
        (honly : ∀ e' ∈ P.activeEdges, ∀ u' > 0, e'.poly u' = 0 → e'.alpha = e.alpha ∧ u' = u0) :
        ∀ᶠ eps in 𝓝[>] (0 : ℝ), countProp eps ∧ twoProp eps := by
      obtain ⟨r0, hr0, hroot⟩ :=
        Assembled.alg_simple_root_count built inputs s sb series fac e hu0
          (half_pos hu0) (half_lt_self hu0) hz0 hd_ne (u0 / 4) ⟨by linarith, by linarith⟩
      have hmem_r := hin_alg e (u1 := u0 - r0) (u2 := u0 + r0) (by linarith [hr0.2])
      filter_upwards [hlog_part, hroot, hmem_r, hclus r0 hr0.1, hbest] with eps hlp hrt hm hcl hbm
      obtain ⟨s1, hin1, hsl1, hc1_1, hpos1, hneg1, huniq1⟩ := hrt
      have hs1_in := hm s1 (Ioo_subset_Icc_self hin1)
      have hz1 := (periodAt_critical_iff_slope (window.high.trans hs1_in.1.1)).mpr hsl1
      have halg_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
          M0 * logWidth (cubeRoot eps) < action t →
          (deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s1) := fun t ht ha => by
        constructor
        · intro hzt
          obtain ⟨e', he', u', hu', hz', hdist⟩ :=
            hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          obtain ⟨hα_eq, hu_eq⟩ := honly e' he' u' hu' hz'
          rw [hα_eq, hu_eq] at hdist
          have hmem_icc : cubeRoot eps ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) := by
            rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
          exact (huniq1 t hmem_icc).mp ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
        · rintro rfl; exact hz1
      rcases lt_or_gt_of_ne hd_ne with hdn | hdp
      · obtain ⟨_, _, hnot_mx1⟩ := hneg1 hdn
        rcases hlp with ⟨_, hno_l⟩ | ⟨_, s0, hs0_S, hs0_a, hz0, hc1_0, hnc0, hmx0, huniq0⟩
        · exfalso; by_cases ha : action (best eps) ≤ M0 * logWidth (cubeRoot eps)
          · exact hno_l _ hbm.1 ha hbm.local_max.deriv_eq_zero
          · exact hnot_mx1 ((halg_z _ hbm.1 (lt_of_not_ge ha)).mp hbm.local_max.deriv_eq_zero ▸ hbm.local_max)
        · have hs0_lt_s1 : s0 < s1 := by
            by_contra hge; push Not at hge
            rcases hge.eq_or_lt with heq | hlt
            · linarith [heq ▸ hs1_in.2, hs0_a]
            · linarith [action_strict (window.high.trans hs1_in.1.1) hlt, hs1_in.2, hs0_a]
          have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
              deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 ∨ t = s1 := fun t ht => by
            by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
            · exact ⟨fun hz => Or.inl ((huniq0 t ht ha).mp hz),
                fun h => h.elim (fun he => he ▸ hz0) (fun he => by linarith [he ▸ hs1_in.2])⟩
            · exact ⟨fun hz => Or.inr ((halg_z t ht (lt_of_not_ge ha)).mp hz),
                fun h => h.elim (fun he => by linarith [he ▸ hs0_a]) (fun he => he ▸ hz1)⟩
          have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
              IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s0 := fun t ht hmt => by
            rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl
            · rfl
            · exact (hnot_mx1 hmt).elim
          refine ⟨⟨⟨[(s0, 1), (s1, 1)],
            fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl <;> exact ⟨1, by simp⟩,
            fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact ⟨⟨hs0_S, hz0⟩, Or.inl rfl, hc1_0⟩
              · exact ⟨⟨hs1_in.1, hz1⟩, Or.inl rfl, hc1_1⟩,
            by simp [hs0_lt_s1.ne], by simp⟩,
            fun t ⟨ht, hmt⟩ => by rw [hmax_eq t ht hmt]; exact ⟨hnc0, hc1_0⟩,
            Or.inl ⟨s0, ⟨hs0_S, hmx0⟩, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
            fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
              rw [hmax_eq t1 ht1 hm1, hmax_eq t2 ht2 hm2] at hlt; exact (lt_irrefl _ hlt).elim⟩
      · obtain ⟨_, hnc1, hmx1⟩ := hpos1 hdp
        rcases hlp with ⟨_, hno_l⟩ | ⟨hbp, s0, hs0_S, hs0_a, hz0_l, hc1_0, hnc0, hmx0, huniq0⟩
        · have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
              deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s1 := fun t ht => by
            by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
            · exact ⟨fun hz => (hno_l t ht ha hz).elim, fun he => he ▸ hz1⟩
            · exact halg_z t ht (lt_of_not_ge ha)
          exact ⟨⟨⟨[(s1, 1)], fun t ⟨ht, hz⟩ => ⟨1, by simp [(hall_z t ht).mp hz]⟩,
            fun p hp => by simp at hp; subst hp; exact ⟨⟨hs1_in.1, hz1⟩, Or.inl rfl, hc1_1⟩,
            by simp, by simp⟩,
            fun t ⟨ht, hmt⟩ => by rw [(hall_z t ht).mp hmt.deriv_eq_zero]; exact ⟨hnc1, hc1_1⟩,
            Or.inl ⟨s1, ⟨hs1_in.1, hmx1⟩, fun t ⟨ht, hmt⟩ => (hall_z t ht).mp hmt.deriv_eq_zero⟩⟩,
            fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
              rw [(hall_z t1 ht1).mp hm1.deriv_eq_zero, (hall_z t2 ht2).mp hm2.deriv_eq_zero] at hlt
              exact (lt_irrefl _ hlt).elim⟩
        · have hs0_lt_s1 : s0 < s1 := by
            by_contra hge; push Not at hge
            rcases hge.eq_or_lt with heq | hlt
            · linarith [heq ▸ hs1_in.2, hs0_a]
            · linarith [action_strict (window.high.trans hs1_in.1.1) hlt, hs1_in.2, hs0_a]
          have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
              deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 ∨ t = s1 := fun t ht => by
            by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
            · exact ⟨fun hz => Or.inl ((huniq0 t ht ha).mp hz),
                fun h => h.elim (fun he => he ▸ hz0_l) (fun he => by linarith [he ▸ hs1_in.2])⟩
            · exact ⟨fun hz => Or.inr ((halg_z t ht (lt_of_not_ge ha)).mp hz),
                fun h => h.elim (fun he => by linarith [he ▸ hs0_a]) (fun he => he ▸ hz1)⟩
          exact ⟨⟨⟨[(s0, 1), (s1, 1)],
            fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl <;> exact ⟨1, by simp⟩,
            fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact ⟨⟨hs0_S, hz0_l⟩, Or.inl rfl, hc1_0⟩
              · exact ⟨⟨hs1_in.1, hz1⟩, Or.inl rfl, hc1_1⟩,
            by simp [hs0_lt_s1.ne], by simp⟩,
            fun t ⟨ht, hmt⟩ => by
              rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl
              · exact ⟨hnc0, hc1_0⟩
              · exact ⟨hnc1, hc1_1⟩,
            Or.inr ⟨s0, ⟨hs0_S, hmx0⟩, s1, ⟨hs1_in.1, hmx1⟩, hs0_lt_s1,
              fun t ⟨ht, hmt⟩ => (hall_z t ht).mp hmt.deriv_eq_zero⟩⟩,
            fun _ _ _ _ _ _ _ => hmk_two hbp e he_mem u0 hu0 hz0 (Or.inl hdp)⟩
    -- Reusable helper: 2 ordered simple algebraic roots `(e_lo, u_lo)` (min) and `(e_hi, u_hi)` (max)
    -- with `s_lo < s_hi` eventually (covers both 1 trinomial with 2 roots AND 2 distinct binomial edges!).
    have h2_simple (eLo eHi : NewtonEdge order coeff P) (heLo : eLo ∈ P.activeEdges) (heHi : eHi ∈ P.activeEdges)
        (uLo uHi : ℝ) (huLo : 0 < uLo) (huHi : 0 < uHi)
        (hzLo : eLo.poly uLo = 0) (hzHi : eHi.poly uHi = 0)
        (hdLo : deriv eLo.poly uLo < 0) (hdHi : 0 < deriv eHi.poly uHi)
        (hsep : eHi.alpha < eLo.alpha ∨ (eHi.alpha = eLo.alpha ∧ uLo < uHi))
        (honly : ∀ e' ∈ P.activeEdges, ∀ u' > 0, e'.poly u' = 0 →
          (e'.alpha = eLo.alpha ∧ u' = uLo) ∨ (e'.alpha = eHi.alpha ∧ u' = uHi)) :
        ∀ᶠ eps in 𝓝[>] (0 : ℝ), countProp eps ∧ twoProp eps := by
      let ρ := if h : eHi.alpha = eLo.alpha then min (min (uLo / 4) (uHi / 4)) ((uHi - uLo) / 4)
        else min (uLo / 4) (uHi / 4)
      have hρ_pos : 0 < ρ := by
        dsimp only [ρ]; split_ifs with h
        · have hu_lt : uLo < uHi := (hsep.resolve_left (by linarith)).2
          exact lt_min (lt_min (by positivity) (by positivity)) (by linarith)
        · exact lt_min (by positivity) (by positivity)
      obtain ⟨rLo, hrLo, hrootLo⟩ :=
        Assembled.alg_simple_root_count built inputs s sb series fac eLo huLo
          (half_pos huLo) (half_lt_self huLo) hzLo hdLo.ne (min ρ (uLo / 4))
          ⟨lt_min hρ_pos (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩
      obtain ⟨rHi, hrHi, hrootHi⟩ :=
        Assembled.alg_simple_root_count built inputs s sb series fac eHi huHi
          (half_pos huHi) (half_lt_self huHi) hzHi hdHi.ne' (min ρ (uHi / 4))
          ⟨lt_min hρ_pos (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩
      have hmLo := hin_alg eLo (u1 := uLo - rLo) (u2 := uLo + rLo) (by linarith [hrLo.2, min_le_right ρ (uLo / 4)])
      have hmHi := hin_alg eHi (u1 := uHi - rHi) (u2 := uHi + rHi) (by linarith [hrHi.2, min_le_right ρ (uHi / 4)])
      have hs_ord : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ tLo tHi,
          cubeRoot eps ^ 2 * tLo / eps ^ eLo.alpha ∈ Ioo (uLo - rLo) (uLo + rLo) →
          cubeRoot eps ^ 2 * tHi / eps ^ eHi.alpha ∈ Ioo (uHi - rHi) (uHi + rHi) →
          tLo < tHi := by
        rcases hsep with hα_lt | ⟨hα_eq, hu_lt⟩
        · have hrat : Tendsto (fun eps : ℝ => eps ^ (eLo.alpha - eHi.alpha) * ((uLo + rLo) / (uHi - rHi)))
              (𝓝[>] 0) (𝓝 0) := by
            have h := ((Real.continuousAt_rpow_const 0 (eLo.alpha - eHi.alpha) (Or.inr (by linarith))).tendsto.comp
              (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const
              ((uLo + rLo) / (uHi - rHi))
            rw [Real.zero_rpow (by linarith), zero_mul] at h
            exact h
          filter_upwards [self_mem_nhdsWithin, hrat.eventually (Iio_mem_nhds zero_lt_one)]
            with eps (heps : 0 < eps) hlt tLo tHi htL htH
          have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
          have huHp : 0 < uHi - rHi := by linarith [hrHi.2, min_le_right ρ (uHi / 4)]
          have hL : cubeRoot eps ^ 2 * tLo < eps ^ eLo.alpha * (uLo + rLo) := by
            linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos heps _)).mp htL.2]
          have hH : eps ^ eHi.alpha * (uHi - rHi) < cubeRoot eps ^ 2 * tHi := by
            linarith [(lt_div_iff₀ (Real.rpow_pos_of_pos heps _)).mp htH.1]
          have hmid : eps ^ eLo.alpha * (uLo + rLo) < eps ^ eHi.alpha * (uHi - rHi) := by
            rw [← div_lt_one (mul_pos (Real.rpow_pos_of_pos heps _) huHp)]
            rw [show eps ^ eLo.alpha * (uLo + rLo) / (eps ^ eHi.alpha * (uHi - rHi)) =
              eps ^ (eLo.alpha - eHi.alpha) * ((uLo + rLo) / (uHi - rHi)) by
              rw [Real.rpow_sub heps]; field_simp [(Real.rpow_pos_of_pos heps eHi.alpha).ne', huHp.ne']]
            exact hlt
          exact lt_of_mul_lt_mul_left (hL.trans (hmid.trans hH)) (sq_nonneg _)
        · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps) tLo tHi htL htH
          have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
          have hρ_eq : ρ = min (min (uLo / 4) (uHi / 4)) ((uHi - uLo) / 4) := dite_eq_left hα_eq
          have hrL : rLo < (uHi - uLo) / 4 := hrLo.2.trans_le ((min_le_left _ _).trans (by rw [hρ_eq]; exact min_le_right _ _))
          have hrH : rHi < (uHi - uLo) / 4 := hrHi.2.trans_le ((min_le_left _ _).trans (by rw [hρ_eq]; exact min_le_right _ _))
          have htH' : cubeRoot eps ^ 2 * tHi / eps ^ eLo.alpha ∈ Ioo (uHi - rHi) (uHi + rHi) := by
            rwa [← hα_eq]
          have hlt_u : cubeRoot eps ^ 2 * tLo / eps ^ eLo.alpha < cubeRoot eps ^ 2 * tHi / eps ^ eLo.alpha := by
            linarith [htL.2, htH'.1]
          have := (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos heps eLo.alpha)).mp hlt_u
          exact lt_of_mul_lt_mul_left this (sq_nonneg _)
      filter_upwards [hlog_part, hrootLo, hrootHi, hmLo, hmHi, hs_ord, hclus (min rLo rHi) (lt_min hrLo.1 hrHi.1), hbest]
        with eps hlp hrL hrH hml hmh hsord hcl hbm
      obtain ⟨sLo, hinL, hslL, hc1L, _, hnegL, huniqL⟩ := hrL
      obtain ⟨sHi, hinH, hslH, hc1H, hposH, _, huniqH⟩ := hrH
      obtain ⟨_, _, hnot_mxL⟩ := hnegL hdLo
      obtain ⟨_, hncH, hmxH⟩ := hposH hdHi
      have hsL_in := hml sLo (Ioo_subset_Icc_self hinL)
      have hsH_in := hmh sHi (Ioo_subset_Icc_self hinH)
      have hzL := (periodAt_critical_iff_slope (window.high.trans hsL_in.1.1)).mpr hslL
      have hzH := (periodAt_critical_iff_slope (window.high.trans hsH_in.1.1)).mpr hslH
      have hsL_lt_sH : sLo < sHi := hsord sLo sHi hinL hinH
      have halg_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
          M0 * logWidth (cubeRoot eps) < action t →
          (deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = sLo ∨ t = sHi) := fun t ht ha => by
        constructor
        · intro hzt
          obtain ⟨e', he', u', hu', hz', hdist⟩ :=
            hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          rcases honly e' he' u' hu' hz' with ⟨hα_eq, hu_eq⟩ | ⟨hα_eq, hu_eq⟩
          · left; rw [hα_eq, hu_eq] at hdist
            have hd' : |cubeRoot eps ^ 2 * t / eps ^ eLo.alpha - uLo| < rLo := hdist.trans_le (min_le_left _ _)
            exact (huniqL t (by rw [abs_lt] at hd'; exact ⟨by linarith, by linarith⟩)).mp
              ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          · right; rw [hα_eq, hu_eq] at hdist
            have hd' : |cubeRoot eps ^ 2 * t / eps ^ eHi.alpha - uHi| < rHi := hdist.trans_le (min_le_right _ _)
            exact (huniqH t (by rw [abs_lt] at hd'; exact ⟨by linarith, by linarith⟩)).mp
              ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
        · rintro (rfl | rfl) <;> assumption
      rcases hlp with ⟨_, hno_l⟩ | ⟨hbp, s0, hs0_S, hs0_a, hz0, hc1_0, hnc0, hmx0, huniq0⟩
      · have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = sLo ∨ t = sHi := fun t ht => by
          by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
          · exact ⟨fun hz => (hno_l t ht ha hz).elim, fun h => h.elim (fun he => he ▸ hzL) (fun he => he ▸ hzH)⟩
          · exact halg_z t ht (lt_of_not_ge ha)
        have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = sHi := fun t ht hmt => by
          rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl
          · exact (hnot_mxL hmt).elim
          · rfl
        refine ⟨⟨⟨[(sLo, 1), (sHi, 1)],
          fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl <;> exact ⟨1, by simp⟩,
          fun p hp => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨⟨hsL_in.1, hzL⟩, Or.inl rfl, hc1L⟩
            · exact ⟨⟨hsH_in.1, hzH⟩, Or.inl rfl, hc1H⟩,
          by simp [hsL_lt_sH.ne], by simp⟩,
          fun t ⟨ht, hmt⟩ => by rw [hmax_eq t ht hmt]; exact ⟨hncH, hc1H⟩,
          Or.inl ⟨sHi, ⟨hsH_in.1, hmxH⟩, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
          fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
            rw [hmax_eq t1 ht1 hm1, hmax_eq t2 ht2 hm2] at hlt; exact (lt_irrefl _ hlt).elim⟩
      · have hs0_lt_sL : s0 < sLo := by
          by_contra hge; push Not at hge
          rcases hge.eq_or_lt with heq | hlt
          · linarith [heq ▸ hsL_in.2, hs0_a]
          · linarith [action_strict (window.high.trans hsL_in.1.1) hlt, hsL_in.2, hs0_a]
        have hs0_lt_sH : s0 < sHi := hs0_lt_sL.trans hsL_lt_sH
        have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 ∨ t = sLo ∨ t = sHi := fun t ht => by
          by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
          · constructor
            · intro hz; exact Or.inl ((huniq0 t ht ha).mp hz)
            · rintro (rfl | rfl | rfl)
              · exact hz0
              · linarith [hsL_in.2]
              · linarith [hsH_in.2]
          · constructor
            · intro hz; exact Or.inr ((halg_z t ht (lt_of_not_ge ha)).mp hz)
            · rintro (rfl | rfl | rfl)
              · linarith [hs0_a]
              · exact hzL
              · exact hzH
        have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s0 ∨ t = sHi := fun t ht hmt => by
          rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hnot_mxL hmt).elim
          · exact Or.inr rfl
        refine ⟨⟨⟨[(s0, 1), (sLo, 1), (sHi, 1)],
          fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl | rfl <;> exact ⟨1, by simp⟩,
          fun p hp => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨⟨hs0_S, hz0⟩, Or.inl rfl, hc1_0⟩
            · exact ⟨⟨hsL_in.1, hzL⟩, Or.inl rfl, hc1L⟩
            · exact ⟨⟨hsH_in.1, hzH⟩, Or.inl rfl, hc1H⟩,
          by simp [hs0_lt_sL.ne, hs0_lt_sH.ne, hsL_lt_sH.ne], by simp⟩,
          fun t ⟨ht, hmt⟩ => by
            rcases hmax_eq t ht hmt with rfl | rfl
            · exact ⟨hnc0, hc1_0⟩
            · exact ⟨hncH, hc1H⟩,
          Or.inr ⟨s0, ⟨hs0_S, hmx0⟩, sHi, ⟨hsH_in.1, hmxH⟩, hs0_lt_sH, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
          fun _ _ _ _ _ _ _ => hmk_two hbp eHi heHi uHi huHi hzHi (Or.inl hdHi)⟩
    -- Now dispatch on `P.activeEdges` length (`0`, `1`, or `2`).
    match hlist : P.activeEdges with
    | [] =>
      refine h0_alg ?_
      filter_upwards [hclus 1 zero_lt_one] with eps hcl t ht ha hzt
      obtain ⟨e, he, _⟩ := hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
      rw [hlist] at he; cases he
    | [e] =>
      have hrc := e.roots_classified hc
      have he_mem : e ∈ P.activeEdges := by rw [hlist]; simp
      by_cases hall3 : e.has1 = true ∧ e.has2 = true ∧ e.has3 = true
      · rcases (hrc.1 hall3).2.2.2.2 with hno_r | ⟨u0, hu0, hz0, huniq_r, hdp⟩ |
            ⟨u0, hu0, hz0, hd1, hd2, huniq_r, hpos_l⟩ |
            ⟨u1, hu1, u2, hu12, hz1, hz2, huniq_r, hd1, hd2⟩
        · refine h0_alg ?_
          filter_upwards [hclus 1 zero_lt_one] with eps hcl t ht ha hzt
          obtain ⟨e', he', u0, hu0, hz, _⟩ := hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          rw [hlist, List.mem_singleton] at he'; subst he'
          exact hno_r u0 hu0 hz
        · exact h1_simple e he_mem u0 hu0 hz0 hdp.ne' fun e' he' u' hu' hz' => by
            rw [hlist, List.mem_singleton] at he'; subst he'
            exact ⟨rfl, (huniq_r u' hu').mp hz'⟩
        · -- Trinomial, 1 double root `u0`.
          obtain ⟨r0, hr0, hroot⟩ :=
            Assembled.alg_double_root_count built inputs s sb series fac e hu0
              (half_pos hu0) (half_lt_self hu0) hz0 hd1 hd2 huniq_r hpos_l (u0 / 4) ⟨by linarith, by linarith⟩
          have hmem_r := hin_alg e (u1 := u0 - r0) (u2 := u0 + r0) (by linarith [hr0.2])
          filter_upwards [hlog_part, hroot, hmem_r, hclus r0 hr0.1, hbest] with eps hlp hrt hm hcl hbm
          have halg_in : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
              M0 * logWidth (cubeRoot eps) < action t →
              deriv (route.periodAt laps (cubeRoot eps)) t = 0 →
              cubeRoot eps ^ 2 * t / eps ^ e.alpha ∈ Icc (u0 - r0) (u0 + r0) := fun t ht ha hzt => by
            obtain ⟨e', he', u', hu', hz', hdist⟩ :=
              hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
            rw [hlist, List.mem_singleton] at he'; subst he'
            rw [(huniq_r u' hu').mp hz'] at hdist
            rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
          rcases hrt with hno_a | ⟨sa, hin_a, hsl_a, hc2_a, hnot_a, huniq_a⟩ |
              ⟨s1, s2, hin1, hin2, hs12, hsl1, hsl2, hc1_1, hc1_2, _, hnot1, hnc2, hmx2, huniq12⟩
          · -- 0 algebraic zeros
            rcases hlp with ⟨_, hno_l⟩ | ⟨_, s0, hs0_S, hs0_a, hz0_l, hc1_0, hnc0, hmx0, huniq0⟩
            · exfalso; by_cases ha : action (best eps) ≤ M0 * logWidth (cubeRoot eps)
              · exact hno_l _ hbm.1 ha hbm.local_max.deriv_eq_zero
              · exact hno_a _ (halg_in _ hbm.1 (lt_of_not_ge ha) hbm.local_max.deriv_eq_zero)
                  ((periodAt_critical_iff_slope (window.high.trans hbm.1.1)).mp hbm.local_max.deriv_eq_zero)
            · have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 := fun t ht => by
                by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
                · exact huniq0 t ht ha
                · exact ⟨fun hz => (hno_a t (halg_in t ht (lt_of_not_ge ha) hz)
                    ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hz)).elim,
                    fun he => by linarith [he ▸ hs0_a]⟩
              exact ⟨⟨⟨[(s0, 1)], fun t ⟨ht, hz⟩ => ⟨1, by simp [(hall_z t ht).mp hz]⟩,
                fun p hp => by simp at hp; subst hp; exact ⟨⟨hs0_S, hz0_l⟩, Or.inl rfl, hc1_0⟩,
                by simp, by simp⟩,
                fun t ⟨ht, hmt⟩ => by rw [(hall_z t ht).mp hmt.deriv_eq_zero]; exact ⟨hnc0, hc1_0⟩,
                Or.inl ⟨s0, ⟨hs0_S, hmx0⟩, fun t ⟨ht, hmt⟩ => (hall_z t ht).mp hmt.deriv_eq_zero⟩⟩,
                fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
                  rw [(hall_z t1 ht1).mp hm1.deriv_eq_zero, (hall_z t2 ht2).mp hm2.deriv_eq_zero] at hlt
                  exact (lt_irrefl _ hlt).elim⟩
          · -- 1 double algebraic zero `sa` (`CriticalOrder = 2`, NOT a local max)
            have hsa_in := hm sa (Ioo_subset_Icc_self hin_a)
            have hz_a := (periodAt_critical_iff_slope (window.high.trans hsa_in.1.1)).mpr hsl_a
            rcases hlp with ⟨_, hno_l⟩ | ⟨_, s0, hs0_S, hs0_a, hz0_l, hc1_0, hnc0, hmx0, huniq0⟩
            · exfalso; by_cases ha : action (best eps) ≤ M0 * logWidth (cubeRoot eps)
              · exact hno_l _ hbm.1 ha hbm.local_max.deriv_eq_zero
              · have heq := (huniq_a _ (halg_in _ hbm.1 (lt_of_not_ge ha) hbm.local_max.deriv_eq_zero)).mp
                  ((periodAt_critical_iff_slope (window.high.trans hbm.1.1)).mp hbm.local_max.deriv_eq_zero)
                exact hnot_a (heq ▸ hbm.local_max)
            · have hs0_lt_sa : s0 < sa := by
                by_contra hge; push Not at hge
                rcases hge.eq_or_lt with heq | hlt
                · linarith [heq ▸ hsa_in.2, hs0_a]
                · linarith [action_strict (window.high.trans hsa_in.1.1) hlt, hsa_in.2, hs0_a]
              have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 ∨ t = sa := fun t ht => by
                by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
                · exact ⟨fun hz => Or.inl ((huniq0 t ht ha).mp hz),
                    fun h => h.elim (fun he => he ▸ hz0_l) (fun he => by linarith [he ▸ hsa_in.2])⟩
                · exact ⟨fun hz => Or.inr ((huniq_a t (halg_in t ht (lt_of_not_ge ha) hz)).mp
                      ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hz)),
                    fun h => h.elim (fun he => by linarith [he ▸ hs0_a]) (fun he => he ▸ hz_a)⟩
              have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s0 := fun t ht hmt => by
                rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl
                · rfl
                · exact (hnot_a hmt).elim
              exact ⟨⟨⟨[(s0, 1), (sa, 2)],
                fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩,
                fun p hp => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · exact ⟨⟨hs0_S, hz0_l⟩, Or.inl rfl, hc1_0⟩
                  · exact ⟨⟨hsa_in.1, hz_a⟩, Or.inr rfl, hc2_a⟩,
                by simp [hs0_lt_sa.ne], by simp⟩,
                fun t ⟨ht, hmt⟩ => by rw [hmax_eq t ht hmt]; exact ⟨hnc0, hc1_0⟩,
                Or.inl ⟨s0, ⟨hs0_S, hmx0⟩, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
                fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
                  rw [hmax_eq t1 ht1 hm1, hmax_eq t2 ht2 hm2] at hlt; exact (lt_irrefl _ hlt).elim⟩
          · -- 2 split simple algebraic zeros `s1 < s2` (`s1` min, `s2` max)
            have hs1_in := hm s1 (Ioo_subset_Icc_self hin1)
            have hs2_in := hm s2 (Ioo_subset_Icc_self hin2)
            have hz1 := (periodAt_critical_iff_slope (window.high.trans hs1_in.1.1)).mpr hsl1
            have hz2 := (periodAt_critical_iff_slope (window.high.trans hs2_in.1.1)).mpr hsl2
            rcases hlp with ⟨_, hno_l⟩ | ⟨hbp, s0, hs0_S, hs0_a, hz0_l, hc1_0, hnc0, hmx0, huniq0⟩
            · have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s1 ∨ t = s2 := fun t ht => by
                by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
                · exact ⟨fun hz => (hno_l t ht ha hz).elim,
                    fun h => h.elim (fun he => he ▸ hz1) (fun he => he ▸ hz2)⟩
                · exact ⟨fun hz => (huniq12 t (halg_in t ht (lt_of_not_ge ha) hz)).mp
                      ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hz),
                    fun h => h.elim (fun he => he ▸ hz1) (fun he => he ▸ hz2)⟩
              have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s2 := fun t ht hmt => by
                rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl
                · exact (hnot1 hmt).elim
                · rfl
              exact ⟨⟨⟨[(s1, 1), (s2, 1)],
                fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl <;> exact ⟨1, by simp⟩,
                fun p hp => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · exact ⟨⟨hs1_in.1, hz1⟩, Or.inl rfl, hc1_1⟩
                  · exact ⟨⟨hs2_in.1, hz2⟩, Or.inl rfl, hc1_2⟩,
                by simp [hs12.ne], by simp⟩,
                fun t ⟨ht, hmt⟩ => by rw [hmax_eq t ht hmt]; exact ⟨hnc2, hc1_2⟩,
                Or.inl ⟨s2, ⟨hs2_in.1, hmx2⟩, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
                fun t1 ht1 t2 ht2 hlt hm1 hm2 => by
                  rw [hmax_eq t1 ht1 hm1, hmax_eq t2 ht2 hm2] at hlt; exact (lt_irrefl _ hlt).elim⟩
            · have hs0_lt_s1 : s0 < s1 := by
                by_contra hge; push Not at hge
                rcases hge.eq_or_lt with heq | hlt
                · linarith [heq ▸ hs1_in.2, hs0_a]
                · linarith [action_strict (window.high.trans hs1_in.1.1) hlt, hs1_in.2, hs0_a]
              have hs0_lt_s2 : s0 < s2 := hs0_lt_s1.trans hs12
              have hall_z : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  deriv (route.periodAt laps (cubeRoot eps)) t = 0 ↔ t = s0 ∨ t = s1 ∨ t = s2 := fun t ht => by
                by_cases ha : action t ≤ M0 * logWidth (cubeRoot eps)
                · exact ⟨fun hz => Or.inl ((huniq0 t ht ha).mp hz),
                    by rintro (rfl | rfl | rfl); exact hz0_l; linarith [hs1_in.2]; linarith [hs2_in.2]⟩
                · exact ⟨fun hz => Or.inr ((huniq12 t (halg_in t ht (lt_of_not_ge ha) hz)).mp
                      ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hz)),
                    by rintro (rfl | rfl | rfl); linarith [hs0_a]; exact hz1; exact hz2⟩
              have hmax_eq : ∀ t ∈ labelSet threshold depth (cubeRoot eps),
                  IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s0 ∨ t = s2 := fun t ht hmt => by
                rcases (hall_z t ht).mp hmt.deriv_eq_zero with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (hnot1 hmt).elim
                · exact Or.inr rfl
              exact ⟨⟨⟨[(s0, 1), (s1, 1), (s2, 1)],
                fun t ⟨ht, hz⟩ => by rcases (hall_z t ht).mp hz with rfl | rfl | rfl <;> exact ⟨1, by simp⟩,
                fun p hp => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl
                  · exact ⟨⟨hs0_S, hz0_l⟩, Or.inl rfl, hc1_0⟩
                  · exact ⟨⟨hs1_in.1, hz1⟩, Or.inl rfl, hc1_1⟩
                  · exact ⟨⟨hs2_in.1, hz2⟩, Or.inl rfl, hc1_2⟩,
                by simp [hs0_lt_s1.ne, hs0_lt_s2.ne, hs12.ne], by simp⟩,
                fun t ⟨ht, hmt⟩ => by
                  rcases hmax_eq t ht hmt with rfl | rfl
                  · exact ⟨hnc0, hc1_0⟩
                  · exact ⟨hnc2, hc1_2⟩,
                Or.inr ⟨s0, ⟨hs0_S, hmx0⟩, s2, ⟨hs2_in.1, hmx2⟩, hs0_lt_s2, fun t ⟨ht, hmt⟩ => hmax_eq t ht hmt⟩⟩,
                fun _ _ _ _ _ _ _ => hmk_two hbp e he_mem u0 hu0 hz0 (Or.inr hd1)⟩
        · -- Trinomial, 2 simple roots `0 < u1 < u2`
          exact h2_simple e e he_mem he_mem u1 u2 hu1 (hu1.trans hu12) hz1 hz2 hd1 hd2
            (Or.inr ⟨rfl, hu12⟩) fun e' he' u' hu' hz' => by
              rw [hlist, List.mem_singleton] at he'; subst he'
              exact ((huniq_r u' hu').mp hz').imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)
      · -- Single binomial edge `e`
        rcases hrc.2 hall3 with hno_r | ⟨u0, hu0, hz0, huniq_r, hd_ne, _, _⟩
        · refine h0_alg ?_
          filter_upwards [hclus 1 zero_lt_one] with eps hcl t ht ha hzt
          obtain ⟨e', he', u0, hu0, hz, _⟩ := hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
          rw [hlist, List.mem_singleton] at he'; subst he'
          exact hno_r u0 hu0 hz
        · exact h1_simple e he_mem u0 hu0 hz0 hd_ne fun e' he' u' hu' hz' => by
            rw [hlist, List.mem_singleton] at he'; subst he'
            exact ⟨rfl, (huniq_r u' hu').mp hz'⟩
    | [e1, e2] =>
      rcases hrb.2 with hlen | ⟨e1', e2', heq_l, c11, c12, c13, c21, c22, c23, hα_lt, he1_r, he2_r⟩
      · rw [hlist] at hlen; simp at hlen
      rw [hlist] at heq_l; injection heq_l with h1e h2l; injection h2l with h2e
      subst h1e; subst h2e
      have he1_m : e1 ∈ P.activeEdges := by rw [hlist]; simp
      have he2_m : e2 ∈ P.activeEdges := by rw [hlist]; simp
      have hnot1 : ¬(e1.has1 = true ∧ e1.has2 = true ∧ e1.has3 = true) := fun h => by rw [c13] at h; cases h.2.2
      have hnot2 : ¬(e2.has1 = true ∧ e2.has2 = true ∧ e2.has3 = true) := fun h => by rw [c21] at h; cases h.1
      rcases (e1.roots_classified hc).2 hnot1 with hn1 | ⟨u1, hu1, hz1, hu1_uniq, hd1_ne, _, _⟩ <;>
        rcases (e2.roots_classified hc).2 hnot2 with hn2 | ⟨u2, hu2, hz2, hu2_uniq, hd2_ne, _, _⟩
      · refine h0_alg ?_
        filter_upwards [hclus 1 zero_lt_one] with eps hcl t ht ha hzt
        obtain ⟨e', he', u', hu', hz', _⟩ := hcl t ht ha ((periodAt_critical_iff_slope (window.high.trans ht.1)).mp hzt)
        rw [hlist] at he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · exact hn1 u' hu' hz'
        · exact hn2 u' hu' hz'
      · exact h1_simple e2 he2_m u2 hu2 hz2 hd2_ne fun e' he' u' hu' hz' => by
          rw [hlist] at he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · exact (hn1 u' hu' hz').elim
          · exact ⟨rfl, (hu2_uniq u' hu').mp hz'⟩
      · exact h1_simple e1 he1_m u1 hu1 hz1 hd1_ne fun e' he' u' hu' hz' => by
          rw [hlist] at he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · exact ⟨rfl, (hu1_uniq u' hu').mp hz'⟩
          · exact (hn2 u' hu' hz').elim
      · obtain ⟨hd1_p, hβ_n⟩ := he1_r u1 hu1 hz1
        have hd2_n := he2_r u2 hu2 hz2 hβ_n
        exact h2_simple e2 e1 he2_m he1_m u2 u1 hu2 hu1 hz2 hz1 hd2_n hd1_p
          (Or.inl hα_lt) fun e' he' u' hu' hz' => by
            rw [hlist] at he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
            rcases he' with rfl | rfl
            · exact Or.inr ⟨rfl, (hu1_uniq u' hu').mp hz'⟩
            · exact Or.inl ⟨rfl, (hu2_uniq u' hu').mp hz'⟩
    | _ :: _ :: _ :: _ =>
      have := P.activeEdges_length_le_two; rw [hlist] at this; simp at this
  exact ⟨hcount_and_two.mono fun _ h => h.1, hcount_and_two.mono fun _ h => h.2, hlog_max, hedge_max, hno_log, halg_clus⟩

/-! ### Part 6: Fixed-neighborhood critical count (`Assembled.critical_count`) -/

/-- A periodic orbit pair `(bias, orbit)` of duration `duration` is a nondegenerate local period
maximum on its bias continuation branch (`T_a = 0`, `T_{aa} < 0`). -/
def NondegBiasMax (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) : Prop :=
  Hyperbolic fast slow eps bias orbit duration ∧
  ∃ point ∈ orbit, ∃ levels lengths paths,
    BiasContinuation fast slow eps bias orbit duration point levels lengths paths ∧
    IsLocalMax lengths bias ∧ deriv lengths bias = 0 ∧ deriv (deriv lengths) bias < 0

/-- Translate `LabelCriticalSummary` on `labelSet` into the full fixed-neighborhood critical-period
and local-maximum count (Proposition 16 & Theorem 1 counting clauses). -/
theorem Assembled.critical_count_of_window {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
    {order : ℕ} {route : Route fast slow fold height} {laps : Plane → Lap}
    {threshold depth size cost radius : ℝ}
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (window : CriticalWindow route laps lower upper order threshold depth size cost)
    (cover : CriticalCover route laps threshold depth radius)
    (P : PeriodPolyData order coeff)
    (summary : LabelCriticalSummary route laps P threshold depth) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
        Competitor.separation fast fold height bias orbit < radius →
        ∃ curve, SectionChart fast slow eps bias orbit duration curve) ∧
      (∃ L : List ((ℝ × Set Plane × ℝ) × ℕ),
        (∀ bias orbit duration, Critical fast slow eps bias orbit duration →
          Competitor.separation fast fold height bias orbit < radius →
          ∃ m, ((bias, orbit, duration), m) ∈ L) ∧
        (∀ p ∈ L,
          Critical fast slow eps p.1.1 p.1.2.1 p.1.2.2 ∧
          Competitor.separation fast fold height p.1.1 p.1.2.1 < radius →
          (p.2 = 1 ∨ p.2 = 2) ∧
          Multiplicity fast slow eps p.1.1 p.1.2.1 p.1.2.2 p.2) ∧
        (∀ p ∈ L, p.2 = 1 ∨ p.2 = 2) ∧
        (∀ p ∈ L, Multiplicity fast slow eps p.1.1 p.1.2.1 p.1.2.2 p.2) ∧
        L.Nodup ∧ (L.map Prod.snd).sum ≤ 3) ∧
      (∀ bias orbit duration, LocalMaxPair fast slow eps bias orbit duration →
        Competitor.separation fast fold height bias orbit < radius →
        NondegBiasMax fast slow eps bias orbit duration ∧
        Multiplicity fast slow eps bias orbit duration 1) ∧
      ((∃ t1 ∈ labelSet threshold depth (cubeRoot eps),
          IsLocalMax (route.periodAt laps (cubeRoot eps)) t1 ∧
          ∀ t2 ∈ labelSet threshold depth (cubeRoot eps),
            IsLocalMax (route.periodAt laps (cubeRoot eps)) t2 → t2 = t1) ∨
        (∃ s1 ∈ labelSet threshold depth (cubeRoot eps),
          ∃ s2 ∈ labelSet threshold depth (cubeRoot eps),
          s1 < s2 ∧ IsLocalMax (route.periodAt laps (cubeRoot eps)) s1 ∧
          IsLocalMax (route.periodAt laps (cubeRoot eps)) s2 ∧
          ∀ t ∈ labelSet threshold depth (cubeRoot eps),
            IsLocalMax (route.periodAt laps (cubeRoot eps)) t → t = s1 ∨ t = s2)) := by
  filter_upwards [self_mem_nhdsWithin, window.works, window.classifies cover inputs, summary.count]
    with eps (heps : 0 < eps) hworks hclass ⟨⟨L, hL_cov, hL_val, hL_nodup, hL_sum⟩, hmax_nc, hmax_12⟩
  have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
  have hinj : InjOn (biasAt laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) :=
    projected_injective (fun t ht => (hworks t ht).1)
  let embed : ℝ × ℕ → (ℝ × Set Plane × ℝ) × ℕ := fun p =>
    ((biasAt laps (cubeRoot eps) p.1, route.traceAt laps (cubeRoot eps) p.1,
      route.periodAt laps (cubeRoot eps) p.1), p.2)
  have hchart_at (t : ℝ) (ht : t ∈ labelSet threshold depth (cubeRoot eps)) :=
    (hworks t ht).1.section_chart inputs.shape inputs.bias heps hδ (window.high.trans ht.1)
  refine ⟨fun bias orbit duration cyc sep => (hclass _ _ _ cyc sep).1, ?_, ?_, ?_⟩
  · refine ⟨L.map embed, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro bias orbit duration hcrit sep
      obtain ⟨_, _, t, ht, hz, rfl, rfl, rfl⟩ := ((hclass _ _ _ hcrit.cycle sep).2 hcrit)
      obtain ⟨m, hm⟩ := hL_cov t ⟨ht, hz⟩
      exact ⟨m, List.mem_map.mpr ⟨(t, m), hm, rfl⟩⟩
    · intro p hp _
      obtain ⟨⟨t, m⟩, hmem, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨ht, _⟩, hm12, hord⟩ := hL_val (t, m) hmem
      exact ⟨hm12, ((hworks t ht).1.multiplicity_iff inputs.shape inputs.bias heps hδ
        (window.high.trans ht.1) m).mpr hord⟩
    · intro p hp
      obtain ⟨⟨t, m⟩, hmem, rfl⟩ := List.mem_map.mp hp
      exact (hL_val (t, m) hmem).2.1
    · intro p hp
      obtain ⟨⟨t, m⟩, hmem, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨ht, _⟩, _, hord⟩ := hL_val (t, m) hmem
      exact ((hworks t ht).1.multiplicity_iff inputs.shape inputs.bias heps hδ
        (window.high.trans ht.1) m).mpr hord
    · refine hL_nodup.map_on ?_
      intro ⟨t1, m1⟩ h1 ⟨t2, m2⟩ h2 heq
      have h1m : t1 ∈ labelSet threshold depth (cubeRoot eps) := (hL_val (t1, m1) h1).1.1
      have h2m : t2 ∈ labelSet threshold depth (cubeRoot eps) := (hL_val (t2, m2) h2).1.1
      have hb : biasAt laps (cubeRoot eps) t1 = biasAt laps (cubeRoot eps) t2 :=
        congrArg (fun q : (ℝ × Set Plane × ℝ) × ℕ => q.1.1) heq
      have hm : m1 = m2 := congrArg Prod.snd heq
      exact Prod.ext (hinj h1m h2m hb) hm
    · simpa only [List.map_map, Function.comp_def, embed] using hL_sum
  · intro bias orbit duration hmax sep
    have hcrit := hmax.critical
    obtain ⟨hhyp, _, t, ht, hz, rfl, rfl, rfl⟩ := (hclass _ _ _ hcrit.cycle sep).2 hcrit
    have hmt : IsLocalMax (route.periodAt laps (cubeRoot eps)) t :=
      (SectionChart.localMax_iff (hchart_at t ht) inputs.shape inputs.bias).mp hmax
    obtain ⟨hnc, hc1⟩ := hmax_nc t ⟨ht, hmt⟩
    obtain ⟨levels, lengths, paths, branch, change⟩ :=
      (hworks t ht).1.coordinate inputs.shape inputs.bias hδ (window.high.trans ht.1)
    have hnc_b : NegativeCurvature lengths (biasAt laps (cubeRoot eps) t) :=
      change.curvature.mp hnc
    have hmax_b : IsLocalMax lengths (biasAt laps (cubeRoot eps) t) :=
      change.localMax_iff.mp hmt
    have hhit : mark fold height (cubeRoot eps) t ∈ route.traceAt laps (cubeRoot eps) t :=
      (hchart_at t ht).toRegularAt.hit
    exact ⟨⟨hhyp, _, hhit, levels, lengths, paths, branch, hmax_b, hnc_b.1, hnc_b.2⟩,
      ((hworks t ht).1.multiplicity_iff inputs.shape inputs.bias heps hδ
        (window.high.trans ht.1) 1).mpr hc1⟩
  · rcases hmax_12 with ⟨t1, ⟨ht1, hm1⟩, huniq⟩ | ⟨s1, ⟨hs1, hm1⟩, s2, ⟨hs2, hm2⟩, hs12, huniq⟩
    · exact Or.inl ⟨t1, ht1, hm1, fun t2 ht2 hm2 => huniq t2 ⟨ht2, hm2⟩⟩
    · exact Or.inr ⟨s1, hs1, s2, hs2, hs12, hm1, hm2, fun t ht hmt => huniq t ⟨ht, hmt⟩⟩

/-- Full existence packaging of Proposition 16 and Section 6.2 for any `LocalData`. -/
theorem Assembled.critical_count {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap)
      (threshold depth size cost radius : ℝ)
      (s : FoldSplit fast slow fold height order coeff)
      (terms : ℕ → ℝ → ℝ),
      Atlas route laps ∧
      0 < radius ∧
      CriticalWindow route laps lower upper order threshold depth size cost ∧
      CriticalCover route laps threshold depth radius ∧
      Nonempty (ScaledBox fast slow fold height lower upper coeff order s) ∧
      Central.Series fast slow route.cut terms ∧
      Nonempty (s.FactorData terms) ∧
      LabelCriticalSummary route laps (s.periodPoly terms) threshold depth := by
  obtain ⟨route, laps, recog⟩ := recognizes inputs.shape inputs.bias inputs.units
  obtain ⟨threshold, depth, size, cost, window⟩ := recog.atlas.critical_window inputs
  obtain ⟨radius, hrad, cover⟩ := recog.cover inputs.shape inputs.bias inputs.units threshold window.deep
  obtain ⟨s⟩ := FoldSplit.exists_of_localData inputs
  obtain ⟨sb⟩ := exists_scaledBox inputs.shape inputs.bias inputs.units s
  obtain ⟨terms, series, _⟩ := recog.atlas.expansion inputs.shape inputs.bias
  obtain ⟨fac⟩ := s.exists_factorData inputs.shape inputs.bias terms
  exact ⟨route, laps, threshold, depth, size, cost, radius, s, terms, recog.atlas, hrad,
    window, cover, ⟨sb⟩, series, ⟨fac⟩,
    Assembled.label_critical_count recog.atlas inputs s sb series fac window⟩

end LongestPeriod.Passage

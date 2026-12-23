module

public import Canard.ScaledCrossing

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Classical

/-! ### Section 1: Finite-order chord transport -/

namespace LongestPeriod.Passage
open LongestPeriod.Higher LongestPeriod.Branch

theorem chord_deriv_finite {func : ℝ → ℝ} (hf : ContDiff ℝ 2 func) (a b : ℝ) :
    (b - a) * deriv (dslope func a) b = deriv func b - dslope func a b := by
  have hd_slope : DifferentiableAt ℝ (dslope func a) b :=
    (Higher.contDiff_dslope_nat (n := 1) hf a).differentiable one_ne_zero b
  have hd_f : DifferentiableAt ℝ func b :=
    (hf.of_le (by norm_num)).differentiable one_ne_zero b
  have heq : (fun x => func x - func a) = fun x => (x - a) * dslope func a x := by
    funext x
    have := sub_smul_dslope func a x
    simpa only [smul_eq_mul] using this.symm
  have h1 : HasDerivAt (fun x => func x - func a) (deriv func b) b := hd_f.hasDerivAt.sub_const _
  have h2 : HasDerivAt (fun x => (x - a) * dslope func a x)
      (1 * dslope func a b + (b - a) * deriv (dslope func a) b) b :=
    ((hasDerivAt_id' b).sub_const a).mul hd_slope.hasDerivAt
  rw [heq] at h1
  have hu := h1.unique h2
  linarith only [hu]

theorem moving_chord_finite {func low high : ℝ → ℝ} {rate speed time : ℝ}
    (hf : ContDiff ℝ 3 func) (first : HasDerivAt low rate time)
    (second : HasDerivAt high speed time) :
    HasDerivAt (fun arg => dslope func (low arg) (high arg))
      (rate * chordFirst func (low time) (high time) + speed * deriv (dslope func (low time)) (high time)) time := by
  let joint : Plane → ℝ := fun pair => dslope func pair.1 pair.2
  let linear := fderiv ℝ joint (low time, high time)
  have hcd : ContDiff ℝ 2 joint := Higher.contDiff_chord_nat (n := 2) hf
  have reg : HasFDerivAt joint linear (low time, high time) :=
    (hcd.differentiable (by norm_num) _).hasFDerivAt
  have one : HasDerivAt (fun arg => dslope func arg (high time)) (linear (1, 0)) (low time) :=
    reg.comp_hasDerivAt (l := joint) (low time) ((hasDerivAt_id' (low time)).prodMk (hasDerivAt_const _ (high time)))
  have two : HasDerivAt (dslope func (low time)) (linear (0, 1)) (high time) :=
    reg.comp_hasDerivAt (l := joint) (high time) ((hasDerivAt_const _ (low time)).prodMk (hasDerivAt_id' (high time)))
  refine (reg.comp_hasDerivAt (l := joint) time (first.prodMk second)).congr_deriv ?_
  rw [chordFirst, one.deriv, two.deriv, show (rate, speed) = rate • ((1, 0) : Plane) + speed • ((0, 1) : Plane) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem chord_transport_finite {func low high flux : ℝ → ℝ} {delta rate speed change time : ℝ}
    (hf : ContDiff ℝ 3 func) (first : HasDerivAt low (-(delta ^ 2)) time)
    (second : HasDerivAt high speed time) (flow : HasDerivAt flux rate time)
    (start : delta * rate = change) (along : delta * flux time * speed = (high time - low time) * change) :
    HasDerivAt (fun arg => delta * flux arg * dslope func (low arg) (high arg))
      (change * deriv func (high time) - delta ^ 3 * flux time * chordFirst func (low time) (high time)) time := by
  refine ((flow.const_mul delta).fun_mul (moving_chord_finite hf first second)).congr_deriv ?_
  rw [start, mul_add (delta * flux time), ← mul_assoc (delta * flux time) speed, along,
    mul_comm (high time - low time) change, mul_assoc change,
    chord_deriv_finite (hf.of_le (by norm_num)) (low time) (high time)]
  ring

namespace Crossing

theorem flux_transport_finite {fast slow path func : ℝ → ℝ}
    {fold height lower upper delta bias cap base level : ℝ}
    (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
    (hf : ContDiff ℝ 3 func) (mem : level ∈ Ioo (-cap) 0) :
    HasDerivAt (fun time => delta * crossingFlux fast slow fold delta bias cap base path time *
      dslope func (instantDrop delta time) (crossingDrop fast fold height delta path time))
      (-deriv fast (lateral fold delta path level) * sensitivity fast slow fold delta bias cap base level *
        deriv func (crossingDrop fast fold height delta path level) -
        delta ^ 3 * crossingFlux fast slow fold delta bias cap base path level *
          chordFirst func (instantDrop delta level) (crossingDrop fast fold height delta path level)) level := by
  have here := Ioo_subset_Icc_self mem
  have low : HasDerivAt (instantDrop delta) (-(delta ^ 2)) level :=
    ((hasDerivAt_id' level).const_mul (-(delta ^ 2))).congr_deriv (mul_one _)
  have top := ((shape.diff _).hasDerivAt.comp level (arc.position_diff here)).const_sub height
  refine chord_transport_finite hf low top (arc.flux_diff box shape control valid mem)
    (arc.flux_rate box shape here) ?_
  have motion := arc.flux_motion box shape here
  change _ * -(deriv fast (lateral fold delta path level) * _) =
    (crossingDrop fast fold height delta path level - instantDrop delta level) * _
  linear_combination -deriv fast (lateral fold delta path level) * motion

end Crossing

/-! ### Section 2: Restriction of `FoldBox` and `VariationBounds` to `cap₀ ≤ cap` -/

section CapRestrict
variable {fast slow : ℝ → ℝ} {fold height lower upper delta bias cap cap₀ base small large : ℝ}

theorem FoldBox.of_le (box : FoldBox fast slow fold delta bias cap)
    (h0 : 0 ≤ cap₀) (hle : cap₀ ≤ cap) : FoldBox fast slow fold delta bias cap₀ :=
  ⟨h0, fun c hc => box.curve c (hc.trans (wall_mono hle)),
       fun c hc => box.drift c (hc.trans (wall_mono hle))⟩

theorem shot_eq_of_cap_le (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (h0 : 0 ≤ cap₀) (hle : cap₀ ≤ cap)
    (hbase : base ∈ Ioo 0 cap₀) :
    EqOn (shot fast slow fold delta cap (base, bias)) (shot fast slow fold delta cap₀ (base, bias))
      (Icc (-cap₀) 0) := by
  have box₀ := box.of_le h0 hle
  have arc := shot_spec shape control box ⟨hbase.1.le, hbase.2.le.trans hle⟩
  have arc₀ := shot_spec shape control box₀ (Ioo_subset_Icc_self hbase)
  have sub : Icc (-cap₀) 0 ⊆ Icc (-cap) 0 := Icc_subset_Icc_left (neg_le_neg hle)
  exact (arc₀.unique shape control box₀ hbase (fun level mem => arc.equation level (sub mem)) arc.initial).symm

theorem sensitivity_eq_of_cap_le (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (h0 : 0 ≤ cap₀) (hle : cap₀ ≤ cap)
    (hbase : base ∈ Ioo 0 cap₀) {level : ℝ} (hlev : level ∈ Icc (-cap₀) 0) :
    sensitivity fast slow fold delta bias cap base level =
      sensitivity fast slow fold delta bias cap₀ base level := by
  have heq : (fun s' => shot fast slow fold delta cap (s', bias) level) =ᶠ[𝓝 base]
      fun s' => shot fast slow fold delta cap₀ (s', bias) level :=
    Filter.Eventually.mono (Ioo_mem_nhds hbase.1 hbase.2) fun s' hs' =>
      shot_eq_of_cap_le shape control box h0 hle hs' hlev
  unfold sensitivity; rw [heq.deriv_eq]

theorem VariationBounds.of_bend {rx bendLo bendHi : ℝ}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (h0 : 0 ≤ cap₀) (hle : cap₀ ≤ cap)
    (hbLo : 0 < bendLo) (hbHi : 0 < bendHi)
    (hbend : ∀ pos ∈ Icc (fold - rx) (fold + rx), bend fast fold pos ∈ Icc bendLo bendHi)
    (hd : 0 < delta) (hnarrow : delta * wall cap₀ ≤ rx)
    (hbase1 : 1 ≤ base) (hroom : base < cap₀) :
    VariationBounds fast slow fold delta bias cap₀ base (bendLo / 32) (6 * bendHi)
      (shot fast slow fold delta cap₀ (base, bias)) := by
  have hpos : 0 < base := zero_lt_one.trans_le hbase1
  have box₀ := box.of_le h0 hle
  have arc₀ := shot_spec shape control box₀ ⟨hpos.le, hroom.le⟩
  exact arc₀.estimates box₀ shape control hbase1 hroom
    ⟨arc₀.response_profile box₀ shape control hbLo hbHi hbend (by rwa [abs_of_pos hd]),
     arc₀.drift_continuous control, fun _ h => arc₀.drift_bounds box₀ h⟩

end CapRestrict

/-! ### Section 3: `dirDeriv` ↔ `iteratedFDeriv` bridge and `I_fn` derivative bounds -/

section BridgeAndIFn

theorem PolyC.mono_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ K₂ : ℕ} {f : E → ℝ} (hle : K₁ ≤ K₂) (hf : PolyC K₂ f) : PolyC K₁ f := by
  obtain ⟨hcf, C, hC, M, hb⟩ := hf
  exact ⟨hcf.of_le (Nat.cast_le.mpr hle), C, hC, M, fun x n hn => hb x n (hn.trans hle)⟩

private theorem dirDeriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ws : List E) {g : E → ℝ} {q : E} (hg : ContDiffAt ℝ (ws.length : WithTop ℕ∞) g q) :
    dirDeriv ws g q = iteratedFDeriv ℝ ws.length g q (fun i => ws.get i) := by
  induction ws generalizing q with
  | nil => simp [dirDeriv, iteratedFDeriv_zero_apply]
  | cons w xs ihx =>
    have hcd' : ContDiffAt ℝ ((xs.length : WithTop ℕ∞) + 1) g q := by
      simpa [List.length_cons, Nat.cast_succ] using hg
    have hloc : dirDeriv xs g =ᶠ[𝓝 q]
        fun x => iteratedFDeriv ℝ xs.length g x (fun i => xs.get i) :=
      (hcd'.eventually (by norm_num)).mono fun x hx =>
        ihx (hx.of_le (by exact_mod_cast (by omega : xs.length ≤ xs.length + 1)))
    change fderiv ℝ (dirDeriv xs g) q w = _
    rw [hloc.fderiv_eq]
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ xs.length g) q :=
      (hcd'.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + xs.length ≤ xs.length + 1))).differentiableAt one_ne_zero
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin xs.length => E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin xs.length => E) ℝ (fun i => xs.get i)
    have hfd : HasFDerivAt (fun x => ev (iteratedFDeriv ℝ xs.length g x))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ xs.length g) q)) q :=
      ev.hasFDerivAt.comp q hdiff_iter.hasFDerivAt
    change fderiv ℝ (fun x => ev (iteratedFDeriv ℝ xs.length g x)) q w = _
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (iteratedFDeriv ℝ xs.length g) q w) (fun i => xs.get i) = _
    change _ = iteratedFDeriv ℝ (xs.length + 1) g q (Fin.cons w (fun i => xs.get i))
    rw [iteratedFDeriv_succ_apply_left (n := xs.length)]
    rfl

private theorem fin_prod_norm_get_eq_prodNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ws : List E) : (∏ i : Fin ws.length, ‖ws.get i‖) = prodNorm ws := by
  induction ws with
  | nil => simp [prodNorm]
  | cons w xs ihx =>
    have h1 : (∏ i : Fin (w :: xs).length, ‖(w :: xs).get i‖) =
        ‖(w :: xs).get 0‖ * ∏ i : Fin xs.length, ‖(w :: xs).get i.succ‖ :=
      Fin.prod_univ_succ (n := xs.length) (fun i => ‖(w :: xs).get i‖)
    rw [h1]
    change ‖w‖ * (∏ i : Fin xs.length, ‖xs.get i‖) = ‖w‖ * prodNorm xs
    exact congrArg (‖w‖ * ·) ihx

theorem abs_dirDeriv_le_norm_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (vs : List E)
    (hf : ContDiffAt ℝ (vs.length : WithTop ℕ∞) f p) :
    |dirDeriv vs f p| ≤ ‖iteratedFDeriv ℝ vs.length f p‖ * prodNorm vs := by
  rw [dirDeriv_eq_iteratedFDeriv vs hf, ← Real.norm_eq_abs, ← fin_prod_norm_get_eq_prodNorm vs]
  exact (iteratedFDeriv ℝ vs.length f p).le_opNorm (fun i => vs.get i)

theorem norm_iteratedFDeriv_plane_le_of_dirDeriv {g : Plane → ℝ} {p : Plane} {n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g p)
    (hbd : ∀ vs : List Plane, vs.length = n → (∀ v ∈ vs, v = (1, 0) ∨ v = (0, 1)) →
      |dirDeriv vs g p| ≤ M) :
    ‖iteratedFDeriv ℝ n g p‖ ≤ (2 : ℝ) ^ n * M := by
  have hmult : ∀ (k : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ)
      (v : Fin k → Plane),
      (∀ (ws : List Plane) (hws : ws.length = k), (∀ w ∈ ws, w = (1, 0) ∨ w = (0, 1)) →
        |L (fun i => ws.get (i.cast hws.symm))| ≤ M) →
      |L v| ≤ (2 : ℝ) ^ k * M * ∏ i : Fin k, ‖v i‖ := by
    intro k
    induction k with
    | zero =>
      intro L v hL
      have h0 := hL [] rfl (by simp)
      have hv : v = fun i => ([] : List Plane).get (i.cast rfl) := by funext i; exact Fin.elim0 i
      rw [hv]; simpa using h0
    | succ k ih =>
      intro L v hL
      let e1 : Plane := (1, 0)
      let e2 : Plane := (0, 1)
      have hv0 : v 0 = (v 0).1 • e1 + (v 0).2 • e2 := by ext <;> simp [e1, e2]
      let L1 : ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ := L.curryLeft e1
      let L2 : ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ := L.curryLeft e2
      have hsp : L v = (v 0).1 * L1 (Fin.tail v) + (v 0).2 * L2 (Fin.tail v) := by
        have hv_eq : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        conv_lhs => rw [hv_eq, hv0]
        change L.curryLeft ((v 0).1 • e1 + (v 0).2 • e2) (Fin.tail v) = _
        rw [map_add, map_smul, map_smul]
        simp [L1, L2, smul_eq_mul]
      have hL1 : ∀ (ws : List Plane) (hws : ws.length = k), (∀ w ∈ ws, w = e1 ∨ w = e2) →
          |L1 (fun i => ws.get (i.cast hws.symm))| ≤ M := fun ws hws hmem => by
        have := hL (e1 :: ws) (by simp [hws]) (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw' <;> [left; exact hmem w hw']; rfl)
        have hfn : (Fin.cons e1 (fun i => ws.get (i.cast hws.symm))) =
            fun i : Fin (k + 1) => (e1 :: ws).get (i.cast (by simp [hws])) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [show L1 (fun i => ws.get (i.cast hws.symm)) = L (Fin.cons e1 (fun i => ws.get (i.cast hws.symm))) from rfl, hfn]
        exact this
      have hL2 : ∀ (ws : List Plane) (hws : ws.length = k), (∀ w ∈ ws, w = e1 ∨ w = e2) →
          |L2 (fun i => ws.get (i.cast hws.symm))| ≤ M := fun ws hws hmem => by
        have := hL (e2 :: ws) (by simp [hws]) (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw' <;> [right; exact hmem w hw']; rfl)
        have hfn : (Fin.cons e2 (fun i => ws.get (i.cast hws.symm))) =
            fun i : Fin (k + 1) => (e2 :: ws).get (i.cast (by simp [hws])) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [show L2 (fun i => ws.get (i.cast hws.symm)) = L (Fin.cons e2 (fun i => ws.get (i.cast hws.symm))) from rfl, hfn]
        exact this
      have hb1 := ih L1 (Fin.tail v) hL1
      have hb2 := ih L2 (Fin.tail v) hL2
      have h1 : |(v 0).1| ≤ ‖v 0‖ := le_max_left _ _
      have h2 : |(v 0).2| ≤ ‖v 0‖ := le_max_right _ _
      rw [hsp, Fin.prod_univ_succ, pow_succ']
      calc |(v 0).1 * L1 (Fin.tail v) + (v 0).2 * L2 (Fin.tail v)|
          ≤ |(v 0).1| * |L1 (Fin.tail v)| + |(v 0).2| * |L2 (Fin.tail v)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ ‖v 0‖ * ((2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.tail v i‖) +
            ‖v 0‖ * ((2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.tail v i‖) :=
            add_le_add (mul_le_mul h1 hb1 (abs_nonneg _) (norm_nonneg _))
                       (mul_le_mul h2 hb2 (abs_nonneg _) (norm_nonneg _))
        _ = 2 * (2 : ℝ) ^ k * M * (‖v 0‖ * ∏ i : Fin k, ‖v i.succ‖) := by
            simp only [Fin.tail]; ring
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [Real.norm_eq_abs]
  refine hmult n (iteratedFDeriv ℝ n g p) m fun ws hws hmem => ?_
  subst hws
  have heq := dirDeriv_eq_iteratedFDeriv ws hg
  change |iteratedFDeriv ℝ ws.length g p (fun i => ws.get i)| ≤ M
  rw [← heq]; exact hbd ws rfl hmem

/-- `logOp^[k]` as iterated derivative in logarithmic coordinate `u = log s`. -/
theorem logOp_eq_iteratedDeriv_exp {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f s) {k : ℕ} (hk : k ≤ 2) :
    Higher.logOp^[k] f s = iteratedDeriv k (fun u => f (Real.exp u)) (Real.log s) := by
  have heq_d : ∀ (g : ℝ → ℝ) (t : ℝ), 0 < t → DifferentiableAt ℝ g t →
      deriv (fun u => g (Real.exp u)) (Real.log t) = Higher.logOp g t := by
    intro g t ht hg
    have hg' : HasDerivAt g (deriv g (Real.exp (Real.log t))) (Real.exp (Real.log t)) := by
      rw [Real.exp_log ht]; exact hg.hasDerivAt
    have hd := hg'.comp (Real.log t) (Real.hasDerivAt_exp (Real.log t))
    rw [Real.exp_log ht] at hd
    change deriv (g ∘ Real.exp) (Real.log t) = _
    rw [hd.deriv]; unfold Higher.logOp; ring
  match k with
  | 0 => simp [Real.exp_log hs]
  | 1 =>
    rw [iteratedDeriv_one]
    exact (heq_d f s hs (hf.differentiableAt (by norm_num))).symm
  | 2 =>
    have hpos_ev : ∀ᶠ t in 𝓝 s, 0 < t := isOpen_Ioi.mem_nhds (show s ∈ Ioi (0 : ℝ) from hs)
    have hf_ev : ∀ᶠ t in 𝓝 s, 0 < t ∧ DifferentiableAt ℝ f t :=
      hpos_ev.and ((hf.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num))
    have ht : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
      have := Real.continuous_exp.tendsto (Real.log s); rwa [Real.exp_log hs] at this
    have hdev : deriv (fun u => f (Real.exp u)) =ᶠ[𝓝 (Real.log s)]
        fun u => Higher.logOp f (Real.exp u) := by
      filter_upwards [ht.eventually hf_ev] with u ⟨hpos, hdiff⟩
      have h := heq_d f (Real.exp u) hpos hdiff
      rwa [Real.log_exp] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq]
    have hlg : DifferentiableAt ℝ (Higher.logOp f) s :=
      (Higher.contDiffAt_logOp_nat (n := 1) hf).differentiableAt one_ne_zero
    exact (heq_d (Higher.logOp f) s hs hlg).symm

/-- `iteratedFDeriv` bound for a product `f * g`. -/
theorem norm_iteratedFDeriv_mul_le_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} {n : ℕ} {N : ℕ∞ω} {A B : ℝ}
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) (hn : n ≤ N) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f p‖ ≤ A)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) p‖ ≤ (2 : ℝ) ^ n * A * B := by
  have h := norm_iteratedFDeriv_mul_le hf hg p hn
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (n - i) g p‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B :=
        Finset.sum_le_sum fun i hi => by
          have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hle) (by positivity))
            (hgb (n - i) (Nat.sub_le n i)) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * A * B := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ n * A * B := by
        congr 2
        exact_mod_cast Nat.sum_range_choose n

theorem norm_iteratedFDeriv_clm_apply_le_const {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} {p : E} {n : ℕ} {N : ℕ∞ω} {A B : ℝ}
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) (hn : n ≤ N) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f p‖ ≤ A)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => (f y) (g y)) p‖ ≤ (2 : ℝ) ^ n * A * B := by
  have h := norm_iteratedFDeriv_clm_apply hf hg p hn
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (n - i) g p‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B :=
        Finset.sum_le_sum fun i hi => by
          have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hle) (by positivity))
            (hgb (n - i) (Nat.sub_le n i)) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * A * B := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ n * A * B := by
        congr 2
        exact_mod_cast Nat.sum_range_choose n

theorem norm_iteratedFDeriv_plane_le_of_prod_bounds {f : Plane → ℝ} {p : Plane} {n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f p)
    (hbd : ∀ vs : List Plane, vs.length = n → |dirDeriv vs f p| ≤ M * prodNorm vs) :
    ‖iteratedFDeriv ℝ n f p‖ ≤ (2 : ℝ) ^ n * M :=
  norm_iteratedFDeriv_plane_le_of_dirDeriv hM hf fun vs hlen hmem => by
    have hp1 : prodNorm vs = 1 := by
      clear hlen; induction vs with
      | nil => simp [prodNorm]
      | cons v ws ih =>
        rw [prodNorm, List.map_cons, List.prod_cons]
        have hv : ‖v‖ = 1 := by rcases hmem v List.mem_cons_self with rfl | rfl <;> simp [Prod.norm_def]
        rw [hv, one_mul]; exact ih fun w hw => hmem w (List.mem_cons_of_mem _ hw)
    have h := hbd vs hlen; rwa [hp1, mul_one] at h

/-- Product-space `iteratedFDeriv` norm bound from the two components `f : E → F₁`, `g : E → F₂`. -/
theorem norm_iteratedFDeriv_prod_le {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : E → F₁} {g : E → F₂} {p : E} {n : ℕ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (hg : ContDiff ℝ (n : WithTop ℕ∞) g) :
    ‖iteratedFDeriv ℝ n (fun x => (f x, g x)) p‖ ≤
      max ‖iteratedFDeriv ℝ n f p‖ ‖iteratedFDeriv ℝ n g p‖ := by
  let hL1 := ContinuousLinearMap.inl ℝ F₁ F₂
  let hL2 := ContinuousLinearMap.inr ℝ F₁ F₂
  have heq : (fun x => (f x, g x)) = (hL1 ∘ f) + (hL2 ∘ g) := by funext x; ext <;> simp [hL1, hL2]
  have hft : iteratedFDeriv ℝ n (fun x => (f x, g x)) p =
      hL1.compContinuousMultilinearMap (iteratedFDeriv ℝ n f p) +
      hL2.compContinuousMultilinearMap (iteratedFDeriv ℝ n g p) := by
    rw [heq, iteratedFDeriv_add_apply (hL1.contDiff.comp hf).contDiffAt (hL2.contDiff.comp hg).contDiffAt,
      hL1.iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
      hL2.iteratedFDeriv_comp_left hg.contDiffAt le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [hft, add_apply]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hL1, hL2,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [Prod.norm_def]
  exact max_le
    (((iteratedFDeriv ℝ n f p).le_opNorm m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (((iteratedFDeriv ℝ n g p).le_opNorm m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-! #### Scaled integrand `I_fn` and uniform derivative bounds -/

namespace ScaledBox

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {s : FoldSplit fast slow fold height order coeff}
  (sb : ScaledBox fast slow fold height lower upper coeff order s)

def I_fn (Φ : Plane × Plane → ℝ) (a : ℝ) (p : Plane) (θ : ℝ) : ℝ :=
  (1 / (2 * √2)) * Φ ((p.1, sb.Y_ind a (p, θ)), (p.2 * θ, a)) * sb.K_ind a (p, θ)

theorem I_fn_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : ContDiff ℝ 6 Φ) (a : ℝ) (p : Plane) (θ : ℝ) :
    ContDiffAt ℝ 6 (fun qθ : Plane × ℝ => sb.I_fn Φ a qθ.1 qθ.2) (p, θ) := by
  have hY : ContDiffAt ℝ 6 (fun qθ : Plane × ℝ => sb.Y_ind a qθ) (p, θ) :=
    (sb.Y_ind_smooth shape control a p θ).self.of_le (by simp)
  have hK : ContDiffAt ℝ 6 (fun qθ : Plane × ℝ => sb.K_ind a qθ) (p, θ) :=
    (sb.K_ind_smooth shape control a p θ).self.of_le (by simp)
  have harg : ContDiffAt ℝ 6 (fun qθ : Plane × ℝ => ((qθ.1.1, sb.Y_ind a qθ), (qθ.1.2 * qθ.2, a))) (p, θ) :=
    ((contDiffAt_fst.fst.prodMk hY).prodMk ((contDiffAt_fst.snd.mul contDiffAt_snd).prodMk contDiffAt_const))
  exact (contDiffAt_const.mul (hΦ.contDiffAt.comp (p, θ) harg)).mul hK

/-- Helper for Part 2 of `I_fn_iteratedFDeriv_bounds`: `n ≤ 2` bound for `q ↦ deriv (t ↦ sb.I_fn Φ a q t) θ`. -/
private theorem I_fn_part2_bound (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ_cd : ContDiff ℝ 6 Φ)
    {C_Y : ℝ} (hCY : 1 ≤ C_Y) {N_Y : ℕ}
    (hY_bd : ∀ a : ℝ, ∀ p : Plane, ∀ θ : ℝ, ∀ vs : List Plane,
      1 ≤ vs.length → vs.length ≤ 4 →
      |dirDeriv vs (fun q => sb.Y_ind a (q, θ)) p| ≤ C_Y * (1 + |θ|) ^ N_Y * prodNorm vs)
    {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hF_bd : ∀ a : ℝ, ∀ p : Plane, ∀ θ Y : ℝ, |Y| ≤ 3 →
      ∀ α : List Plane, ∀ β : ℕ, 1 ≤ α.length + β → α.length + β ≤ 5 →
      |evalPartial (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, θ), qz.2)) α β p Y| ≤
        M_F * (1 + |θ|) ^ 5 * prodNorm α)
    {C_Φ0 C_K0 : ℝ} {N_Φ N_K : ℕ} (hCΦ0 : 0 ≤ C_Φ0) (hCK0 : 0 ≤ C_K0)
    {a : ℝ} {p : Plane} {θ : ℝ} (hτ : |p.2| ≤ 1)
    {g : Plane → Plane × Plane}
    (hg_eq : g = fun q => ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)))
    (hYq_sm : ContDiff ℝ ∞ (fun q : Plane => sb.Y_ind a (q, θ)))
    (hKq_sm : ContDiff ℝ ∞ (fun q : Plane => sb.K_ind a (q, θ)))
    (hg_sm : ContDiff ℝ ∞ g)
    (hΦg_n : ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun q => Φ (g q)) p‖ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ)
    (hdΦg_n : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun q => fderiv ℝ Φ (g q)) p‖ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ)
    (hKq_n : ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun q : Plane => sb.K_ind a (q, θ)) p‖ ≤
      C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) :
    let C_FY : ℝ := 4 * ((1 + (lowerCount 4 : ℝ)) * M_F * (1 + C_Y) ^ 4 + 1)
    let N_FY : ℕ := 5 + 4 * N_Y
    let C_Fval : ℝ := max 8 M_F
    let C_V : ℝ := max (4 * C_Fval) (max C_FY 2)
    let N_V : ℕ := max N_FY 1
    let C_I2 : ℝ := (1 / (2 * √2)) * (4 * (4 * C_Φ0 * C_V) * C_K0 + 4 * C_Φ0 * (4 * C_V * C_K0))
    let N_I2 : ℕ := N_Φ + N_V + N_K + 2
    ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p‖ ≤
      C_I2 * (1 + |θ|) ^ N_I2 * Real.exp (-(|θ| / 8)) := by
  intro C_FY N_FY C_Fval C_V N_V C_I2 N_I2
  subst hg_eq
  have h1θ : 1 ≤ 1 + |θ| := by linarith only [abs_nonneg θ]
  have h1θ_nn : 0 ≤ 1 + |θ| := by linarith only [h1θ]
  let F_comp : Plane → ℝ := fun q => sb.F_cl a ((q, θ), sb.Y_ind a (q, θ))
  let FY_comp : Plane → ℝ := fun q => deriv (fun y => sb.F_cl a ((q, θ), y)) (sb.Y_ind a (q, θ))
  have hF_sm : ContDiff ℝ ∞ F_comp :=
    (sb.F_cl_smooth shape control a).comp ((contDiff_id.prodMk contDiff_const).prodMk hYq_sm)
  have hFY_sm : ContDiff ℝ ∞ FY_comp :=
    (contDiff_iff_contDiffAt.mpr fun x : (Plane × ℝ) × ℝ =>
      partial_smooth (func := fun a' y => sb.F_cl a (a', y))
        (sb.F_cl_smooth shape control a).contDiffAt (point := x)).comp
      ((contDiff_id.prodMk contDiff_const).prodMk hYq_sm)
  have hcomp_bd (G : Plane × ℝ → ℝ) (hG_sm : SmoothAt G (p, sb.Y_ind a (p, θ)))
      (hG_ep : ∀ α : List Plane, ∀ β : ℕ, 1 ≤ α.length + β → α.length + β ≤ 3 →
        |evalPartial G α β p (sb.Y_ind a (p, θ))| ≤ M_F * (1 + |θ|) ^ 5 * prodNorm α)
      (hG0 : |G (p, sb.Y_ind a (p, θ))| ≤ C_Fval * (1 + |θ|) ^ 5)
      (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (fun q => G (q, sb.Y_ind a (q, θ))) p‖ ≤
        C_V * (1 + |θ|) ^ N_V := by
    have hsm_c : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => G (q, sb.Y_ind a (q, θ))) p :=
      (hG_sm.self.comp p (contDiffAt_id.prodMk hYq_sm.contDiffAt)).of_le (by simp)
    have hbd := norm_iteratedFDeriv_plane_le_of_prod_bounds (M := max C_Fval (C_FY / 4) * (1 + |θ|) ^ N_FY)
      (by positivity) hsm_c fun vs hlen => by
        by_cases h0 : vs.length = 0
        · cases vs with
          | nil =>
            simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one]
            exact hG0.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h1θ (by unfold N_FY; omega)) (by positivity) (by positivity))
          | cons _ _ => simp at h0
        · have hne : vs ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h0)
          have hY_sm_p : SmoothAt (fun q : Plane => sb.Y_ind a (q, θ)) p := .of_contDiff hYq_sm
          have hc := dirDeriv_comp_bound (G := G) (g := fun q : Plane => sb.Y_ind a (q, θ))
            (p := p) (vs := vs) (M := M_F * (1 + |θ|) ^ 5) (Y := C_Y * (1 + |θ|) ^ N_Y)
            hG_sm hY_sm_p hne (by positivity) (by positivity)
            (fun α β ha1 haw => hG_ep α β ha1 (by omega))
            (fun us hu1 huw => hY_bd a p θ us hu1 (by omega))
          have hlc : (lowerCount vs.length : ℝ) ≤ (lowerCount 4 : ℝ) := by
            exact_mod_cast (by
              have h4 : vs.length ≤ 4 := by omega
              interval_cases h : vs.length <;> decide : lowerCount vs.length ≤ lowerCount 4)
          have hYp : (1 + C_Y * (1 + |θ|) ^ N_Y) ^ vs.length ≤ (1 + C_Y) ^ 4 * (1 + |θ|) ^ (4 * N_Y) := by
            have h1 : 1 + C_Y * (1 + |θ|) ^ N_Y ≤ (1 + C_Y) * (1 + |θ|) ^ N_Y := by
              have := one_le_pow₀ h1θ (n := N_Y); linarith only [this]
            calc (1 + C_Y * (1 + |θ|) ^ N_Y) ^ vs.length
                ≤ ((1 + C_Y) * (1 + |θ|) ^ N_Y) ^ vs.length := pow_le_pow_left₀ (by positivity) h1 _
              _ ≤ ((1 + C_Y) * (1 + |θ|) ^ N_Y) ^ 4 :=
                  pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith only [hCY]) (one_le_pow₀ h1θ)) (by omega)
              _ = (1 + C_Y) ^ 4 * (1 + |θ|) ^ (4 * N_Y) := by rw [mul_pow, ← pow_mul, mul_comm N_Y 4]
          have hres : |dirDeriv vs (fun q => G (q, sb.Y_ind a (q, θ))) p| ≤
              (C_FY / 4) * (1 + |θ|) ^ N_FY * prodNorm vs := by
            calc _ ≤ (1 + (lowerCount vs.length : ℝ)) * (M_F * (1 + |θ|) ^ 5) *
                      (1 + C_Y * (1 + |θ|) ^ N_Y) ^ vs.length * prodNorm vs := hc
              _ ≤ (1 + (lowerCount 4 : ℝ)) * (M_F * (1 + |θ|) ^ 5) *
                      ((1 + C_Y) ^ 4 * (1 + |θ|) ^ (4 * N_Y)) * prodNorm vs := by gcongr; exact prodNorm_nonneg vs
              _ = ((1 + (lowerCount 4 : ℝ)) * M_F * (1 + C_Y) ^ 4) * (1 + |θ|) ^ N_FY * prodNorm vs := by
                  unfold N_FY; rw [pow_add]; ring
              _ ≤ (C_FY / 4) * (1 + |θ|) ^ N_FY * prodNorm vs :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C_FY; linarith) (by positivity)) (prodNorm_nonneg vs)
          exact hres.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (prodNorm_nonneg vs))
    have h2n : (2 : ℝ) ^ n ≤ 4 := (pow_le_pow_right₀ (by norm_num) hn).trans_eq (by norm_num)
    have hmax : (2 : ℝ) ^ n * max C_Fval (C_FY / 4) ≤ C_V := by
      have h1 : 4 * C_Fval ≤ C_V := le_max_left _ _
      have h2 : C_FY ≤ C_V := (le_max_left _ _).trans (le_max_right _ _)
      calc (2 : ℝ) ^ n * max C_Fval (C_FY / 4)
          ≤ 4 * max C_Fval (C_FY / 4) := by gcongr
        _ = max (4 * C_Fval) C_FY := by rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]; ring_nf
        _ ≤ C_V := max_le h1 h2
    have hpow : (1 + |θ|) ^ N_FY ≤ (1 + |θ|) ^ N_V := pow_le_pow_right₀ h1θ (le_max_left _ _)
    calc ‖iteratedFDeriv ℝ n (fun q => G (q, sb.Y_ind a (q, θ))) p‖
        ≤ (2 : ℝ) ^ n * (max C_Fval (C_FY / 4) * (1 + |θ|) ^ N_FY) := hbd
      _ = ((2 : ℝ) ^ n * max C_Fval (C_FY / 4)) * (1 + |θ|) ^ N_FY := by ring
      _ ≤ C_V * (1 + |θ|) ^ N_V := by gcongr
  have hF_abs0 : |F_comp p| ≤ C_Fval * (1 + |θ|) ^ 5 := by
    have hY3 := sb.Y_ind_abs_le shape control a p θ
    have hW := sb.clW_bound (p.2 * θ)
    have hZ := sb.clZ_bound (sb.clR p.1 * sb.Y_ind a (p, θ))
    have hphi := sb.phi_band _ hZ
    have hden := (sb.F_cl_denom_band a ((p, θ), sb.Y_ind a (p, θ))).1
    have hnum : |-(1 - sb.clW (p.2 * θ)) + sb.Y_ind a (p, θ) ^ 2 * phi fast fold (sb.clZ (sb.clR p.1 * sb.Y_ind a (p, θ)))| ≤ 7 := by
      have h1 : |-(1 - sb.clW (p.2 * θ))| ≤ 2 := by
        rw [abs_neg]; exact abs_le.mpr ⟨by linarith only [(abs_le.mp hW).2], by linarith only [(abs_le.mp hW).1]⟩
      have h2 : |sb.Y_ind a (p, θ) ^ 2 * phi fast fold (sb.clZ (sb.clR p.1 * sb.Y_ind a (p, θ)))| ≤ 5 := by
        have hphi0 : 0 ≤ phi fast fold (sb.clZ (sb.clR p.1 * sb.Y_ind a (p, θ))) := by linarith only [hphi.1]
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hphi0)]
        have hy2 : sb.Y_ind a (p, θ) ^ 2 ≤ 9 := by nlinarith only [(abs_le.mp hY3).1, (abs_le.mp hY3).2]
        nlinarith only [hy2, hphi.2, hphi0]
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    have hf8 : |F_comp p| ≤ 8 := by
      dsimp only [F_comp, F_cl] at hden ⊢
      have hdp : 0 < sb.clA a - slow (fold + sb.clZ (sb.clR p.1 * sb.Y_ind a (p, θ))) := by linarith only [hden]
      rw [abs_div, abs_of_pos hdp]
      exact (div_le_iff₀ hdp).mpr (by linarith only [hnum, hden])
    calc |F_comp p| ≤ 8 * 1 := by linarith only [hf8]
      _ ≤ C_Fval * (1 + |θ|) ^ 5 := mul_le_mul (le_max_left _ _) (one_le_pow₀ h1θ) zero_le_one (by unfold C_Fval; positivity)
  have hFY_abs0 : |FY_comp p| ≤ C_Fval * (1 + |θ|) ^ 5 := by
    have h := hF_bd a p θ (sb.Y_ind a (p, θ)) (sb.Y_ind_abs_le shape control a p θ) [] 1 (by simp) (by simp)
    simp only [evalPartial, dirDeriv, iteratedDeriv_one, prodNorm, List.map_nil, List.prod_nil, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hF_n (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n F_comp p‖ ≤ C_V * (1 + |θ|) ^ N_V :=
    hcomp_bd (fun qz => sb.F_cl a ((qz.1, θ), qz.2))
      (.of_contDiff ((sb.F_cl_smooth shape control a).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)))
      (fun α β ha1 haw => hF_bd a p θ (sb.Y_ind a (p, θ)) (sb.Y_ind_abs_le shape control a p θ) α β ha1 (by omega))
      hF_abs0 n hn
  have hFY_n (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n FY_comp p‖ ≤ C_V * (1 + |θ|) ^ N_V := by
    have hFY_sm_G : SmoothAt (fun qz : Plane × ℝ => deriv (fun y => sb.F_cl a ((qz.1, θ), y)) qz.2)
        (p, sb.Y_ind a (p, θ)) := .of_forall fun xy =>
      partial_smooth (func := fun q y => sb.F_cl a ((q, θ), y))
        ((sb.F_cl_smooth shape control a).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).contDiffAt
    refine hcomp_bd (fun qz => deriv (fun y => sb.F_cl a ((qz.1, θ), y)) qz.2) hFY_sm_G ?_ hFY_abs0 n hn
    intro α β ha1 haw
    have heq_ep : evalPartial (fun qz : Plane × ℝ => deriv (fun y => sb.F_cl a ((qz.1, θ), y)) qz.2)
        α β p (sb.Y_ind a (p, θ)) =
        evalPartial (fun qz : Plane × ℝ => sb.F_cl a ((qz.1, θ), qz.2))
          α (β + 1) p (sb.Y_ind a (p, θ)) := by
      unfold evalPartial; congr 1; funext q
      exact (congrFun (iteratedDeriv_succ' (n := β) (f := fun z => sb.F_cl a ((q, θ), z))) _).symm
    rw [heq_ep]
    exact hF_bd a p θ (sb.Y_ind a (p, θ)) (sb.Y_ind_abs_le shape control a p θ) α (β + 1) (by omega) (by omega)
  let V : Plane → Plane × Plane := fun q => (((0 : ℝ), F_comp q), (q.2, (0 : ℝ)))
  have hV_sm : ContDiff ℝ ∞ V :=
    (contDiff_const.prodMk hF_sm).prodMk (contDiff_snd.prodMk contDiff_const)
  have hV_n (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n V p‖ ≤ C_V * (1 + |θ|) ^ N_V := by
    have h1 := norm_iteratedFDeriv_prod_le (n := n)
      (f := fun q : Plane => ((0 : ℝ), F_comp q)) (g := fun q : Plane => (q.2, (0 : ℝ)))
      ((contDiff_const.prodMk hF_sm).of_le (by simp))
      (contDiff_snd.prodMk contDiff_const : ContDiff ℝ (n : WithTop ℕ∞) (fun q : Plane => (q.2, (0 : ℝ))))
      (p := p)
    have h2 := norm_iteratedFDeriv_prod_le (n := n)
      (f := fun _ : Plane => (0 : ℝ)) (g := F_comp)
      contDiff_const (hF_sm.of_le (by simp)) (p := p)
    have h3 := norm_iteratedFDeriv_prod_le (n := n)
      (f := fun q : Plane => q.2) (g := fun _ : Plane => (0 : ℝ))
      contDiff_snd contDiff_const (p := p)
    have h0_le : (0 : ℝ) ≤ C_V * (1 + |θ|) ^ N_V := by positivity
    have hzero_bd : ‖iteratedFDeriv ℝ n (fun _ : Plane => (0 : ℝ)) p‖ ≤ C_V * (1 + |θ|) ^ N_V := by
      cases n with
      | zero => simp [h0_le]
      | succ m => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]; exact h0_le
    have hsnd_bd : ‖iteratedFDeriv ℝ n (fun q : Plane => q.2) p‖ ≤ C_V * (1 + |θ|) ^ N_V := by
      have hCV2 : 2 ≤ C_V := (le_max_right _ _).trans (le_max_right _ _)
      have h1p : 1 ≤ (1 + |θ|) ^ N_V := one_le_pow₀ h1θ
      match n with
      | 0 =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        calc |p.2| ≤ 1 := hτ
          _ ≤ C_V * (1 + |θ|) ^ N_V := by nlinarith only [hCV2, h1p]
      | 1 =>
        rw [norm_iteratedFDeriv_one]
        have hL : ‖fderiv ℝ (fun q : Plane => q.2) p‖ ≤ 1 := by
          change ‖fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ ≤ 1
          rw [ContinuousLinearMap.fderiv]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa only [one_mul, Real.norm_eq_abs, ContinuousLinearMap.coe_snd', Prod.norm_def] using
              (le_max_right |v.1| |v.2|)
        calc ‖fderiv ℝ (fun q : Plane => q.2) p‖ ≤ 1 := hL
          _ ≤ C_V * (1 + |θ|) ^ N_V := by nlinarith only [hCV2, h1p]
      | m + 2 =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun q : Plane => q.2) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ from
          funext fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        exact h0_le
    exact h1.trans (max_le (h2.trans (max_le hzero_bd (hF_n n hn))) (h3.trans (max_le hsnd_bd hzero_bd)))
  have hdt_eq : (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) =
      fun q => (1 / (2 * √2)) * ((fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q)) * sb.K_ind a (q, θ) +
        Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) := by
    funext q
    have hg_d : HasDerivAt (fun t : ℝ => ((q.1, sb.Y_ind a (q, t)), (q.2 * t, a))) (V q) θ := by
      have h1 : HasDerivAt (fun t : ℝ => sb.Y_ind a (q, t)) (F_comp q) θ := sb.Y_ind_ode shape control a q θ
      have h2 : HasDerivAt (fun t : ℝ => q.2 * t) q.2 θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul q.2
      exact ((hasDerivAt_const θ q.1).prodMk h1).prodMk (h2.prodMk (hasDerivAt_const θ a))
    have hΦ_d : HasDerivAt (fun t : ℝ => Φ ((q.1, sb.Y_ind a (q, t)), (q.2 * t, a)))
        (fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q)) θ :=
      ((hΦ_cd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt θ hg_d)
    have hK_d : HasDerivAt (fun t : ℝ => sb.K_ind a (q, t)) (FY_comp q * sb.K_ind a (q, θ)) θ := by
      have hcont_fy : Continuous (fun t : ℝ => deriv (fun y => sb.F_cl a ((q, t), y)) (sb.Y_ind a (q, t))) := by
        have hF_d : Continuous (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2) :=
          (contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := fun a' y => sb.F_cl a (a', y))
            (sb.F_cl_smooth shape control a).contDiffAt :
            ContDiff ℝ ∞ (fun x : (Plane × ℝ) × ℝ => deriv (fun y => sb.F_cl a (x.1, y)) x.2)).continuous
        exact continuous_iff_continuousAt.mpr fun t => hF_d.continuousAt.comp
          (f := fun u : ℝ => ((q, u), sb.Y_ind a (q, u)))
          ((continuousAt_const.prodMk continuousAt_id).prodMk
            ((sb.Y_ind_smooth shape control a q t).self.continuousAt.comp
              (f := fun u : ℝ => (q, u)) (continuousAt_const.prodMk continuousAt_id)))
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hcont_fy.intervalIntegrable 0 θ) (hcont_fy.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_fy.continuousAt
      have he := ((Real.hasDerivAt_exp _).comp θ hint).div_const (sb.clA a - slow fold)
      refine he.congr_deriv ?_
      unfold K_ind FY_comp; ring
    have htot := (hΦ_d.const_mul (1 / (2 * √2))).mul hK_d
    exact htot.deriv.trans (by ring)
  have hdΦ2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a))) := by
    have hf1 : ContDiff ℝ (5 : WithTop ℕ∞) (fderiv ℝ Φ) :=
      hΦ_cd.fderiv_right (m := 5) le_rfl
    have hf2 : ContDiff ℝ (2 : WithTop ℕ∞) (fderiv ℝ Φ) := hf1.of_le (by decide)
    exact hf2.comp (hg_sm.of_le (by simp))
  have hV2 : ContDiff ℝ (2 : WithTop ℕ∞) V := hV_sm.of_le (by simp)
  have hK2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun q : Plane => sb.K_ind a (q, θ)) := hKq_sm.of_le (by simp)
  have hFY2 : ContDiff ℝ (2 : WithTop ℕ∞) FY_comp := hFY_sm.of_le (by simp)
  have hΦ2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun q => Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a))) :=
    (hΦ_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 6)).comp (hg_sm.of_le (by simp))
  have hcdΦV : ContDiff ℝ (2 : WithTop ℕ∞) (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q)) :=
    hdΦ2.clm_apply hV2
  have hΦV_n (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q)) p‖ ≤
        4 * C_Φ0 * C_V * (1 + |θ|) ^ (N_Φ + N_V) := by
    have h := norm_iteratedFDeriv_clm_apply_le_const (n := j) (N := (2 : WithTop ℕ∞))
      hdΦ2 hV2 (Nat.cast_le.mpr hj) (by positivity) (by positivity)
      (fun i hi => hdΦg_n i (by omega)) (fun i hi => hV_n i (by omega))
    have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
    calc _ ≤ (2 : ℝ) ^ j * (C_Φ0 * (1 + |θ|) ^ N_Φ) * (C_V * (1 + |θ|) ^ N_V) := h
      _ ≤ 4 * (C_Φ0 * (1 + |θ|) ^ N_Φ) * (C_V * (1 + |θ|) ^ N_V) := by gcongr
      _ = 4 * C_Φ0 * C_V * (1 + |θ|) ^ (N_Φ + N_V) := by rw [pow_add]; ring
  have hFYK_n (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fun q => FY_comp q * sb.K_ind a (q, θ)) p‖ ≤
        4 * C_V * C_K0 * (1 + |θ|) ^ (N_V + N_K) * Real.exp (-(|θ| / 8)) := by
    have h := norm_iteratedFDeriv_mul_le_const (n := j) (N := (2 : WithTop ℕ∞))
      hFY2 hK2 (Nat.cast_le.mpr hj) (by positivity) (by positivity)
      (fun i hi => hFY_n i (by omega)) (fun i hi => hKq_n i (by omega))
    have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
    calc _ ≤ (2 : ℝ) ^ j * (C_V * (1 + |θ|) ^ N_V) * (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) := h
      _ ≤ 4 * (C_V * (1 + |θ|) ^ N_V) * (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) := by gcongr
      _ = 4 * C_V * C_K0 * (1 + |θ|) ^ (N_V + N_K) * Real.exp (-(|θ| / 8)) := by rw [pow_add]; ring
  intro n hn
  have hT1 := norm_iteratedFDeriv_mul_le_const (n := n) (N := (2 : WithTop ℕ∞))
    hcdΦV hK2 (Nat.cast_le.mpr hn) (by positivity) (by positivity)
    (fun i hi => hΦV_n i (by omega)) (fun i hi => hKq_n i (by omega))
  have hT2 := norm_iteratedFDeriv_mul_le_const (n := n) (N := (2 : WithTop ℕ∞))
    hΦ2 (hFY2.mul hK2) (Nat.cast_le.mpr hn) (by positivity) (by positivity)
    (fun i hi => hΦg_n i (by omega)) (fun i hi => hFYK_n i (by omega))
  have heq_dt : (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) =
      (1 / (2 * √2)) • fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
        Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ)) := by
    funext q; rw [congrFun hdt_eq q]; simp [smul_eq_mul]
  have hsm_dt : ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
        Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) p :=
    ((hcdΦV.mul hK2).add (hΦ2.mul (hFY2.mul hK2))).contDiffAt.of_le (Nat.cast_le.mpr hn)
  have hsmul_dt : iteratedFDeriv ℝ n ((1 / (2 * √2)) •
      fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
        Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) p =
      (1 / (2 * √2)) • iteratedFDeriv ℝ n
        (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
          Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) p :=
    iteratedFDeriv_const_smul_apply hsm_dt
  rw [heq_dt, hsmul_dt, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * √2))]
  have hadd := iteratedFDeriv_add_apply (x := p) (i := n)
    ((hcdΦV.mul hK2).contDiffAt.of_le (Nat.cast_le.mpr hn))
    ((hΦ2.mul (hFY2.mul hK2)).contDiffAt.of_le (Nat.cast_le.mpr hn))
  have htri := (norm_add_le _ _).trans (add_le_add hT1 hT2)
  have h2n : (2 : ℝ) ^ n ≤ 4 := (pow_le_pow_right₀ (by norm_num) hn).trans_eq (by norm_num)
  have hpow : (1 + |θ|) ^ (N_Φ + N_V) * (1 + |θ|) ^ N_K ≤ (1 + |θ|) ^ N_I2 := by
    rw [← pow_add]; exact pow_le_pow_right₀ h1θ (by unfold N_I2; omega)
  have hpow2 : (1 + |θ|) ^ N_Φ * (1 + |θ|) ^ (N_V + N_K) ≤ (1 + |θ|) ^ N_I2 := by
    rw [← pow_add, show N_Φ + (N_V + N_K) = N_Φ + N_V + N_K by omega]
    exact pow_le_pow_right₀ h1θ (by unfold N_I2; omega)
  calc (1 / (2 * √2)) * ‖iteratedFDeriv ℝ n
          (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
            Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) p‖
      ≤ (1 / (2 * √2)) * (4 * (4 * C_Φ0 * C_V * (1 + |θ|) ^ (N_Φ + N_V)) *
          (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) +
          4 * (C_Φ0 * (1 + |θ|) ^ N_Φ) *
          (4 * C_V * C_K0 * (1 + |θ|) ^ (N_V + N_K) * Real.exp (-(|θ| / 8)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_fn : (fun q => fderiv ℝ Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) (V q) * sb.K_ind a (q, θ) +
            Φ ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a)) * (FY_comp q * sb.K_ind a (q, θ))) =
            (fun x => fderiv ℝ Φ ((x.1, sb.Y_ind a (x, θ)), (x.2 * θ, a)) (V x) * sb.K_ind a (x, θ)) +
            (fun x => Φ ((x.1, sb.Y_ind a (x, θ)), (x.2 * θ, a)) * (FY_comp x * sb.K_ind a (x, θ))) := rfl
        rw [hsum_fn, hadd]
        exact htri.trans (add_le_add (by gcongr) (by gcongr))
    _ ≤ (1 / (2 * √2)) * (4 * (4 * C_Φ0 * C_V) * C_K0 + 4 * C_Φ0 * (4 * C_V * C_K0)) *
          (1 + |θ|) ^ N_I2 * Real.exp (-(|θ| / 8)) := by
        have hsum : 4 * (4 * C_Φ0 * C_V * (1 + |θ|) ^ (N_Φ + N_V)) *
            (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) +
            4 * (C_Φ0 * (1 + |θ|) ^ N_Φ) *
            (4 * C_V * C_K0 * (1 + |θ|) ^ (N_V + N_K) * Real.exp (-(|θ| / 8))) ≤
            (4 * (4 * C_Φ0 * C_V) * C_K0 + 4 * C_Φ0 * (4 * C_V * C_K0)) *
            (1 + |θ|) ^ N_I2 * Real.exp (-(|θ| / 8)) := by
          have he1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 * (4 * C_Φ0 * C_V) * C_K0)
          have he2 := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 4 * C_Φ0 * (4 * C_V * C_K0))
          have he := mul_le_mul_of_nonneg_right (add_le_add he1 he2) (Real.exp_pos (-(|θ| / 8))).le
          linarith only [he]
        have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * √2))
        linarith only [this]
    _ = C_I2 * (1 + |θ|) ^ N_I2 * Real.exp (-(|θ| / 8)) := by unfold C_I2; ring

/-- Uniform `iteratedFDeriv` bounds for `q ↦ sb.I_fn Φ a q θ` (`n ≤ 4`) and
`q ↦ deriv (t ↦ sb.I_fn Φ a q t) θ` (`n ≤ 2`). -/
theorem I_fn_iteratedFDeriv_bounds (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ) :
    ∃ C_I ≥ 1, ∃ N_I : ℕ, ∀ a : ℝ, ∀ p : Plane, ∀ θ : ℝ,
      |a| ≤ sb.a_0 → |p.1| ≤ sb.r_0 → |p.2| ≤ 1 →
      (∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun q => sb.I_fn Φ a q θ) p‖ ≤
        C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8))) ∧
      (∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p‖ ≤
        C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8))) := by
  obtain ⟨hΦ_cd, CΦ, hCΦ, MΦ, hΦ_bd⟩ := hΦ
  obtain ⟨C_Y, hCY, N_Y, hY_bd⟩ := sb.Y_ind_deriv_bounds shape control
  obtain ⟨C_K, hCK, N_K, hK_bd⟩ := sb.K_ind_deriv_bounds shape control
  obtain ⟨M_F, hMF, hF_bd⟩ := sb.F_cl_evalPartial_bound shape control
  let B_arg : ℝ := max (max sb.r_0 sb.a_0) 3
  let D_0 : ℝ := 16 * C_Y
  let N_D : ℕ := N_Y + 1
  let C_Φ0 : ℝ := 24 * CΦ * (1 + B_arg) ^ MΦ * D_0 ^ 4 + 1
  let N_Φ : ℕ := MΦ + 4 * N_D
  let C_K0 : ℝ := 16 * C_K
  let C_I1 : ℝ := (1 / (2 * √2)) * 16 * C_Φ0 * C_K0
  let N_I1 : ℕ := N_Φ + N_K
  let C_FY : ℝ := 4 * ((1 + (lowerCount 4 : ℝ)) * M_F * (1 + C_Y) ^ 4 + 1)
  let N_FY : ℕ := 5 + 4 * N_Y
  let C_F0 : ℝ := max (max (1 + M_F * 4 ^ 5) (4 * C_FY)) 2
  -- `|F_cl a ((p, θ), Y)| ≤ 8` for `|Y| ≤ 3` (uniform in `a, p, θ`).
  let C_Fval : ℝ := max 8 M_F
  let C_V : ℝ := max (4 * C_Fval) (max C_FY 2)
  let N_V : ℕ := max N_FY 1
  let C_I2 : ℝ := (1 / (2 * √2)) * (4 * (4 * C_Φ0 * C_V) * C_K0 + 4 * C_Φ0 * (4 * C_V * C_K0))
  let N_I2 : ℕ := N_Φ + N_V + N_K + 2
  let C_I : ℝ := max (max C_I1 C_I2) 1
  let N_I : ℕ := max N_I1 N_I2
  refine ⟨C_I, le_max_right _ _, N_I, fun a p θ ha hr hτ => ?_⟩
  have h1θ : 1 ≤ 1 + |θ| := by linarith only [abs_nonneg θ]
  have h1θ_nn : 0 ≤ 1 + |θ| := by linarith only [h1θ]
  let g : Plane → Plane × Plane := fun q => ((q.1, sb.Y_ind a (q, θ)), (q.2 * θ, a))
  have hYq_sm : ContDiff ℝ ∞ (fun q : Plane => sb.Y_ind a (q, θ)) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      (sb.Y_ind_smooth shape control a q θ).self.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have hKq_sm : ContDiff ℝ ∞ (fun q : Plane => sb.K_ind a (q, θ)) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      (sb.K_ind_smooth shape control a q θ).self.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have hg_sm : ContDiff ℝ ∞ g :=
    (contDiff_fst.prodMk hYq_sm).prodMk ((contDiff_snd.mul contDiff_const).prodMk contDiff_const)
  have hgp_norm : ‖g p‖ ≤ B_arg * (1 + |θ|) := by
    have hY3 : |sb.Y_ind a (p, θ)| ≤ 3 := sb.Y_ind_abs_le shape control a p θ
    have hrB : |p.1| ≤ B_arg := hr.trans ((le_max_left _ _).trans (le_max_left _ _))
    have haB : |a| ≤ B_arg := ha.trans ((le_max_right _ _).trans (le_max_left _ _))
    have h3B : (3 : ℝ) ≤ B_arg := le_max_right _ _
    have hB1 : 1 ≤ B_arg := (by norm_num : (1 : ℝ) ≤ 3).trans h3B
    have hτθ : |p.2 * θ| ≤ |θ| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg θ) hτ
    change max (max |p.1| |sb.Y_ind a (p, θ)|) (max |p.2 * θ| |a|) ≤ B_arg * (1 + |θ|)
    exact max_le
      (max_le (hrB.trans (le_mul_of_one_le_right (by linarith) h1θ))
              ((hY3.trans h3B).trans (le_mul_of_one_le_right (by linarith) h1θ)))
      (max_le (hτθ.trans (by nlinarith only [hB1, abs_nonneg θ]))
              (haB.trans (le_mul_of_one_le_right (by linarith) h1θ)))
  have h1gp : (1 + ‖g p‖) ^ MΦ ≤ (1 + B_arg) ^ MΦ * (1 + |θ|) ^ MΦ := by
    calc (1 + ‖g p‖) ^ MΦ
        ≤ ((1 + B_arg) * (1 + |θ|)) ^ MΦ :=
          pow_le_pow_left₀ (by positivity) (by nlinarith only [hgp_norm, h1θ]) MΦ
      _ = (1 + B_arg) ^ MΦ * (1 + |θ|) ^ MΦ := mul_pow _ _ _
  have hD_ge1 : 1 ≤ D_0 * (1 + |θ|) ^ N_D :=
    one_le_mul_of_one_le_of_one_le (by unfold D_0; linarith only [hCY]) (one_le_pow₀ h1θ)
  have hg_iter (i : ℕ) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
      ‖iteratedFDeriv ℝ i g p‖ ≤ (D_0 * (1 + |θ|) ^ N_D) ^ i := by
    have h1 := norm_iteratedFDeriv_prod_le (n := i)
      (f := fun q : Plane => (q.1, sb.Y_ind a (q, θ)))
      (g := fun q : Plane => (q.2 * θ, a))
      ((contDiff_fst.prodMk hYq_sm).of_le (by simp))
      ((contDiff_snd.mul contDiff_const).prodMk contDiff_const :
        ContDiff ℝ (i : WithTop ℕ∞) (fun q : Plane => (q.2 * θ, a))) (p := p)
    have h2 := norm_iteratedFDeriv_prod_le (n := i)
      (f := fun q : Plane => q.1) (g := fun q : Plane => sb.Y_ind a (q, θ))
      contDiff_fst (hYq_sm.of_le (by simp)) (p := p)
    have h3 := norm_iteratedFDeriv_prod_le (n := i)
      (f := fun q : Plane => q.2 * θ) (g := fun _ : Plane => a)
      (contDiff_snd.mul contDiff_const) contDiff_const (p := p)
    have hlin_bd (L : Plane →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (c : ℝ) (hc : |c| ≤ 1 + |θ|) :
        ‖iteratedFDeriv ℝ i (fun q => c * L q) p‖ ≤ 1 + |θ| := by
      have hfn : (fun q => c * L q) = (c • L : Plane →L[ℝ] ℝ) := by funext q; simp
      rw [hfn]
      match i with
      | 0 => omega
      | 1 =>
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg c) hL).trans hc
      | m + 2 =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (c • L : Plane →L[ℝ] ℝ) = fun _ => c • L from
          funext fun _ => (c • L).fderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        positivity
    have hfst_bd : ‖iteratedFDeriv ℝ i (fun q : Plane => q.1) p‖ ≤ 1 + |θ| := by
      rw [show (fun q : Plane => q.1) = fun q => (1 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ q) by funext q; simp]
      exact hlin_bd (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa only [one_mul, Real.norm_eq_abs, ContinuousLinearMap.coe_fst', Prod.norm_def] using
            (le_max_left |v.1| |v.2|))
        1 (by rw [abs_one]; linarith only [abs_nonneg θ])
    have hsnd_bd : ‖iteratedFDeriv ℝ i (fun q : Plane => q.2 * θ) p‖ ≤ 1 + |θ| := by
      rw [show (fun q : Plane => q.2 * θ) = fun q => θ * (ContinuousLinearMap.snd ℝ ℝ ℝ q) by
        funext q; simp [mul_comm]]
      exact hlin_bd (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa only [one_mul, Real.norm_eq_abs, ContinuousLinearMap.coe_snd', Prod.norm_def] using
            (le_max_right |v.1| |v.2|))
        θ (by linarith only [])
    have hc_bd : ‖iteratedFDeriv ℝ i (fun _ : Plane => a) p‖ ≤ 1 + |θ| := by
      rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, norm_zero]; positivity
    have hY_n : ‖iteratedFDeriv ℝ i (fun q : Plane => sb.Y_ind a (q, θ)) p‖ ≤
        (2 : ℝ) ^ i * (C_Y * (1 + |θ|) ^ N_Y) :=
      norm_iteratedFDeriv_plane_le_of_prod_bounds (by positivity)
        (hYq_sm.contDiffAt.of_le (by simp))
        fun vs hlen => hY_bd a p θ vs (by omega) (by omega)
    have h1_le : 1 + |θ| ≤ D_0 * (1 + |θ|) ^ N_D := by
      have hpow : 1 + |θ| ≤ (1 + |θ|) ^ N_D := by
        calc 1 + |θ| = (1 + |θ|) ^ 1 := (pow_one _).symm
          _ ≤ (1 + |θ|) ^ N_D := pow_le_pow_right₀ h1θ (by unfold N_D; omega)
      have hD1 : 1 ≤ D_0 := by unfold D_0; linarith only [hCY]
      nlinarith only [hpow, hD1, h1θ_nn]
    have h2_le : (2 : ℝ) ^ i * (C_Y * (1 + |θ|) ^ N_Y) ≤ D_0 * (1 + |θ|) ^ N_D := by
      have h2i : (2 : ℝ) ^ i ≤ 16 := (pow_le_pow_right₀ (by norm_num) hi4).trans_eq (by norm_num)
      have hpow : (1 + |θ|) ^ N_Y ≤ (1 + |θ|) ^ N_D := pow_le_pow_right₀ h1θ (by unfold N_D; omega)
      calc (2 : ℝ) ^ i * (C_Y * (1 + |θ|) ^ N_Y)
          ≤ 16 * (C_Y * (1 + |θ|) ^ N_D) := by gcongr
        _ = D_0 * (1 + |θ|) ^ N_D := by unfold D_0; ring
    have hpow_i : D_0 * (1 + |θ|) ^ N_D ≤ (D_0 * (1 + |θ|) ^ N_D) ^ i := by
      calc D_0 * (1 + |θ|) ^ N_D = (D_0 * (1 + |θ|) ^ N_D) ^ 1 := (pow_one _).symm
        _ ≤ (D_0 * (1 + |θ|) ^ N_D) ^ i := pow_le_pow_right₀ hD_ge1 hi1
    exact h1.trans (max_le
      (h2.trans (max_le (hfst_bd.trans (h1_le.trans hpow_i)) (hY_n.trans (h2_le.trans hpow_i))))
      (h3.trans (max_le (hsnd_bd.trans (h1_le.trans hpow_i)) (hc_bd.trans (h1_le.trans hpow_i)))))
  have hΦg_n (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n (fun q => Φ (g q)) p‖ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ := by
    have hnb := norm_iteratedFDeriv_comp_le (hΦ_cd.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6))
      (hg_sm.of_le (by simp)) (Nat.cast_le.mpr hn) p
      (fun i hi => hΦ_bd (g p) i (by omega))
      (fun i hi1 hi => hg_iter i hi1 (by omega))
    have hfac : (n.factorial : ℝ) ≤ 24 := by
      exact_mod_cast (by interval_cases n <;> decide : n.factorial ≤ 24)
    have hDn : (D_0 * (1 + |θ|) ^ N_D) ^ n ≤ D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D) := by
      calc (D_0 * (1 + |θ|) ^ N_D) ^ n
          ≤ (D_0 * (1 + |θ|) ^ N_D) ^ 4 := pow_le_pow_right₀ hD_ge1 hn
        _ = D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D) := by rw [mul_pow, ← pow_mul, mul_comm N_D 4]
    calc ‖iteratedFDeriv ℝ n (Φ ∘ g) p‖
        ≤ (n.factorial : ℝ) * (CΦ * (1 + ‖g p‖) ^ MΦ) * (D_0 * (1 + |θ|) ^ N_D) ^ n := hnb
      _ ≤ 24 * (CΦ * ((1 + B_arg) ^ MΦ * (1 + |θ|) ^ MΦ)) * (D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D)) := by gcongr
      _ = (24 * CΦ * (1 + B_arg) ^ MΦ * D_0 ^ 4) * (1 + |θ|) ^ N_Φ := by unfold N_Φ; rw [pow_add]; ring
      _ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ := mul_le_mul_of_nonneg_right (by unfold C_Φ0; linarith) (by positivity)
  have hdΦg_n (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (fun q => fderiv ℝ Φ (g q)) p‖ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ := by
    have hfd_cd : ContDiff ℝ 4 (fderiv ℝ Φ) :=
      (hΦ_cd.fderiv_right (m := 5) (by norm_num)).of_le (by norm_num)
    have hnb := norm_iteratedFDeriv_comp_le hfd_cd (hg_sm.of_le (by simp)) (Nat.cast_le.mpr (by omega : n ≤ 4)) p
      (fun i hi => by rw [norm_iteratedFDeriv_fderiv]; exact hΦ_bd (g p) (i + 1) (by omega))
      (fun i hi1 hi => hg_iter i hi1 (by omega))
    have hfac : (n.factorial : ℝ) ≤ 24 := by
      exact_mod_cast (by interval_cases n <;> decide : n.factorial ≤ 24)
    have hDn : (D_0 * (1 + |θ|) ^ N_D) ^ n ≤ D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D) := by
      calc (D_0 * (1 + |θ|) ^ N_D) ^ n
          ≤ (D_0 * (1 + |θ|) ^ N_D) ^ 4 := pow_le_pow_right₀ hD_ge1 (by omega)
        _ = D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D) := by rw [mul_pow, ← pow_mul, mul_comm N_D 4]
    calc ‖iteratedFDeriv ℝ n (fderiv ℝ Φ ∘ g) p‖
        ≤ (n.factorial : ℝ) * (CΦ * (1 + ‖g p‖) ^ MΦ) * (D_0 * (1 + |θ|) ^ N_D) ^ n := hnb
      _ ≤ 24 * (CΦ * ((1 + B_arg) ^ MΦ * (1 + |θ|) ^ MΦ)) * (D_0 ^ 4 * (1 + |θ|) ^ (4 * N_D)) := by gcongr
      _ = (24 * CΦ * (1 + B_arg) ^ MΦ * D_0 ^ 4) * (1 + |θ|) ^ N_Φ := by unfold N_Φ; rw [pow_add]; ring
      _ ≤ C_Φ0 * (1 + |θ|) ^ N_Φ := mul_le_mul_of_nonneg_right (by unfold C_Φ0; linarith) (by positivity)
  have hKq_n (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n (fun q : Plane => sb.K_ind a (q, θ)) p‖ ≤
        C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)) := by
    have h := norm_iteratedFDeriv_plane_le_of_prod_bounds (by positivity)
      (hKq_sm.contDiffAt.of_le (by simp))
      fun vs hlen => hK_bd a p θ vs (hlen.le.trans hn)
    have h2n : (2 : ℝ) ^ n ≤ 16 := (pow_le_pow_right₀ (by norm_num) hn).trans_eq (by norm_num)
    exact h.trans (by
      calc (2 : ℝ) ^ n * (C_K * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)))
          ≤ 16 * (C_K * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8))) := by gcongr
        _ = C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)) := by unfold C_K0; ring)
  -- Part 1: `I_fn` itself (`n ≤ 4`)
  have hpart1 (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n (fun q => sb.I_fn Φ a q θ) p‖ ≤
        C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) := by
    have hmul := norm_iteratedFDeriv_mul_le_const (n := n) (N := (4 : WithTop ℕ∞))
      ((hΦ_cd.of_le (by norm_num)).comp (hg_sm.of_le (by simp))) (hKq_sm.of_le (by simp))
      (Nat.cast_le.mpr hn) (by positivity) (by positivity)
      (fun i hi => hΦg_n i (hi.trans hn)) (fun i hi => hKq_n i (hi.trans hn))
    have h2n : (2 : ℝ) ^ n ≤ 16 := (pow_le_pow_right₀ (by norm_num) hn).trans_eq (by norm_num)
    have heq_f : (fun q => sb.I_fn Φ a q θ) = (1 / (2 * √2)) • fun q => Φ (g q) * sb.K_ind a (q, θ) := by
      funext q; simp only [I_fn, Pi.smul_apply, smul_eq_mul]; ring
    have hsm_mul : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => Φ (g q) * sb.K_ind a (q, θ)) p :=
      (((hΦ_cd.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)).comp (hg_sm.of_le (by simp))).mul
        (hKq_sm.of_le (by simp))).contDiffAt.of_le (Nat.cast_le.mpr hn)
    have hsmul_eq : iteratedFDeriv ℝ n ((1 / (2 * √2)) • fun q => Φ (g q) * sb.K_ind a (q, θ)) p =
        (1 / (2 * √2)) • iteratedFDeriv ℝ n (fun q => Φ (g q) * sb.K_ind a (q, θ)) p :=
      iteratedFDeriv_const_smul_apply hsm_mul
    rw [heq_f, hsmul_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * √2))]
    have hpow : (1 + |θ|) ^ N_Φ * (1 + |θ|) ^ N_K ≤ (1 + |θ|) ^ N_I := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1θ ((le_max_left N_I1 N_I2))
    have hC_le : C_I1 ≤ C_I := (le_max_left _ _).trans (le_max_left _ _)
    calc (1 / (2 * √2)) * ‖iteratedFDeriv ℝ n (fun q => Φ (g q) * sb.K_ind a (q, θ)) p‖
        ≤ (1 / (2 * √2)) * ((2 : ℝ) ^ n * (C_Φ0 * (1 + |θ|) ^ N_Φ) *
            (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ (1 / (2 * √2)) * (16 * (C_Φ0 * (1 + |θ|) ^ N_Φ) *
            (C_K0 * (1 + |θ|) ^ N_K * Real.exp (-(|θ| / 8)))) := by gcongr
      _ = C_I1 * ((1 + |θ|) ^ N_Φ * (1 + |θ|) ^ N_K) * Real.exp (-(|θ| / 8)) := by unfold C_I1; ring
      _ ≤ C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) := by gcongr
  have hpart2 (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p‖ ≤
        C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) := by
    have h := sb.I_fn_part2_bound shape control hΦ_cd hCY hY_bd hMF hF_bd
      (by positivity : 0 ≤ C_Φ0) (by positivity : 0 ≤ C_K0) hτ rfl hYq_sm hKq_sm hg_sm hΦg_n hdΦg_n hKq_n n hn
    have hC_le : C_I2 ≤ C_I := (le_max_right _ _).trans (le_max_left _ _)
    have hpow_le : (1 + |θ|) ^ N_I2 ≤ (1 + |θ|) ^ N_I := pow_le_pow_right₀ h1θ (le_max_right _ _)
    exact h.trans (by gcongr)
  exact ⟨hpart1, hpart2⟩

theorem I_fn_deriv_bounds (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ) :
    ∃ C_I ≥ 1, ∃ N_I : ℕ, ∀ a : ℝ, ∀ p : Plane, ∀ θ : ℝ,
      |a| ≤ sb.a_0 → |p.1| ≤ sb.r_0 → |p.2| ≤ 1 →
      (∀ vs : List Plane, vs.length ≤ 4 →
        |dirDeriv vs (fun q => sb.I_fn Φ a q θ) p| ≤
          C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) * prodNorm vs) ∧
      (∀ vs : List Plane, vs.length ≤ 2 →
        |dirDeriv vs (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p| ≤
          C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) * prodNorm vs) := by
  obtain ⟨C_I, hCI, N_I, hb⟩ := sb.I_fn_iteratedFDeriv_bounds shape control hΦ
  refine ⟨C_I, hCI, N_I, fun a p θ ha hr hτ => ⟨?_, ?_⟩⟩
  · intro vs hlen
    have hcd : ContDiffAt ℝ (vs.length : WithTop ℕ∞) (fun q => sb.I_fn Φ a q θ) p :=
      ((sb.I_fn_smooth shape control hΦ.1 a p θ).comp p (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (Nat.cast_le.mpr (by omega : vs.length ≤ 6))
    exact (abs_dirDeriv_le_norm_iteratedFDeriv vs hcd).trans
      (mul_le_mul_of_nonneg_right ((hb a p θ ha hr hτ).1 vs.length hlen) (prodNorm_nonneg vs))
  · intro vs hlen
    have hdt_cd : ContDiffAt ℝ 5 (fun qθ : Plane × ℝ => deriv (fun t => sb.I_fn Φ a qθ.1 t) qθ.2) (p, θ) := by
      have h6 := sb.I_fn_smooth shape control hΦ.1 a p θ
      have heq : (fun qθ : Plane × ℝ => deriv (fun t => sb.I_fn Φ a qθ.1 t) qθ.2) =ᶠ[𝓝 (p, θ)]
          fun qθ : Plane × ℝ => fderiv ℝ (fun xy : Plane × ℝ => sb.I_fn Φ a xy.1 xy.2) qθ (0, 1) :=
        (h6.eventually (by norm_num)).mono fun qθ hqθ =>
          ((hqθ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
            (l := fun xy : Plane × ℝ => sb.I_fn Φ a xy.1 xy.2)
            (f := fun t : ℝ => (qθ.1, t)) qθ.2
            ((hasDerivAt_const qθ.2 qθ.1).prodMk (hasDerivAt_id' qθ.2))).deriv
      exact ((h6.fderiv_right (m := 5) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq heq
    have hcd : ContDiffAt ℝ (vs.length : WithTop ℕ∞) (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p :=
      (hdt_cd.comp p (contDiffAt_id.prodMk contDiffAt_const)).of_le (Nat.cast_le.mpr (by omega : vs.length ≤ 5))
    exact (abs_dirDeriv_le_norm_iteratedFDeriv vs hcd).trans
      (mul_le_mul_of_nonneg_right ((hb a p θ ha hr hτ).2 vs.length hlen) (prodNorm_nonneg vs))

end ScaledBox

end BridgeAndIFn

/-! ### Section 4: Single-factor precision (`single_factor_precision`) -/

section SingleFactorPrecision

/-! #### Elementary exponential-polynomial and symmetry helpers -/

theorem pow_mul_exp_neg_le_div (N : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ N * Real.exp (-(c * x)) ≤ (N.factorial : ℝ) / c ^ N := by
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
  have hsum := Real.sum_le_exp_of_nonneg hcx (N + 1)
  have hterm : (c * x) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * x) :=
    (Finset.single_le_sum (f := fun k => (c * x) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
  have hmul : (c * x) ^ N * Real.exp (-(c * x)) ≤ (N.factorial : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hterm (Real.exp_pos (-(c * x))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have h2 := mul_le_mul_of_nonneg_right h1 hfac.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hfac.ne', one_mul] at h2
    linarith only [h2]
  rw [mul_pow] at hmul
  rw [le_div_iff₀ (pow_pos hc N)]
  linarith only [hmul]

theorem one_add_pow_mul_exp_neg_le (N : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (1 + x) ^ N * Real.exp (-(c * x)) ≤ Real.exp c * ((N.factorial : ℝ) / c ^ N) := by
  have h := pow_mul_exp_neg_le_div N hc (show 0 ≤ 1 + x by linarith only [hx])
  have heq : Real.exp (-(c * x)) = Real.exp c * Real.exp (-(c * (1 + x))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  calc (1 + x) ^ N * (Real.exp c * Real.exp (-(c * (1 + x))))
      = Real.exp c * ((1 + x) ^ N * Real.exp (-(c * (1 + x)))) := by ring
    _ ≤ Real.exp c * ((N.factorial : ℝ) / c ^ N) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos c).le

theorem exp_poly_integral_bound (N : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => (1 + u) ^ N * Real.exp (-(c * u))) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), (1 + u) ^ N * Real.exp (-(c * u))) ≤
      Real.exp (c / 2) * ((N.factorial : ℝ) / (c / 2) ^ N) * (2 / c) := by
  let K : ℝ := Real.exp (c / 2) * ((N.factorial : ℝ) / (c / 2) ^ N)
  have hdom_int : IntegrableOn (fun u : ℝ => K * Real.exp (-(c / 2) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith only [hc] : -(c / 2) < 0) 0).const_mul K
  have hbound : ∀ u ∈ Ioi (0 : ℝ),
      ‖(1 + u) ^ N * Real.exp (-(c * u))‖ ≤ K * Real.exp (-(c / 2) * u) := fun u hu => by
    have hu0 : 0 ≤ u := le_of_lt hu
    have hnn : 0 ≤ (1 + u) ^ N * Real.exp (-(c * u)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_le N (half_pos hc) hu0) (Real.exp_pos _).le
  have hint : IntegrableOn (fun u : ℝ => (1 + u) ^ N * Real.exp (-(c * u))) (Ioi 0) :=
    hdom_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint hdom_int measurableSet_Ioi fun u hu => by
    have := hbound u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + u) ^ N * Real.exp (-(c * u)))] at this
  have heval : (∫ u in Ioi (0 : ℝ), K * Real.exp (-(c / 2) * u)) = K * (2 / c) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith only [hc] : -(c / 2) < 0) 0]
    congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [hc.ne']
  exact hle.trans_eq heval

theorem exp_poly_tail_bound (N : ℕ) {c Θ : ℝ} (hc : 0 < c) (hΘ : 0 ≤ Θ) :
    IntegrableOn (fun u : ℝ => (1 + (Θ + u)) ^ N * Real.exp (-(c * (Θ + u)))) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), (1 + (Θ + u)) ^ N * Real.exp (-(c * (Θ + u)))) ≤
      Real.exp (c / 2) * ((N.factorial : ℝ) / (c / 2) ^ N) * (2 / c) * Real.exp (-(c / 2 * Θ)) := by
  let K : ℝ := Real.exp (c / 2) * ((N.factorial : ℝ) / (c / 2) ^ N)
  let eΘ : ℝ := Real.exp (-(c / 2 * Θ))
  have hdom_int : IntegrableOn (fun u : ℝ => (K * eΘ) * Real.exp (-(c / 2) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith only [hc] : -(c / 2) < 0) 0).const_mul (K * eΘ)
  have hbound : ∀ u ∈ Ioi (0 : ℝ),
      ‖(1 + (Θ + u)) ^ N * Real.exp (-(c * (Θ + u)))‖ ≤ (K * eΘ) * Real.exp (-(c / 2) * u) := fun u hu => by
    have hnn : 0 ≤ (1 + (Θ + u)) ^ N * Real.exp (-(c * (Θ + u))) := by
      have : 0 ≤ Θ + u := add_nonneg hΘ (le_of_lt hu); positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq : Real.exp (-(c * (Θ + u))) = Real.exp (-(c / 2 * (Θ + u))) * (eΘ * Real.exp (-(c / 2) * u)) := by
      dsimp only [eΘ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [heq, ← mul_assoc, mul_assoc K]
    exact mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_le N (half_pos hc) (add_nonneg hΘ (le_of_lt hu))) (by positivity)
  have hint : IntegrableOn (fun u : ℝ => (1 + (Θ + u)) ^ N * Real.exp (-(c * (Θ + u)))) (Ioi 0) :=
    hdom_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint hdom_int measurableSet_Ioi fun u hu => by
    have h := hbound u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ Θ + u := add_nonneg hΘ (le_of_lt hu); positivity)] at h
  have heval : (∫ u in Ioi (0 : ℝ), (K * eΘ) * Real.exp (-(c / 2) * u)) = K * (2 / c) * eΘ := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith only [hc] : -(c / 2) < 0) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hc.ne']
  exact hle.trans_eq heval

/-- Swap `deriv` in the scalar variable `θ` with `dirDeriv` in `Plane` (`vs.length ≤ 2`). -/
theorem deriv_dirDeriv_swap {F : Plane × ℝ → ℝ} {p : Plane} {θ : ℝ}
    (hF : ContDiff ℝ 4 F) (vs : List Plane) (hlen : vs.length ≤ 2) :
    deriv (fun t => dirDeriv vs (fun q => F (q, t)) p) θ =
      dirDeriv vs (fun q => deriv (fun t => F (q, t)) θ) p := by
  have hswap1 {G : Plane × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (w : Plane) (q₀ : Plane) (t₀ : ℝ) :
      deriv (fun t => fderiv ℝ (fun q => G (q, t)) q₀ w) t₀ =
        fderiv ℝ (fun q => deriv (fun t => G (q, t)) t₀) q₀ w := by
    have hfd_q (q : Plane) (t : ℝ) : fderiv ℝ (fun x => G (x, t)) q w = fderiv ℝ G (q, t) (w, 0) := by
      have hd : HasFDerivAt (fun x : Plane => G (x, t))
          ((fderiv ℝ G (q, t)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) q :=
        ((hG.differentiable (by decide) (q, t)).hasFDerivAt).comp q
          (hasFDerivAt_id q |>.prodMk (hasFDerivAt_const t q))
      rw [hd.fderiv]; rfl
    have hdt_q (q : Plane) (t : ℝ) : deriv (fun u => G (q, u)) t = fderiv ℝ G (q, t) (0, 1) :=
      (((hG.differentiable (by decide) (q, t)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t))).deriv
    have hG_fd : DifferentiableAt ℝ (fderiv ℝ G) (q₀, t₀) :=
      (hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (q₀, t₀)
    have h1 : HasDerivAt (fun t => fderiv ℝ G (q₀, t) (w, 0))
        ((fderiv ℝ (fderiv ℝ G) (q₀, t₀) (0, 1)) (w, 0)) t₀ := by
      have h := (hG_fd.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ q₀).prodMk (hasDerivAt_id' t₀))).clm_apply
        (hasDerivAt_const t₀ (w, (0 : ℝ)))
      simpa only [Function.comp_def, map_zero, add_zero] using h
    have h2 : HasFDerivAt (fun q => fderiv ℝ G (q, t₀) (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : Plane), (1 : ℝ))).comp
          ((fderiv ℝ (fderiv ℝ G) (q₀, t₀)).comp (ContinuousLinearMap.inl ℝ Plane ℝ))) q₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : Plane), (1 : ℝ))).hasFDerivAt).comp q₀
        (hG_fd.hasFDerivAt.comp q₀ ((hasFDerivAt_id q₀).prodMk (hasFDerivAt_const t₀ q₀)))
    have hsym : (fderiv ℝ (fderiv ℝ G) (q₀, t₀) (0, 1)) (w, 0) =
        (fderiv ℝ (fderiv ℝ G) (q₀, t₀) (w, 0)) (0, 1) :=
      (hG.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq (0, 1) (w, 0)
    simp_rw [hfd_q, hdt_q]
    rw [h1.deriv, h2.fderiv, hsym]; rfl
  match vs with
  | [] => simp [dirDeriv]
  | [w] => exact hswap1 (hF.of_le (by decide)) w p θ
  | [w₁, w₂] =>
    let G : Plane × ℝ → ℝ := fun qt => dirDeriv [w₂] (fun q => F (q, qt.2)) qt.1
    have hG_eq : G = fun qt => fderiv ℝ F qt (w₂, 0) := by
      funext ⟨q, t⟩
      have hd : HasFDerivAt (fun x : Plane => F (x, t))
          ((fderiv ℝ F (q, t)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) q :=
        ((hF.differentiable (by decide) (q, t)).hasFDerivAt).comp q
          ((hasFDerivAt_id q).prodMk (hasFDerivAt_const t q))
      change fderiv ℝ (fun x => F (x, t)) q w₂ = _
      rw [hd.fderiv]; rfl
    have hG_cd : ContDiff ℝ 2 G := by
      rw [hG_eq]
      exact ((hF.fderiv_right (m := 3) le_rfl).clm_apply contDiff_const).of_le (by decide)
    change deriv (fun t => fderiv ℝ (fun q => G (q, t)) p w₁) θ =
      fderiv ℝ (fun q => fderiv ℝ (fun x => deriv (fun t => F (x, t)) θ) q w₂) p w₁
    rw [hswap1 hG_cd w₁ p θ]
    have hfun : (fun q => deriv (fun t => G (q, t)) θ) =
        fun q => fderiv ℝ (fun x => deriv (fun t => F (x, t)) θ) q w₂ :=
      funext fun q => hswap1 (hF.of_le (by decide)) w₂ q θ
    rw [hfun]
  | _ :: _ :: _ :: _ => simp at hlen

/-- Uniform bound on `iteratedDeriv k (fun u => g (r u, Θ u)) u₀` for `k ≤ 2`, where
`r u = delta * exp (u / 2)` and `Θ u = (1 / 2) * exp (3 * u / 2)`. -/
private theorem exp_coord3_iteratedDeriv_le2 {g : Plane × ℝ → ℝ} {delta s₀ B : ℝ}
    (hs1 : 1 ≤ s₀) (hd_pos : 0 < delta) (hr_le : delta * √s₀ ≤ 1) (hB : 0 ≤ B)
    (hg : ContDiffAt ℝ 2 g ((delta * √s₀, tau s₀), depthPower s₀ / 2))
    (h0 : |g ((delta * √s₀, tau s₀), depthPower s₀ / 2)| ≤ B)
    (h1r : |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((1, 0), 0)| ≤ B)
    (h1τ : |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 1), 0)| ≤ B)
    (h1Θ : (1 + depthPower s₀ / 2) * |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 0), 1)| ≤ B)
    (h2_p : ∀ w₁ w₂ : Plane × ℝ, (w₁ = ((1, 0), 0) ∨ w₁ = ((0, 1), 0)) →
      (w₂ = ((1, 0), 0) ∨ w₂ = ((0, 1), 0)) →
      |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) w₁) w₂| ≤ B)
    (h2_pΘ : ∀ w : Plane × ℝ, (w = ((1, 0), 0) ∨ w = ((0, 1), 0)) →
      (1 + depthPower s₀ / 2) *
        |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) w) ((0, 0), 1)| ≤ B)
    (h2_ΘΘ : (1 + depthPower s₀ / 2) ^ 2 *
      |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 0), 1)) ((0, 0), 1)| ≤ B)
    {k : ℕ} (hk : k ≤ 2) :
    |iteratedDeriv k (fun u =>
      g ((delta * Real.exp (u / 2), Real.exp (-(3 * u / 2))), (1 / 2) * Real.exp (3 * u / 2)))
      (Real.log s₀)| ≤ 50 * B := by
  let u₀ : ℝ := Real.log s₀
  let r : ℝ → ℝ := fun u => delta * Real.exp (u / 2)
  let τ : ℝ → ℝ := fun u => Real.exp (-(3 * u / 2))
  let Θ : ℝ → ℝ := fun u => (1 / 2) * Real.exp (3 * u / 2)
  let γ : ℝ → Plane × ℝ := fun u => ((r u, τ u), Θ u)
  let e1 : Plane × ℝ := ((1, 0), 0)
  let e2 : Plane × ℝ := ((0, 1), 0)
  let e3 : Plane × ℝ := ((0, 0), 1)
  let Θ₀ : ℝ := depthPower s₀ / 2
  let q₀ : Plane × ℝ := ((delta * √s₀, tau s₀), Θ₀)
  have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
  have hdp : depthPower s₀ = s₀ * √s₀ := rfl
  have hdp_pos : 0 < depthPower s₀ := by unfold depthPower; positivity
  have hdp_eq : Real.exp (3 * u₀ / 2) = depthPower s₀ := by
    dsimp only [u₀]; unfold depthPower
    rw [show 3 * Real.log s₀ / 2 = Real.log s₀ * (3 / 2) by ring,
      ← Real.rpow_def_of_pos hs0, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hs0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr0 : r u₀ = delta * √s₀ := by
    dsimp only [r, u₀]; rw [show Real.log s₀ / 2 = Real.log s₀ * (1 / 2) by ring,
      ← Real.rpow_def_of_pos hs0, ← Real.sqrt_eq_rpow]
  have hτ0 : τ u₀ = tau s₀ := by
    dsimp only [τ]; rw [Real.exp_neg, hdp_eq]; unfold tau depthPower; rw [one_div]
  have hΘ0 : Θ u₀ = Θ₀ := by dsimp only [Θ, Θ₀]; rw [hdp_eq]; ring
  have hγ0 : γ u₀ = q₀ := by dsimp only [γ, q₀]; rw [hr0, hτ0, hΘ0]
  have hΘ0_nn : 0 ≤ Θ₀ := by dsimp only [Θ₀]; positivity
  have hτ0_le : |tau s₀| ≤ 1 := by
    unfold tau; rw [abs_of_pos (by positivity)]
    have h1 : 1 ≤ s₀ * √s₀ := one_le_mul_of_one_le_of_one_le hs1 (Real.one_le_sqrt.mpr hs1)
    exact div_le_one_of_le₀ h1 (by positivity)
  have hr0_le : |delta * √s₀| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact hr_le
  have hΘ0_le : |Θ₀| ≤ 1 + Θ₀ := by rw [abs_of_nonneg hΘ0_nn]; linarith only []
  have hr_d (u : ℝ) : HasDerivAt r ((1 / 2) * r u) u := by
    have h := ((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id' u).div_const 2)).const_mul delta
    exact h.congr_deriv (by dsimp only [r]; ring)
  have hτ_d (u : ℝ) : HasDerivAt τ (-(3 / 2) * τ u) u := by
    have h := (Real.hasDerivAt_exp (-(3 * u / 2))).comp u
      ((((hasDerivAt_id' u).const_mul 3).div_const 2).neg)
    exact h.congr_deriv (by dsimp only [τ]; ring)
  have hΘ_d (u : ℝ) : HasDerivAt Θ ((3 / 2) * Θ u) u := by
    have h := ((Real.hasDerivAt_exp (3 * u / 2)).comp u
      (((hasDerivAt_id' u).const_mul 3).div_const 2)).const_mul (1 / 2)
    exact h.congr_deriv (by dsimp only [Θ]; ring)
  have hγ_d (u : ℝ) : HasDerivAt γ (((1 / 2) * r u, -(3 / 2) * τ u), (3 / 2) * Θ u) u :=
    ((hr_d u).prodMk (hτ_d u)).prodMk (hΘ_d u)
  have hsp (u : ℝ) : (((1 / 2) * r u, -(3 / 2) * τ u), (3 / 2) * Θ u) =
      ((1 / 2) * r u) • e1 + (-(3 / 2) * τ u) • e2 + ((3 / 2) * Θ u) • e3 := by
    ext <;> simp [e1, e2, e3]
  have hcomp_d1 : deriv (fun u => g (γ u)) =ᶠ[𝓝 u₀]
      fun u => (1 / 2) * r u * fderiv ℝ g (γ u) e1 +
        (-(3 / 2)) * τ u * fderiv ℝ g (γ u) e2 +
        (3 / 2) * Θ u * fderiv ℝ g (γ u) e3 := by
    have ht : Tendsto γ (𝓝 u₀) (𝓝 q₀) := by rw [← hγ0]; exact (hγ_d u₀).continuousAt
    filter_upwards [ht.eventually (hg.eventually (by decide))] with u hu
    have hd := (hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (hγ_d u)
    change deriv (g ∘ γ) u = _
    rw [hd.deriv, hsp u, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  match k with
  | 0 =>
    rw [iteratedDeriv_zero]
    change |g (γ u₀)| ≤ 50 * B
    rw [hγ0]; exact h0.trans (by linarith only [hB])
  | 1 =>
    rw [iteratedDeriv_one]
    change |deriv (fun u => g (γ u)) u₀| ≤ 50 * B
    rw [hcomp_d1.self_of_nhds]; dsimp only; rw [hγ0, hr0, hτ0, hΘ0]
    have htri : |(1 / 2) * (delta * √s₀) * fderiv ℝ g q₀ e1 +
        -(3 / 2) * tau s₀ * fderiv ℝ g q₀ e2 + (3 / 2) * Θ₀ * fderiv ℝ g q₀ e3| ≤
        (1 / 2) * |delta * √s₀| * |fderiv ℝ g q₀ e1| +
        (3 / 2) * |tau s₀| * |fderiv ℝ g q₀ e2| +
        (3 / 2) * |Θ₀| * |fderiv ℝ g q₀ e3| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans_eq ?_
        simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), le_refl]
    have ht1 : (1 / 2) * |delta * √s₀| * |fderiv ℝ g q₀ e1| ≤ (1 / 2) * B := by
      have := mul_le_mul hr0_le h1r (abs_nonneg _) zero_le_one; linarith only [this]
    have ht2 : (3 / 2) * |tau s₀| * |fderiv ℝ g q₀ e2| ≤ (3 / 2) * B := by
      have := mul_le_mul hτ0_le h1τ (abs_nonneg _) zero_le_one; linarith only [this]
    have ht3 : (3 / 2) * |Θ₀| * |fderiv ℝ g q₀ e3| ≤ (3 / 2) * B := by
      have h' : (1 + Θ₀) * |fderiv ℝ g q₀ e3| ≤ B := h1Θ
      have := mul_le_mul_of_nonneg_right hΘ0_le (abs_nonneg (fderiv ℝ g q₀ e3))
      linarith only [this, h']
    linarith only [htri, ht1, ht2, ht3, hB]
  | 2 =>
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change |deriv (deriv (fun u => g (γ u))) u₀| ≤ 50 * B
    rw [hcomp_d1.deriv_eq]
    have hfd_at (e : Plane × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ g q e) (γ u₀) := by
      rw [hγ0]; exact ((hg.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hdd_eq (e w : Plane × ℝ) :
        fderiv ℝ (fun q => fderiv ℝ g q e) q₀ w = (fderiv ℝ (fderiv ℝ g) q₀ w) e := by
      have hd := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const e q₀)
      rw [hd.fderiv]; simp; rfl
    have hsym := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    have hstep (e : Plane × ℝ) (s_w : ℝ) (hs_w : 0 ≤ s_w)
        (h_e1 : s_w * |(fderiv ℝ (fderiv ℝ g) q₀ e1) e| ≤ B)
        (h_e2 : s_w * |(fderiv ℝ (fderiv ℝ g) q₀ e2) e| ≤ B)
        (h_e3 : s_w * (1 + Θ₀) * |(fderiv ℝ (fderiv ℝ g) q₀ e3) e| ≤ B) :
        s_w * |fderiv ℝ (fun q => fderiv ℝ g q e) q₀ (((1 / 2) * r u₀, -(3 / 2) * τ u₀), (3 / 2) * Θ u₀)| ≤
          (7 / 2) * B := by
      rw [hsp u₀, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hdd_eq e e1, hdd_eq e e2, hdd_eq e e3, hr0, hτ0, hΘ0]
      have htri : |(1 / 2) * (delta * √s₀) * (fderiv ℝ (fderiv ℝ g) q₀ e1) e +
          -(3 / 2) * tau s₀ * (fderiv ℝ (fderiv ℝ g) q₀ e2) e +
          (3 / 2) * Θ₀ * (fderiv ℝ (fderiv ℝ g) q₀ e3) e| ≤
          (1 / 2) * |delta * √s₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e1) e| +
          (3 / 2) * |tau s₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e2) e| +
          (3 / 2) * |Θ₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e3) e| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans_eq ?_
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), le_refl]
      have h1 : s_w * ((1 / 2) * |delta * √s₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e1) e|) ≤ (1 / 2) * B := by
        have := mul_le_mul_of_nonneg_right hr0_le (mul_nonneg hs_w (abs_nonneg ((fderiv ℝ (fderiv ℝ g) q₀ e1) e)))
        linarith only [this, h_e1]
      have h2 : s_w * ((3 / 2) * |tau s₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e2) e|) ≤ (3 / 2) * B := by
        have := mul_le_mul_of_nonneg_right hτ0_le (mul_nonneg hs_w (abs_nonneg ((fderiv ℝ (fderiv ℝ g) q₀ e2) e)))
        linarith only [this, h_e2]
      have h3 : s_w * ((3 / 2) * |Θ₀| * |(fderiv ℝ (fderiv ℝ g) q₀ e3) e|) ≤ (3 / 2) * B := by
        have := mul_le_mul_of_nonneg_right hΘ0_le (mul_nonneg hs_w (abs_nonneg ((fderiv ℝ (fderiv ℝ g) q₀ e3) e)))
        linarith only [this, h_e3]
      have := mul_le_mul_of_nonneg_left htri hs_w
      linarith only [this, h1, h2, h3]
    have hd1 := ((hr_d u₀).const_mul (1 / 2)).fun_mul ((hfd_at e1).hasFDerivAt.comp_hasDerivAt u₀ (hγ_d u₀))
    have hd2 := ((hτ_d u₀).const_mul (-(3 / 2))).fun_mul ((hfd_at e2).hasFDerivAt.comp_hasDerivAt u₀ (hγ_d u₀))
    have hd3 := ((hΘ_d u₀).const_mul (3 / 2)).fun_mul ((hfd_at e3).hasFDerivAt.comp_hasDerivAt u₀ (hγ_d u₀))
    have htot := (hd1.fun_add hd2).fun_add hd3
    change HasDerivAt (fun u => (1 / 2) * r u * fderiv ℝ g (γ u) e1 +
      -(3 / 2) * τ u * fderiv ℝ g (γ u) e2 + (3 / 2) * Θ u * fderiv ℝ g (γ u) e3) _ u₀ at htot
    rw [htot.deriv]; dsimp only [Function.comp_def]; rw [hγ0]
    let v₀ : Plane × ℝ := (((1 / 2) * r u₀, -(3 / 2) * τ u₀), (3 / 2) * Θ u₀)
    have hD1 : |fderiv ℝ (fun q => fderiv ℝ g q e1) q₀ v₀| ≤ (7 / 2) * B := by
      simpa only [one_mul] using hstep e1 1 zero_le_one
        (by simpa only [one_mul] using h2_p e1 e1 (Or.inl rfl) (Or.inl rfl))
        (by simpa only [one_mul] using h2_p e2 e1 (Or.inr rfl) (Or.inl rfl))
        (by rw [one_mul, hsym.eq e3 e1]; exact h2_pΘ e1 (Or.inl rfl))
    have hD2 : |fderiv ℝ (fun q => fderiv ℝ g q e2) q₀ v₀| ≤ (7 / 2) * B := by
      simpa only [one_mul] using hstep e2 1 zero_le_one
        (by simpa only [one_mul] using h2_p e1 e2 (Or.inl rfl) (Or.inr rfl))
        (by simpa only [one_mul] using h2_p e2 e2 (Or.inr rfl) (Or.inr rfl))
        (by rw [one_mul, hsym.eq e3 e2]; exact h2_pΘ e2 (Or.inr rfl))
    have hD3 : (1 + Θ₀) * |fderiv ℝ (fun q => fderiv ℝ g q e3) q₀ v₀| ≤ (7 / 2) * B :=
      hstep e3 (1 + Θ₀) (by linarith only [hΘ0_nn])
        (h2_pΘ e1 (Or.inl rfl))
        (h2_pΘ e2 (Or.inr rfl))
        (by rwa [← sq])
    have htri : |1 / 2 * (1 / 2 * r u₀) * fderiv ℝ g q₀ e1 +
        1 / 2 * r u₀ * fderiv ℝ (fun q => fderiv ℝ g q e1) q₀ v₀ +
        (-(3 / 2) * (-(3 / 2) * τ u₀) * fderiv ℝ g q₀ e2 +
        -(3 / 2) * τ u₀ * fderiv ℝ (fun q => fderiv ℝ g q e2) q₀ v₀) +
        (3 / 2 * (3 / 2 * Θ u₀) * fderiv ℝ g q₀ e3 +
        3 / 2 * Θ u₀ * fderiv ℝ (fun q => fderiv ℝ g q e3) q₀ v₀)| ≤
        (1 / 4) * |r u₀| * |fderiv ℝ g q₀ e1| +
        (1 / 2) * |r u₀| * |fderiv ℝ (fun q => fderiv ℝ g q e1) q₀ v₀| +
        ((9 / 4) * |τ u₀| * |fderiv ℝ g q₀ e2| +
        (3 / 2) * |τ u₀| * |fderiv ℝ (fun q => fderiv ℝ g q e2) q₀ v₀|) +
        ((9 / 4) * |Θ u₀| * |fderiv ℝ g q₀ e3| +
        (3 / 2) * |Θ u₀| * |fderiv ℝ (fun q => fderiv ℝ g q e3) q₀ v₀|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
        · refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring
      · refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring
    rw [hr0, hτ0, hΘ0] at htri
    have hb1 : (1 / 4) * |delta * √s₀| * |fderiv ℝ g q₀ e1| ≤ (1 / 4) * B := by
      have := mul_le_mul hr0_le h1r (abs_nonneg _) zero_le_one; linarith only [this]
    have hb2 : (1 / 2) * |delta * √s₀| * |fderiv ℝ (fun q => fderiv ℝ g q e1) q₀ v₀| ≤ (7 / 4) * B := by
      have := mul_le_mul hr0_le hD1 (abs_nonneg _) zero_le_one; linarith only [this]
    have hb3 : (9 / 4) * |tau s₀| * |fderiv ℝ g q₀ e2| ≤ (9 / 4) * B := by
      have := mul_le_mul hτ0_le h1τ (abs_nonneg _) zero_le_one; linarith only [this]
    have hb4 : (3 / 2) * |tau s₀| * |fderiv ℝ (fun q => fderiv ℝ g q e2) q₀ v₀| ≤ (21 / 4) * B := by
      have := mul_le_mul hτ0_le hD2 (abs_nonneg _) zero_le_one; linarith only [this]
    have hb5 : (9 / 4) * |Θ₀| * |fderiv ℝ g q₀ e3| ≤ (9 / 4) * B := by
      have h' : (1 + Θ₀) * |fderiv ℝ g q₀ e3| ≤ B := h1Θ
      have := mul_le_mul_of_nonneg_right hΘ0_le (abs_nonneg (fderiv ℝ g q₀ e3))
      linarith only [this, h']
    have hb6 : (3 / 2) * |Θ₀| * |fderiv ℝ (fun q => fderiv ℝ g q e3) q₀ v₀| ≤ (21 / 4) * B := by
      have := mul_le_mul_of_nonneg_right hΘ0_le (abs_nonneg (fderiv ℝ (fun q => fderiv ℝ g q e3) q₀ v₀))
      linarith only [this, hD3]
    dsimp only [v₀] at htri hD1 hD2 hD3 hb2 hb4 hb6 ⊢
    rw [hr0, hτ0, hΘ0] at htri hD1 hD2 hD3 hb2 hb4 hb6 ⊢
    linarith only [htri, hb1, hb2, hb3, hb4, hb5, hb6, hB]

theorem logOp_comp_exp_coord3 {g : Plane × ℝ → ℝ} {delta s₀ B : ℝ}
    (hs1 : 1 ≤ s₀) (hd_pos : 0 < delta) (hr_le : delta * √s₀ ≤ 1) (hB : 0 ≤ B)
    (hg : ContDiffAt ℝ 2 g ((delta * √s₀, tau s₀), depthPower s₀ / 2))
    (h0 : |g ((delta * √s₀, tau s₀), depthPower s₀ / 2)| ≤ B)
    (h1r : |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((1, 0), 0)| ≤ B)
    (h1τ : |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 1), 0)| ≤ B)
    (h1Θ : (1 + depthPower s₀ / 2) * |fderiv ℝ g ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 0), 1)| ≤ B)
    (h2_p : ∀ w₁ w₂ : Plane × ℝ, (w₁ = ((1, 0), 0) ∨ w₁ = ((0, 1), 0)) →
      (w₂ = ((1, 0), 0) ∨ w₂ = ((0, 1), 0)) →
      |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) w₁) w₂| ≤ B)
    (h2_pΘ : ∀ w : Plane × ℝ, (w = ((1, 0), 0) ∨ w = ((0, 1), 0)) →
      (1 + depthPower s₀ / 2) *
        |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) w) ((0, 0), 1)| ≤ B)
    (h2_ΘΘ : (1 + depthPower s₀ / 2) ^ 2 *
      |(fderiv ℝ (fderiv ℝ g) ((delta * √s₀, tau s₀), depthPower s₀ / 2) ((0, 0), 1)) ((0, 0), 1)| ≤ B)
    {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun s' => g ((delta * √s', tau s'), depthPower s' / 2)) s₀| ≤ 50 * B := by
  have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
  have hcurve : ContDiffAt ℝ 2 (fun s' : ℝ => ((delta * √s', tau s'), depthPower s' / 2)) s₀ := by
    have hsq : ContDiffAt ℝ 2 Real.sqrt s₀ := contDiffAt_id.sqrt hs0.ne'
    have hdp : ContDiffAt ℝ 2 depthPower s₀ := contDiffAt_id.mul hsq
    have hτ : ContDiffAt ℝ 2 tau s₀ := by
      have hne : depthPower s₀ ≠ 0 := by unfold depthPower; positivity
      exact contDiffAt_const.div hdp hne
    exact ((contDiffAt_const.mul hsq).prodMk hτ).prodMk (hdp.div_const 2)
  change |logOp^[k] (g ∘ fun s' : ℝ => ((delta * √s', tau s'), depthPower s' / 2)) s₀| ≤ 50 * B
  rw [logOp_eq_iteratedDeriv_exp hs0 (hg.comp s₀ hcurve) hk]
  have heq : (fun u => g ((delta * √(Real.exp u), tau (Real.exp u)), depthPower (Real.exp u) / 2)) =
      fun u => g ((delta * Real.exp (u / 2), Real.exp (-(3 * u / 2))), (1 / 2) * Real.exp (3 * u / 2)) := by
    funext u
    have hsq : √(Real.exp u) = Real.exp (u / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have hdp : depthPower (Real.exp u) = Real.exp (3 * u / 2) := by
      unfold depthPower; rw [hsq, ← Real.exp_add]; ring_nf
    have hτ : tau (Real.exp u) = Real.exp (-(3 * u / 2)) := by
      unfold tau; rw [show Real.exp u * √(Real.exp u) = depthPower (Real.exp u) from rfl, hdp, one_div, Real.exp_neg]
    rw [hsq, hτ, hdp]; ring_nf
  change |iteratedDeriv k (fun u => g ((delta * √(Real.exp u), tau (Real.exp u)), depthPower (Real.exp u) / 2)) (Real.log s₀)| ≤ 50 * B
  rw [heq]
  exact exp_coord3_iteratedDeriv_le2 hs1 hd_pos hr_le hB hg h0 h1r h1τ h1Θ h2_p h2_pΘ h2_ΘΘ hk

/-! #### Core definitions for single-factor precision -/

def I_auto {fast slow : ℝ → ℝ} {fold height coeff : ℝ} {order : ℕ}
    (s : FoldSplit fast slow fold height order coeff) (Φ : Plane × Plane → ℝ) (r a : ℝ) : ℝ :=
  (1 / (2 * √2)) * ∫ Y in ScaledBox.Y_minus s r..ScaledBox.Y_plus s r, Φ ((r, Y), (0, a))

def A_factor {fast slow : ℝ → ℝ} {fold : ℝ}
    (Φ : Plane × Plane → ℝ) (delta a cap₀ s' : ℝ) : ℝ :=
  (1 / (2 * √(2 * s'))) *
    ∫ v in (-cap₀)..0,
      Φ ((delta * √s', shot fast slow fold delta cap₀ (s', a) v / √s'), (1 + v / s', a)) *
        sensitivity fast slow fold delta a cap₀ s' v

def coreInt {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (Φ : Plane × Plane → ℝ) (a r τ' Θ : ℝ) : ℝ :=
  ∫ θ in (-Θ)..Θ, sb.I_fn Φ a (r, τ') θ

end SingleFactorPrecision

/-! #### Sublemma 4.1: Autonomous truncation error `auto_trunc_logOp_bound` -/

section AutoTrunc

theorem coreInt_contDiff {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : ContDiff ℝ 6 Φ) (a : ℝ) :
    ContDiff ℝ 6 (fun q : Plane × ℝ => coreInt sb Φ a q.1.1 q.1.2 q.2) := by
  have heq : (fun q : Plane × ℝ => coreInt sb Φ a q.1.1 q.1.2 q.2) =
      fun q : Plane × ℝ => q.2 * ∫ t in (-1 : ℝ)..1, sb.I_fn Φ a q.1 (q.2 * t) := by
    funext ⟨p, Θ⟩
    unfold coreInt
    by_cases hΘ : Θ = 0
    · simp [hΘ]
    · have h := intervalIntegral.integral_comp_mul_left (fun θ => sb.I_fn Φ a p θ) hΘ (a := (-1 : ℝ)) (b := 1)
      have h' : (∫ t in (-1 : ℝ)..1, sb.I_fn Φ a p (Θ * t)) = Θ⁻¹ * ∫ θ in (-Θ)..Θ, sb.I_fn Φ a p θ := by
        simpa only [mul_neg, mul_one, smul_eq_mul] using h
      rw [h', ← mul_assoc, mul_inv_cancel₀ hΘ, one_mul]
  rw [heq]
  have hI_cd : ContDiff ℝ 6 (fun x : (Plane × ℝ) × ℝ => sb.I_fn Φ a x.1.1 (x.1.2 * x.2)) :=
    contDiff_iff_contDiffAt.mpr fun ⟨⟨p, Θ⟩, t⟩ =>
      (sb.I_fn_smooth shape control hΦ a p (Θ * t)).comp ((p, Θ), t)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.mul contDiffAt_snd))
  exact contDiff_snd.mul hI_cd.parametric_intervalIntegral

theorem I_auto_sub_coreInt {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ)
    {a r Θ : ℝ} (ha : |a| ≤ sb.a_0) (hr : |r| ≤ sb.r_0) (hΘ : 0 ≤ Θ) :
    I_auto s Φ r a - coreInt sb Φ a r 0 Θ =
      ∫ u in Ioi (0 : ℝ), (sb.I_fn Φ a (r, 0) (Θ + u) + sb.I_fn Φ a (r, 0) (-(Θ + u))) := by
  obtain ⟨C_I, hCI, N_I, hI_bd⟩ := sb.I_fn_deriv_bounds shape control hΦ
  obtain ⟨C_end, _, hY_end⟩ := sb.Y_ind_end_exp_conv shape control units
  let f : ℝ → ℝ := fun θ => sb.I_fn Φ a (r, 0) θ
  have hf_cont : Continuous f :=
    (contDiff_iff_contDiffAt.mpr fun θ =>
      (sb.I_fn_smooth shape control hΦ.1 a (r, 0) θ).comp θ
        (contDiffAt_const.prodMk contDiffAt_id) : ContDiff ℝ 6 f).continuous
  let g : ℝ → ℝ := fun u => f (Θ + u) + f (-(Θ + u))
  have hg_cont : Continuous g := by fun_prop
  have hg_bd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ 2 * C_I * (1 + (Θ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ + u))) := by
    intro u hu
    have hΘu : 0 ≤ Θ + u := add_nonneg hΘ (le_of_lt hu)
    have h1 := (hI_bd a (r, 0) (Θ + u) ha hr (by norm_num)).1 [] (by simp)
    have h2 := (hI_bd a (r, 0) (-(Θ + u)) ha hr (by norm_num)).1 [] (by simp)
    simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, abs_neg, abs_of_nonneg hΘu] at h1 h2
    have h1' : |f (Θ + u)| ≤ C_I * (1 + (Θ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ + u))) := by
      simpa only [f, show (Θ + u) / 8 = (1 / 8) * (Θ + u) by ring] using h1
    have h2' : |f (-(Θ + u))| ≤ C_I * (1 + (Θ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ + u))) := by
      simpa only [f, show (Θ + u) / 8 = (1 / 8) * (Θ + u) by ring] using h2
    exact (abs_add_le _ _).trans (by linarith only [h1', h2'])
  have ⟨htail_int, _⟩ := exp_poly_tail_bound N_I (c := 1 / 8) (by norm_num) hΘ
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (htail_int.const_mul (2 * C_I)).mono' hg_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [Real.norm_eq_abs]; exact (hg_bd u hu).trans_eq (by ring))
  have htend_rhs : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, g u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), g u)) :=
    intervalIntegral_tendsto_integral_Ioi (μ := volume) (a := (0 : ℝ)) (f := g) (b := id)
      (by simpa only [IntegrableOn] using hg_int) tendsto_id
  have hdiff_eq (T : ℝ) : (∫ θ in (-(Θ + T))..(Θ + T), f θ) - coreInt sb Φ a r 0 Θ = ∫ u in (0 : ℝ)..T, g u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable (-(Θ + T)) (-Θ)) (hf_cont.intervalIntegrable (-Θ) Θ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable (-(Θ + T)) Θ) (hf_cont.intervalIntegrable Θ (Θ + T))
    have hsplit : (∫ θ in (-(Θ + T))..(Θ + T), f θ) - coreInt sb Φ a r 0 Θ =
        (∫ θ in Θ..(Θ + T), f θ) + ∫ θ in (-(Θ + T))..(-Θ), f θ := by
      unfold coreInt; change _ - ∫ θ in (-Θ)..Θ, f θ = _; linarith only [h1, h2]
    have hp : (∫ θ in Θ..(Θ + T), f θ) = ∫ u in (0 : ℝ)..T, f (Θ + u) := by
      simpa only [add_zero] using (intervalIntegral.integral_comp_add_left f Θ (a := 0) (b := T)).symm
    have hm : (∫ θ in (-(Θ + T))..(-Θ), f θ) = ∫ u in (0 : ℝ)..T, f (-(Θ + u)) := by
      have hc := intervalIntegral.integral_comp_neg f (a := Θ) (b := Θ + T)
      have hneg : (∫ θ in (-(Θ + T))..(-Θ), f θ) = ∫ θ in Θ..(Θ + T), f (-θ) := by
        simpa only [neg_neg] using hc.symm
      rw [hneg]
      simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (fun θ => f (-θ)) Θ (a := 0) (b := T)).symm
    rw [hsplit, hp, hm, ← intervalIntegral.integral_add
      (f := fun u => f (Θ + u)) (g := fun u => f (-(Θ + u)))
      ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 T)
      ((hf_cont.comp (continuous_const.add continuous_id).neg).intervalIntegrable 0 T)]
  have hcov (A : ℝ) : (∫ θ in (-A)..A, f θ) =
      (1 / (2 * √2)) * ∫ Y in sb.Y_ind a ((r, 0), A)..sb.Y_ind a ((r, 0), -A), Φ ((r, Y), (0, a)) := by
    have hY_d : ∀ θ ∈ uIcc (-A) A, HasDerivAt (fun t => sb.Y_ind a ((r, 0), t))
        (deriv (fun t => sb.Y_ind a ((r, 0), t)) θ) θ := fun θ _ =>
      (sb.Y_ind_ode shape control a (r, 0) θ).differentiableAt.hasDerivAt
    have hYd_cont : Continuous (fun t => deriv (fun τ => sb.Y_ind a ((r, 0), τ)) t) := by
      have heq : (fun t => deriv (fun τ => sb.Y_ind a ((r, 0), τ)) t) =
          fun t => -sb.K_ind a ((r, 0), t) := funext (sb.K_ind_autonomous_eq shape control a r)
      rw [heq]
      exact (contDiff_iff_contDiffAt.mpr fun t =>
        (sb.K_ind_smooth shape control a (r, 0) t).self.comp t
          (contDiffAt_const.prodMk contDiffAt_id) : ContDiff ℝ ∞ _).continuous.neg
    have hΦ_cont : Continuous (fun Y : ℝ => Φ ((r, Y), (0, a))) :=
      (hΦ.1.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).continuous
    have hch := intervalIntegral.integral_comp_mul_deriv hY_d hYd_cont.continuousOn hΦ_cont
    have hsym := intervalIntegral.integral_symm (sb.Y_ind a ((r, 0), A)) (sb.Y_ind a ((r, 0), -A))
      (f := fun Y => Φ ((r, Y), (0, a))) (μ := volume)
    have hrew : (∫ θ in (-A)..A, f θ) =
        -(1 / (2 * √2)) * ∫ θ in (-A)..A,
          Φ ((r, sb.Y_ind a ((r, 0), θ)), (0, a)) * deriv (fun t => sb.Y_ind a ((r, 0), t)) θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [f]; unfold ScaledBox.I_fn; simp only [zero_mul]
      rw [sb.K_ind_autonomous_eq shape control a r θ]; ring
    dsimp only [Function.comp_def] at hch
    rw [hrew, hch, hsym]; ring
  have hY_lim_pos : Tendsto (fun T : ℝ => sb.Y_ind a ((r, 0), Θ + T)) atTop (𝓝 (ScaledBox.Y_minus s r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htop : Tendsto (fun T : ℝ => C_end * Real.exp (-((Θ + T) / 8))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => -((Θ + T) / 8)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop Θ tendsto_id |>.atTop_div_const (by norm_num : (0 : ℝ) < 8))
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C_end
      exact by simpa only [Function.comp_def, mul_zero] using h2
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ htop
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    have h := (hY_end a r (Θ + T) hr (by linarith only [hΘ, hT]) 0 (by omega)).1
    simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using h
  have hY_lim_neg : Tendsto (fun T : ℝ => sb.Y_ind a ((r, 0), -(Θ + T))) atTop (𝓝 (ScaledBox.Y_plus s r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htop : Tendsto (fun T : ℝ => C_end * Real.exp (-((Θ + T) / 8))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => -((Θ + T) / 8)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop Θ tendsto_id |>.atTop_div_const (by norm_num : (0 : ℝ) < 8))
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C_end
      exact by simpa only [Function.comp_def, mul_zero] using h2
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ htop
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    have h := (hY_end a r (Θ + T) hr (by linarith only [hΘ, hT]) 0 (by omega)).2
    simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using h
  have hΦ_cont : Continuous (fun Y : ℝ => Φ ((r, Y), (0, a))) :=
    (hΦ.1.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).continuous
  let prim : ℝ → ℝ := fun y => ∫ Y in (0 : ℝ)..y, Φ ((r, Y), (0, a))
  have hprim_cont : Continuous prim :=
    continuous_iff_continuousAt.mpr fun y =>
      (intervalIntegral.integral_hasDerivAt_right (hΦ_cont.intervalIntegrable 0 y)
        (hΦ_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hΦ_cont.continuousAt).continuousAt
  have htend_lhs : Tendsto (fun T : ℝ => (∫ θ in (-(Θ + T))..(Θ + T), f θ) - coreInt sb Φ a r 0 Θ) atTop
      (𝓝 (I_auto s Φ r a - coreInt sb Φ a r 0 Θ)) := by
    have h1 : Tendsto (fun T : ℝ => (1 / (2 * √2)) *
        (prim (sb.Y_ind a ((r, 0), -(Θ + T))) - prim (sb.Y_ind a ((r, 0), Θ + T)))) atTop
        (𝓝 ((1 / (2 * √2)) * (prim (ScaledBox.Y_plus s r) - prim (ScaledBox.Y_minus s r)))) :=
      (((hprim_cont.tendsto _).comp hY_lim_neg).sub ((hprim_cont.tendsto _).comp hY_lim_pos)).const_mul _
    have hprim_eq (u v : ℝ) : prim v - prim u = ∫ Y in u..v, Φ ((r, Y), (0, a)) := by
      dsimp only [prim]
      linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hΦ_cont.intervalIntegrable 0 u) (hΦ_cont.intervalIntegrable u v)]
    rw [hprim_eq] at h1
    refine (h1.sub_const (coreInt sb Φ a r 0 Θ)).congr fun T => ?_
    rw [hcov (Θ + T), hprim_eq]
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun T => (hdiff_eq T).symm)

private theorem I_auto_contDiff {fast slow : ℝ → ℝ} {fold height coeff : ℝ} {order : ℕ}
    (s : FoldSplit fast slow fold height order coeff)
    {Φ : Plane × Plane → ℝ} (hΦ : ContDiff ℝ 6 Φ) (a : ℝ) :
    ContDiff ℝ 6 (fun r : ℝ => I_auto s Φ r a) := by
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
          (a := 0) (b := ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)).symm
  have heq_all : (fun r : ℝ => (1 / (2 * √2)) * ∫ Y in ScaledBox.Y_minus s r..ScaledBox.Y_plus s r, Φ ((r, Y), (0, a))) =
      fun r : ℝ => (1 / (2 * √2)) * ((ScaledBox.Y_plus s r - ScaledBox.Y_minus s r) *
        ∫ t in (0 : ℝ)..1,
          Φ ((r, ScaledBox.Y_minus s r + t * (ScaledBox.Y_plus s r - ScaledBox.Y_minus s r)), (0, a))) :=
    funext fun r => congrArg ((1 / (2 * √2)) * ·) (congrFun hrew r)
  change ContDiff ℝ 6 (fun r : ℝ => (1 / (2 * √2)) * ∫ Y in ScaledBox.Y_minus s r..ScaledBox.Y_plus s r, Φ ((r, Y), (0, a)))
  rw [heq_all]
  have hYp : ContDiff ℝ 6 (ScaledBox.Y_plus s) := (ScaledBox.Y_plus_smooth s).of_le (by simp)
  have hYm : ContDiff ℝ 6 (ScaledBox.Y_minus s) := (ScaledBox.Y_minus_smooth s).of_le (by simp)
  have hfam : ContDiff ℝ 6 (fun x : ℝ × ℝ =>
      Φ ((x.1, ScaledBox.Y_minus s x.1 + x.2 * (ScaledBox.Y_plus s x.1 - ScaledBox.Y_minus s x.1)), (0, a))) :=
    hΦ.comp ((contDiff_fst.prodMk ((hYm.comp contDiff_fst).add
      (contDiff_snd.mul ((hYp.comp contDiff_fst).sub (hYm.comp contDiff_fst))))).prodMk contDiff_const)
  exact contDiff_const.mul ((hYp.sub hYm).mul hfam.parametric_intervalIntegral)

private theorem I_fn_r_iter_cont {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : ContDiff ℝ 6 Φ) (a r : ℝ) (j : ℕ) (hj : j ≤ 2) :
    Continuous (fun θ : ℝ => iteratedDeriv j (fun x => sb.I_fn Φ a (x, 0) θ) r) := by
  let F : ℝ × ℝ → ℝ := fun xθ => sb.I_fn Φ a (xθ.1, 0) xθ.2
  have hF : ContDiff ℝ 6 F :=
    contDiff_iff_contDiffAt.mpr fun xθ =>
      (sb.I_fn_smooth shape control hΦ a (xθ.1, 0) xθ.2).comp xθ
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have heq1 : ∀ x θ, deriv (fun y => F (y, θ)) x = fderiv ℝ F (x, θ) (1, 0) := fun x θ => by
    have h := (hF.differentiable (by decide) (x, θ)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x θ))
    simpa only [Function.comp_def] using h.deriv
  match j with
  | 0 => exact hF.continuous.comp (continuous_const.prodMk continuous_id)
  | 1 =>
    have hf : (fun θ : ℝ => deriv (fun x => F (x, θ)) r) = fun θ => fderiv ℝ F (r, θ) (1, 0) :=
      funext fun θ => heq1 r θ
    change Continuous (fun θ => iteratedDeriv 1 (fun x => F (x, θ)) r)
    rw [show (fun θ => iteratedDeriv 1 (fun x => F (x, θ)) r) = fun θ => deriv (fun x => F (x, θ)) r from
      funext fun _ => congrFun iteratedDeriv_one r, hf]
    exact ((hF.fderiv_right (m := 5) le_rfl).clm_apply contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)
  | 2 =>
    have hf : (fun θ : ℝ => iteratedDeriv 2 (fun x => F (x, θ)) r) =
        fun θ => (fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (r, θ)) (1, 0) := by
      funext θ
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun x => F (x, θ)) = fun x => fderiv ℝ F (x, θ) (1, 0) from
        funext fun x => heq1 x θ]
      have hfd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => fderiv ℝ F q (1, 0)) (r, θ) :=
        ((hF.fderiv_right (m := 5) le_rfl).clm_apply contDiff_const).differentiable (by decide) (r, θ)
      exact (hfd1.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ))).deriv
    change Continuous (fun θ => iteratedDeriv 2 (fun x => F (x, θ)) r)
    rw [hf]
    exact ((((hF.fderiv_right (m := 5) le_rfl).clm_apply contDiff_const).fderiv_right (m := 4) le_rfl).clm_apply
      contDiff_const).continuous.comp (continuous_const.prodMk continuous_id)

private theorem T_auto_r_deriv_bounds {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ)
    {C_I : ℝ} {N_I : ℕ}
    (hI_bd : ∀ a : ℝ, ∀ p : Plane, ∀ θ : ℝ,
      |a| ≤ sb.a_0 → |p.1| ≤ sb.r_0 → |p.2| ≤ 1 →
      (∀ vs : List Plane, vs.length ≤ 4 →
        |dirDeriv vs (fun q => sb.I_fn Φ a q θ) p| ≤
          C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) * prodNorm vs) ∧
      (∀ vs : List Plane, vs.length ≤ 2 →
        |dirDeriv vs (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p| ≤
          C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) * prodNorm vs))
    (hCI : 1 ≤ C_I) {a r₀ Θ₀ : ℝ} (ha : |a| ≤ sb.a_0) (hr₀ : |r₀| < sb.r_0) (hΘ₀ : 0 ≤ Θ₀) :
    let T_r : ℝ → ℝ := fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀
    let K_tail : ℝ := Real.exp (1 / 16) * ((N_I.factorial : ℝ) / (1 / 16 : ℝ) ^ N_I) * 16
    |T_r r₀| ≤ 2 * C_I * K_tail * Real.exp (-(Θ₀ / 16)) ∧
    |deriv T_r r₀| ≤ 2 * C_I * K_tail * Real.exp (-(Θ₀ / 16)) ∧
    |iteratedDeriv 2 T_r r₀| ≤ 2 * C_I * K_tail * Real.exp (-(Θ₀ / 16)) := by
  intro T_r K_tail
  let G : ℕ → ℝ → ℝ → ℝ := fun j r u =>
    iteratedDeriv j (fun x => sb.I_fn Φ a (x, 0) (Θ₀ + u)) r +
    iteratedDeriv j (fun x => sb.I_fn Φ a (x, 0) (-(Θ₀ + u))) r
  have hG_cont (j : ℕ) (hj : j ≤ 2) (r : ℝ) : Continuous (G j r) := by
    have hc := I_fn_r_iter_cont sb shape control hΦ.1 a r j hj
    exact (hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.add continuous_id).neg)
  have hG_bd (j : ℕ) (hj : j ≤ 2) (r : ℝ) (hr : |r| ≤ sb.r_0) (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      |G j r u| ≤ 2 * C_I * (1 + (Θ₀ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ₀ + u))) := by
    have hΘu : 0 ≤ Θ₀ + u := add_nonneg hΘ₀ (le_of_lt hu)
    have hbd_θ (θ : ℝ) (hθ : |θ| = Θ₀ + u) :
        |iteratedDeriv j (fun x => sb.I_fn Φ a (x, 0) θ) r| ≤
          C_I * (1 + (Θ₀ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ₀ + u))) := by
      have hsm_p : ContDiffAt ℝ 2 (fun p : Plane => sb.I_fn Φ a p θ) (r, 0) :=
        ((sb.I_fn_smooth shape control hΦ.1 a (r, 0) θ).comp (r, 0)
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (by decide)
      have hdir : iteratedDeriv j (fun x => sb.I_fn Φ a (x, 0) θ) r =
          dirDeriv (List.replicate j ((1 : ℝ), (0 : ℝ))) (fun p => sb.I_fn Φ a p θ) (r, 0) := by
        match j with
        | 0 => simp [dirDeriv]
        | 1 =>
          rw [iteratedDeriv_one]
          have h := (hsm_p.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0 : ℝ)))
          simpa only [Function.comp_def, id_eq, List.replicate_one, dirDeriv] using h.deriv
        | 2 =>
          have heq : deriv (fun x => sb.I_fn Φ a (x, 0) θ) =ᶠ[𝓝 r]
              fun x => fderiv ℝ (fun p => sb.I_fn Φ a p θ) (x, 0) (1, 0) :=
            ((continuousAt_id.prodMk continuousAt_const).eventually (hsm_p.eventually (by decide))).mono fun x hx => by
              have h := (hx.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
                ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ)))
              simpa only [Function.comp_def, id_eq] using h.deriv
          rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
          exact ((((hsm_p.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0 : ℝ)))).deriv
      rw [hdir]
      have h := (hI_bd a (r, 0) θ ha hr (by norm_num)).1
        (List.replicate j ((1 : ℝ), (0 : ℝ))) (by simp; omega)
      have hpn : prodNorm (List.replicate j ((1 : ℝ), (0 : ℝ))) = 1 := by
        unfold prodNorm; simp [Prod.norm_def]
      rwa [hpn, mul_one, hθ, show (Θ₀ + u) / 8 = (1 / 8) * (Θ₀ + u) by ring] at h
    exact (abs_add_le _ _).trans (by
      linarith only [hbd_θ (Θ₀ + u) (abs_of_nonneg hΘu),
        hbd_θ (-(Θ₀ + u)) (by rw [abs_neg, abs_of_nonneg hΘu])])
  have ⟨htail_int, htail_le⟩ := exp_poly_tail_bound N_I (c := 1 / 8) (by norm_num) hΘ₀
  let bnd : ℝ → ℝ := fun u => 2 * C_I * ((1 + (Θ₀ + u)) ^ N_I * Real.exp (-((1 / 8) * (Θ₀ + u))))
  have hbnd_int : IntegrableOn bnd (Ioi (0 : ℝ)) := htail_int.const_mul (2 * C_I)
  have hbnd_val : (∫ u in Ioi (0 : ℝ), bnd u) ≤ 2 * C_I * K_tail * Real.exp (-(Θ₀ / 16)) := by
    dsimp only [bnd]; rw [MeasureTheory.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ 2 * C_I)).trans_eq (by unfold K_tail; ring_nf)
  have hG_int (j : ℕ) (hj : j ≤ 2) (r : ℝ) (hr : |r| ≤ sb.r_0) : IntegrableOn (G j r) (Ioi (0 : ℝ)) :=
    hbnd_int.mono' (hG_cont j hj r).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [Real.norm_eq_abs]; exact (hG_bd j hj r hr u hu).trans_eq (by dsimp [bnd]; ring))
  have hG_int_le (j : ℕ) (hj : j ≤ 2) (r : ℝ) (hr : |r| ≤ sb.r_0) :
      |∫ u in Ioi (0 : ℝ), G j r u| ≤ 2 * C_I * K_tail * Real.exp (-(Θ₀ / 16)) :=
    ((abs_integral_le_integral_abs (f := G j r)).trans
      (setIntegral_mono_on (hG_int j hj r hr).norm hbnd_int measurableSet_Ioi fun u hu =>
        (hG_bd j hj r hr u hu).trans_eq (by dsimp [bnd]; ring))).trans hbnd_val
  have hG_deriv (j : ℕ) (hj : j ≤ 1) (x u : ℝ) : HasDerivAt (fun r => G j r u) (G (j + 1) x u) x := by
    have hcd (θ : ℝ) : ContDiffAt ℝ 2 (fun y : ℝ => sb.I_fn Φ a (y, 0) θ) x :=
      ((sb.I_fn_smooth shape control hΦ.1 a (x, 0) θ).comp x
        ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)).of_le (by decide)
    have h1 : HasDerivAt (fun y => iteratedDeriv j (fun r => sb.I_fn Φ a (r, 0) (Θ₀ + u)) y)
        (iteratedDeriv (j + 1) (fun r => sb.I_fn Φ a (r, 0) (Θ₀ + u)) x) x := by
      have hd : DifferentiableAt ℝ (iteratedDeriv j (fun r => sb.I_fn Φ a (r, 0) (Θ₀ + u))) x := by
        cases j with
        | zero => simpa [iteratedDeriv_zero] using (hcd (Θ₀ + u)).differentiableAt (by decide)
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simpa [iteratedDeriv_one] using (Higher.contDiffAt_deriv_nat (n := 1) (hcd (Θ₀ + u))).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ]; exact hd.hasDerivAt
    have h2 : HasDerivAt (fun y => iteratedDeriv j (fun r => sb.I_fn Φ a (r, 0) (-(Θ₀ + u))) y)
        (iteratedDeriv (j + 1) (fun r => sb.I_fn Φ a (r, 0) (-(Θ₀ + u))) x) x := by
      have hd : DifferentiableAt ℝ (iteratedDeriv j (fun r => sb.I_fn Φ a (r, 0) (-(Θ₀ + u)))) x := by
        cases j with
        | zero => simpa [iteratedDeriv_zero] using (hcd (-(Θ₀ + u))).differentiableAt (by decide)
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simpa [iteratedDeriv_one] using (Higher.contDiffAt_deriv_nat (n := 1) (hcd (-(Θ₀ + u)))).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ]; exact hd.hasDerivAt
    exact h1.add h2
  have hstep (j : ℕ) (hj : j ≤ 1) (r : ℝ) (hr : |r| < sb.r_0) :
      HasDerivAt (fun x => ∫ u in Ioi (0 : ℝ), G j x u) (∫ u in Ioi (0 : ℝ), G (j + 1) r u) r := by
    have hmem : Ioo (-sb.r_0) sb.r_0 ∈ 𝓝 r := isOpen_Ioo.mem_nhds (abs_lt.mp hr)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := G j) (F' := G (j + 1)) (bound := bnd) hmem
      (Filter.Eventually.mono hmem fun x _ => (hG_cont j (by omega) x).aestronglyMeasurable)
      (hG_int j (by omega) r hr.le)
      (hG_cont (j + 1) (by omega) r).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu x hx => by
        rw [Real.norm_eq_abs]
        exact (hG_bd (j + 1) (by omega) x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) u hu).trans_eq (by dsimp [bnd]; ring))
      hbnd_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ x _ => hG_deriv j hj x u)).2
  have hT_eq : ∀ r ∈ Ioo (-sb.r_0) sb.r_0, T_r r = ∫ u in Ioi (0 : ℝ), G 0 r u := fun r hr => by
    have := I_auto_sub_coreInt sb shape control units hΦ ha (abs_le.mpr ⟨hr.1.le, hr.2.le⟩) hΘ₀
    simpa only [T_r, G, iteratedDeriv_zero] using this
  have hmem₀ : Ioo (-sb.r_0) sb.r_0 ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds (abs_lt.mp hr₀)
  have hd1_ev : deriv T_r =ᶠ[𝓝 r₀] fun r => ∫ u in Ioi (0 : ℝ), G 1 r u :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds (abs_lt.mp hr₀)) fun r hr =>
      ((hstep 0 (by omega) r (abs_lt.mpr hr)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) hT_eq)).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [hT_eq r₀ (abs_lt.mp hr₀)]; exact hG_int_le 0 (by omega) r₀ hr₀.le
  · rw [hd1_ev.self_of_nhds]; exact hG_int_le 1 (by omega) r₀ hr₀.le
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, (hstep 1 (by omega) r₀ hr₀).deriv]
    exact hG_int_le 2 (by omega) r₀ hr₀.le

theorem auto_trunc_logOp_bound {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ) :
    ∃ C_tr > 0, ∀ delta a s' : ℝ,
      0 < delta → |a| ≤ sb.a_0 → 4 < s' → delta * √s' < min sb.r_0 1 →
      ∀ k ≤ 2,
        |logOp^[k] (fun t =>
          coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) - I_auto s Φ (delta * √t) a) s'| ≤
        C_tr * (tau s') ^ 2 := by
  obtain ⟨C_I, hCI, N_I, hI_bd⟩ := sb.I_fn_deriv_bounds shape control hΦ
  let K_tail : ℝ := Real.exp (1 / 16) * ((N_I.factorial : ℝ) / (1 / 16 : ℝ) ^ N_I) * 16
  let K_pt : ℝ := Real.exp (1 / 16) * (((N_I + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (N_I + 2))
  let B_0 : ℝ := max (2 * C_I * K_tail) (2 * C_I * K_pt)
  let K_τ : ℝ := ((2 : ℕ).factorial : ℝ) / (1 / 16 : ℝ) ^ 2 * 4
  let C_tr : ℝ := max (50 * B_0 * K_τ) 1
  refine ⟨C_tr, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun delta a s' hd ha hs4 hr_lt k hk => ?_⟩
  have hs1 : 1 ≤ s' := by linarith only [hs4]
  have hr_r0 : delta * √s' < sb.r_0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_1 : delta * √s' ≤ 1 := (lt_of_lt_of_le hr_lt (min_le_right _ _)).le
  let Θ₀ : ℝ := depthPower s' / 2
  have hΘ0_nn : 0 ≤ Θ₀ := by dsimp only [Θ₀]; unfold depthPower; positivity
  have hΘ0_pos : 0 < Θ₀ := by dsimp only [Θ₀]; unfold depthPower; positivity
  let q₀ : Plane × ℝ := ((delta * √s', tau s'), Θ₀)
  let T_auto : Plane × ℝ → ℝ := fun q => coreInt sb Φ a q.1.1 0 q.2 - I_auto s Φ q.1.1 a
  have hT_cd : ContDiff ℝ 2 T_auto :=
    (((coreInt_contDiff sb shape control hΦ.1 a).comp
      ((contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd)).sub
     ((I_auto_contDiff s hΦ.1 a).comp (contDiff_fst.comp contDiff_fst))).of_le (by decide)
  have hB_nn : 0 ≤ B_0 * Real.exp (-(Θ₀ / 16)) := by unfold B_0 K_tail K_pt; positivity
  let e1 : Plane × ℝ := ((1, 0), 0)
  let e2 : Plane × ℝ := ((0, 1), 0)
  let e3 : Plane × ℝ := ((0, 0), 1)
  have hfd (q w : Plane × ℝ) : fderiv ℝ T_auto q w = deriv (fun t : ℝ => T_auto (q + t • w)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q).congr_deriv (one_smul ℝ w)
    have hbase : HasFDerivAt T_auto (fderiv ℝ T_auto q) (q + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using (hT_cd.differentiable (by decide) q).hasFDerivAt
    exact (hbase.comp_hasDerivAt 0 hline).deriv.symm
  have hdd (e w : Plane × ℝ) : (fderiv ℝ (fderiv ℝ T_auto) q₀ w) e =
      deriv (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • w) e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q₀ + t • w) w 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q₀).congr_deriv (one_smul ℝ w)
    have hdiff := (hT_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero q₀
    have hbase : HasFDerivAt (fun y => fderiv ℝ T_auto y e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ T_auto) q₀)) (q₀ + (0 : ℝ) • w) := by
      have h0 := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q₀ hdiff.hasFDerivAt
      have h1 : HasFDerivAt (fun y => fderiv ℝ T_auto y e)
          ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ T_auto) q₀)) q₀ := h0
      rw [zero_smul, add_zero]; exact h1
    exact (hbase.comp_hasDerivAt 0 hline).deriv.symm
  have he2_0 (q : Plane × ℝ) : fderiv ℝ T_auto q e2 = 0 := by
    rw [hfd q e2, show (fun t : ℝ => T_auto (q + t • e2)) = fun _ => T_auto q from
      funext fun t => by dsimp only [T_auto, e2]; simp, deriv_const]
  have he3_eq (q : Plane × ℝ) : fderiv ℝ T_auto q e3 =
      sb.I_fn Φ a (q.1.1, 0) q.2 + sb.I_fn Φ a (q.1.1, 0) (-q.2) := by
    rw [hfd q e3]
    have hc : Continuous (fun θ => sb.I_fn Φ a (q.1.1, 0) θ) :=
      (I_fn_r_iter_cont sb shape control hΦ.1 a q.1.1 0 (by omega))
    have heq_i : (fun t : ℝ => T_auto (q + t • e3)) =
        fun t => ((∫ θ in (0 : ℝ)..(q.2 + t), sb.I_fn Φ a (q.1.1, 0) θ) -
          ∫ θ in (0 : ℝ)..(-(q.2 + t)), sb.I_fn Φ a (q.1.1, 0) θ) - I_auto s Φ q.1.1 a := by
      funext t; dsimp only [T_auto, coreInt, e3]; simp only [Prod.smul_mk, smul_eq_mul, mul_zero,
        mul_one, Prod.fst_add, Prod.snd_add, add_zero]; congr 1
      linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable 0 (-(q.2 + t))) (hc.intervalIntegrable (-(q.2 + t)) (q.2 + t))]
    have hp : HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..(q.2 + t), sb.I_fn Φ a (q.1.1, 0) θ)
        (sb.I_fn Φ a (q.1.1, 0) q.2) 0 := by
      have hb : HasDerivAt (fun u => ∫ θ in (0 : ℝ)..u, sb.I_fn Φ a (q.1.1, 0) θ)
          (sb.I_fn Φ a (q.1.1, 0) (q.2 + 0)) (q.2 + 0) := by
        simpa only [add_zero] using intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 q.2)
          (hc.stronglyMeasurableAtFilter volume (𝓝 q.2)) hc.continuousAt
      have h := hb.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add q.2)
      exact by simpa only [Function.comp_def, add_zero, mul_one] using h
    have hm : HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..(-(q.2 + t)), sb.I_fn Φ a (q.1.1, 0) θ)
        (-sb.I_fn Φ a (q.1.1, 0) (-q.2)) 0 := by
      have hb : HasDerivAt (fun u => ∫ θ in (0 : ℝ)..u, sb.I_fn Φ a (q.1.1, 0) θ)
          (sb.I_fn Φ a (q.1.1, 0) (-(q.2 + 0))) (-(q.2 + 0)) := by
        simpa only [add_zero] using intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (-q.2))
          (hc.stronglyMeasurableAtFilter volume (𝓝 (-q.2))) hc.continuousAt
      have h := hb.comp 0 (((hasDerivAt_id' (0 : ℝ)).const_add q.2).neg)
      have h' : HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..(-(q.2 + t)), sb.I_fn Φ a (q.1.1, 0) θ)
          (-sb.I_fn Φ a (q.1.1, 0) (-q.2)) 0 := by
        simpa only [Function.comp_def, add_zero, mul_neg, mul_one, Pi.neg_apply] using h
      exact h'
    have hsub := ((hp.fun_sub hm).sub_const (I_auto s Φ q.1.1 a)).deriv
    rw [heq_i, hsub]; ring
  have hr_bds := T_auto_r_deriv_bounds sb shape control units hΦ hI_bd hCI ha
    (show |delta * √s'| < sb.r_0 by rwa [abs_of_pos (by positivity)]) hΘ0_nn
  have hT_r_eq : ∀ r, T_auto ((r, tau s'), Θ₀) = -(I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) :=
    fun r => by dsimp only [T_auto]; ring
  have hpt_abs (m : ℕ) (hm : m ≤ 2) :
      (1 + Θ₀) ^ m * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8)) ≤ K_pt * Real.exp (-(Θ₀ / 16)) := by
    have hpow : (1 + Θ₀) ^ m * (1 + Θ₀) ^ N_I ≤ (1 + Θ₀) ^ (N_I + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hΘ0_nn]) (by omega)
    rw [show Real.exp (-(Θ₀ / 8)) = Real.exp (-((1 / 16 : ℝ) * Θ₀)) * Real.exp (-(Θ₀ / 16)) by
      rw [← Real.exp_add]; congr 1; ring]
    calc _ ≤ ((1 + Θ₀) ^ (N_I + 2) * Real.exp (-((1 / 16 : ℝ) * Θ₀))) * Real.exp (-(Θ₀ / 16)) := by
            rw [← mul_assoc]; gcongr
      _ ≤ K_pt * Real.exp (-(Θ₀ / 16)) :=
            mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_le (N_I + 2) (by norm_num) hΘ0_nn) (Real.exp_pos _).le
  have hK_tail_le : 2 * C_I * K_tail ≤ B_0 := le_max_left _ _
  have hK_pt_le : 2 * C_I * K_pt ≤ B_0 := le_max_right _ _
  have hsym := (hT_cd.contDiffAt (x := q₀)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hlog := logOp_comp_exp_coord3 (g := T_auto) hs1 hd hr_1 hB_nn hT_cd.contDiffAt
    (by
      rw [hT_r_eq, abs_neg]
      exact hr_bds.1.trans (mul_le_mul_of_nonneg_right hK_tail_le (Real.exp_pos _).le))
    (by
      rw [hfd q₀ e1, show (fun t : ℝ => T_auto (q₀ + t • e1)) =
        fun t => -(I_auto s Φ (delta * √s' + t) a - coreInt sb Φ a (delta * √s' + t) 0 Θ₀) from
        funext fun t => by dsimp only [q₀, e1]; simp [T_auto]]
      rw [show deriv (fun t : ℝ => -(I_auto s Φ (delta * √s' + t) a - coreInt sb Φ a (delta * √s' + t) 0 Θ₀)) 0 =
        -deriv (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) (delta * √s') by
          rw [deriv.fun_neg]
          simpa only [add_zero] using congrArg Neg.neg
            (deriv_comp_const_add (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) (delta * √s') 0), abs_neg]
      exact hr_bds.2.1.trans (mul_le_mul_of_nonneg_right hK_tail_le (Real.exp_pos _).le))
    (by rw [he2_0 q₀, abs_zero]; exact hB_nn)
    (by
      rw [he3_eq q₀]
      have h1 := (hI_bd a (delta * √s', 0) Θ₀ ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).1 [] (by simp)
      have h2 := (hI_bd a (delta * √s', 0) (-Θ₀) ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).1 [] (by simp)
      simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
      have htri : |sb.I_fn Φ a (delta * √s', 0) Θ₀ + sb.I_fn Φ a (delta * √s', 0) (-Θ₀)| ≤
          2 * C_I * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8)) := (abs_add_le _ _).trans (by linarith only [h1, h2])
      calc (1 + Θ₀) * |sb.I_fn Φ a (delta * √s', 0) Θ₀ + sb.I_fn Φ a (delta * √s', 0) (-Θ₀)|
          ≤ 2 * C_I * ((1 + Θ₀) ^ 1 * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8))) := by
            have := mul_le_mul_of_nonneg_left htri (by linarith only [hΘ0_nn] : 0 ≤ 1 + Θ₀); linarith only [this]
        _ ≤ 2 * C_I * K_pt * Real.exp (-(Θ₀ / 16)) := by
            have := mul_le_mul_of_nonneg_left (hpt_abs 1 (by omega)) (by positivity : 0 ≤ 2 * C_I); linarith only [this]
        _ ≤ B_0 * Real.exp (-(Θ₀ / 16)) := mul_le_mul_of_nonneg_right hK_pt_le (Real.exp_pos _).le)
    (fun w₁ w₂ hw₁ hw₂ => by
      rcases hw₂ with rfl | rfl
      · rcases hw₁ with rfl | rfl
        · rw [hdd e1 e1]
          have hfun : (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • e1) e1) =
              fun t => -deriv (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) (delta * √s' + t) := by
            funext t; rw [hfd _ e1]
            rw [show (fun u : ℝ => T_auto (q₀ + t • e1 + u • e1)) =
              fun u => -(I_auto s Φ (delta * √s' + t + u) a - coreInt sb Φ a (delta * √s' + t + u) 0 Θ₀) from
              funext fun u => by dsimp only [q₀, e1]; simp [T_auto, add_assoc]]
            rw [deriv.fun_neg]
            simpa only [add_zero] using congrArg Neg.neg
              (deriv_comp_const_add (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) (delta * √s' + t) 0)
          rw [hfun, deriv.fun_neg, deriv_comp_const_add, abs_neg, add_zero]
          have h2eq : deriv (deriv (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀)) (delta * √s') =
              iteratedDeriv 2 (fun r => I_auto s Φ r a - coreInt sb Φ a r 0 Θ₀) (delta * √s') := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2eq]
          exact hr_bds.2.2.trans (mul_le_mul_of_nonneg_right hK_tail_le (Real.exp_pos _).le)
        · rw [hsym.eq e2 e1, hdd e2 e1, show (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • e1) e2) = fun _ => 0 from
            funext fun _ => he2_0 _, deriv_const, abs_zero]; exact hB_nn
      · rw [hdd e2 w₁, show (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • w₁) e2) = fun _ => 0 from
          funext fun _ => he2_0 _, deriv_const, abs_zero]; exact hB_nn)
    (fun w hw => by
      rcases hw with rfl | rfl
      · rw [hdd e3 e1, show (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • e1) e3) =
          fun t => sb.I_fn Φ a (delta * √s' + t, 0) Θ₀ + sb.I_fn Φ a (delta * √s' + t, 0) (-Θ₀) from
          funext fun t => by rw [he3_eq]; dsimp only [q₀, e1]; simp]
        have hd_θ (θ : ℝ) : HasDerivAt (fun t => sb.I_fn Φ a (delta * √s' + t, 0) θ)
            (dirDeriv [(1, 0)] (fun p => sb.I_fn Φ a p θ) (delta * √s', 0)) 0 := by
          have hd : DifferentiableAt ℝ (fun p : Plane => sb.I_fn Φ a p θ) (delta * √s', (0 : ℝ)) :=
            ((sb.I_fn_smooth shape control hΦ.1 a (delta * √s', 0) θ).comp (delta * √s', 0)
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
          have hpair : HasDerivAt (fun t : ℝ => (delta * √s' + t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
            ((hasDerivAt_id' (0 : ℝ)).const_add (delta * √s')).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (l := fun p : Plane => sb.I_fn Φ a p θ)
            (f := fun t : ℝ => (delta * √s' + t, (0 : ℝ)))
            (show HasFDerivAt (fun p : Plane => sb.I_fn Φ a p θ)
              (fderiv ℝ (fun p : Plane => sb.I_fn Φ a p θ) (delta * √s', (0 : ℝ))) (delta * √s' + 0, (0 : ℝ)) by
              simpa only [add_zero] using hd.hasFDerivAt)
            hpair
          simpa only [Function.comp_def, dirDeriv, add_zero] using hcomp
        rw [((hd_θ Θ₀).fun_add (hd_θ (-Θ₀))).deriv]
        have h1 := (hI_bd a (delta * √s', 0) Θ₀ ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).1 [(1, 0)] (by simp)
        have h2 := (hI_bd a (delta * √s', 0) (-Θ₀) ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).1 [(1, 0)] (by simp)
        have hpn : prodNorm [((1 : ℝ), (0 : ℝ))] = 1 := by unfold prodNorm; simp [Prod.norm_def]
        simp only [hpn, mul_one, abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
        have htri := (abs_add_le _ _).trans (by linarith only [h1, h2] :
          |dirDeriv [(1, 0)] (fun p => sb.I_fn Φ a p Θ₀) (delta * √s', 0)| +
          |dirDeriv [(1, 0)] (fun p => sb.I_fn Φ a p (-Θ₀)) (delta * √s', 0)| ≤
          2 * C_I * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8)))
        calc (1 + Θ₀) * |dirDeriv [(1, 0)] (fun p => sb.I_fn Φ a p Θ₀) (delta * √s', 0) +
                dirDeriv [(1, 0)] (fun p => sb.I_fn Φ a p (-Θ₀)) (delta * √s', 0)|
            ≤ 2 * C_I * ((1 + Θ₀) ^ 1 * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8))) := by
              have := mul_le_mul_of_nonneg_left htri (by linarith only [hΘ0_nn] : 0 ≤ 1 + Θ₀); linarith only [this]
          _ ≤ 2 * C_I * K_pt * Real.exp (-(Θ₀ / 16)) := by
              have := mul_le_mul_of_nonneg_left (hpt_abs 1 (by omega)) (by positivity : 0 ≤ 2 * C_I); linarith only [this]
          _ ≤ B_0 * Real.exp (-(Θ₀ / 16)) := mul_le_mul_of_nonneg_right hK_pt_le (Real.exp_pos _).le
      · rw [hsym.eq e2 e3, hdd e2 e3, show (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • e3) e2) = fun _ => 0 from
          funext fun _ => he2_0 _, deriv_const, abs_zero, mul_zero]; exact hB_nn)
    (by
      rw [hdd e3 e3, show (fun t : ℝ => fderiv ℝ T_auto (q₀ + t • e3) e3) =
        fun t => sb.I_fn Φ a (delta * √s', 0) (Θ₀ + t) + sb.I_fn Φ a (delta * √s', 0) (-(Θ₀ + t)) from
        funext fun t => by rw [he3_eq]; dsimp only [q₀, e3]; simp]
      have hd_θ (σ : ℝ) : HasDerivAt (fun t => sb.I_fn Φ a (delta * √s', 0) (σ * (Θ₀ + t)))
          (σ * deriv (fun θ => sb.I_fn Φ a (delta * √s', 0) θ) (σ * Θ₀)) 0 := by
        have hd : DifferentiableAt ℝ (fun θ : ℝ => sb.I_fn Φ a (delta * √s', 0) θ) (σ * Θ₀) :=
          ((sb.I_fn_smooth shape control hΦ.1 a (delta * √s', 0) (σ * Θ₀)).comp (σ * Θ₀)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
        have hin : HasDerivAt (fun t : ℝ => σ * (Θ₀ + t)) σ (0 : ℝ) := by
          simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add Θ₀).const_mul σ
        have hcomp := (show HasDerivAt (fun θ : ℝ => sb.I_fn Φ a (delta * √s', 0) θ)
          (deriv (fun θ : ℝ => sb.I_fn Φ a (delta * √s', 0) θ) (σ * Θ₀)) (σ * (Θ₀ + 0)) by
          simpa only [add_zero] using hd.hasDerivAt).comp (0 : ℝ) hin
        simpa only [Function.comp_def, mul_comm σ] using hcomp
      have hp := hd_θ 1; have hm := hd_θ (-1); simp only [one_mul, neg_mul] at hp hm
      rw [(hp.fun_add hm).deriv]
      have h1 := (hI_bd a (delta * √s', 0) Θ₀ ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).2 [] (by simp)
      have h2 := (hI_bd a (delta * √s', 0) (-Θ₀) ha (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (by norm_num)).2 [] (by simp)
      simp only [dirDeriv, prodNorm, List.map_nil, List.prod_nil, mul_one, abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
      have htri : |deriv (fun θ => sb.I_fn Φ a (delta * √s', 0) θ) Θ₀ +
          -deriv (fun θ => sb.I_fn Φ a (delta * √s', 0) θ) (-Θ₀)| ≤
          2 * C_I * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8)) :=
        (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [h1, h2])
      calc (1 + Θ₀) ^ 2 * |deriv (fun θ => sb.I_fn Φ a (delta * √s', 0) θ) Θ₀ +
              -deriv (fun θ => sb.I_fn Φ a (delta * √s', 0) θ) (-Θ₀)|
          ≤ 2 * C_I * ((1 + Θ₀) ^ 2 * (1 + Θ₀) ^ N_I * Real.exp (-(Θ₀ / 8))) := by
            have := mul_le_mul_of_nonneg_left htri (sq_nonneg (1 + Θ₀)); linarith only [this]
        _ ≤ 2 * C_I * K_pt * Real.exp (-(Θ₀ / 16)) := by
            have := mul_le_mul_of_nonneg_left (hpt_abs 2 (by omega)) (by positivity : 0 ≤ 2 * C_I); linarith only [this]
        _ ≤ B_0 * Real.exp (-(Θ₀ / 16)) := mul_le_mul_of_nonneg_right hK_pt_le (Real.exp_pos _).le) hk
  have hτ_abs : Real.exp (-(Θ₀ / 16)) ≤ K_τ * (tau s') ^ 2 := by
    have hp := pow_mul_exp_neg_le_div 2 (c := 1 / 16) (x := Θ₀) (by norm_num) hΘ0_nn
    have hdiv : Real.exp (-(Θ₀ / 16)) ≤ ((2 : ℕ).factorial : ℝ) / (1 / 16 : ℝ) ^ 2 * (1 / Θ₀ ^ 2) := by
      rw [show (1 / 16 : ℝ) * Θ₀ = Θ₀ / 16 by ring] at hp
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hΘ0_pos)]; linarith only [hp]
    have hΘ_inv : 1 / Θ₀ ^ 2 = 4 * (tau s') ^ 2 := by
      dsimp only [Θ₀]; unfold tau depthPower; field_simp; norm_num
    calc Real.exp (-(Θ₀ / 16))
        ≤ ((2 : ℕ).factorial : ℝ) / (1 / 16 : ℝ) ^ 2 * (4 * (tau s') ^ 2) := hdiv.trans_eq (by rw [hΘ_inv])
      _ = K_τ * (tau s') ^ 2 := by unfold K_τ; ring
  calc |logOp^[k] (fun t => coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) - I_auto s Φ (delta * √t) a) s'|
      ≤ 50 * (B_0 * Real.exp (-(Θ₀ / 16))) := hlog
    _ ≤ 50 * (B_0 * (K_τ * (tau s') ^ 2)) := by gcongr
    _ = (50 * B_0 * K_τ) * (tau s') ^ 2 := by ring
    _ ≤ C_tr * (tau s') ^ 2 := by gcongr; exact le_max_left _ _

end AutoTrunc

/-! #### Shared symmetric-interval integral helper for Sublemmas 4.2 and 4.3 -/

section SymmInt

private theorem symmInt_fderiv_bounds {h : Plane × ℝ → ℝ} (hh : ContDiff ℝ 3 h) :
    let H : Plane × ℝ → ℝ := fun q => ∫ θ in (-q.2)..q.2, h (q.1, θ)
    ContDiff ℝ 3 H ∧
    (∀ p Θ (w : Plane),
      fderiv ℝ H (p, Θ) (w, 0) = ∫ θ in (-Θ)..Θ, fderiv ℝ h (p, θ) (w, 0)) ∧
    (∀ p Θ (w₁ w₂ : Plane),
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (w₁, 0)) (w₂, 0) =
        ∫ θ in (-Θ)..Θ, (fderiv ℝ (fderiv ℝ h) (p, θ) (w₁, 0)) (w₂, 0)) ∧
    (∀ p Θ,
      fderiv ℝ H (p, Θ) (0, 1) = h (p, Θ) + h (p, -Θ)) ∧
    (∀ p Θ (w : Plane),
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (w, 0)) (0, 1) =
        fderiv ℝ h (p, Θ) (w, 0) + fderiv ℝ h (p, -Θ) (w, 0)) ∧
    (∀ p Θ,
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (0, 1)) (0, 1) =
        deriv (fun θ => h (p, θ)) Θ - deriv (fun θ => h (p, θ)) (-Θ)) := by
  intro H
  have hH_eq : H = fun q : Plane × ℝ => q.2 * ∫ t in (-1 : ℝ)..1, h (q.1, q.2 * t) := by
    funext q
    by_cases h0 : q.2 = 0
    · simp [H, h0]
    · have hch := intervalIntegral.integral_comp_mul_left (fun θ => h (q.1, θ)) h0 (a := (-1 : ℝ)) (b := 1)
      simp only [mul_neg, mul_one, smul_eq_mul] at hch
      dsimp only [H]
      have : q.2 * (q.2⁻¹ * ∫ θ in (-q.2)..q.2, h (q.1, θ)) = ∫ θ in (-q.2)..q.2, h (q.1, θ) := by
        field_simp [h0]
      exact (this.symm.trans (congrArg (q.2 * ·) hch.symm))
  have hH_cd : ContDiff ℝ 3 H := by
    rw [hH_eq]
    have hcomp : ContDiff ℝ 3 (fun p : (Plane × ℝ) × ℝ => h (p.1.1, p.1.2 * p.2)) :=
      hh.comp ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
    exact contDiff_snd.mul (hcomp.parametric_intervalIntegral (a := (-1 : ℝ)) (b := 1))
  have hH_fd (q v : Plane × ℝ) : fderiv ℝ H q v = deriv (fun t : ℝ => H (q + t • v)) 0 := by
    have hd := (hH_cd.contDiffAt (x := q)).differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ => q + t • v) v (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := H) (f := fun t : ℝ => q + t • v)
      (by simpa only [zero_smul, add_zero] using hd.hasFDerivAt) hline
    simpa only [Function.comp_def, zero_smul, add_zero] using hc.deriv.symm
  have hH_dd (q e v : Plane × ℝ) :
      (fderiv ℝ (fderiv ℝ H) q v) e = deriv (fun t : ℝ => fderiv ℝ H (q + t • v) e) 0 := by
    have hd := ((hH_cd.fderiv_right (m := 2) (by decide)).contDiffAt (x := q)).differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ => q + t • v) v (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    have hev : HasFDerivAt (fun x : Plane × ℝ => fderiv ℝ H x e)
        ((fderiv ℝ (fderiv ℝ H) q).flip e) q := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hd.hasFDerivAt.clm_apply (hasFDerivAt_const e q)
    have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun x => fderiv ℝ H x e) (f := fun t : ℝ => q + t • v)
      (by simpa only [zero_smul, add_zero] using hev) hline
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, zero_smul, add_zero] using hc.deriv.symm
  have hf1 (p : Plane) (Θ : ℝ) (w : Plane) :
      fderiv ℝ H (p, Θ) (w, 0) = ∫ θ in (-Θ)..Θ, fderiv ℝ h (p, θ) (w, 0) := by
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun p' θ => h (p', θ)) (a := -Θ) (b := Θ)
      (u := Metric.ball p 1) (Metric.ball_mem_nhds p zero_lt_one)
      (hh.contDiffOn.of_le (by decide))
    have hd_p : HasFDerivAt (fun p' : Plane => H (p', Θ))
        (∫ θ in (-Θ)..Θ, fderiv ℝ (fun p' : Plane => h (p', θ)) p) p := by
      exact hfd_int
    have hcomp : HasDerivAt (fun t : ℝ => H (p + t • w, Θ))
        ((∫ θ in (-Θ)..Θ, fderiv ℝ (fun p' : Plane => h (p', θ)) p) w) (0 : ℝ) := by
      have hline : HasDerivAt (fun t : ℝ => p + t • w) w (0 : ℝ) := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (l := fun p' : Plane => H (p', Θ)) (f := fun t : ℝ => p + t • w)
        (by simpa only [zero_smul, add_zero] using hd_p) hline
    have h1 := hH_fd (p, Θ) (w, 0)
    have hline_eq : (fun t : ℝ => H ((p, Θ) + t • (w, (0 : ℝ)))) = fun t => H (p + t • w, Θ) := by
      funext t; congr 1; ext <;> simp
    rw [h1, hline_eq, hcomp.deriv]
    have hcont_fd : Continuous (fun θ : ℝ => fderiv ℝ (fun p' : Plane => h (p', θ)) p) := by
      have heq_f : (fun θ : ℝ => fderiv ℝ (fun p' : Plane => h (p', θ)) p) =
          fun θ : ℝ => (fderiv ℝ h (p, θ)).comp (ContinuousLinearMap.inl ℝ Plane ℝ) := by
        funext θ
        have hhd := (hh.contDiffAt (x := (p, θ))).differentiableAt (by decide)
        exact (hhd.hasFDerivAt.comp p (hasFDerivAt_id p |>.prodMk (hasFDerivAt_const θ p))).fderiv
      rw [heq_f]
      have hfd_c : Continuous (fun θ : ℝ => fderiv ℝ h (p, θ)) :=
        ((hh.fderiv_right (m := 2) (by decide)).continuous).comp (continuous_const.prodMk continuous_id)
      exact (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ Plane ℝ) |>.continuous.comp hfd_c
    change (ContinuousLinearMap.apply ℝ ℝ w) (∫ θ in (-Θ)..Θ, fderiv ℝ (fun p' : Plane => h (p', θ)) p) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm (hcont_fd.intervalIntegrable (-Θ) Θ)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hhd : HasFDerivAt h (fderiv ℝ h (p, θ)) (p, θ) :=
      ((hh.contDiffAt (x := (p, θ))).differentiableAt (by decide)).hasFDerivAt
    have hin : HasFDerivAt (fun p' : Plane => (p', θ)) (ContinuousLinearMap.inl ℝ Plane ℝ) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const θ p)
    have hf_in := (hhd.comp p hin).fderiv
    change fderiv ℝ (h ∘ fun p' : Plane => (p', θ)) p w = _
    rw [hf_in]; rfl
  have hf2 (p : Plane) (Θ : ℝ) (w₁ w₂ : Plane) :
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (w₁, 0)) (w₂, 0) =
        ∫ θ in (-Θ)..Θ, (fderiv ℝ (fderiv ℝ h) (p, θ) (w₁, 0)) (w₂, 0) := by
    rw [hH_dd (p, Θ) (w₂, 0) (w₁, 0)]
    have hfun : (fun t : ℝ => fderiv ℝ H ((p, Θ) + t • (w₁, (0 : ℝ))) (w₂, 0)) =
        fun t : ℝ => ∫ θ in (-Θ)..Θ, fderiv ℝ h (p + t • w₁, θ) (w₂, 0) := by
      funext t; simpa only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero] using hf1 (p + t • w₁) Θ w₂
    rw [hfun]
    let g2 : Plane → ℝ → ℝ := fun p' θ => fderiv ℝ h (p', θ) (w₂, 0)
    have hg2_cd : ContDiff ℝ 2 (fun x : Plane × ℝ => g2 x.1 x.2) :=
      (hh.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := g2) (a := -Θ) (b := Θ)
      (u := Metric.ball p 1) (Metric.ball_mem_nhds p zero_lt_one)
      (hg2_cd.contDiffOn.of_le (by decide))
    have hline : HasDerivAt (fun t : ℝ => p + t • w₁) w₁ (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w₁).const_add p
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun p' : Plane => ∫ θ in (-Θ)..Θ, g2 p' θ) (f := fun t : ℝ => p + t • w₁)
      (by simpa only [zero_smul, add_zero] using hfd_int) hline
    change deriv ((fun p' : Plane => ∫ θ in (-Θ)..Θ, g2 p' θ) ∘ fun t : ℝ => p + t • w₁) 0 = _
    rw [hcomp.deriv]
    have hcont_fd : Continuous (fun θ : ℝ => fderiv ℝ (fun p' : Plane => g2 p' θ) p) := by
      have heq_f : (fun θ : ℝ => fderiv ℝ (fun p' : Plane => g2 p' θ) p) =
          fun θ : ℝ => (fderiv ℝ (fun x : Plane × ℝ => g2 x.1 x.2) (p, θ)).comp
            (ContinuousLinearMap.inl ℝ Plane ℝ) := by
        funext θ
        have hhd : HasFDerivAt (fun x : Plane × ℝ => g2 x.1 x.2)
            (fderiv ℝ (fun x : Plane × ℝ => g2 x.1 x.2) (p, θ)) (p, θ) :=
          ((hg2_cd.contDiffAt (x := (p, θ))).differentiableAt (by decide)).hasFDerivAt
        have hin : HasFDerivAt (fun p' : Plane => (p', θ)) (ContinuousLinearMap.inl ℝ Plane ℝ) p :=
          (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const θ p)
        exact (hhd.comp p hin).fderiv
      rw [heq_f]
      have hfd_c : Continuous (fun θ : ℝ => fderiv ℝ (fun x : Plane × ℝ => g2 x.1 x.2) (p, θ)) :=
        ((hg2_cd.fderiv_right (m := 1) (by decide)).continuous).comp (continuous_const.prodMk continuous_id)
      exact (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ Plane ℝ) |>.continuous.comp hfd_c
    change (ContinuousLinearMap.apply ℝ ℝ w₁) (∫ θ in (-Θ)..Θ, fderiv ℝ (fun p' : Plane => g2 p' θ) p) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ w₁).intervalIntegral_comp_comm (hcont_fd.intervalIntegrable (-Θ) Θ)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hhd : HasFDerivAt (fun x : Plane × ℝ => g2 x.1 x.2)
        (fderiv ℝ (fun x : Plane × ℝ => g2 x.1 x.2) (p, θ)) (p, θ) :=
      ((hg2_cd.contDiffAt (x := (p, θ))).differentiableAt (by decide)).hasFDerivAt
    have hin : HasFDerivAt (fun p' : Plane => (p', θ)) (ContinuousLinearMap.inl ℝ Plane ℝ) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const θ p)
    have hf_in := (hhd.comp p hin).fderiv
    change fderiv ℝ ((fun x : Plane × ℝ => g2 x.1 x.2) ∘ fun p' : Plane => (p', θ)) p w₁ = _
    rw [hf_in]
    change fderiv ℝ (fun x : Plane × ℝ => fderiv ℝ h x (w₂, 0)) (p, θ) (w₁, 0) = _
    have hdh := ((hh.fderiv_right (m := 2) (by decide)).contDiffAt (x := (p, θ))).differentiableAt (by decide)
    have hclm : HasFDerivAt (fun x : Plane × ℝ => fderiv ℝ h x (w₂, (0 : ℝ)))
        ((fderiv ℝ (fderiv ℝ h) (p, θ)).flip (w₂, (0 : ℝ))) (p, θ) := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hdh.hasFDerivAt.clm_apply (hasFDerivAt_const (w₂, (0 : ℝ)) (p, θ))
    rw [hclm.fderiv]; rfl
  have hf3 (p : Plane) (Θ : ℝ) : fderiv ℝ H (p, Θ) (0, 1) = h (p, Θ) + h (p, -Θ) := by
    rw [hH_fd (p, Θ) (0, 1)]
    have hline_eq : (fun t : ℝ => H ((p, Θ) + t • ((0 : Plane), (1 : ℝ)))) =
        fun t : ℝ => (∫ θ in (0 : ℝ)..(Θ + t), h (p, θ)) - ∫ θ in (0 : ℝ)..(-(Θ + t)), h (p, θ) := by
      funext t
      have hc : Continuous (fun θ : ℝ => h (p, θ)) := hh.continuous.comp (continuous_const.prodMk continuous_id)
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable 0 (-(Θ + t))) (hc.intervalIntegrable (-(Θ + t)) (Θ + t))
      dsimp only [H]
      have harg : (p, Θ) + t • ((0 : Plane), (1 : ℝ)) = (p, Θ + t) := by ext <;> simp
      rw [harg]; linarith only [ha]
    rw [hline_eq]
    have hc : Continuous (fun θ : ℝ => h (p, θ)) := hh.continuous.comp (continuous_const.prodMk continuous_id)
    have hftc (x : ℝ) : HasDerivAt (fun y : ℝ => ∫ θ in (0 : ℝ)..y, h (p, θ)) (h (p, x)) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
    have hp : HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..(Θ + t), h (p, θ)) (h (p, Θ)) (0 : ℝ) := by
      simpa only [Function.comp_def, add_zero, mul_one] using
        (hftc (Θ + 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add Θ)
    have hm : HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..(-(Θ + t)), h (p, θ)) (-h (p, -Θ)) (0 : ℝ) := by
      simpa only [Function.comp_def, Pi.neg_apply, add_zero, mul_neg, mul_one] using
        (hftc (-(Θ + 0))).comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).const_add Θ).neg)
    rw [(hp.fun_sub hm).deriv]; ring
  have hsym (q : Plane × ℝ) : IsSymmSndFDerivAt ℝ H q :=
    (hH_cd.contDiffAt (x := q)).isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
  have hf4 (p : Plane) (Θ : ℝ) (w : Plane) :
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (w, 0)) (0, 1) =
        fderiv ℝ h (p, Θ) (w, 0) + fderiv ℝ h (p, -Θ) (w, 0) := by
    rw [hH_dd (p, Θ) (0, 1) (w, 0)]
    have hfun : (fun t : ℝ => fderiv ℝ H ((p, Θ) + t • (w, (0 : ℝ))) (0, 1)) =
        fun t : ℝ => h (p + t • w, Θ) + h (p + t • w, -Θ) := by
      funext t
      have harg : (p, Θ) + t • (w, (0 : ℝ)) = (p + t • w, Θ) := by ext <;> simp
      rw [harg, hf3]
    rw [hfun]
    have hd_θ (θ : ℝ) : HasDerivAt (fun t : ℝ => h (p + t • w, θ)) (fderiv ℝ h (p, θ) (w, 0)) (0 : ℝ) := by
      have hd := (hh.contDiffAt (x := (p, θ))).differentiableAt (by decide)
      have hline : HasDerivAt (fun t : ℝ => (p + t • w, θ)) (w, (0 : ℝ)) (0 : ℝ) := by
        simpa only [one_smul] using
          (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p).prodMk (hasDerivAt_const (0 : ℝ) θ)
      have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (l := h) (f := fun t : ℝ => (p + t • w, θ))
        (by simpa only [zero_smul, add_zero] using hd.hasFDerivAt) hline
      simpa only [Function.comp_def, zero_smul, add_zero] using hc
    exact ((hd_θ Θ).fun_add (hd_θ (-Θ))).deriv
  have hf5 (p : Plane) (Θ : ℝ) :
      (fderiv ℝ (fderiv ℝ H) (p, Θ) (0, 1)) (0, 1) =
        deriv (fun θ => h (p, θ)) Θ - deriv (fun θ => h (p, θ)) (-Θ) := by
    rw [hH_dd (p, Θ) (0, 1) (0, 1)]
    have hfun : (fun t : ℝ => fderiv ℝ H ((p, Θ) + t • ((0 : Plane), (1 : ℝ))) (0, 1)) =
        fun t : ℝ => h (p, Θ + t) + h (p, -(Θ + t)) := by
      funext t
      have harg : (p, Θ) + t • ((0 : Plane), (1 : ℝ)) = (p, Θ + t) := by ext <;> simp
      rw [harg, hf3]
    rw [hfun]
    have hd_θ (σ : ℝ) : HasDerivAt (fun t : ℝ => h (p, σ * (Θ + t)))
        (σ * deriv (fun θ => h (p, θ)) (σ * Θ)) (0 : ℝ) := by
      have hd : DifferentiableAt ℝ (fun θ : ℝ => h (p, θ)) (σ * Θ) :=
        ((hh.contDiffAt (x := (p, σ * Θ))).comp (σ * Θ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      have hin : HasDerivAt (fun t : ℝ => σ * (Θ + t)) σ (0 : ℝ) := by
        simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add Θ).const_mul σ
      have hc := (show HasDerivAt (fun θ : ℝ => h (p, θ))
        (deriv (fun θ : ℝ => h (p, θ)) (σ * Θ)) (σ * (Θ + 0)) by
        simpa only [add_zero] using hd.hasDerivAt).comp (0 : ℝ) hin
      simpa only [Function.comp_def, mul_comm σ] using hc
    have hp := hd_θ 1; have hm := hd_θ (-1); simp only [one_mul, neg_mul] at hp hm
    rw [(hp.fun_add hm).deriv]; ring
  exact ⟨hH_cd, hf1, hf2, hf3, hf4, hf5⟩

private theorem symmInt_logOp_bound {h : Plane × ℝ → ℝ} (hh : ContDiff ℝ 3 h)
    {delta s₀ C_h : ℝ} {N_h : ℕ}
    (hs1 : 1 ≤ s₀) (hd_pos : 0 < delta) (hr_le : delta * √s₀ ≤ 1) (hCh : 0 ≤ C_h)
    (h_pt : ∀ θ : ℝ, |h ((delta * √s₀, tau s₀), θ)| ≤ C_h * (1 + |θ|) ^ N_h * Real.exp (-(|θ| / 8)))
    (h_p1 : ∀ w : Plane, (w = (1, 0) ∨ w = (0, 1)) → ∀ θ : ℝ,
      |fderiv ℝ h ((delta * √s₀, tau s₀), θ) (w, 0)| ≤ C_h * (1 + |θ|) ^ N_h * Real.exp (-(|θ| / 8)))
    (h_p2 : ∀ w₁ w₂ : Plane, (w₁ = (1, 0) ∨ w₁ = (0, 1)) → (w₂ = (1, 0) ∨ w₂ = (0, 1)) → ∀ θ : ℝ,
      |(fderiv ℝ (fderiv ℝ h) ((delta * √s₀, tau s₀), θ) (w₁, 0)) (w₂, 0)| ≤
        C_h * (1 + |θ|) ^ N_h * Real.exp (-(|θ| / 8)))
    (h_θ1 : ∀ θ : ℝ,
      |deriv (fun t => h ((delta * √s₀, tau s₀), t)) θ| ≤ C_h * (1 + |θ|) ^ N_h * Real.exp (-(|θ| / 8)))
    {k : ℕ} (hk : k ≤ 2) :
    let K_int : ℝ := Real.exp (1 / 16) * ((N_h.factorial : ℝ) / (1 / 16 : ℝ) ^ N_h) * 16
    let K_pt : ℝ := Real.exp (1 / 16) * (((N_h + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (N_h + 2))
    |logOp^[k] (fun s' => ∫ θ in (-(depthPower s' / 2))..(depthPower s' / 2),
      h ((delta * √s', tau s'), θ)) s₀| ≤ 50 * (2 * C_h * max K_int K_pt) := by
  intro K_int K_pt
  let B : ℝ := 2 * C_h * max K_int K_pt
  have hB_nn : 0 ≤ B := by
    have hK_nn : 0 ≤ K_int := by dsimp only [K_int]; positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hCh) (hK_nn.trans (le_max_left _ _))
  obtain ⟨hH_cd, hf1, hf2, hf3, hf4, hf5⟩ := symmInt_fderiv_bounds hh
  let p₀ : Plane := (delta * √s₀, tau s₀)
  let Θ₀ : ℝ := depthPower s₀ / 2
  have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
  have hΘ0_nn : 0 ≤ Θ₀ := by dsimp only [Θ₀]; unfold depthPower; positivity
  have hint_bd (f : ℝ → ℝ) (hf_c : Continuous f)
      (hfb : ∀ θ : ℝ, |f θ| ≤ C_h * (1 + |θ|) ^ N_h * Real.exp (-(|θ| / 8))) :
      |∫ θ in (-Θ₀)..Θ₀, f θ| ≤ B := by
    have ⟨hdom_int, hdom_le⟩ := exp_poly_integral_bound N_h (c := 1 / 8) (by norm_num)
    have hdom_le' : (∫ u in Ioi (0 : ℝ), (1 + u) ^ N_h * Real.exp (-((1 / 8 : ℝ) * u))) ≤ K_int := by
      have h1 : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
      have h2 : (2 : ℝ) / (1 / 8) = 16 := by norm_num
      simpa only [h1, h2] using hdom_le
    have hsplit : (∫ θ in (-Θ₀)..Θ₀, f θ) =
        (∫ θ in (0 : ℝ)..Θ₀, f θ) + ∫ θ in (0 : ℝ)..Θ₀, f (-θ) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_c.intervalIntegrable (-Θ₀) 0) (hf_c.intervalIntegrable 0 Θ₀)
      have hc := intervalIntegral.integral_comp_neg f (a := 0) (b := Θ₀)
      simp only [neg_zero] at hc
      linarith only [ha, hc]
    have hside (σ : ℝ) (hσ : |σ| = 1) :
        |∫ θ in (0 : ℝ)..Θ₀, f (σ * θ)| ≤ C_h * K_int := by
      have hle := intervalIntegral.norm_integral_le_integral_norm hΘ0_nn
        (f := fun θ => f (σ * θ)) (μ := volume)
      rw [Real.norm_eq_abs] at hle
      have hmono : (∫ θ in (0 : ℝ)..Θ₀, ‖f (σ * θ)‖) ≤
          ∫ θ in (0 : ℝ)..Θ₀, C_h * ((1 + θ) ^ N_h * Real.exp (-((1 / 8 : ℝ) * θ))) := by
        refine intervalIntegral.integral_mono_on hΘ0_nn
          ((hf_c.comp (continuous_const.mul continuous_id)).norm.intervalIntegrable 0 Θ₀)
          (((by fun_prop : Continuous fun θ : ℝ => C_h * ((1 + θ) ^ N_h * Real.exp (-((1 / 8 : ℝ) * θ))))).intervalIntegrable 0 Θ₀)
          fun θ hθ => ?_
        rw [Real.norm_eq_abs]
        have h := hfb (σ * θ)
        rw [abs_mul, hσ, one_mul, abs_of_nonneg hθ.1] at h
        exact h.trans_eq (by rw [show θ / 8 = (1 / 8 : ℝ) * θ by ring]; ring)
      have hIoi : (∫ θ in (0 : ℝ)..Θ₀, (1 + θ) ^ N_h * Real.exp (-((1 / 8 : ℝ) * θ))) ≤
          ∫ u in Ioi (0 : ℝ), (1 + u) ^ N_h * Real.exp (-((1 / 8 : ℝ) * u)) := by
        rw [intervalIntegral.integral_of_le hΘ0_nn]
        exact setIntegral_mono_set hdom_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by have := le_of_lt hu; positivity)
          (Eventually.of_forall fun u hu => hu.1)
      rw [intervalIntegral.integral_const_mul] at hmono
      calc |∫ θ in (0 : ℝ)..Θ₀, f (σ * θ)|
          ≤ C_h * ∫ θ in (0 : ℝ)..Θ₀, (1 + θ) ^ N_h * Real.exp (-((1 / 8 : ℝ) * θ)) := hle.trans hmono
        _ ≤ C_h * K_int := mul_le_mul_of_nonneg_left (hIoi.trans hdom_le') hCh
    rw [hsplit]
    have h1 := hside 1 (by norm_num)
    have h2 := hside (-1) (by norm_num)
    simp only [one_mul, neg_mul] at h1 h2
    calc |(∫ θ in (0 : ℝ)..Θ₀, f θ) + ∫ θ in (0 : ℝ)..Θ₀, f (-θ)|
        ≤ 2 * C_h * K_int := (abs_add_le _ _).trans (by linarith only [h1, h2])
      _ ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hpt_bd (m : ℕ) (hm : m ≤ 2) (a b : ℝ)
      (ha : |a| ≤ C_h * (1 + Θ₀) ^ N_h * Real.exp (-(Θ₀ / 8)))
      (hb : |b| ≤ C_h * (1 + Θ₀) ^ N_h * Real.exp (-(Θ₀ / 8))) :
      (1 + Θ₀) ^ m * |a + b| ≤ B := by
    have htri : |a + b| ≤ 2 * C_h * (1 + Θ₀) ^ N_h * Real.exp (-(Θ₀ / 8)) :=
      (abs_add_le _ _).trans (by linarith only [ha, hb])
    have hpow : (1 + Θ₀) ^ m * (1 + Θ₀) ^ N_h ≤ (1 + Θ₀) ^ (N_h + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hΘ0_nn]) (by omega)
    have he := one_add_pow_mul_exp_neg_le (N_h + 2) (c := 1 / 16) (by norm_num) hΘ0_nn
    have hexp_le : Real.exp (-(Θ₀ / 8)) ≤ Real.exp (-((1 / 16 : ℝ) * Θ₀)) :=
      Real.exp_le_exp.mpr (by linarith only [hΘ0_nn])
    calc (1 + Θ₀) ^ m * |a + b|
        ≤ 2 * C_h * ((1 + Θ₀) ^ m * (1 + Θ₀) ^ N_h * Real.exp (-(Θ₀ / 8))) := by
          have := mul_le_mul_of_nonneg_left htri (pow_nonneg (show 0 ≤ 1 + Θ₀ by linarith only [hΘ0_nn]) m)
          linarith only [this]
      _ ≤ 2 * C_h * ((1 + Θ₀) ^ (N_h + 2) * Real.exp (-((1 / 16 : ℝ) * Θ₀))) := by
          gcongr
      _ ≤ 2 * C_h * K_pt := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hsym := (hH_cd.contDiffAt (x := (p₀, Θ₀))).isSymmSndFDerivAt
    (by norm_num [minSmoothness_of_isRCLikeNormedField])
  have hcont_h : Continuous (fun θ : ℝ => h (p₀, θ)) :=
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_f1 (w : Plane) : Continuous (fun θ : ℝ => fderiv ℝ h (p₀, θ) (w, 0)) :=
    (((hh.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const).continuous).comp
      (continuous_const.prodMk continuous_id)
  have hcont_f2 (w₁ w₂ : Plane) :
      Continuous (fun θ : ℝ => (fderiv ℝ (fderiv ℝ h) (p₀, θ) (w₁, 0)) (w₂, 0)) :=
    ((((hh.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).clm_apply
      contDiff_const).continuous.comp (continuous_const.prodMk continuous_id)
  exact logOp_comp_exp_coord3 hs1 hd_pos hr_le hB_nn
    ((hH_cd.contDiffAt (x := (p₀, Θ₀))).of_le (by decide))
    (hint_bd (fun θ => h (p₀, θ)) hcont_h h_pt)
    (by rw [hf1]; exact hint_bd _ (hcont_f1 (1, 0)) (h_p1 (1, 0) (Or.inl rfl)))
    (by rw [hf1]; exact hint_bd _ (hcont_f1 (0, 1)) (h_p1 (0, 1) (Or.inr rfl)))
    (by
      rw [show (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) = ((0 : Plane), (1 : ℝ)) from rfl, hf3]
      have h1 := h_pt Θ₀; have h2 := h_pt (-Θ₀)
      simp only [abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
      simpa only [pow_one] using hpt_bd 1 (by omega) _ _ h1 h2)
    (fun w₁ w₂ hw₁ hw₂ => by
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · rw [hf2]; exact hint_bd _ (hcont_f2 (1, 0) (1, 0)) (h_p2 (1, 0) (1, 0) (Or.inl rfl) (Or.inl rfl))
      · rw [hf2]; exact hint_bd _ (hcont_f2 (1, 0) (0, 1)) (h_p2 (1, 0) (0, 1) (Or.inl rfl) (Or.inr rfl))
      · rw [hf2]; exact hint_bd _ (hcont_f2 (0, 1) (1, 0)) (h_p2 (0, 1) (1, 0) (Or.inr rfl) (Or.inl rfl))
      · rw [hf2]; exact hint_bd _ (hcont_f2 (0, 1) (0, 1)) (h_p2 (0, 1) (0, 1) (Or.inr rfl) (Or.inr rfl)))
    (fun w hw => by
      rcases hw with rfl | rfl
      · rw [show (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) = ((0 : Plane), (1 : ℝ)) from rfl, hf4]
        have h1 := h_p1 (1, 0) (Or.inl rfl) Θ₀; have h2 := h_p1 (1, 0) (Or.inl rfl) (-Θ₀)
        simp only [abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
        simpa only [pow_one] using hpt_bd 1 (by omega) _ _ h1 h2
      · rw [show (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) = ((0 : Plane), (1 : ℝ)) from rfl, hf4]
        have h1 := h_p1 (0, 1) (Or.inr rfl) Θ₀; have h2 := h_p1 (0, 1) (Or.inr rfl) (-Θ₀)
        simp only [abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
        simpa only [pow_one] using hpt_bd 1 (by omega) _ _ h1 h2)
    (by
      rw [show (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) = ((0 : Plane), (1 : ℝ)) from rfl, hf5, sub_eq_add_neg]
      have h1 := h_θ1 Θ₀; have h2 := h_θ1 (-Θ₀)
      simp only [abs_neg, abs_of_nonneg hΘ0_nn] at h1 h2
      exact hpt_bd 2 (by omega) _ _ h1 (by rwa [abs_neg]))
    hk

end SymmInt

/-! #### Sublemmas 4.2 & 4.3: First-variation cancellation and second-order remainder -/

section FirstAndSecondVar

private theorem fderiv_slice_plane {F : Plane × ℝ → ℝ} (hF : Differentiable ℝ F)
    (q : Plane) (θ : ℝ) (w : Plane) :
    fderiv ℝ (fun p : Plane => F (p, θ)) q w = fderiv ℝ F (q, θ) (w, 0) := by
  have hin : HasFDerivAt (fun p : Plane => (p, θ)) (ContinuousLinearMap.inl ℝ Plane ℝ) q :=
    (hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const θ q)
  have hf := ((hF (q, θ)).hasFDerivAt.comp q hin).fderiv
  change fderiv ℝ (F ∘ fun p : Plane => (p, θ)) q w = _
  rw [hf]; rfl

private theorem fderiv_slice_r {F : Plane × ℝ → ℝ} (hF : Differentiable ℝ F)
    (r y θ : ℝ) :
    deriv (fun x : ℝ => F ((x, y), θ)) r = fderiv ℝ F ((r, y), θ) ((1, 0), 0) := by
  have hin : HasDerivAt (fun x : ℝ => ((x, y), θ)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) r :=
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y)).prodMk (hasDerivAt_const r θ)
  exact ((hF ((r, y), θ)).hasFDerivAt.comp_hasDerivAt r hin).deriv

private theorem hasDerivAt_fderiv_one {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    fderiv ℝ f x 1 = d := by
  rw [h.hasFDerivAt.fderiv]; simp

private theorem logOp_iter_r_tau_abs {delta s₀ : ℝ} (hd : 0 < delta) (hs : 0 < s₀)
    {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun t => delta * √t * tau t) s₀| = delta * √s₀ * tau s₀ := by
  have heq : (fun t => delta * √t * tau t) =ᶠ[𝓝 s₀] fun t => delta * t⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    have hsq : 0 < √t := Real.sqrt_pos_of_pos ht
    unfold tau; field_simp [ht.ne', hsq.ne']
  rw [(logOp_iter_congr heq k).eq_of_nhds]
  have hcd : ContDiffAt ℝ 2 (fun t : ℝ => delta * t⁻¹) s₀ :=
    contDiffAt_const.mul (contDiffAt_id.inv hs.ne')
  rw [logOp_eq_iteratedDeriv_exp hs hcd hk]
  have hcomp : (fun u : ℝ => delta * (Real.exp u)⁻¹) = fun u => delta * Real.exp (-u) := by
    funext u; rw [Real.exp_neg]
  change |iteratedDeriv k (fun u : ℝ => delta * (Real.exp u)⁻¹) (Real.log s₀)| = _
  rw [hcomp]
  have hval : delta * s₀⁻¹ = delta * √s₀ * tau s₀ := by
    have hsq : 0 < √s₀ := Real.sqrt_pos_of_pos hs
    unfold tau; field_simp [hs.ne', hsq.ne']
  rw [← hval]
  have hd1 (u : ℝ) : HasDerivAt (fun x : ℝ => delta * Real.exp (-x)) (-(delta * Real.exp (-u))) u := by
    have h := (((hasDerivAt_neg u).exp).const_mul delta)
    exact h.congr_deriv (by ring)
  match k with
  | 0 => rw [iteratedDeriv_zero, Real.exp_neg, Real.exp_log hs, abs_of_pos (by positivity)]
  | 1 => rw [iteratedDeriv_one, (hd1 _).deriv, abs_neg, Real.exp_neg, Real.exp_log hs, abs_of_pos (by positivity)]
  | 2 =>
    have hd2 : HasDerivAt (fun x : ℝ => -(delta * Real.exp (-x))) (delta * Real.exp (-Real.log s₀)) (Real.log s₀) :=
      ((hd1 (Real.log s₀)).fun_neg).congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun x : ℝ => delta * Real.exp (-x)) =
      fun x => -(delta * Real.exp (-x)) from funext fun x => (hd1 x).deriv,
      hd2.deriv, Real.exp_neg, Real.exp_log hs, abs_of_pos (by positivity)]

private theorem logOp_iter_tau_sq_abs {s₀ : ℝ} (hs : 0 < s₀) {k : ℕ} (hk : k ≤ 2) :
    |logOp^[k] (fun t => (tau t) ^ 2) s₀| ≤ 9 * (tau s₀) ^ 2 := by
  have heq : (fun t => (tau t) ^ 2) =ᶠ[𝓝 s₀] fun t => (t⁻¹) ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    have hsq : 0 < √t := Real.sqrt_pos_of_pos ht
    unfold tau
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ht.le, inv_pow]; ring
  rw [(logOp_iter_congr heq k).eq_of_nhds]
  have hcd : ContDiffAt ℝ 2 (fun t : ℝ => (t⁻¹) ^ 3) s₀ :=
    (contDiffAt_id.inv hs.ne').pow 3
  rw [logOp_eq_iteratedDeriv_exp hs hcd hk]
  have hcomp : (fun u : ℝ => ((Real.exp u)⁻¹) ^ 3) = fun u => Real.exp (-(3 * u)) := by
    funext u; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  change |iteratedDeriv k (fun u : ℝ => ((Real.exp u)⁻¹) ^ 3) (Real.log s₀)| ≤ _
  rw [hcomp]
  have hval : Real.exp (-(3 * Real.log s₀)) = (tau s₀) ^ 2 := by
    rw [show -(3 * Real.log s₀) = -((3 : ℕ) * Real.log s₀) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs]
    unfold tau
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs.le]; ring
  have hτ_pos : 0 < tau s₀ := by unfold tau; positivity
  have hd1 (u : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-(3 * x))) (-3 * Real.exp (-(3 * u))) u := by
    have hlin : HasDerivAt (fun x : ℝ => -(3 * x)) (-3) u :=
      (((hasDerivAt_id' u).const_mul (3 : ℝ)).fun_neg).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  match k with
  | 0 => rw [iteratedDeriv_zero, hval, abs_of_pos (sq_pos_of_pos hτ_pos)]; linarith [sq_nonneg (tau s₀)]
  | 1 => rw [iteratedDeriv_one, (hd1 _).deriv, hval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (sq_pos_of_pos hτ_pos)]; linarith [sq_nonneg (tau s₀)]
  | 2 =>
    have hd2 : HasDerivAt (fun x : ℝ => -3 * Real.exp (-(3 * x))) (9 * Real.exp (-(3 * Real.log s₀))) (Real.log s₀) := by
      have h := (hd1 (Real.log s₀)).const_mul (-3)
      exact h.congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun x : ℝ => Real.exp (-(3 * x))) =
      fun x => -3 * Real.exp (-(3 * x)) from funext fun x => (hd1 x).deriv,
      hd2.deriv, hval, abs_of_pos (by positivity)]

private theorem dirDeriv_plane_eq_fderiv_two {F : Plane × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (w₁ w₂ : Plane) (q : Plane) (θ : ℝ) :
    dirDeriv [w₁, w₂] (fun p => F (p, θ)) q =
      (fderiv ℝ (fderiv ℝ F) (q, θ) (w₁, 0)) (w₂, 0) := by
  have h1 (p : Plane) : dirDeriv [w₂] (fun x => F (x, θ)) p = fderiv ℝ F (p, θ) (w₂, 0) :=
    fderiv_slice_plane (hF.differentiable (by decide)) p θ w₂
  change fderiv ℝ (fun p => dirDeriv [w₂] (fun x => F (x, θ)) p) q w₁ = _
  simp_rw [h1]
  have hG_diff : Differentiable ℝ (fun xy : Plane × ℝ => fderiv ℝ F xy (w₂, (0 : ℝ))) :=
    ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable one_ne_zero
  rw [fderiv_slice_plane hG_diff q θ w₁]
  have hdh : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (q, θ)) (q, θ) :=
    (((hF.fderiv_right (m := 1) (by decide)).contDiffAt (x := (q, θ))).differentiableAt one_ne_zero).hasFDerivAt
  have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ F xy (w₂, (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ F) (q, θ)).flip (w₂, (0 : ℝ))) (q, θ) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hdh.clm_apply (hasFDerivAt_const (w₂, (0 : ℝ)) (q, θ))
  rw [hclm.fderiv]; rfl

private theorem taylor_two_integral_rem {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    g 1 - g 0 - deriv g 0 = ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv g) u := by
  let F : ℝ → ℝ := fun u => g u + (1 - u) * deriv g u
  have hd_g (u : ℝ) : HasDerivAt g (deriv g u) u :=
    ((hg.contDiffAt (x := u)).differentiableAt (by decide)).hasDerivAt
  have hd_g1 (u : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    (((contDiff_deriv_nat (n := 1) hg).contDiffAt (x := u)).differentiableAt one_ne_zero).hasDerivAt
  have hd_F (u : ℝ) : HasDerivAt F ((1 - u) * deriv (deriv g) u) u := by
    have h := (hd_g u).fun_add ((((hasDerivAt_id' u).const_sub 1)).fun_mul (hd_g1 u))
    exact h.congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ => (1 - u) * deriv (deriv g) u) :=
    (continuous_const.sub continuous_id).mul (contDiff_deriv_nat (n := 0) (contDiff_deriv_nat (n := 1) hg)).continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd_F u) (hcont.intervalIntegrable 0 1)
  rw [hftc]; dsimp only [F]; ring

private theorem I_fn_symm_zero {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ_even : ∀ Y w a, Φ ((0, -Y), (w, a)) = Φ ((0, Y), (w, a)))
    (a τ' θ : ℝ) :
    sb.I_fn Φ a (0, -τ') (-θ) = sb.I_fn Φ a (0, τ') θ := by
  unfold ScaledBox.I_fn
  rw [sb.Y_ind_symm_zero shape control a τ' θ, sb.K_ind_symm_zero shape control a τ' θ,
    show (-τ') * (-θ) = τ' * θ by ring, hΦ_even]

private theorem I_fn_deriv_tau_zero_odd {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : ContDiff ℝ 6 Φ)
    (hΦ_even : ∀ Y w a, Φ ((0, -Y), (w, a)) = Φ ((0, Y), (w, a)))
    (a θ : ℝ) :
    deriv (fun τ' => sb.I_fn Φ a (0, τ') (-θ)) 0 = -deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0 := by
  have heq : (fun τ' => sb.I_fn Φ a (0, τ') (-θ)) = fun τ' => sb.I_fn Φ a (0, -τ') θ := by
    funext τ'
    simpa only [neg_neg] using I_fn_symm_zero sb shape control hΦ_even a (-τ') θ
  rw [heq]
  have hd : DifferentiableAt ℝ (fun τ' => sb.I_fn Φ a (0, τ') θ) 0 :=
    ((sb.I_fn_smooth shape control hΦ a (0, 0) θ).comp (0 : ℝ)
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by decide)
  have hc : HasDerivAt (fun τ' : ℝ => sb.I_fn Φ a (0, -τ') θ)
      (-deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0) (0 : ℝ) := by
    have h := (show HasDerivAt (fun τ' : ℝ => sb.I_fn Φ a (0, τ') θ)
      (deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0) (-(0 : ℝ)) by
      simpa only [neg_zero] using hd.hasDerivAt).comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  exact hc.deriv

private theorem first_var_logOp_bound {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ)
    (hΦ_even : ∀ Y w a, Φ ((0, -Y), (w, a)) = Φ ((0, Y), (w, a))) :
    ∃ C_1 ≥ 1, ∀ delta a s' : ℝ,
      0 < delta → |a| ≤ sb.a_0 → 4 < s' → delta * √s' < min sb.r_0 1 →
      ContDiffAt ℝ 2 (fun t => tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
        deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) s' ∧
      ∀ k ≤ 2,
        |logOp^[k] (fun t => tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
          deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) s'| ≤
          C_1 * (delta * √s' * tau s') := by
  obtain ⟨C_I, hCI, N_I, hI_bd⟩ := sb.I_fn_deriv_bounds shape control hΦ
  let K_int : ℝ := Real.exp (1 / 16) * ((N_I.factorial : ℝ) / (1 / 16 : ℝ) ^ N_I) * 16
  let K_pt : ℝ := Real.exp (1 / 16) * (((N_I + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (N_I + 2))
  let B_1 : ℝ := 2 * C_I * max K_int K_pt
  let C_1 : ℝ := max (200 * B_1) 1
  refine ⟨C_1, le_max_right _ _, fun delta a s' hd ha hs4 hr_lt => ?_⟩
  have hs0 : 0 < s' := by linarith only [hs4]
  have hs1 : 1 ≤ s' := by linarith only [hs4]
  have hr_r0 : delta * √s' < sb.r_0 := hr_lt.trans_le (min_le_left _ _)
  have hr_1 : delta * √s' ≤ 1 := (hr_lt.trans_le (min_le_right _ _)).le
  let F : Plane × ℝ → ℝ := fun qθ => sb.I_fn Φ a qθ.1 qθ.2
  have hF_cd : ContDiff ℝ 6 F :=
    contDiff_iff_contDiffAt.mpr fun qθ => sb.I_fn_smooth shape control hΦ.1 a qθ.1 qθ.2
  let D12 : Plane × ℝ → ℝ := fun qθ => (fderiv ℝ (fderiv ℝ F) qθ ((1, 0), 0)) ((0, 1), 0)
  have hD12_cd : ContDiff ℝ 4 D12 :=
    (((hF_cd.fderiv_right (m := 5) (by decide)).fderiv_right (m := 4) (by decide)).clm_apply
      contDiff_const).clm_apply contDiff_const
  have hD12_eq (q : Plane) (θ : ℝ) :
      D12 (q, θ) = dirDeriv [(1, 0), (0, 1)] (fun p => sb.I_fn Φ a p θ) q :=
    (dirDeriv_plane_eq_fderiv_two (hF_cd.of_le (by decide)) (1, 0) (0, 1) q θ).symm
  let h : Plane × ℝ → ℝ := fun qθ => ∫ u in (0 : ℝ)..1, D12 ((u * qθ.1.1, 0), qθ.2)
  have hh_cd : ContDiff ℝ 4 h := by
    have harg : ContDiff ℝ 4 (fun x : (Plane × ℝ) × ℝ => ((x.2 * x.1.1.1, (0 : ℝ)), x.1.2)) :=
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk contDiff_const).prodMk
        (contDiff_snd.comp contDiff_fst)
    exact (hD12_cd.comp harg).parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)
  have hfactor (r Θ : ℝ) :
      (∫ θ in (-Θ)..Θ, deriv (fun τ' => sb.I_fn Φ a (r, τ') θ) 0) =
        r * ∫ θ in (-Θ)..Θ, h ((r, tau s'), θ) := by
    have hpt (θ : ℝ) : deriv (fun τ' => sb.I_fn Φ a (r, τ') θ) 0 =
        deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0 + r * h ((r, tau s'), θ) := by
      let f : ℝ → ℝ := fun x => deriv (fun τ' => sb.I_fn Φ a (x, τ') θ) 0
      have hf_eq (x : ℝ) : f x = fderiv ℝ F ((x, 0), θ) ((0, 1), 0) := by
        have hhd := (hF_cd.contDiffAt (x := ((x, 0), θ))).differentiableAt (by decide)
        have hin : HasDerivAt (fun τ' : ℝ => ((x, τ'), θ)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) (0 : ℝ) :=
          ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) θ)
        exact (hhd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hin).deriv
      have hf_cd : ContDiff ℝ 4 f := by
        rw [show f = fun x => fderiv ℝ F ((x, 0), θ) ((0, 1), 0) from funext hf_eq]
        exact (((hF_cd.fderiv_right (m := 5) (by decide)).clm_apply contDiff_const).comp
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).of_le (by decide)
      have hf_d (x : ℝ) : deriv f x = D12 ((x, 0), θ) := by
        rw [show f = fun y => fderiv ℝ F ((y, 0), θ) ((0, 1), 0) from funext hf_eq]
        have hdh := ((hF_cd.fderiv_right (m := 5) (by decide)).contDiffAt (x := ((x, 0), θ))).differentiableAt (by decide)
        have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ F xy ((0, 1), (0 : ℝ)))
            ((fderiv ℝ (fderiv ℝ F) ((x, 0), θ)).flip ((0, 1), (0 : ℝ))) ((x, 0), θ) := by
          simpa only [ContinuousLinearMap.comp_zero, zero_add] using
            hdh.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1), (0 : ℝ)) ((x, 0), θ))
        have hin : HasDerivAt (fun y : ℝ => ((y, (0 : ℝ)), θ)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) x :=
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ))).prodMk (hasDerivAt_const x θ)
        exact (hclm.comp_hasDerivAt x hin).deriv
      have hdu (u : ℝ) : HasDerivAt (fun t : ℝ => f (t * r)) (r * D12 ((u * r, 0), θ)) u := by
        have h1 := ((hf_cd.contDiffAt (x := u * r)).differentiableAt (by decide)).hasDerivAt.comp u
          ((hasDerivAt_id' u).mul_const r)
        exact h1.congr_deriv (by rw [hf_d]; ring)
      have hcu : Continuous (fun u : ℝ => r * D12 ((u * r, 0), θ)) :=
        continuous_const.mul (hD12_cd.continuous.comp
          (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hdu u) (hcu.intervalIntegrable 0 1)
      rw [one_mul, zero_mul, intervalIntegral.integral_const_mul] at hftc
      dsimp only [f, h] at hftc ⊢
      linarith only [hftc]
    have hc_f (x : ℝ) : Continuous (fun θ : ℝ => deriv (fun τ' => sb.I_fn Φ a (x, τ') θ) 0) := by
      have heq : (fun θ : ℝ => deriv (fun τ' => sb.I_fn Φ a (x, τ') θ) 0) =
          fun θ : ℝ => fderiv ℝ F ((x, 0), θ) ((0, 1), 0) := by
        funext θ
        have hhd := (hF_cd.contDiffAt (x := ((x, 0), θ))).differentiableAt (by decide)
        exact (hhd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) θ))).deriv
      rw [heq]
      exact (((hF_cd.fderiv_right (m := 5) (by decide)).clm_apply contDiff_const).continuous).comp
        (continuous_const.prodMk continuous_id)
    have hzero : (∫ θ in (-Θ)..Θ, deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0) = 0 := by
      have hodd := intervalIntegral.integral_comp_neg (fun θ => deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0)
        (a := -Θ) (b := Θ)
      rw [neg_neg] at hodd
      have hneg : (∫ θ in (-Θ)..Θ, deriv (fun τ' => sb.I_fn Φ a (0, τ') (-θ)) 0) =
          -(∫ θ in (-Θ)..Θ, deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0) := by
        simp_rw [I_fn_deriv_tau_zero_odd sb shape control hΦ.1 hΦ_even a]
        exact intervalIntegral.integral_neg
      linarith only [hodd, hneg]
    have hch : Continuous (fun θ : ℝ => h ((r, tau s'), θ)) :=
      hh_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hrew : (∫ θ in (-Θ)..Θ, deriv (fun τ' => sb.I_fn Φ a (r, τ') θ) 0) =
        ∫ θ in (-Θ)..Θ, (deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0 + r * h ((r, tau s'), θ)) :=
      intervalIntegral.integral_congr fun θ _ => hpt θ
    rw [hrew, intervalIntegral.integral_add
      (f := fun θ => deriv (fun τ' => sb.I_fn Φ a (0, τ') θ) 0)
      (g := fun θ => r * h ((r, tau s'), θ))
      ((hc_f 0).intervalIntegrable (-Θ) Θ)
      ((continuous_const.mul hch).intervalIntegrable (-Θ) Θ),
      intervalIntegral.integral_const_mul, hzero, zero_add]
  have hQ_eq : (fun t => tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
      deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) =
      fun t => (delta * √t * tau t) * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
        h ((delta * √t, tau t), θ) := by
    funext t
    have h1 := hfactor (delta * √t) (depthPower t / 2)
    have h2 : (fun θ : ℝ => h ((delta * √t, tau s'), θ)) = fun θ => h ((delta * √t, tau t), θ) := rfl
    rw [h1, h2]; ring
  have hH_cd := (symmInt_fderiv_bounds (hh_cd.of_le (by decide))).1
  have hcurve : ContDiffAt ℝ 2 (fun t : ℝ => ((delta * √t, tau t), depthPower t / 2)) s' := by
    have hsq : ContDiffAt ℝ 2 Real.sqrt s' := contDiffAt_id.sqrt hs0.ne'
    have hdp : ContDiffAt ℝ 2 depthPower s' := contDiffAt_id.mul hsq
    have hne : depthPower s' ≠ 0 := by unfold depthPower; positivity
    exact ((contDiffAt_const.mul hsq).prodMk (contDiffAt_const.div hdp hne)).prodMk (hdp.div_const 2)
  have hQ_cd : ContDiffAt ℝ 2 (fun t => ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
      h ((delta * √t, tau t), θ)) s' := (hH_cd.of_le (by decide)).contDiffAt.comp s' hcurve
  have hfac_cd : ContDiffAt ℝ 2 (fun t => delta * √t * tau t) s' := by
    have hsq : ContDiffAt ℝ 2 Real.sqrt s' := contDiffAt_id.sqrt hs0.ne'
    have hdp : ContDiffAt ℝ 2 depthPower s' := contDiffAt_id.mul hsq
    have hne : depthPower s' ≠ 0 := by unfold depthPower; positivity
    exact (contDiffAt_const.mul hsq).mul (contDiffAt_const.div hdp hne)
  refine ⟨by rw [hQ_eq]; exact hfac_cd.mul hQ_cd, fun k hk => ?_⟩
  rw [hQ_eq]
  let p₀ : Plane := (delta * √s', tau s')
  have hu_r (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |u * (delta * √s')| ≤ sb.r_0 := by
    rw [abs_mul, abs_of_nonneg hu.1, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hu.2).trans hr_r0.le
  have hD_bd (j : ℕ) (hj : j ≤ 2) (θ : ℝ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      |dirDeriv (List.replicate j ((1 : ℝ), (0 : ℝ)) ++ [(1, 0), (0, 1)])
        (fun q => sb.I_fn Φ a q θ) (u * (delta * √s'), 0)| ≤
        C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)) := by
    have hb := (hI_bd a (u * (delta * √s'), 0) θ ha (hu_r u hu) (by norm_num)).1
      (List.replicate j ((1 : ℝ), (0 : ℝ)) ++ [(1, 0), (0, 1)]) (by simp; omega)
    have hpn : prodNorm (List.replicate j ((1 : ℝ), (0 : ℝ)) ++ [(1, 0), (0, 1)]) = 1 := by
      unfold prodNorm; simp [Prod.norm_def]
    rwa [hpn, mul_one] at hb
  have hQ_r_d1 (r θ : ℝ) : fderiv ℝ h ((r, tau s'), θ) ((1, 0), 0) =
      ∫ u in (0 : ℝ)..1, u * dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) (u * r, 0) := by
    have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun x u => D12 ((u * x, 0), θ)) (a := (0 : ℝ)) (b := 1)
      (u := Metric.ball r 1) (Metric.ball_mem_nhds r zero_lt_one)
      ((hD12_cd.comp (((contDiff_snd.mul contDiff_fst).prodMk contDiff_const).prodMk contDiff_const)).contDiffOn.of_le (by decide))
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun x : ℝ => ∫ u in (0 : ℝ)..1, D12 ((u * x, 0), θ))
      (f := fun t : ℝ => r + t)
      (by simpa only [add_zero] using hfd_i) ((hasDerivAt_id' (0 : ℝ)).const_add r)
    have heq_d : fderiv ℝ h ((r, tau s'), θ) ((1, 0), 0) =
        (∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => D12 ((u * x, 0), θ)) r) 1 := by
      have h1 := (fderiv_slice_r (hh_cd.differentiable (by decide)) r (tau s') θ).symm
      rw [h1]
      have hc2 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..1, D12 ((u * x, 0), θ))
          ((∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => D12 ((u * x, 0), θ)) r) 1) r := by
        have := HasFDerivAt.comp_hasDerivAt r hfd_i (hasDerivAt_id' r)
        simpa only [Function.comp_def, id_eq] using this
      exact hc2.deriv
    rw [heq_d]
    have hcf_d : Continuous (fun u : ℝ => fderiv ℝ (fun x : ℝ => D12 ((u * x, 0), θ)) r) := by
      have heq_f : (fun u : ℝ => fderiv ℝ (fun x : ℝ => D12 ((u * x, 0), θ)) r) =
          fun u : ℝ => u • ((fderiv ℝ D12 ((u * r, 0), θ)).comp
            ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)) := by
        funext u
        have hhd := (hD12_cd.contDiffAt (x := ((u * r, 0), θ))).differentiableAt (by decide)
        have hin : HasFDerivAt (fun x : ℝ => ((u * x, (0 : ℝ)), θ))
            (u • ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)) r := by
          have hx : HasFDerivAt (fun x : ℝ => u * x) (u • ContinuousLinearMap.id ℝ ℝ) r :=
            (hasFDerivAt_id (𝕜 := ℝ) r).const_mul u
          exact (hx.prodMk (hasFDerivAt_const (0 : ℝ) r)).prodMk (hasFDerivAt_const θ r) |>.congr_fderiv
            (ContinuousLinearMap.ext fun v => by simp)
        change fderiv ℝ (D12 ∘ fun x : ℝ => ((u * x, (0 : ℝ)), θ)) r = _
        rw [(hhd.hasFDerivAt.comp r hin).fderiv]
        exact ContinuousLinearMap.ext fun v => by simp
      rw [heq_f]
      exact continuous_id.smul (((ContinuousLinearMap.compL ℝ ℝ (Plane × ℝ) ℝ).flip
        ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)).continuous.comp
        ((hD12_cd.fderiv_right (m := 3) (by decide)).continuous.comp
          (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const)))
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => D12 ((u * x, 0), θ)) r) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (hcf_d.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hD12_d : Differentiable ℝ D12 := hD12_cd.differentiable (by decide)
    have hcomp_u := (hD12_d ((u * r, 0), θ)).hasFDerivAt.comp_hasDerivAt r
      ((((hasDerivAt_id' r).const_mul u).prodMk (hasDerivAt_const r (0 : ℝ))).prodMk (hasDerivAt_const r θ))
    change fderiv ℝ (D12 ∘ fun x : ℝ => ((u * x, (0 : ℝ)), θ)) r 1 = _
    rw [hasDerivAt_fderiv_one hcomp_u,
      show (((u * 1, (0 : ℝ)), (0 : ℝ)) : Plane × ℝ) = u • (((1, 0), 0) : Plane × ℝ) by ext <;> simp,
      map_smul, smul_eq_mul]
    congr 1
    have hdir_eq : dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) (u * r, 0) =
        fderiv ℝ (fun p : Plane => D12 (p, θ)) (u * r, 0) (1, 0) := by
      change fderiv ℝ (fun p : Plane => dirDeriv [(1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) (u * r, 0) (1, 0) = _
      congr 2; funext p; exact (hD12_eq p θ).symm
    rw [hdir_eq, fderiv_slice_plane hD12_d (u * r, 0) θ (1, 0)]
  have hQ_r_d2 (θ : ℝ) : (fderiv ℝ (fderiv ℝ h) (p₀, θ) ((1, 0), 0)) ((1, 0), 0) =
      ∫ u in (0 : ℝ)..1, u ^ 2 * dirDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ)
        (u * (delta * √s'), 0) := by
    let D3 : Plane × ℝ → ℝ := fun qθ => fderiv ℝ D12 qθ ((1, 0), 0)
    have hD3_cd : ContDiff ℝ 3 D3 :=
      (hD12_cd.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const
    have hD12_d : Differentiable ℝ D12 := hD12_cd.differentiable (by decide)
    have hD3_d : Differentiable ℝ D3 := hD3_cd.differentiable (by decide)
    have hD3_eq (p : Plane) : D3 (p, θ) = dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p := by
      change fderiv ℝ D12 (p, θ) ((1, 0), 0) =
        fderiv ℝ (fun q : Plane => dirDeriv [(1, 0), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) p (1, 0)
      rw [show (fun q : Plane => dirDeriv [(1, 0), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) =
        fun q => D12 (q, θ) from funext fun q => (hD12_eq q θ).symm,
        fderiv_slice_plane hD12_d p θ (1, 0)]
    have hfun (x : ℝ) : fderiv ℝ h ((x, tau s'), θ) ((1, 0), 0) =
        ∫ u in (0 : ℝ)..1, u * D3 ((u * x, 0), θ) := by
      rw [hQ_r_d1]; exact intervalIntegral.integral_congr fun u _ => by rw [hD3_eq]
    have hG_d : Differentiable ℝ (fun xy : Plane × ℝ => fderiv ℝ h xy ((1, 0), (0 : ℝ))) :=
      ((hh_cd.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).differentiable (by decide)
    have hlhs1 : (fderiv ℝ (fderiv ℝ h) (p₀, θ) ((1, 0), 0)) ((1, 0), 0) =
        deriv (fun x : ℝ => fderiv ℝ h ((x, tau s'), θ) ((1, 0), 0)) (delta * √s') := by
      rw [fderiv_slice_r hG_d (delta * √s') (tau s') θ]
      have hdh := ((hh_cd.fderiv_right (m := 3) (by decide)).contDiffAt (x := (p₀, θ))).differentiableAt (by decide)
      have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ h xy ((1, 0), (0 : ℝ)))
          ((fderiv ℝ (fderiv ℝ h) (p₀, θ)).flip ((1, 0), (0 : ℝ))) (p₀, θ) := by
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using
          hdh.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0), (0 : ℝ)) (p₀, θ))
      rw [hclm.fderiv]; rfl
    have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun x u => u * D3 ((u * x, 0), θ)) (a := (0 : ℝ)) (b := 1)
      (u := Metric.ball (delta * √s') 1) (Metric.ball_mem_nhds (delta * √s') zero_lt_one)
      ((contDiff_snd.mul (hD3_cd.comp (((contDiff_snd.mul contDiff_fst).prodMk contDiff_const).prodMk contDiff_const))).contDiffOn.of_le (by decide))
    have hc2 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..1, u * D3 ((u * x, 0), θ))
        ((∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => u * D3 ((u * x, 0), θ)) (delta * √s')) 1) (delta * √s') := by
      have := HasFDerivAt.comp_hasDerivAt (delta * √s') hfd_i (hasDerivAt_id' (delta * √s'))
      simpa only [Function.comp_def, id_eq] using this
    rw [hlhs1, show (fun x : ℝ => fderiv ℝ h ((x, tau s'), θ) ((1, 0), 0)) =
      fun x => ∫ u in (0 : ℝ)..1, u * D3 ((u * x, 0), θ) from funext hfun, hc2.deriv]
    have hcf_d : Continuous (fun u : ℝ => fderiv ℝ (fun x : ℝ => u * D3 ((u * x, 0), θ)) (delta * √s')) := by
      have heq_f : (fun u : ℝ => fderiv ℝ (fun x : ℝ => u * D3 ((u * x, 0), θ)) (delta * √s')) =
          fun u : ℝ => (u ^ 2) • ((fderiv ℝ D3 ((u * (delta * √s'), 0), θ)).comp
            ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)) := by
        funext u
        have hin : HasFDerivAt (fun x : ℝ => ((u * x, (0 : ℝ)), θ))
            (u • ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)) (delta * √s') :=
          ((((hasFDerivAt_id (𝕜 := ℝ) (delta * √s')).const_mul u).prodMk
            (hasFDerivAt_const (0 : ℝ) (delta * √s'))).prodMk
            (hasFDerivAt_const θ (delta * √s'))).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
        change fderiv ℝ (fun y => u * (D3 ∘ fun x : ℝ => ((u * x, (0 : ℝ)), θ)) y) (delta * √s') = _
        rw [(((hD3_d ((u * (delta * √s'), 0), θ)).hasFDerivAt.comp (delta * √s') hin).const_mul u).fderiv]
        exact ContinuousLinearMap.ext fun v => by simp [sq]; ring
      rw [heq_f]
      exact (continuous_id.pow 2).smul (((ContinuousLinearMap.compL ℝ ℝ (Plane × ℝ) ℝ).flip
        ((ContinuousLinearMap.inl ℝ ℝ ℝ).prod 0)).continuous.comp
        ((hD3_cd.fderiv_right (m := 2) (by decide)).continuous.comp
          (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const)))
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun x : ℝ => u * D3 ((u * x, 0), θ)) (delta * √s')) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (hcf_d.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hcomp_u := ((hD3_d ((u * (delta * √s'), 0), θ)).hasFDerivAt.comp_hasDerivAt (delta * √s')
      ((((hasDerivAt_id' (delta * √s')).const_mul u).prodMk (hasDerivAt_const (delta * √s') (0 : ℝ))).prodMk
        (hasDerivAt_const (delta * √s') θ))).const_mul u
    change fderiv ℝ (fun y => u * (D3 ∘ fun x : ℝ => ((u * x, (0 : ℝ)), θ)) y) (delta * √s') 1 = _
    rw [hasDerivAt_fderiv_one hcomp_u,
      show (((u * 1, (0 : ℝ)), (0 : ℝ)) : Plane × ℝ) = u • (((1, 0), 0) : Plane × ℝ) by ext <;> simp,
      map_smul, smul_eq_mul, show u * (u * fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0)) =
        u ^ 2 * fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0) by ring]
    congr 1
    change fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0) =
      fderiv ℝ (fun p : Plane => dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) (u * (delta * √s'), 0) (1, 0)
    rw [show (fun p : Plane => dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) =
      fun p => D3 (p, θ) from funext fun p => (hD3_eq p).symm,
      fderiv_slice_plane hD3_d (u * (delta * √s'), 0) θ (1, 0)]
  have hQ_τ0 (r y θ : ℝ) : fderiv ℝ h ((r, y), θ) ((0, 1), 0) = 0 := by
    have hin : HasDerivAt (fun t : ℝ => ((r, t), θ)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) y :=
      ((hasDerivAt_const y r).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y θ)
    have h1 := ((hh_cd.differentiable (by decide) ((r, y), θ)).hasFDerivAt.comp_hasDerivAt y hin).deriv
    change deriv (fun _ : ℝ => h ((r, y), θ)) y = _ at h1
    rw [deriv_const] at h1; exact h1.symm
  have hsym_bd (j : ℕ) (hj : j ≤ 2) :
      |logOp^[j] (fun t => ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
      h ((delta * √t, tau t), θ)) s'| ≤ 50 * B_1 := by
    refine symmInt_logOp_bound (hh_cd.of_le (by decide)) hs1 hd hr_1 (by positivity : 0 ≤ C_I) ?_ ?_ ?_ ?_ hj
    · intro θ
      have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
        (f := fun u => D12 ((u * (delta * √s'), 0), θ)) (μ := volume)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one
        (((hD12_cd.continuous.comp (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const)).norm).intervalIntegrable 0 1)
        (intervalIntegrable_const (c := C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
      dsimp only [Function.comp_def, Pi.mul_apply, id_eq]
      rw [Real.norm_eq_abs, hD12_eq]; exact hD_bd 0 (by omega) θ u hu
    · intro w hw θ
      rcases hw with rfl | rfl
      · rw [hQ_r_d1]
        have hD12_d : Differentiable ℝ D12 := hD12_cd.differentiable (by decide)
        have hcont_i : Continuous (fun u : ℝ => u * fderiv ℝ D12 ((u * (delta * √s'), 0), θ) ((1, 0), 0)) :=
          continuous_id.mul (((hD12_cd.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).continuous.comp
            (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const))
        have hcon_i : ∀ u, u * dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) (u * (delta * √s'), 0) =
            u * fderiv ℝ D12 ((u * (delta * √s'), 0), θ) ((1, 0), 0) := fun u => by
          congr 1
          change fderiv ℝ (fun p : Plane => dirDeriv [(1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) (u * (delta * √s'), 0) (1, 0) = _
          rw [show (fun p : Plane => dirDeriv [(1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) = fun p => D12 (p, θ) from
            funext fun p => (hD12_eq p θ).symm, fderiv_slice_plane hD12_d (u * (delta * √s'), 0) θ (1, 0)]
        simp_rw [hcon_i]
        have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
          (f := fun u => u * fderiv ℝ D12 ((u * (delta * √s'), 0), θ) ((1, 0), 0)) (μ := volume)
        rw [Real.norm_eq_abs] at hle
        refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one
          (hcont_i.norm.intervalIntegrable 0 1)
          (intervalIntegrable_const (c := C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
        rw [Real.norm_eq_abs, ← hcon_i u, abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hD_bd 1 (by omega) θ u hu)
      · rw [hQ_τ0, abs_zero]; positivity
    · intro w₁ w₂ hw₁ hw₂ θ
      have hG_d : Differentiable ℝ (fun xy : Plane × ℝ => fderiv ℝ h xy ((0, 1), (0 : ℝ))) :=
        ((hh_cd.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).differentiable (by decide)
      have hdh := ((hh_cd.fderiv_right (m := 3) (by decide)).contDiffAt (x := (p₀, θ))).differentiableAt (by decide)
      have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ h xy ((0, 1), (0 : ℝ)))
          ((fderiv ℝ (fderiv ℝ h) (p₀, θ)).flip ((0, 1), (0 : ℝ))) (p₀, θ) := by
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using
          hdh.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1), (0 : ℝ)) (p₀, θ))
      have hzero_12 : (fderiv ℝ (fderiv ℝ h) (p₀, θ) ((1, 0), 0)) ((0, 1), 0) = 0 := by
        have h1 : (fderiv ℝ (fderiv ℝ h) (p₀, θ) ((1, 0), 0)) ((0, 1), 0) =
            deriv (fun x : ℝ => fderiv ℝ h ((x, tau s'), θ) ((0, 1), 0)) (delta * √s') := by
          rw [fderiv_slice_r hG_d (delta * √s') (tau s') θ, hclm.fderiv]; rfl
        rw [h1, show (fun x : ℝ => fderiv ℝ h ((x, tau s'), θ) ((0, 1), 0)) = fun _ => 0 from
          funext fun x => hQ_τ0 x (tau s') θ, deriv_const]
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · rw [hQ_r_d2]
        let D3 : Plane × ℝ → ℝ := fun qθ => fderiv ℝ D12 qθ ((1, 0), 0)
        have hD12_d : Differentiable ℝ D12 := hD12_cd.differentiable (by decide)
        have hD3_cd : ContDiff ℝ 3 D3 := (hD12_cd.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const
        have hD3_d : Differentiable ℝ D3 := hD3_cd.differentiable (by decide)
        have hcon_i : ∀ u, u ^ 2 * dirDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ)
            (u * (delta * √s'), 0) = u ^ 2 * fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0) := fun u => by
          congr 1
          have hD3_eq (p : Plane) : D3 (p, θ) = dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p := by
            change fderiv ℝ D12 (p, θ) ((1, 0), 0) =
              fderiv ℝ (fun q : Plane => dirDeriv [(1, 0), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) p (1, 0)
            rw [show (fun q : Plane => dirDeriv [(1, 0), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) = fun q => D12 (q, θ) from
              funext fun q => (hD12_eq q θ).symm, fderiv_slice_plane hD12_d p θ (1, 0)]
          change fderiv ℝ (fun p : Plane => dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p)
            (u * (delta * √s'), 0) (1, 0) = _
          rw [show (fun p : Plane => dirDeriv [(1, 0), (1, 0), (0, 1)] (fun q => sb.I_fn Φ a q θ) p) =
            fun p => D3 (p, θ) from funext fun p => (hD3_eq p).symm,
            fderiv_slice_plane hD3_d (u * (delta * √s'), 0) θ (1, 0)]
        simp_rw [hcon_i]
        have hcont_i : Continuous (fun u : ℝ => u ^ 2 * fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0)) :=
          (continuous_id.pow 2).mul (((hD3_cd.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const).continuous.comp
            (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const))
        have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
          (f := fun u => u ^ 2 * fderiv ℝ D3 ((u * (delta * √s'), 0), θ) ((1, 0), 0)) (μ := volume)
        rw [Real.norm_eq_abs] at hle
        refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one
          (hcont_i.norm.intervalIntegrable 0 1)
          (intervalIntegrable_const (c := C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
        rw [Real.norm_eq_abs, ← hcon_i u, abs_mul, abs_of_nonneg (sq_nonneg u)]
        have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu2).trans (hD_bd 2 (by omega) θ u hu)
      · rw [hzero_12, abs_zero]; positivity
      · have hsym := (hh_cd.contDiffAt (x := (p₀, θ))).isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
        rw [hsym.eq, hzero_12, abs_zero]; positivity
      · have h0 : (fderiv ℝ (fderiv ℝ h) (p₀, θ) ((0, 1), 0)) ((0, 1), 0) = 0 := by
          have hin : HasDerivAt (fun y : ℝ => ((delta * √s', y), θ)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) (tau s') :=
            ((hasDerivAt_const (tau s') (delta * √s')).prodMk (hasDerivAt_id' (tau s'))).prodMk
              (hasDerivAt_const (tau s') θ)
          have h1 := (hclm.comp_hasDerivAt (tau s') hin).deriv
          have hz : (fun y : ℝ => fderiv ℝ h ((delta * √s', y), θ) ((0, 1), 0)) = fun _ => 0 :=
            funext fun y => hQ_τ0 (delta * √s') y θ
          change deriv (fun y : ℝ => fderiv ℝ h ((delta * √s', y), θ) ((0, 1), 0)) (tau s') = _ at h1
          rw [hz, deriv_const] at h1; exact h1.symm
        rw [h0, abs_zero]; positivity
    · intro θ
      have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (f := fun t u => D12 ((u * (delta * √s'), 0), t)) (a := (0 : ℝ)) (b := 1)
        (u := Metric.ball θ 1) (Metric.ball_mem_nhds θ zero_lt_one)
        ((hD12_cd.comp (((contDiff_snd.mul contDiff_const).prodMk contDiff_const).prodMk contDiff_fst)).contDiffOn.of_le (by decide))
      have hdt_eq : deriv (fun t => h (p₀, t)) θ =
          (∫ u in (0 : ℝ)..1, fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ) 1 := by
        have hc := HasFDerivAt.comp_hasDerivAt θ hfd_i (hasDerivAt_id' θ)
        simpa only [Function.comp_def, id_eq] using hc.deriv
      rw [hdt_eq]
      have hcf_d : Continuous (fun u : ℝ => fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ) := by
        have heq_f : (fun u : ℝ => fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ) =
            fun u : ℝ => (fderiv ℝ D12 ((u * (delta * √s'), 0), θ)).comp (ContinuousLinearMap.inr ℝ Plane ℝ) := by
          funext u
          have hhd := (hD12_cd.contDiffAt (x := ((u * (delta * √s'), 0), θ))).differentiableAt (by decide)
          have hin : HasFDerivAt (fun t : ℝ => ((u * (delta * √s'), (0 : ℝ)), t))
              (ContinuousLinearMap.inr ℝ Plane ℝ) θ :=
            (hasFDerivAt_const ((u * (delta * √s'), (0 : ℝ)) : Plane) θ).prodMk (hasFDerivAt_id (𝕜 := ℝ) θ)
          change fderiv ℝ (D12 ∘ fun t : ℝ => ((u * (delta * √s'), (0 : ℝ)), t)) θ = _
          exact (hhd.hasFDerivAt.comp θ hin).fderiv
        rw [heq_f]
        exact ((ContinuousLinearMap.compL ℝ ℝ (Plane × ℝ) ℝ).flip (ContinuousLinearMap.inr ℝ Plane ℝ)).continuous.comp
          ((hD12_cd.fderiv_right (m := 3) (by decide)).continuous.comp
            (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk continuous_const))
      change |(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ u in (0 : ℝ)..1, fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ)| ≤ _
      rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (hcf_d.intervalIntegrable 0 1)]
      have hcon_u (u : ℝ) : fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ 1 =
          dirDeriv [(1, 0), (0, 1)] (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) (u * (delta * √s'), 0) := by
        have hhd := (hD12_cd.contDiffAt (x := ((u * (delta * √s'), 0), θ))).differentiableAt (by decide)
        have hin : HasDerivAt (fun t : ℝ => ((u * (delta * √s'), (0 : ℝ)), t)) ((0 : Plane), (1 : ℝ)) θ :=
          (hasDerivAt_const θ ((u * (delta * √s'), (0 : ℝ)) : Plane)).prodMk (hasDerivAt_id' θ)
        have hc := hhd.hasFDerivAt.comp_hasDerivAt θ hin
        change fderiv ℝ (D12 ∘ Prod.mk (u * (delta * √s'), (0 : ℝ))) θ 1 = _
        rw [hasDerivAt_fderiv_one hc, ← hc.deriv]
        change deriv (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ = _
        rw [show (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) =
            fun t => dirDeriv [(1, 0), (0, 1)] (fun q => sb.I_fn Φ a q t) (u * (delta * √s'), 0) from
            funext fun t => hD12_eq _ t]
        exact deriv_dirDeriv_swap (hF_cd.of_le (by decide)) [(1, 0), (0, 1)] (by simp)
      have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
        (f := fun u => fderiv ℝ (fun t : ℝ => D12 ((u * (delta * √s'), 0), t)) θ 1) (μ := volume)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcf_d).norm.intervalIntegrable 0 1)
        (intervalIntegrable_const (c := C_I * (1 + |θ|) ^ N_I * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      rw [Real.norm_eq_abs, hcon_u u]
      have hb := (hI_bd a (u * (delta * √s'), 0) θ ha (hu_r u hu) (by norm_num)).2 [(1, 0), (0, 1)] (by simp)
      have hpn : prodNorm [((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 1 := by
        unfold prodNorm; simp [Prod.norm_def]
      rwa [hpn, mul_one] at hb
  have hτ_pos : 0 < tau s' := by unfold tau; positivity
  have hB1_nn : 0 ≤ B_1 := by
    have hK_nn : 0 ≤ K_int := by dsimp only [K_int]; positivity
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity : 0 ≤ C_I)) (hK_nn.trans (le_max_left _ _))
  have hmul := logOp_iter_mul_le2_cd hfac_cd hQ_cd
    (A := delta * √s' * tau s') (B := 50 * B_1)
    (by positivity) (by linarith only [hB1_nn])
    (fun j hj => (logOp_iter_r_tau_abs hd hs0 hj).le)
    (fun j hj => hsym_bd j hj) hk
  calc |logOp^[k] (fun t => (delta * √t * tau t) * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
          h ((delta * √t, tau t), θ)) s'|
      ≤ 4 * (delta * √s' * tau s') * (50 * B_1) := hmul
    _ = 200 * B_1 * (delta * √s' * tau s') := by ring
    _ ≤ C_1 * (delta * √s' * tau s') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem scale2_int_symm_bound {G : Plane × ℝ → ℝ} (hG : ContDiff ℝ 4 G)
    {delta s₀ C_G : ℝ} {N_G : ℕ}
    (hs1 : 1 ≤ s₀) (hd_pos : 0 < delta) (hr_le : delta * √s₀ ≤ 1) (hCG : 0 ≤ C_G)
    (hG_bd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      |G ((delta * √s₀, u * tau s₀), θ)| ≤ C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))
    (hG1_bd : ∀ w : Plane, (w = (1, 0) ∨ w = (0, 1)) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      |fderiv ℝ G ((delta * √s₀, u * tau s₀), θ) (w, 0)| ≤ C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))
    (hG2_bd : ∀ w₁ w₂ : Plane, (w₁ = (1, 0) ∨ w₁ = (0, 1)) → (w₂ = (1, 0) ∨ w₂ = (0, 1)) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      |(fderiv ℝ (fderiv ℝ G) ((delta * √s₀, u * tau s₀), θ) (w₁, 0)) (w₂, 0)| ≤
        C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))
    (hGθ_bd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      |deriv (fun t => G ((delta * √s₀, u * tau s₀), t)) θ| ≤ C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))
    {k : ℕ} (hk : k ≤ 2) :
    let h : Plane × ℝ → ℝ := fun qθ => ∫ u in (0 : ℝ)..1, (1 - u) * G ((qθ.1.1, u * qθ.1.2), qθ.2)
    let K_int : ℝ := Real.exp (1 / 16) * ((N_G.factorial : ℝ) / (1 / 16 : ℝ) ^ N_G) * 16
    let K_pt : ℝ := Real.exp (1 / 16) * (((N_G + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (N_G + 2))
    ContDiffAt ℝ 2 (fun t => ∫ θ in (-(depthPower t / 2))..(depthPower t / 2), h ((delta * √t, tau t), θ)) s₀ ∧
    |logOp^[k] (fun t => ∫ θ in (-(depthPower t / 2))..(depthPower t / 2), h ((delta * √t, tau t), θ)) s₀| ≤
      50 * (2 * C_G * max K_int K_pt) := by
  intro h K_int K_pt
  let p₀ : Plane := (delta * √s₀, tau s₀)
  have hs0 : 0 < s₀ := zero_lt_one.trans_le hs1
  have hG_d : Differentiable ℝ G := hG.differentiable (by decide)
  have hh_cd : ContDiff ℝ 4 h := by
    have harg : ContDiff ℝ 4 (fun x : (Plane × ℝ) × ℝ => ((x.1.1.1, x.2 * x.1.1.2), x.1.2)) :=
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk
        (contDiff_snd.comp contDiff_fst)
    exact ((contDiff_const.sub contDiff_snd).mul (hG.comp harg)).parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)
  have hH_cd := (symmInt_fderiv_bounds (hh_cd.of_le (by decide))).1
  have hcurve : ContDiffAt ℝ 2 (fun t : ℝ => ((delta * √t, tau t), depthPower t / 2)) s₀ := by
    have hsq : ContDiffAt ℝ 2 Real.sqrt s₀ := contDiffAt_id.sqrt hs0.ne'
    have hdp : ContDiffAt ℝ 2 depthPower s₀ := contDiffAt_id.mul hsq
    have hne : depthPower s₀ ≠ 0 := by unfold depthPower; positivity
    exact ((contDiffAt_const.mul hsq).prodMk (contDiffAt_const.div hdp hne)).prodMk (hdp.div_const 2)
  refine ⟨(hH_cd.of_le (by decide)).contDiffAt.comp s₀ hcurve, ?_⟩
  let c_w (w : Plane) (u : ℝ) : ℝ := if w = (1, 0) then 1 else u
  have hcw_le (w : Plane) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |c_w w u| ≤ 1 := by
    dsimp only [c_w]; split_ifs
    · norm_num
    · rw [abs_of_nonneg hu.1]; exact hu.2
  have hL_w (w : Plane) (hw : w = (1, 0) ∨ w = (0, 1)) (u : ℝ) :
      ((w.1, u * w.2), (0 : ℝ)) = c_w w u • (w, (0 : ℝ)) := by
    rcases hw with rfl | rfl <;> ext <;> simp [c_w]
  have hd_p1 (q : Plane) (θ : ℝ) (w : Plane) (hw : w = (1, 0) ∨ w = (0, 1)) :
      fderiv ℝ h (q, θ) (w, 0) =
        ∫ u in (0 : ℝ)..1, (1 - u) * c_w w u * fderiv ℝ G ((q.1, u * q.2), θ) (w, 0) := by
    have harg_cd : ContDiff ℝ 4 (fun x : Plane × ℝ => (1 - x.2) * G ((q.1 + x.2 * 0, x.2 * q.2), θ)) := by fun_prop
    have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun p u => (1 - u) * G ((p.1, u * p.2), θ)) (a := (0 : ℝ)) (b := 1)
      (u := Metric.ball q 1) (Metric.ball_mem_nhds q zero_lt_one)
      (((contDiff_const.sub contDiff_snd).mul (hG.comp
        (((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).prodMk
          contDiff_const))).contDiffOn.of_le (by decide))
    have hc1 : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..1, (1 - u) * G ((q.1 + t * w.1, u * (q.2 + t * w.2)), θ))
        ((∫ u in (0 : ℝ)..1, fderiv ℝ (fun p : Plane => (1 - u) * G ((p.1, u * p.2), θ)) q) w) (0 : ℝ) := by
      have hline : HasDerivAt (fun t : ℝ => q + t • w) w (0 : ℝ) := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q
      have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (l := fun p : Plane => ∫ u in (0 : ℝ)..1, (1 - u) * G ((p.1, u * p.2), θ))
        (f := fun t : ℝ => q + t • w)
        (by simpa only [zero_smul, add_zero] using hfd_i) hline
      simpa only [Function.comp_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hc
    have hc_lhs : HasDerivAt (fun t : ℝ => h (q + t • w, θ)) (fderiv ℝ h (q, θ) (w, 0)) (0 : ℝ) := by
      have hline : HasDerivAt (fun t : ℝ => (q + t • w, θ)) (w, (0 : ℝ)) (0 : ℝ) := by
        simpa only [one_smul] using
          (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q).prodMk (hasDerivAt_const (0 : ℝ) θ)
      have hhd := ((hh_cd.contDiffAt (x := (q, θ))).differentiableAt (by decide)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := h) (f := fun t : ℝ => (q + t • w, θ))
        (by simpa only [zero_smul, add_zero] using hhd) hline
    have heq_f : (fun t : ℝ => h (q + t • w, θ)) =
        fun t => ∫ u in (0 : ℝ)..1, (1 - u) * G ((q.1 + t * w.1, u * (q.2 + t * w.2)), θ) := by
      funext t; simp [h, smul_eq_mul]
    rw [← hc_lhs.deriv, heq_f, hc1.deriv]
    have hcf : Continuous (fun u : ℝ => fderiv ℝ (fun p : Plane => (1 - u) * G ((p.1, u * p.2), θ)) q) := by
      let L0 : Plane →L[ℝ] Plane × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod 0
      let L1 : Plane →L[ℝ] Plane × ℝ := ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0
      have hfeq : (fun u : ℝ => fderiv ℝ (fun p : Plane => (1 - u) * G ((p.1, u * p.2), θ)) q) =
          fun u : ℝ => (1 - u) • ((fderiv ℝ G ((q.1, u * q.2), θ)).comp (L0 + u • L1)) := by
        funext u
        have hin : HasFDerivAt (fun p : Plane => ((p.1, u * p.2), θ)) (L0 + u • L1) q :=
          (((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul u)).prodMk
            (hasFDerivAt_const θ q)).congr_fderiv (ContinuousLinearMap.ext fun v => by ext <;> simp [L0, L1])
        change fderiv ℝ (fun p : Plane => (1 - u) * (G ∘ fun p' : Plane => ((p'.1, u * p'.2), θ)) p) q = _
        rw [(((hG_d ((q.1, u * q.2), θ)).hasFDerivAt.comp q hin).const_mul (1 - u)).fderiv]
      rw [hfeq]
      refine (continuous_const.sub continuous_id).smul ?_
      have hfG : Continuous (fun u : ℝ => fderiv ℝ G ((q.1, u * q.2), θ)) :=
        ((hG.fderiv_right (m := 3) (by decide)).continuous).comp
          ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const)
      have hL : Continuous (fun u : ℝ => L0 + u • L1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) ℝ).continuous₂.comp (hfG.prodMk hL)
    change (ContinuousLinearMap.apply ℝ ℝ w)
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun p : Plane => (1 - u) * G ((p.1, u * p.2), θ)) q) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm (hcf.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hin : HasFDerivAt (fun p : Plane => ((p.1, u * p.2), θ))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (u • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0) q :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul u)).prodMk (hasFDerivAt_const θ q)
    change fderiv ℝ (fun p : Plane => (1 - u) * (G ∘ fun p' : Plane => ((p'.1, u * p'.2), θ)) p) q w = _
    rw [(((hG_d ((q.1, u * q.2), θ)).hasFDerivAt.comp q hin).const_mul (1 - u)).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hL_w w hw u, map_smul, smul_eq_mul]; ring
  have hd_p2 (θ : ℝ) (w₁ w₂ : Plane) (hw₁ : w₁ = (1, 0) ∨ w₁ = (0, 1)) (hw₂ : w₂ = (1, 0) ∨ w₂ = (0, 1)) :
      (fderiv ℝ (fderiv ℝ h) (p₀, θ) (w₁, 0)) (w₂, 0) =
        ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₁ u * c_w w₂ u *
          (fderiv ℝ (fderiv ℝ G) ((p₀.1, u * p₀.2), θ) (w₁, 0)) (w₂, 0) := by
    let Gw : Plane × ℝ → ℝ := fun qθ => fderiv ℝ G qθ (w₂, 0)
    have hGw_cd : ContDiff ℝ 3 Gw := (hG.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const
    have hGw_d : Differentiable ℝ Gw := hGw_cd.differentiable (by decide)
    have hfun (q : Plane) : fderiv ℝ h (q, θ) (w₂, 0) =
        ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₂ u * Gw ((q.1, u * q.2), θ) := hd_p1 q θ w₂ hw₂
    have hdh := ((hh_cd.fderiv_right (m := 3) (by decide)).contDiffAt (x := (p₀, θ))).differentiableAt (by decide)
    have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ h xy (w₂, (0 : ℝ)))
        ((fderiv ℝ (fderiv ℝ h) (p₀, θ)).flip (w₂, (0 : ℝ))) (p₀, θ) := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hdh.hasFDerivAt.clm_apply (hasFDerivAt_const (w₂, (0 : ℝ)) (p₀, θ))
    have hline : HasDerivAt (fun t : ℝ => (p₀ + t • w₁, θ)) (w₁, (0 : ℝ)) (0 : ℝ) := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const w₁).const_add p₀).prodMk (hasDerivAt_const (0 : ℝ) θ)
    have hc_lhs := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun xy : Plane × ℝ => fderiv ℝ h xy (w₂, (0 : ℝ)))
      (f := fun t : ℝ => (p₀ + t • w₁, θ))
      (by simpa only [zero_smul, add_zero] using hclm) hline
    have hcw_cd : ContDiff ℝ 4 (c_w w₂) := by dsimp only [c_w]; split_ifs <;> fun_prop
    have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun p u => (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) (a := (0 : ℝ)) (b := 1)
      (u := Metric.ball p₀ 1) (Metric.ball_mem_nhds p₀ zero_lt_one)
      ((((contDiff_const.sub contDiff_snd).mul ((hcw_cd.of_le (by decide)).comp contDiff_snd)).mul
        (hGw_cd.comp (((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).prodMk
          contDiff_const))).contDiffOn.of_le (by decide))
    have hline_p : HasDerivAt (fun t : ℝ => p₀ + t • w₁) w₁ (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w₁).const_add p₀
    have hc1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun p : Plane => ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ))
      (f := fun t : ℝ => p₀ + t • w₁)
      (by simpa only [zero_smul, add_zero] using hfd_i) hline_p
    have heq_t : (fun t : ℝ => fderiv ℝ h (p₀ + t • w₁, θ) (w₂, 0)) =
        fun t => ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₂ u * Gw (((p₀ + t • w₁).1, u * (p₀ + t • w₁).2), θ) :=
      funext fun t => hfun (p₀ + t • w₁)
    have hlhs : (fderiv ℝ (fderiv ℝ h) (p₀, θ) (w₁, 0)) (w₂, 0) =
        (∫ u in (0 : ℝ)..1, fderiv ℝ (fun p : Plane => (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) p₀) w₁ := by
      have h1 := hc_lhs.deriv
      change deriv (fun t : ℝ => fderiv ℝ h (p₀ + t • w₁, θ) (w₂, 0)) 0 = _ at h1
      change (fderiv ℝ (fderiv ℝ h) (p₀, θ)).flip (w₂, 0) (w₁, 0) = _
      rw [← h1, heq_t]
      have heq_c : (fun t : ℝ => ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₂ u * Gw (((p₀ + t • w₁).1, u * (p₀ + t • w₁).2), θ)) =
          (fun p : Plane => ∫ u in (0 : ℝ)..1, (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) ∘ (fun t : ℝ => p₀ + t • w₁) := rfl
      rw [heq_c]; exact hc1.deriv
    rw [hlhs]
    have hcf : Continuous (fun u : ℝ => fderiv ℝ (fun p : Plane => (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) p₀) := by
      let L0 : Plane →L[ℝ] Plane × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod 0
      let L1 : Plane →L[ℝ] Plane × ℝ := ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0
      have hfeq : (fun u : ℝ => fderiv ℝ (fun p : Plane => (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) p₀) =
          fun u : ℝ => ((1 - u) * c_w w₂ u) • ((fderiv ℝ Gw ((p₀.1, u * p₀.2), θ)).comp (L0 + u • L1)) := by
        funext u
        have hin : HasFDerivAt (fun p : Plane => ((p.1, u * p.2), θ)) (L0 + u • L1) p₀ :=
          (((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul u)).prodMk
            (hasFDerivAt_const θ p₀)).congr_fderiv (ContinuousLinearMap.ext fun v => by ext <;> simp [L0, L1])
        change fderiv ℝ (fun p : Plane => ((1 - u) * c_w w₂ u) * (Gw ∘ fun p' : Plane => ((p'.1, u * p'.2), θ)) p) p₀ = _
        rw [(((hGw_d ((p₀.1, u * p₀.2), θ)).hasFDerivAt.comp p₀ hin).const_mul ((1 - u) * c_w w₂ u)).fderiv]
      rw [hfeq]
      have hfGw : Continuous (fun u : ℝ => fderiv ℝ Gw ((p₀.1, u * p₀.2), θ)) :=
        ((hGw_cd.fderiv_right (m := 2) (by decide)).continuous).comp
          ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const)
      have hL : Continuous (fun u : ℝ => L0 + u • L1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((continuous_const.sub continuous_id).mul hcw_cd.continuous).smul
        ((ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) ℝ).continuous₂.comp (hfGw.prodMk hL))
    change (ContinuousLinearMap.apply ℝ ℝ w₁)
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun p : Plane => (1 - u) * c_w w₂ u * Gw ((p.1, u * p.2), θ)) p₀) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ w₁).intervalIntegral_comp_comm (hcf.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hin : HasFDerivAt (fun p : Plane => ((p.1, u * p.2), θ))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (u • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0) p₀ :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul u)).prodMk (hasFDerivAt_const θ p₀)
    change fderiv ℝ (fun p : Plane => ((1 - u) * c_w w₂ u) * (Gw ∘ fun p' : Plane => ((p'.1, u * p'.2), θ)) p) p₀ w₁ = _
    rw [(((hGw_d ((p₀.1, u * p₀.2), θ)).hasFDerivAt.comp p₀ hin).const_mul ((1 - u) * c_w w₂ u)).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hL_w w₁ hw₁ u, map_smul, smul_eq_mul]
    have hdhG := ((hG.fderiv_right (m := 3) (by decide)).contDiffAt (x := ((p₀.1, u * p₀.2), θ))).differentiableAt (by decide)
    have hclmG : HasFDerivAt Gw ((fderiv ℝ (fderiv ℝ G) ((p₀.1, u * p₀.2), θ)).flip (w₂, (0 : ℝ))) ((p₀.1, u * p₀.2), θ) := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hdhG.hasFDerivAt.clm_apply (hasFDerivAt_const (w₂, (0 : ℝ)) ((p₀.1, u * p₀.2), θ))
    rw [hclmG.fderiv]; simp only [ContinuousLinearMap.flip_apply]; ring
  refine symmInt_logOp_bound (hh_cd.of_le (by decide)) hs1 hd_pos hr_le hCG ?_ ?_ ?_ ?_ hk
  · intro θ
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun u => (1 - u) * G ((p₀.1, u * p₀.2), θ)) (μ := volume)
    rw [Real.norm_eq_abs] at hle
    have hc : Continuous (fun u : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), θ)) :=
      (continuous_const.sub continuous_id).mul (hG.continuous.comp ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const))
    refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hu.1])).trans (hG_bd u hu θ)
  · intro w hw θ
    rw [hd_p1 p₀ θ w hw]
    have hcw_c : Continuous (c_w w) := by dsimp only [c_w]; split_ifs <;> fun_prop
    have hc : Continuous (fun u : ℝ => (1 - u) * c_w w u * fderiv ℝ G ((p₀.1, u * p₀.2), θ) (w, 0)) :=
      ((continuous_const.sub continuous_id).mul hcw_c).mul
        (((hG.fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).continuous.comp
          ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const))
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun u => (1 - u) * c_w w u * fderiv ℝ G ((p₀.1, u * p₀.2), θ) (w, 0)) (μ := volume)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have h1 : (1 - u) * |c_w w u| ≤ 1 := by
      have := mul_le_mul (show 1 - u ≤ 1 by linarith only [hu.1]) (hcw_le w u hu) (abs_nonneg _) zero_le_one
      linarith only [this]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hG1_bd w hw u hu θ)
  · intro w₁ w₂ hw₁ hw₂ θ
    rw [hd_p2 θ w₁ w₂ hw₁ hw₂]
    have hcw1 : Continuous (c_w w₁) := by dsimp only [c_w]; split_ifs <;> fun_prop
    have hcw2 : Continuous (c_w w₂) := by dsimp only [c_w]; split_ifs <;> fun_prop
    have hc : Continuous (fun u : ℝ => (1 - u) * c_w w₁ u * c_w w₂ u *
        (fderiv ℝ (fderiv ℝ G) ((p₀.1, u * p₀.2), θ) (w₁, 0)) (w₂, 0)) :=
      (((continuous_const.sub continuous_id).mul hcw1).mul hcw2).mul
        ((((hG.fderiv_right (m := 3) (by decide)).fderiv_right (m := 2) (by decide)).clm_apply contDiff_const).clm_apply contDiff_const |>.continuous.comp
          ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const))
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun u => (1 - u) * c_w w₁ u * c_w w₂ u * (fderiv ℝ (fderiv ℝ G) ((p₀.1, u * p₀.2), θ) (w₁, 0)) (w₂, 0)) (μ := volume)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have h1 : (1 - u) * |c_w w₁ u| * |c_w w₂ u| ≤ 1 := by
      have ha : (1 - u) * |c_w w₁ u| ≤ 1 := by
        have := mul_le_mul (show 1 - u ≤ 1 by linarith only [hu.1]) (hcw_le w₁ u hu) (abs_nonneg _) zero_le_one
        linarith only [this]
      have hb := mul_le_mul ha (hcw_le w₂ u hu) (abs_nonneg _) zero_le_one
      linarith only [hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hG2_bd w₁ w₂ hw₁ hw₂ u hu θ)
  · intro θ
    have hfd_i := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun t u => (1 - u) * G ((p₀.1, u * p₀.2), t)) (a := (0 : ℝ)) (b := 1)
      (u := Metric.ball θ 1) (Metric.ball_mem_nhds θ zero_lt_one)
      (((contDiff_const.sub contDiff_snd).mul (hG.comp
        ((contDiff_const.prodMk (contDiff_snd.mul contDiff_const)).prodMk contDiff_fst))).contDiffOn.of_le (by decide))
    have hdt_eq : deriv (fun t => h (p₀, t)) θ =
        (∫ u in (0 : ℝ)..1, fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ) 1 := by
      have hc := HasFDerivAt.comp_hasDerivAt θ hfd_i (hasDerivAt_id' θ)
      simpa only [Function.comp_def, id_eq] using hc.deriv
    rw [hdt_eq]
    have hcf : Continuous (fun u : ℝ => fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ) := by
      have hfeq : (fun u : ℝ => fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ) =
          fun u : ℝ => (1 - u) • ((fderiv ℝ G ((p₀.1, u * p₀.2), θ)).comp (ContinuousLinearMap.inr ℝ Plane ℝ)) := by
        funext u
        have hin : HasFDerivAt (fun t : ℝ => ((p₀.1, u * p₀.2), t)) (ContinuousLinearMap.inr ℝ Plane ℝ) θ :=
          (hasFDerivAt_const (p₀.1, u * p₀.2) θ).prodMk (hasFDerivAt_id (𝕜 := ℝ) θ)
        change fderiv ℝ (fun t : ℝ => (1 - u) * (G ∘ fun t' : ℝ => ((p₀.1, u * p₀.2), t')) t) θ = _
        rw [(((hG_d ((p₀.1, u * p₀.2), θ)).hasFDerivAt.comp θ hin).const_mul (1 - u)).fderiv]
      rw [hfeq]
      exact (continuous_const.sub continuous_id).smul
        (((ContinuousLinearMap.compL ℝ ℝ (Plane × ℝ) ℝ).flip (ContinuousLinearMap.inr ℝ Plane ℝ)).continuous.comp
          ((hG.fderiv_right (m := 3) (by decide)).continuous.comp
            ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const)))
    change |(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ)| ≤ _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (hcf.intervalIntegrable 0 1)]
    have hcon_u (u : ℝ) : fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ 1 =
        (1 - u) * deriv (fun t : ℝ => G ((p₀.1, u * p₀.2), t)) θ := by
      have hin : HasDerivAt (fun t : ℝ => ((p₀.1, u * p₀.2), t)) ((0 : Plane), (1 : ℝ)) θ :=
        (hasDerivAt_const θ (p₀.1, u * p₀.2)).prodMk (hasDerivAt_id' θ)
      have hc := ((hG_d ((p₀.1, u * p₀.2), θ)).hasFDerivAt.comp_hasDerivAt θ hin).const_mul (1 - u)
      change fderiv ℝ (fun t : ℝ => (1 - u) * (G ∘ Prod.mk (p₀.1, u * p₀.2)) t) θ 1 = _
      rw [hasDerivAt_fderiv_one hc]
      have hdG := ((hG_d ((p₀.1, u * p₀.2), θ)).hasFDerivAt.comp_hasDerivAt θ hin).deriv
      change deriv (fun t : ℝ => G ((p₀.1, u * p₀.2), t)) θ = _ at hdG
      rw [hdG]
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun u => fderiv ℝ (fun t : ℝ => (1 - u) * G ((p₀.1, u * p₀.2), t)) θ 1) (μ := volume)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ((intervalIntegral.integral_mono_on zero_le_one
      (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcf).norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := C_G * (1 + |θ|) ^ N_G * Real.exp (-(|θ| / 8)))) fun u hu => ?_).trans_eq (by simp))
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
    rw [Real.norm_eq_abs, hcon_u u, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hu.1])).trans (hGθ_bd u hu θ)

private theorem second_rem_logOp_bound {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ) :
    ∃ C_2 ≥ 1, ∀ delta a s' : ℝ,
      0 < delta → |a| ≤ sb.a_0 → 4 < s' → delta * √s' < min sb.r_0 1 →
      ContDiffAt ℝ 2 (fun t =>
        coreInt sb Φ a (delta * √t) (tau t) (depthPower t / 2) -
        coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) -
        tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
          deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) s' ∧
      ∀ k ≤ 2,
        |logOp^[k] (fun t =>
          coreInt sb Φ a (delta * √t) (tau t) (depthPower t / 2) -
          coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) -
          tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
            deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) s'| ≤
          C_2 * (tau s') ^ 2 := by
  obtain ⟨C_I, hCI, N_I, hI_bd⟩ := sb.I_fn_deriv_bounds shape control hΦ
  let K_int : ℝ := Real.exp (1 / 16) * ((N_I.factorial : ℝ) / (1 / 16 : ℝ) ^ N_I) * 16
  let K_pt : ℝ := Real.exp (1 / 16) * (((N_I + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (N_I + 2))
  let B_2 : ℝ := 2 * C_I * max K_int K_pt
  let C_2 : ℝ := max (1800 * B_2) 1
  refine ⟨C_2, le_max_right _ _, fun delta a s' hd ha hs4 hr_lt => ?_⟩
  have hs0 : 0 < s' := by linarith only [hs4]
  have hs1 : 1 ≤ s' := by linarith only [hs4]
  have hr_r0 : delta * √s' < sb.r_0 := hr_lt.trans_le (min_le_left _ _)
  have hr_1 : delta * √s' ≤ 1 := (hr_lt.trans_le (min_le_right _ _)).le
  let F : Plane × ℝ → ℝ := fun qθ => sb.I_fn Φ a qθ.1 qθ.2
  have hF_cd : ContDiff ℝ 6 F :=
    contDiff_iff_contDiffAt.mpr fun qθ => sb.I_fn_smooth shape control hΦ.1 a qθ.1 qθ.2
  let D22 : Plane × ℝ → ℝ := fun qθ => (fderiv ℝ (fderiv ℝ F) qθ ((0, 1), 0)) ((0, 1), 0)
  have hD22_cd : ContDiff ℝ 4 D22 :=
    (((hF_cd.fderiv_right (m := 5) (by decide)).fderiv_right (m := 4) (by decide)).clm_apply
      contDiff_const).clm_apply contDiff_const
  have hD22_eq (q : Plane) (θ : ℝ) :
      D22 (q, θ) = dirDeriv [(0, 1), (0, 1)] (fun p => sb.I_fn Φ a p θ) q :=
    (dirDeriv_plane_eq_fderiv_two (hF_cd.of_le (by decide)) (0, 1) (0, 1) q θ).symm
  let h : Plane × ℝ → ℝ := fun qθ => ∫ u in (0 : ℝ)..1, (1 - u) * D22 ((qθ.1.1, u * qθ.1.2), qθ.2)
  have hrem_eq (t : ℝ) :
      coreInt sb Φ a (delta * √t) (tau t) (depthPower t / 2) -
      coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) -
      tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
        deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0 =
      (tau t) ^ 2 * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2), h ((delta * √t, tau t), θ) := by
    let r := delta * √t; let τ' := tau t; let Θ := depthPower t / 2
    have hpt (θ : ℝ) : sb.I_fn Φ a (r, τ') θ - sb.I_fn Φ a (r, 0) θ -
        τ' * deriv (fun τ => sb.I_fn Φ a (r, τ) θ) 0 = τ' ^ 2 * h ((r, τ'), θ) := by
      let g : ℝ → ℝ := fun u => sb.I_fn Φ a (r, u * τ') θ
      have hg_cd : ContDiff ℝ 2 g :=
        ((hF_cd.comp ((contDiff_const.prodMk (contDiff_id.mul contDiff_const)).prodMk contDiff_const)).of_le (by decide))
      have htay := taylor_two_integral_rem hg_cd
      have hf_d1 (u : ℝ) : deriv g u = τ' * deriv (fun τ => sb.I_fn Φ a (r, τ) θ) (u * τ') := by
        have hd : DifferentiableAt ℝ (fun τ => sb.I_fn Φ a (r, τ) θ) (u * τ') :=
          ((hF_cd.contDiffAt (x := ((r, u * τ'), θ))).comp (u * τ')
            ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by decide)
        have hc := hd.hasDerivAt.comp u ((hasDerivAt_id' u).mul_const τ')
        simpa only [Function.comp_def, one_mul, mul_comm τ'] using hc.deriv
      have hf_d2 (u : ℝ) : deriv (deriv g) u = τ' ^ 2 * D22 ((r, u * τ'), θ) := by
        rw [show deriv g = fun x => τ' * deriv (fun τ => sb.I_fn Φ a (r, τ) θ) (x * τ') from funext hf_d1]
        let f1 : ℝ → ℝ := fun τ => deriv (fun y => sb.I_fn Φ a (r, y) θ) τ
        have hf1_eq (τ : ℝ) : f1 τ = fderiv ℝ F ((r, τ), θ) ((0, 1), 0) := by
          have hd := (hF_cd.contDiffAt (x := ((r, τ), θ))).differentiableAt (by decide)
          have hc := hd.hasFDerivAt.comp_hasDerivAt τ
            (((hasDerivAt_const τ r).prodMk (hasDerivAt_id' τ)).prodMk (hasDerivAt_const τ θ))
          exact hc.deriv
        have hF1_d : Differentiable ℝ (fun xy : Plane × ℝ => fderiv ℝ F xy ((0, 1), (0 : ℝ))) :=
          ((hF_cd.fderiv_right (m := 5) (by decide)).clm_apply contDiff_const).differentiable (by decide)
        have hdh := ((hF_cd.fderiv_right (m := 5) (by decide)).contDiffAt (x := ((r, u * τ'), θ))).differentiableAt (by decide)
        have hclm : HasFDerivAt (fun xy : Plane × ℝ => fderiv ℝ F xy ((0, 1), (0 : ℝ)))
            ((fderiv ℝ (fderiv ℝ F) ((r, u * τ'), θ)).flip ((0, 1), (0 : ℝ))) ((r, u * τ'), θ) := by
          simpa only [ContinuousLinearMap.comp_zero, zero_add] using
            hdh.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1), (0 : ℝ)) ((r, u * τ'), θ))
        have hin : HasDerivAt (fun τ : ℝ => ((r, τ), θ)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) (u * τ') :=
          ((hasDerivAt_const (u * τ') r).prodMk (hasDerivAt_id' (u * τ'))).prodMk (hasDerivAt_const (u * τ') θ)
        have hd_f1 : HasDerivAt f1 (D22 ((r, u * τ'), θ)) (u * τ') := by
          rw [show f1 = fun τ => fderiv ℝ F ((r, τ), θ) ((0, 1), 0) from funext hf1_eq]
          exact hclm.comp_hasDerivAt (u * τ') hin
        have hc := (hd_f1.comp u ((hasDerivAt_id' u).mul_const τ')).const_mul τ'
        exact hc.deriv.trans (by ring)
      simp_rw [hf_d2] at htay
      have h0 : g 0 = sb.I_fn Φ a (r, 0) θ := by simp [g]
      have h1 : g 1 = sb.I_fn Φ a (r, τ') θ := by simp [g]
      have hd0 : deriv g 0 = τ' * deriv (fun τ => sb.I_fn Φ a (r, τ) θ) 0 := by
        simpa only [zero_mul] using hf_d1 0
      rw [h0, h1, hd0] at htay
      rw [htay, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    have hc1 : Continuous (fun θ : ℝ => sb.I_fn Φ a (r, τ') θ) :=
      hF_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun θ : ℝ => sb.I_fn Φ a (r, 0) θ) :=
      hF_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hc3 : Continuous (fun θ : ℝ => deriv (fun τ => sb.I_fn Φ a (r, τ) θ) 0) := by
      have heq : (fun θ : ℝ => deriv (fun τ => sb.I_fn Φ a (r, τ) θ) 0) =
          fun θ : ℝ => fderiv ℝ F ((r, 0), θ) ((0, 1), 0) := by
        funext θ
        have hd := (hF_cd.contDiffAt (x := ((r, 0), θ))).differentiableAt (by decide)
        exact (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id' (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) θ))).deriv
      rw [heq]
      exact (((hF_cd.fderiv_right (m := 5) (by decide)).clm_apply contDiff_const).continuous).comp
        (continuous_const.prodMk continuous_id)
    unfold coreInt
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (-Θ) Θ) (hc2.intervalIntegrable (-Θ) Θ),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (f := fun θ => sb.I_fn Φ a (r, τ') θ - sb.I_fn Φ a (r, 0) θ)
        (g := fun θ => τ' * deriv (fun τ => sb.I_fn Φ a (r, τ) θ) 0)
        ((hc1.sub hc2).intervalIntegrable (-Θ) Θ)
        ((continuous_const.mul hc3).intervalIntegrable (-Θ) Θ),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => hpt θ
  have hfun_eq : (fun t => coreInt sb Φ a (delta * √t) (tau t) (depthPower t / 2) -
      coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) -
      tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
        deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0) =
      fun t => (tau t) ^ 2 * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2), h ((delta * √t, tau t), θ) :=
    funext hrem_eq
  have hτ_le1 : tau s' ≤ 1 := by
    have hdp : 1 ≤ depthPower s' := by
      unfold depthPower
      have hsq : 1 ≤ √s' := Real.one_le_sqrt.mpr hs1
      nlinarith only [hs1, hsq]
    unfold tau; exact div_le_one_of_le₀ hdp (by positivity)
  have hτ_nn : 0 ≤ tau s' := by unfold tau; positivity
  have hu_τ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |u * tau s'| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hτ_nn]
    exact (mul_le_of_le_one_left hτ_nn hu.2).trans hτ_le1
  have hD22_fd (p : Plane) (θ : ℝ) (w : Plane) :
      fderiv ℝ D22 (p, θ) (w, 0) = dirDeriv [w, (0, 1), (0, 1)] (fun q => sb.I_fn Φ a q θ) p := by
    change _ = fderiv ℝ (fun q : Plane => dirDeriv [(0, 1), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) p w
    rw [show (fun q : Plane => dirDeriv [(0, 1), (0, 1)] (fun x => sb.I_fn Φ a x θ) q) = fun q => D22 (q, θ) from
      funext fun q => (hD22_eq q θ).symm, fderiv_slice_plane (hD22_cd.differentiable (by decide)) p θ w]
  have hD22_fd2 (p : Plane) (θ : ℝ) (w₁ w₂ : Plane) :
      (fderiv ℝ (fderiv ℝ D22) (p, θ) (w₁, 0)) (w₂, 0) =
        dirDeriv [w₁, w₂, (0, 1), (0, 1)] (fun q => sb.I_fn Φ a q θ) p := by
    rw [← dirDeriv_plane_eq_fderiv_two (hD22_cd.of_le (by decide)) w₁ w₂ p θ]
    change dirDeriv [w₁, w₂] (fun q => D22 (q, θ)) p = _
    simp_rw [hD22_eq]; rfl
  have hD22_dθ (p : Plane) (θ : ℝ) :
      deriv (fun t => D22 (p, t)) θ = dirDeriv [(0, 1), (0, 1)] (fun q => deriv (fun t => sb.I_fn Φ a q t) θ) p := by
    rw [show (fun t => D22 (p, t)) = fun t => dirDeriv [(0, 1), (0, 1)] (fun q => sb.I_fn Φ a q t) p from
      funext fun t => hD22_eq p t]
    exact deriv_dirDeriv_swap (hF_cd.of_le (by decide)) [(0, 1), (0, 1)] (by simp)
  have hpn_unit (w : Plane) (hw : w = (1, 0) ∨ w = (0, 1)) : ‖w‖ = 1 := by
    rcases hw with rfl | rfl <;> simp [Prod.norm_def]
  have hsc (j : ℕ) (hj : j ≤ 2) := scale2_int_symm_bound hD22_cd hs1 hd hr_1 (by positivity : 0 ≤ C_I)
    (fun u hu θ => by
      rw [hD22_eq]
      have hb := (hI_bd a (delta * √s', u * tau s') θ ha
        (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (hu_τ u hu)).1 [(0, 1), (0, 1)] (by simp)
      have hpn : prodNorm [((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 1 := by unfold prodNorm; simp [Prod.norm_def]
      rwa [hpn, mul_one] at hb)
    (fun w hw u hu θ => by
      rw [hD22_fd]
      have hb := (hI_bd a (delta * √s', u * tau s') θ ha
        (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (hu_τ u hu)).1 [w, (0, 1), (0, 1)] (by simp)
      have hpn : prodNorm [w, (0, 1), (0, 1)] = 1 := by
        unfold prodNorm; simp [hpn_unit w hw, Prod.norm_def]
      rwa [hpn, mul_one] at hb)
    (fun w₁ w₂ hw₁ hw₂ u hu θ => by
      rw [hD22_fd2]
      have hb := (hI_bd a (delta * √s', u * tau s') θ ha
        (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (hu_τ u hu)).1 [w₁, w₂, (0, 1), (0, 1)] (by simp)
      have hpn : prodNorm [w₁, w₂, (0, 1), (0, 1)] = 1 := by
        unfold prodNorm; simp [hpn_unit w₁ hw₁, hpn_unit w₂ hw₂, Prod.norm_def]
      rwa [hpn, mul_one] at hb)
    (fun u hu θ => by
      rw [hD22_dθ]
      have hb := (hI_bd a (delta * √s', u * tau s') θ ha
        (by rw [abs_of_pos (by positivity)]; exact hr_r0.le) (hu_τ u hu)).2 [(0, 1), (0, 1)] (by simp)
      have hpn : prodNorm [((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 1 := by unfold prodNorm; simp [Prod.norm_def]
      rwa [hpn, mul_one] at hb)
    hj
  have hτ2_cd : ContDiffAt ℝ 2 (fun t => (tau t) ^ 2) s' := by
    have hsq : ContDiffAt ℝ 2 Real.sqrt s' := contDiffAt_id.sqrt hs0.ne'
    have hdp : ContDiffAt ℝ 2 depthPower s' := contDiffAt_id.mul hsq
    have hne : depthPower s' ≠ 0 := by unfold depthPower; positivity
    exact (contDiffAt_const.div hdp hne).pow 2
  refine ⟨by rw [hfun_eq]; exact hτ2_cd.mul (hsc 0 (by omega)).1, fun k hk => ?_⟩
  rw [hfun_eq]
  have hB2_nn : 0 ≤ B_2 := by
    have hK_nn : 0 ≤ K_int := by dsimp only [K_int]; positivity
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity : 0 ≤ C_I)) (hK_nn.trans (le_max_left _ _))
  have hmul := logOp_iter_mul_le2_cd hτ2_cd (hsc 0 (by omega)).1
    (A := 9 * (tau s') ^ 2) (B := 50 * B_2)
    (by positivity) (by linarith only [hB2_nn])
    (fun j hj => logOp_iter_tau_sq_abs hs0 hj)
    (fun j hj => (hsc j hj).2) hk
  calc |logOp^[k] (fun t => (tau t) ^ 2 * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2), h ((delta * √t, tau t), θ)) s'|
      ≤ 4 * (9 * (tau s') ^ 2) * (50 * B_2) := hmul
    _ = 1800 * B_2 * (tau s') ^ 2 := by ring
    _ ≤ C_2 * (tau s') ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-! #### Main single-factor precision theorem -/

theorem single_factor_precision {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    {s : FoldSplit fast slow fold height order coeff}
    (sb : ScaledBox fast slow fold height lower upper coeff order s)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
    {Φ : Plane × Plane → ℝ} (hΦ : PolyC 6 Φ)
    (hΦ_even : ∀ Y w a, Φ ((0, -Y), (w, a)) = Φ ((0, Y), (w, a)))
    {small large : ℝ} (hsmall : 0 < small)
    (hsp_lb : ∀ z a, |z| ≤ sb.r_0 → |a| ≤ 1 / 4 → 1 / 2 ≤ a - slow (fold + z)) :
    ∃ C_fac ≥ 1, ∀ delta a cap₀ s' : ℝ,
      0 < delta → delta ≤ 1 → |a| ≤ min sb.a_0 (1 / 4) →
      delta * wall cap₀ ≤ min sb.r_0 1 → s' ∈ Ioo 4 (cap₀ / 4) →
      FoldBox fast slow fold delta a cap₀ →
      VariationBounds fast slow fold delta a cap₀ s' small large (shot fast slow fold delta cap₀ (s', a)) →
      ContDiffAt ℝ 2 (A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀) s' ∧
      ∀ k ≤ 2, |logOp^[k] (fun t => A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀ t - I_auto s Φ (delta * √t) a) s'| ≤
        C_fac * (delta * √s' * tau s' + (tau s') ^ 2) := by
  obtain ⟨C_tail, hC_tail, htail⟩ := tail_integral_logOp_bound (Φ := Φ) shape control sb.r_0_pos hsmall hsp_lb
    (PolyC.mono_order (by omega : 2 ≤ 6) hΦ)
  obtain ⟨C_tr, hC_tr, htr⟩ := auto_trunc_logOp_bound sb shape control units hΦ
  obtain ⟨C_1, hC_1, h1v⟩ := first_var_logOp_bound sb shape control hΦ hΦ_even
  obtain ⟨C_2, hC_2, h2v⟩ := second_rem_logOp_bound sb shape control hΦ
  let K_abs : ℝ := ((2 : ℕ).factorial : ℝ) / (small / 16) ^ 2
  let C_fac : ℝ := max (C_tail * K_abs + C_tr + C_1 + C_2) 1
  refine ⟨C_fac, le_max_right _ _, fun delta a cap₀ s' hd hd1 ha hw hs box₀ vb₀ => ?_⟩
  have hs4 : 4 < s' := hs.1
  have hs0 : 0 < s' := by linarith only [hs4]
  have hscap : s' < cap₀ / 4 := hs.2
  have hcap_pos : 0 < cap₀ := by linarith only [hs4, hscap]
  have ha_a0 : |a| ≤ sb.a_0 := ha.trans (min_le_left _ _)
  have ha_q : |a| ≤ 1 / 4 := ha.trans (min_le_right _ _)
  have hw_r0 : delta * wall cap₀ ≤ sb.r_0 := hw.trans (min_le_left _ _)
  have hr_lt_of {t : ℝ} (ht0 : 0 ≤ t) (ht : t < cap₀ / 4) : delta * √t < min sb.r_0 1 := by
    have h1 : √t < wall cap₀ := by
      unfold wall
      have : t < 1 + cap₀ := by linarith only [ht, hcap_pos]
      have hsq : √t < √(1 + cap₀) := Real.sqrt_lt_sqrt ht0 this
      nlinarith only [hsq, Real.sqrt_nonneg (1 + cap₀)]
    exact (mul_lt_mul_of_pos_left h1 hd).trans_le hw
  have hr_lt : delta * √s' < min sb.r_0 1 := hr_lt_of hs0.le hscap
  have htail_s := htail delta a cap₀ s' hd hd1 ha_q hw_r0 ⟨by linarith only [hs4], hscap⟩ box₀ vb₀
  let I_v : ℝ → ℝ → ℝ := fun t v =>
    (1 / (2 * √(2 * t))) *
      Φ ((delta * √t, shot fast slow fold delta cap₀ (t, a) v / √t), (1 + v / t, a)) *
      sensitivity fast slow fold delta a cap₀ t v
  let T_left : ℝ → ℝ := fun t => ∫ v in (-cap₀)..(-3 * t / 2), I_v t v
  let T_right : ℝ → ℝ := fun t => ∫ v in (-t / 2)..0, I_v t v
  let T_core : ℝ → ℝ := fun t => coreInt sb Φ a (delta * √t) (tau t) (depthPower t / 2)
  have hsplit_ev : A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀ =ᶠ[𝓝 s'] fun t => T_left t + T_core t + T_right t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have ht2 : 2 ≤ t := by linarith only [ht.1]
    have hsq_t : 0 < √t := Real.sqrt_pos_of_pos ht0
    have htcap : t ∈ Ioo 0 cap₀ := ⟨ht0, by linarith only [ht.2, ht0]⟩
    have h3t : 3 * t / 2 ≤ cap₀ := by linarith only [ht.2, ht0]
    have hrt : delta * √t ≤ sb.r_0 := (hr_lt_of ht0.le ht.2).le.trans (min_le_left _ _)
    have arc := shot_spec shape control box₀ ⟨ht0.le, htcap.2.le⟩
    have hcont_I : ContinuousOn (I_v t) (Icc (-cap₀) 0) := by
      have hp_c := HasDerivAt.continuousOn arc.equation
      have hs_c := arc.sensitivity_continuous box₀ shape control htcap
      intro v hv
      have harg_c : ContinuousWithinAt (fun x => ((delta * √t, shot fast slow fold delta cap₀ (t, a) x / √t), (1 + x / t, a))) (Icc (-cap₀) 0) v :=
        ((continuousWithinAt_const.prodMk ((hp_c v hv).div_const _))).prodMk
          ((continuousWithinAt_const.add (continuousWithinAt_id.div_const _)).prodMk continuousWithinAt_const)
      exact (continuousWithinAt_const.mul (hΦ.1.continuous.continuousAt.comp_continuousWithinAt harg_c)).mul (hs_c v hv)
    have hsub1 : Icc (-cap₀) (-3 * t / 2) ⊆ Icc (-cap₀) 0 := Icc_subset_Icc_right (by linarith only [ht0])
    have hsub2 : Icc (-3 * t / 2) (-t / 2) ⊆ Icc (-cap₀) 0 := Icc_subset_Icc (by linarith only [h3t]) (by linarith only [ht0])
    have hsub3 : Icc (-t / 2) 0 ⊆ Icc (-cap₀) 0 := Icc_subset_Icc_left (by linarith only [ht.2, ht0])
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_I.mono hsub1).intervalIntegrable_of_Icc (by linarith only [h3t]))
      ((hcont_I.mono hsub2).intervalIntegrable_of_Icc (by linarith only [ht0]))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_I.mono (Icc_subset_Icc_right (by linarith only [ht0]))).intervalIntegrable_of_Icc (by linarith only [h3t, ht0]))
      ((hcont_I.mono hsub3).intervalIntegrable_of_Icc (by linarith only [ht0]))
    have hcore_eq : (∫ v in (-3 * t / 2)..(-t / 2), I_v t v) = T_core t := by
      let Θ := depthPower t / 2
      have hll_lo : localLevel t (-Θ) = -3 * t / 2 := by dsimp only [Θ]; unfold localLevel depthPower; field_simp [hsq_t.ne']; ring
      have hll_hi : localLevel t Θ = -t / 2 := by dsimp only [Θ]; unfold localLevel depthPower; field_simp [hsq_t.ne']; ring
      have hch : (∫ θ in (-Θ)..Θ, I_v t (localLevel t θ) * (1 / √t)) =
          ∫ v in (-3 * t / 2)..(-t / 2), I_v t v := by
        have h1 : (∫ θ in (-Θ)..Θ, I_v t (-t + θ / √t)) = √t * ∫ u in (-Θ / √t)..(Θ / √t), I_v t (-t + u) := by
          simpa only [smul_eq_mul] using
            intervalIntegral.integral_comp_div (fun u => I_v t (-t + u)) hsq_t.ne' (a := -Θ) (b := Θ)
        have h2 := intervalIntegral.integral_comp_add_left (I_v t) (-t) (a := -Θ / √t) (b := Θ / √t)
        have hlo : -t + -Θ / √t = -3 * t / 2 := by dsimp only [Θ]; unfold depthPower; field_simp [hsq_t.ne']; ring
        have hhi : -t + Θ / √t = -t / 2 := by dsimp only [Θ]; unfold depthPower; field_simp [hsq_t.ne']; ring
        rw [hlo, hhi] at h2
        rw [← h2]
        calc (∫ θ in (-Θ)..Θ, I_v t (localLevel t θ) * (1 / √t))
            = (∫ θ in (-Θ)..Θ, I_v t (-t + θ / √t)) * (1 / √t) := by
                rw [intervalIntegral.integral_mul_const]; rfl
          _ = (√t * ∫ u in (-Θ / √t)..(Θ / √t), I_v t (-t + u)) * (1 / √t) := by rw [h1]
          _ = ∫ u in (-Θ / √t)..(Θ / √t), I_v t (-t + u) := by field_simp [hsq_t.ne']
      dsimp only [T_core]; unfold coreInt ScaledBox.I_fn
      calc (∫ v in (-3 * t / 2)..(-t / 2), I_v t v)
          = ∫ θ in (-Θ)..Θ, I_v t (localLevel t θ) * (1 / √t) := hch.symm
        _ = ∫ θ in (-Θ)..Θ, (1 / (2 * √2)) *
              Φ ((delta * √t, sb.Y_ind a ((delta * √t, tau t), θ)), (tau t * θ, a)) *
              sb.K_ind a ((delta * √t, tau t), θ) := by
            refine intervalIntegral.integral_congr fun θ hθ => ?_
            have hΘ_nn : 0 ≤ Θ := by dsimp only [Θ]; unfold depthPower; positivity
            rw [uIcc_of_le (by linarith only [hΘ_nn])] at hθ
            have hθ_abs : |θ| ≤ depthPower t / 2 := abs_le.mpr hθ
            have hY := sb.Y_ind_agree_shot shape control arc ht2 h3t hd hrt ha_a0 hθ_abs
            have hK := sb.K_ind_agree_localPulse shape control box₀ arc ht2 h3t hd hrt ha_a0 hθ_abs
            have hw_eq : 1 + localLevel t θ / t = tau t * θ := by
              unfold localLevel tau; field_simp [ht0.ne', hsq_t.ne']; ring
            have hs_eq : sensitivity fast slow fold delta a cap₀ t (localLevel t θ) = t * sb.K_ind a ((delta * √t, tau t), θ) := by
              rw [← hK]; unfold localPulse; field_simp [ht0.ne']
            have hpref : (1 / (2 * √(2 * t))) * (t / √t) = 1 / (2 * √2) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have hsq2 : (0 : ℝ) < √2 := Real.sqrt_pos_of_pos (by norm_num)
              field_simp [hsq_t.ne', hsq2.ne']
              exact (Real.sq_sqrt ht0.le).symm
            dsimp only [I_v]
            rw [show shot fast slow fold delta cap₀ (t, a) (localLevel t θ) / √t = localPath t (shot fast slow fold delta cap₀ (t, a)) θ from rfl,
              hY, hw_eq, hs_eq]
            rw [show (1 / (2 * √(2 * t))) * Φ ((delta * √t, sb.Y_ind a ((delta * √t, tau t), θ)), (tau t * θ, a)) *
                (t * sb.K_ind a ((delta * √t, tau t), θ)) * (1 / √t) =
              ((1 / (2 * √(2 * t))) * (t / √t)) * Φ ((delta * √t, sb.Y_ind a ((delta * √t, tau t), θ)), (tau t * θ, a)) *
                sb.K_ind a ((delta * √t, tau t), θ) by ring, hpref]
    have hA_eq_int : A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀ t =
        ∫ v in (-cap₀)..0, I_v t v := by
      unfold A_factor; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => by dsimp only [I_v]; ring
    rw [hA_eq_int, ← hcore_eq]; linarith only [ha1, ha2]
  have htr_s := htr delta a s' hd ha_a0 hs4 hr_lt
  have h1v_s := h1v delta a s' hd ha_a0 hs4 hr_lt
  have h2v_s := h2v delta a s' hd ha_a0 hs4 hr_lt
  have hIauto_cd : ContDiffAt ℝ 2 (fun t => I_auto s Φ (delta * √t) a) s' :=
    ((I_auto_contDiff s hΦ.1 a).of_le (by decide)).contDiffAt.comp s' (contDiffAt_const.mul (contDiffAt_id.sqrt hs0.ne'))
  let f_tr : ℝ → ℝ := fun t => coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) - I_auto s Φ (delta * √t) a
  let f_1 : ℝ → ℝ := fun t => tau t * ∫ θ in (-(depthPower t / 2))..(depthPower t / 2),
    deriv (fun τ' => sb.I_fn Φ a (delta * √t, τ') θ) 0
  let f_2 : ℝ → ℝ := fun t => T_core t - coreInt sb Φ a (delta * √t) 0 (depthPower t / 2) - f_1 t
  have hf_tr_cd : ContDiffAt ℝ 2 f_tr s' := by
    have hc_cd : ContDiffAt ℝ 2 (fun t => coreInt sb Φ a (delta * √t) 0 (depthPower t / 2)) s' := by
      have hsq : ContDiffAt ℝ 2 Real.sqrt s' := contDiffAt_id.sqrt hs0.ne'
      have hdp : ContDiffAt ℝ 2 depthPower s' := contDiffAt_id.mul hsq
      exact ((coreInt_contDiff sb shape control hΦ.1 a).of_le (by decide)).contDiffAt.comp s'
        (((contDiffAt_const.mul hsq).prodMk contDiffAt_const).prodMk (hdp.div_const 2))
    exact hc_cd.sub hIauto_cd
  have hcore_cd : ContDiffAt ℝ 2 T_core s' := by
    have heq : T_core = fun t => f_2 t + f_1 t + (f_tr t + I_auto s Φ (delta * √t) a) := by
      funext t; dsimp only [f_2, f_1, f_tr]; ring
    rw [heq]; exact (h2v_s.1.add h1v_s.1).add (hf_tr_cd.add hIauto_cd)
  have hA_cd : ContDiffAt ℝ 2 (A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀) s' :=
    ((htail_s.1.add hcore_cd).add htail_s.2.1).congr_of_eventuallyEq hsplit_ev
  refine ⟨hA_cd, fun k hk => ?_⟩
  have hdiff_ev : (fun t => A_factor (fast := fast) (slow := slow) (fold := fold) Φ delta a cap₀ t - I_auto s Φ (delta * √t) a) =ᶠ[𝓝 s']
      fun t => (T_left t + T_right t) + (f_tr t + (f_1 t + f_2 t)) :=
    hsplit_ev.mono fun t ht => by dsimp only; rw [ht]; dsimp only [f_tr, f_1, f_2]; ring
  rw [(logOp_iter_congr hdiff_ev k).eq_of_nhds,
    logOp_iter_add_cd (f := fun t => T_left t + T_right t) (g := fun t => f_tr t + (f_1 t + f_2 t))
      (htail_s.1.add htail_s.2.1) (hf_tr_cd.add (h1v_s.1.add h2v_s.1)) hk,
    logOp_iter_add_cd (f := T_left) (g := T_right) htail_s.1 htail_s.2.1 hk,
    logOp_iter_add_cd (f := f_tr) (g := fun t => f_1 t + f_2 t) hf_tr_cd (h1v_s.1.add h2v_s.1) hk,
    logOp_iter_add_cd (f := f_1) (g := f_2) h1v_s.1 h2v_s.1 hk]
  have htail_tau : C_tail * Real.exp (-(small / 16 * depthPower s')) ≤ C_tail * K_abs * (tau s') ^ 2 := by
    have hdp_pos : 0 < depthPower s' := by unfold depthPower; positivity
    have hp := pow_mul_exp_neg_le_div 2 (c := small / 16) (x := depthPower s') (by positivity) hdp_pos.le
    have hdiv : Real.exp (-(small / 16 * depthPower s')) ≤ K_abs * (1 / (depthPower s') ^ 2) := by
      dsimp only [K_abs]; rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hdp_pos)]; linarith only [hp]
    have htau2 : 1 / (depthPower s') ^ 2 = (tau s') ^ 2 := by unfold tau depthPower; rw [div_pow, one_pow]
    rw [htau2] at hdiv
    exact (mul_le_mul_of_nonneg_left hdiv hC_tail.le).trans_eq (by ring)
  have hτ_pos : 0 < tau s' := by unfold tau; positivity
  have hlin_nn : 0 ≤ delta * √s' * tau s' := by positivity
  have htri : |logOp^[k] T_left s' + logOp^[k] T_right s' +
      (logOp^[k] f_tr s' + (logOp^[k] f_1 s' + logOp^[k] f_2 s'))| ≤
      (|logOp^[k] T_left s'| + |logOp^[k] T_right s'|) +
      |logOp^[k] f_tr s'| + |logOp^[k] f_1 s'| + |logOp^[k] f_2 s'| := by
    have h1 := abs_add_le (logOp^[k] T_left s' + logOp^[k] T_right s') (logOp^[k] f_tr s' + (logOp^[k] f_1 s' + logOp^[k] f_2 s'))
    have h2 := abs_add_le (logOp^[k] T_left s') (logOp^[k] T_right s')
    have h3 := abs_add_le (logOp^[k] f_tr s') (logOp^[k] f_1 s' + logOp^[k] f_2 s')
    have h4 := abs_add_le (logOp^[k] f_1 s') (logOp^[k] f_2 s')
    linarith only [h1, h2, h3, h4]
  have hT : |logOp^[k] T_left s'| + |logOp^[k] T_right s'| ≤ C_tail * K_abs * (tau s') ^ 2 :=
    (htail_s.2.2 k hk).trans htail_tau
  have hTr : |logOp^[k] f_tr s'| ≤ C_tr * (tau s') ^ 2 := htr_s k hk
  have h1b : |logOp^[k] f_1 s'| ≤ C_1 * (delta * √s' * tau s') := h1v_s.2 k hk
  have h2b : |logOp^[k] f_2 s'| ≤ C_2 * (tau s') ^ 2 := h2v_s.2 k hk
  have hK_abs_nn : 0 ≤ K_abs := by dsimp only [K_abs]; positivity
  have hsum : (|logOp^[k] T_left s'| + |logOp^[k] T_right s'|) +
      |logOp^[k] f_tr s'| + |logOp^[k] f_1 s'| + |logOp^[k] f_2 s'| ≤
      (C_tail * K_abs + C_tr + C_1 + C_2) * (delta * √s' * tau s' + (tau s') ^ 2) := by
    have ha : 0 ≤ (C_tail * K_abs + C_tr + C_2) * (delta * √s' * tau s') :=
      mul_nonneg (by nlinarith only [hC_tail, hK_abs_nn, hC_tr, hC_2]) hlin_nn
    have hb : 0 ≤ C_1 * (tau s') ^ 2 := mul_nonneg (by linarith only [hC_1]) (sq_nonneg _)
    linarith only [hT, hTr, h1b, h2b, ha, hb]
  exact (htri.trans hsum).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end FirstAndSecondVar

end LongestPeriod.Passage

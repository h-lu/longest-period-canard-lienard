module

public import Canard.PeakOrdering
public import Canard.SingleStrand
public import Canard.Competition

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Metric
namespace LongestPeriod
open Passage Competitor Blowup

/-- **Theorem 1** (`paper/results.tex`, `\label{th:main}`):
Under `(H1)`, `(H2)`, the fold normalization `(1.3)`, and finite order `(1.7)` with `B > 0`,
there exist a fixed neighborhood radius `radius > 0`, a uniform constant `cost > 0`, and a
maximizing family `(biases, periods, minima, traces)` such that for every sufficiently small
`eps > 0`:
1. All periodic orbit pairs within `radius` of `(0, Γ)` lie on a single `SmoothStrand`
   (and admit a `SectionChart`).
2. Inside `radius`, `T` has at most three critical pairs counted with multiplicity
   (each of multiplicity `1` or `2`, exact `List` with `Nodup` and sum `≤ 3`) and
   between one and two local maxima (exact `List` with `Nodup`, `1 ≤ length ≤ 2`),
   each hyperbolic with `T_a = 0`, `T_{aa} < 0` on its bias continuation and simple.
3. The pair `(biases eps, traces eps, periods eps)` lies in `radius`, is a simple
   nondegenerate local maximum, and uniquely attains the largest period in `radius`.
4. Under `Gaps`, it uniquely maximizes `T` among all periodic orbits for `bias ∈ [lower, upper]`.
5. Every critical pair in `radius` satisfies the uniform period expansion `(1.8)` with error `≤ cost`,
   and all critical pairs converge uniformly to `(0, Γ)` (and their lifts to `liftedLimit`) as `eps → 0⁺`.
6. When `order = 0`, `(biases eps, traces eps, periods eps)` is the unique critical pair in `radius`,
   `minima eps` is the leftmost `x`-coordinate of `traces eps`, and
   `(fold - minima eps)^3 ~ eps * log(1 / eps)`. -/
theorem theorem_one {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ radius > 0, ∃ cost > 0,
      ∃ (biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
        (∀ᶠ eps in 𝓝[>] (0 : ℝ),
          separation fast fold height (biases eps) (traces eps) < radius ∧
          Cycle (field fast slow eps (biases eps)) (traces eps) (periods eps) ∧
          IsLeast (Prod.fst '' traces eps) (minima eps) ∧
          NondegBiasMax fast slow eps (biases eps) (traces eps) (periods eps) ∧
          Multiplicity fast slow eps (biases eps) (traces eps) (periods eps) 1 ∧
          (∃ strand, SmoothStrand fast slow lower upper eps strand ∧
            ∀ pair : PairSpace, dist pair (transition inputs.shape) < radius → ∀ duration,
              Cycle (field fast slow eps pair.1) pair.2 duration → pair ∈ strand) ∧
          (∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
            separation fast fold height bias orbit < radius →
            ∃ curve, SectionChart fast slow eps bias orbit duration curve) ∧
          (∃ L : List ((ℝ × Set Plane × ℝ) × ℕ),
            (∀ bias orbit duration,
              (Critical fast slow eps bias orbit duration ∧
                separation fast fold height bias orbit < radius) ↔
              ∃ m, ((bias, orbit, duration), m) ∈ L) ∧
            (∀ p ∈ L, p.2 = 1 ∨ p.2 = 2) ∧
            (∀ p ∈ L, Multiplicity fast slow eps p.1.1 p.1.2.1 p.1.2.2 p.2) ∧
            L.Nodup ∧ (L.map Prod.snd).sum ≤ 3) ∧
          (∃ M : List (ℝ × Set Plane × ℝ),
            (∀ bias orbit duration,
              (LocalMaxPair fast slow eps bias orbit duration ∧
                separation fast fold height bias orbit < radius) ↔
              (bias, orbit, duration) ∈ M) ∧
            M.Nodup ∧ 1 ≤ M.length ∧ M.length ≤ 2 ∧
            (∀ p ∈ M, NondegBiasMax fast slow eps p.1 p.2.1 p.2.2 ∧
              Multiplicity fast slow eps p.1 p.2.1 p.2.2 1)) ∧
          (∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
            separation fast fold height bias orbit < radius →
            Defeats (periods eps) (biases eps) (traces eps) duration bias orbit) ∧
          (∀ bias orbit duration, Critical fast slow eps bias orbit duration →
            separation fast fold height bias orbit < radius →
            |duration - periodModel fast slow fold height (cubeRoot eps)| ≤ cost)) ∧
        (Gaps fast slow fold height lower →
          ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ orbit duration,
            Cycle (field fast slow eps bias) orbit duration →
            Defeats (periods eps) (biases eps) (traces eps) duration bias orbit) ∧
        (∀ tol > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
          Critical fast slow eps bias orbit duration →
          separation fast fold height bias orbit < radius →
          separation fast fold height bias orbit < tol ∧
          hausdorffDist (liftSet fold height eps orbit) (liftedLimit fast fold height) < tol) ∧
        (order = 0 →
          (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
            Cycle (field fast slow eps bias) orbit duration →
            separation fast fold height bias orbit < radius →
            (Critical fast slow eps bias orbit duration ↔
              bias = biases eps ∧ orbit = traces eps ∧ duration = periods eps)) ∧
          (fun eps => (fold - minima eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps))) := by
  classical
  -- Single shared `deep_periods` construction for all clauses.
  obtain ⟨route, laps, threshold, depth, size, cost, recog, window, boundary, hbd_pos, covers⟩ :=
    deep_periods inputs
  obtain ⟨r1, hr1, hstrand⟩ := covers.strands hbd_pos inputs window
  obtain ⟨r2, hr2, cover⟩ := recog.cover inputs.shape inputs.bias inputs.units threshold window.deep
  obtain ⟨labels, longest⟩ := window.choose_maximum
  let biases : ℝ → ℝ := fun eps => biasAt laps (cubeRoot eps) (labels eps)
  let periods : ℝ → ℝ := fun eps => route.periodAt laps (cubeRoot eps) (labels eps)
  let minima : ℝ → ℝ := fun eps =>
    route.leftmost (cubeRoot eps) (laps (cubeRoot eps, labels eps))
  let traces : ℝ → Set Plane := fun eps => route.traceAt laps (cubeRoot eps) (labels eps)
  -- Build `Competition` on the exact same `(route, laps, window, covers)`.
  have family := window.family (eps := id) (labels := labels) tendsto_id
    (longest.mono fun _ best => best.1)
    (longest.mono fun _ best => best.local_max.deriv_eq_zero) recog.atlas inputs
  have expansion : (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps))
      =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound cost ?_
    filter_upwards [longest, window.works] with eps best ready
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using (ready _ best.1).2.2.2 best.local_max.deriv_eq_zero
  have comp : Competition route laps lower upper threshold depth labels biases periods minima traces := by
    refine ⟨family, longest.mono fun _ best => ⟨best, rfl, rfl, rfl⟩, expansion, ?_⟩
    have near := nearby_cluster inputs.shape inputs.bias
    have all := shallow_loses inputs.shape inputs.bias inputs.units hbd_pos expansion
    filter_upwards [covers, all, near.small.eventually longest,
      near.small.eventually (window.maximum_peaks inputs)] with sample covered deep best peaks
    rcases lt_or_ge sample.duration (periods sample.eps) with short | long
    · exact Or.inl short
    obtain ⟨label, big, hit⟩ := deep long
    obtain ⟨inside, rep⟩ := covered label big hit
    have upper : sample.duration ≤ periods sample.eps := rep.2.2.symm.trans_le (best.2 inside)
    have winner : LongestLabel route laps threshold depth sample.eps label :=
      ⟨inside, fun _ mem => (best.2 mem).trans (long.trans_eq rep.2.2.symm)⟩
    refine Or.inr ⟨le_antisymm upper long, label, winner, rep, ?_⟩
    rw [← rep.1, ← rep.2.1, ← rep.2.2]
    exact peaks _ winner
  obtain ⟨r3, hr3, hcomp_within⟩ := comp.within inputs.shape inputs.bias
  -- Build `LabelCriticalSummary` and `PeakOrdering` on the same `(route, laps, window)`.
  obtain ⟨s⟩ := FoldSplit.exists_of_localData inputs
  obtain ⟨sb⟩ := exists_scaledBox inputs.shape inputs.bias inputs.units s
  obtain ⟨terms, series, _⟩ := recog.atlas.expansion inputs.shape inputs.bias
  obtain ⟨fac⟩ := s.exists_factorData inputs.shape inputs.bias terms
  have summary : LabelCriticalSummary route laps (s.periodPoly terms) threshold depth :=
    Assembled.label_critical_count recog.atlas inputs s sb series fac window
  have hcount := Assembled.critical_count_of_window inputs window cover (s.periodPoly terms) summary
  have hdistinct := Assembled.two_peaks_distinct_heights recog.atlas inputs s sb series fac window summary
  -- Optional `order = 0` radius and family.
  have hzero_opt : ∃ r0 > 0,
      (∀ h0 : order = 0,
        ∃ (biases0 periods0 minima0 : ℝ → ℝ) (traces0 : ℝ → Set Plane),
          (∀ᶠ eps in 𝓝[>] (0 : ℝ),
            separation fast fold height (biases0 eps) (traces0 eps) < r0 ∧
            Critical fast slow eps (biases0 eps) (traces0 eps) (periods0 eps) ∧
            IsLeast (Prod.fst '' traces0 eps) (minima0 eps) ∧
            ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
              separation fast fold height bias orbit < r0 →
              Defeats (periods0 eps) (biases0 eps) (traces0 eps) duration bias orbit ∧
              (Critical fast slow eps bias orbit duration ↔
                bias = biases0 eps ∧ orbit = traces0 eps ∧ duration = periods0 eps)) ∧
          (fun eps => (fold - minima0 eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps))) := by
    by_cases h0 : order = 0
    · subst h0
      obtain ⟨_, b0, p0, m0, t0, peak0, _, ⟨r0, hr0, hev0⟩, _⟩ := zero_order_critical inputs
      refine ⟨r0, hr0, fun _ => ⟨b0, p0, m0, t0, ?_, peak0.cubicLaw⟩⟩
      filter_upwards [hev0, peak0.actual] with eps ⟨hsep, hcr, _, hall⟩ hact
      exact ⟨hsep, hcr, hact.2.2.2, hall⟩
    · exact ⟨1, one_pos, fun h => (h0 h).elim⟩
  obtain ⟨r0, hr0, hzero_spec⟩ := hzero_opt
  let radius : ℝ := min (min r1 (min r2 r3)) r0
  have hrad_pos : 0 < radius := lt_min (lt_min hr1 (lt_min hr2 hr3)) hr0
  have hrad_r1 : radius ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad_r2 : radius ≤ r2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrad_r3 : radius ≤ r3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrad_r0 : radius ≤ r0 := min_le_right _ _
  -- Every critical label in `labelSet` eventually lies strictly inside `radius` of `(0, Γ)`.
  have hcrit_sep' : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ labelSet threshold depth (cubeRoot eps),
      deriv (route.periodAt laps (cubeRoot eps)) t = 0 →
      separation fast fold height (biasAt laps (cubeRoot eps) t) (route.traceAt laps (cubeRoot eps) t) < radius := by
    let Pts := {p : ℝ × ℝ // 0 < p.1 ∧ p.2 ∈ labelSet threshold depth (cubeRoot p.1) ∧
      deriv (route.periodAt laps (cubeRoot p.1)) p.2 = 0}
    let param : Pts → ℝ := fun p => p.val.1
    have small : Tendsto param (comap param (𝓝[>] 0)) (𝓝[>] 0) := tendsto_comap
    have fam := window.family small (labels := fun p : Pts => p.val.2)
      (.of_forall fun p => p.property.2.1) (.of_forall fun p => p.property.2.2) recog.atlas inputs
    have hsep_lim : Tendsto (fun p : Pts => separation fast fold height
        (biasAt laps (cubeRoot (param p)) p.val.2) (route.traceAt laps (cubeRoot (param p)) p.val.2))
        (comap param (𝓝[>] 0)) (𝓝 0) := by
      simpa only [separation, abs_zero, max_self] using fam.bias.abs.max fam.planar
    filter_upwards [self_mem_nhdsWithin, eventually_comap.mp (hsep_lim.eventually_lt_const hrad_pos)]
      with eps heps h t ht hz
    exact h ⟨(eps, t), heps, ht, hz⟩ rfl
  -- Helper: upgrade `Winner` to strict `Defeats` using `two_peaks_distinct_heights`.
  have hlong_uniq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ label,
      LongestLabel route laps threshold depth eps label → label = labels eps := by
    filter_upwards [longest, hdistinct] with eps best hne label hlab
    rcases lt_trichotomy label (labels eps) with hlt | heq | hgt
    · have hp_eq : route.periodAt laps (cubeRoot eps) label = route.periodAt laps (cubeRoot eps) (labels eps) :=
        le_antisymm (best.2 hlab.1) (hlab.2 best.1)
      exact (hne label hlab.1 (labels eps) best.1 hlt hlab.local_max best.local_max hp_eq).elim
    · exact heq
    · have hp_eq : route.periodAt laps (cubeRoot eps) (labels eps) = route.periodAt laps (cubeRoot eps) label :=
        le_antisymm (hlab.2 best.1) (best.2 hlab.1)
      exact (hne (labels eps) best.1 label hlab.1 hgt best.local_max hlab.local_max hp_eq).elim
  have hwin_defeats (eps bias duration : ℝ) (orbit : Set Plane)
      (huniq : ∀ label, LongestLabel route laps threshold depth eps label → label = labels eps)
      (hwin : Winner route laps threshold depth eps (periods eps) bias orbit duration) :
      Defeats (periods eps) (biases eps) (traces eps) duration bias orbit := by
    rcases hwin with hlt | ⟨heq_t, label, hlab, hrep, _⟩
    · exact Or.inl hlt
    · have hle := huniq label hlab
      subst hle
      exact Or.inr ⟨hrep.1, hrep.2.1, heq_t.symm⟩
  -- Main eventual conjunction.
  refine ⟨radius, hrad_pos, cost, window.bounded, biases, periods, minima, traces, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, window.works, longest, family.actual,
      family.separation_limit.eventually_lt_const hrad_pos, hstrand,
      window.classifies cover inputs, hcount, hcomp_within, hlong_uniq, hcrit_sep']
      with eps (heps : 0 < eps) hworks hbest hact hsep_best ⟨strand, hsm, _, hsub_str⟩ hclass
        ⟨hcharts, ⟨L0, hL0_cov, hL0_val, hL0_12, hL0_mult, hL0_nd, hL0_sum⟩, hmax_nd, hmax_12⟩
        ⟨_, hwin_in⟩ huniq hcsep
    have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
    have hchart_at (t : ℝ) (ht : t ∈ labelSet threshold depth (cubeRoot eps)) :=
      (hworks t ht).1.section_chart inputs.shape inputs.bias heps hδ (window.high.trans ht.1)
    have hinj : InjOn (biasAt laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) :=
      projected_injective (fun t ht => (hworks t ht).1)
    -- Main maximizer properties.
    have hmax_best : LocalMaxPair fast slow eps (biases eps) (traces eps) (periods eps) :=
      (SectionChart.localMax_iff (hchart_at (labels eps) hbest.1) inputs.shape inputs.bias).mpr hbest.local_max
    have hnd_best := hmax_nd (biases eps) (traces eps) (periods eps) hmax_best (hsep_best.trans_le hrad_r2)
    refine ⟨hsep_best, hact.2.1, hact.2.2.2, hnd_best.1, hnd_best.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨strand, hsm, fun pair hdist duration cyc =>
        hsub_str pair (hdist.trans_le hrad_r1) duration cyc⟩
    · exact fun bias orbit duration cyc hsep => hcharts bias orbit duration cyc (hsep.trans_le hrad_r2)
    · -- Exact critical pair list `L` inside `radius` (filter `L0` to `separation < radius`).
      let L := L0.filter fun p => decide (separation fast fold height p.1.1 p.1.2.1 < radius)
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · intro bias orbit duration
        constructor
        · rintro ⟨hcr, hsep⟩
          obtain ⟨m, hm⟩ := hL0_cov bias orbit duration hcr (hsep.trans_le hrad_r2)
          exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hsep]⟩⟩
        · rintro ⟨m, hm⟩
          have ⟨hm0, hdec⟩ := List.mem_filter.mp hm
          have hsep : separation fast fold height bias orbit < radius := of_decide_eq_true hdec
          have hcrit0 : Critical fast slow eps bias orbit duration := by
            have := (hL0_mult ((bias, orbit, duration), m) hm0)
            obtain ⟨curve, arc, hord⟩ := this
            exact ⟨curve, arc, by simpa using hord.2.1 0 hord.1⟩
          exact ⟨hcrit0, hsep⟩
      · intro p hp; exact hL0_12 p (List.mem_filter.mp hp).1
      · intro p hp; exact hL0_mult p (List.mem_filter.mp hp).1
      · exact hL0_nd.filter _
      · have hsub_sum : ∀ {l1 l2 : List ℕ}, l1.Sublist l2 → l1.sum ≤ l2.sum := by
          intro l1 l2 hs
          induction hs with
          | slnil => rfl
          | cons _ _ ih => simp only [List.sum_cons]; omega
          | cons_cons _ _ ih => simp only [List.sum_cons]; omega
        exact (hsub_sum ((List.filter_sublist).map Prod.snd)).trans hL0_sum
    · -- Exact local maximum list `M` inside `radius`.
      rcases hmax_12 with ⟨t1, ht1_mem, ht1_max, huniq1⟩ | ⟨s1, hs1_mem, s2, hs2_mem, hs12, hs1_max, hs2_max, huniq12⟩
      · have ht1_eq : t1 = labels eps := by
          exact (huniq1 (labels eps) hbest.1 hbest.local_max).symm
        subst ht1_eq
        refine ⟨[(biases eps, traces eps, periods eps)], ?_, List.nodup_singleton _, by simp, by simp, ?_⟩
        · intro bias orbit duration
          constructor
          · rintro ⟨hmp, hsep⟩
            obtain ⟨_, _, t, ht, _, rfl, rfl, rfl⟩ := (hclass _ _ _ hmp.critical.cycle (hsep.trans_le hrad_r2)).2 hmp.critical
            have hmt := (SectionChart.localMax_iff (hchart_at t ht) inputs.shape inputs.bias).mp hmp
            rw [huniq1 t ht hmt]; simp [biases, traces, periods]
          · intro hmem
            simp only [List.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl⟩
            exact ⟨hmax_best, hsep_best⟩
        · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hnd_best
      · let p1 := (biasAt laps (cubeRoot eps) s1, route.traceAt laps (cubeRoot eps) s1, route.periodAt laps (cubeRoot eps) s1)
        let p2 := (biasAt laps (cubeRoot eps) s2, route.traceAt laps (cubeRoot eps) s2, route.periodAt laps (cubeRoot eps) s2)
        have hm1 : LocalMaxPair fast slow eps p1.1 p1.2.1 p1.2.2 :=
          (SectionChart.localMax_iff (hchart_at s1 hs1_mem) inputs.shape inputs.bias).mpr hs1_max
        have hm2 : LocalMaxPair fast slow eps p2.1 p2.2.1 p2.2.2 :=
          (SectionChart.localMax_iff (hchart_at s2 hs2_mem) inputs.shape inputs.bias).mpr hs2_max
        have hsep1 : separation fast fold height p1.1 p1.2.1 < radius :=
          hcsep s1 hs1_mem hs1_max.deriv_eq_zero
        have hsep2 : separation fast fold height p2.1 p2.2.1 < radius :=
          hcsep s2 hs2_mem hs2_max.deriv_eq_zero
        have hne12 : p1 ≠ p2 := fun heq => hs12.ne (hinj hs1_mem hs2_mem (congrArg Prod.fst heq))
        refine ⟨[p1, p2], ?_, ?_, by simp, by simp, ?_⟩
        · intro bias orbit duration
          constructor
          · rintro ⟨hmp, hsep⟩
            obtain ⟨_, _, t, ht, _, rfl, rfl, rfl⟩ := (hclass _ _ _ hmp.critical.cycle (hsep.trans_le hrad_r2)).2 hmp.critical
            have hmt := (SectionChart.localMax_iff (hchart_at t ht) inputs.shape inputs.bias).mp hmp
            rcases huniq12 t ht hmt with rfl | rfl <;> simp [p1, p2]
          · intro hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · rw [show bias = p1.1 from congrArg Prod.fst h,
                show orbit = p1.2.1 from congrArg (fun q => q.2.1) h,
                show duration = p1.2.2 from congrArg (fun q => q.2.2) h]
              exact ⟨hm1, hsep1⟩
            · rw [show bias = p2.1 from congrArg Prod.fst h,
                show orbit = p2.2.1 from congrArg (fun q => q.2.1) h,
                show duration = p2.2.2 from congrArg (fun q => q.2.2) h]
              exact ⟨hm2, hsep2⟩
        · simp [hne12]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hmax_nd p1.1 p1.2.1 p1.2.2 hm1 (hsep1.trans_le hrad_r2)
          · exact hmax_nd p2.1 p2.2.1 p2.2.2 hm2 (hsep2.trans_le hrad_r2)
    · -- Local unique maximizer inside `radius`.
      intro bias orbit duration cyc hsep
      have hb_in : bias ∈ Icc lower upper := by
        have habs : |bias| < r3 := (le_max_left _ _).trans_lt (hsep.trans_le hrad_r3)
        -- We get `bias ∈ Icc lower upper` from `hwin_in`? Wait: check `r3` vs `lower`/`upper`!
        have := (hclass bias orbit duration cyc (hsep.trans_le hrad_r2)).1
        obtain ⟨curve, chart⟩ := this
        -- `SectionChart` doesn't expose `Icc lower upper`, use `hstrand`? No, `SmoothStrand.regular`!
        have hmem_pair : (bias, compactTrace orbit) ∈ strand :=
          hsub_str (bias, compactTrace orbit) (by
            rw [PairSpace.separation inputs.shape, cyc.trace_eq]; exact hsep.trans_le hrad_r1) duration
            (by rw [cyc.trace_eq]; exact cyc)
        exact Ioo_subset_Icc_self (hsm.regular hmem_pair).1
      exact hwin_defeats eps bias duration orbit huniq
        (hwin_in bias hb_in orbit duration cyc (hsep.trans_le hrad_r3))
    · -- Uniform period expansion `(1.8)` on all critical pairs inside `radius`.
      intro bias orbit duration hcr hsep
      exact ((hclass bias orbit duration hcr.cycle (hsep.trans_le hrad_r2)).2 hcr).2.1
  · -- Global unique maximizer on `Icc lower upper` under `Gaps`.
    intro gaps
    filter_upwards [comp.global inputs.shape inputs.bias gaps, hlong_uniq] with eps hglob huniq
    intro bias hb orbit duration cyc
    exact hwin_defeats eps bias duration orbit huniq (hglob bias hb orbit duration cyc)
  · -- Uniform convergence of all critical pairs in `radius` to `(0, Γ)` and `liftedLimit`.
    intro tol htol
    filter_upwards [window.uniform_limits recog.atlas inputs cover htol] with eps hlim
    intro bias orbit duration hcr hsep
    exact hlim bias orbit duration hcr (hsep.trans_le hrad_r2)
  · -- Special case `order = 0`.
    intro h0
    obtain ⟨b0, p0, m0, t0, hev0, hlaw0⟩ := hzero_spec h0
    have hmatch : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        biases eps = b0 eps ∧ traces eps = t0 eps ∧ periods eps = p0 eps ∧ minima eps = m0 eps := by
      filter_upwards [self_mem_nhdsWithin, family.actual, family.separation_limit.eventually_lt_const hrad_pos,
        window.works, longest, hev0] with eps (heps : 0 < eps) hact hsep hworks hbest ⟨hsep0, hcr0, hmin0, hall0⟩
      have hδ : 0 < cubeRoot eps := Real.rpow_pos_of_pos heps _
      have hcr_best : Critical fast slow eps (biases eps) (traces eps) (periods eps) := by
        have hch := (hworks (labels eps) hbest.1).1.section_chart inputs.shape inputs.bias
          heps hδ (window.high.trans hbest.1.1)
        exact (hch.critical_iff inputs.shape inputs.bias).mpr hbest.local_max.deriv_eq_zero
      have heq := (hall0 (biases eps) (traces eps) (periods eps) hact.2.1 (hsep.trans_le hrad_r0)).2.mp hcr_best
      have hm_eq : minima eps = m0 eps := by
        have h1 : IsLeast (Prod.fst '' traces eps) (minima eps) := hact.2.2.2
        rw [heq.2.1] at h1; exact h1.unique hmin0
      exact ⟨heq.1, heq.2.1, heq.2.2, hm_eq⟩
    refine ⟨?_, hlaw0.congr' (hmatch.mono fun _ h => by simp only [Pi.sub_apply, h.2.2.2]) EventuallyEq.rfl⟩
    filter_upwards [hev0, hmatch] with eps ⟨_, _, _, hall0⟩ ⟨hb, ht, hp, _⟩
    intro bias orbit duration cyc hsep
    rw [hb, ht, hp]
    exact (hall0 bias orbit duration cyc (hsep.trans_le hrad_r0)).2

end LongestPeriod

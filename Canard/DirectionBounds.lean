module

public import Canard.CrossingSegment

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage

variable {fast slow path rate : ℝ → ℝ} {fold height lower upper step bound span base delta bias cap : ℝ}

theorem fence_above (growth : 0 < step) (enough : 6 < bound + step * span) (length : 0 ≤ span)
    (eq : ∀ time ∈ Icc 0 span, HasDerivAt path (rate time) time)
    (push : ∀ time ∈ Icc 0 span, bound ≤ path time → step < rate time)
    (small : path span ≤ 6) : path 0 < bound := by
  by_contra! start
  let ramp := fun time : ℝ => bound + step * time
  have diff (time : ℝ) : HasDerivAt ramp step time :=
    (((hasDerivAt_id' time).const_mul step).const_add bound).congr_deriv (mul_one _)
  have initial : ramp 0 ≤ path 0 := by simpa [ramp] using start
  have lowerBound : ramp span ≤ path span := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun _ => step) (B' := rate)
      (HasDerivAt.continuousOn (fun time _ => diff time)) (fun time _ => (diff time).hasDerivWithinAt)
      initial (HasDerivAt.continuousOn eq) (fun time member => (eq time (Ico_subset_Icc_self member)).hasDerivWithinAt)
      ?_ (right_mem_Icc.mpr length)
    intro time member same
    apply push time (Ico_subset_Icc_self member)
    rw [← same]
    exact le_add_of_nonneg_right (mul_nonneg growth.le member.1)
  exact not_lt.mpr (lowerBound.trans small) enough

theorem fence_both (growth : 0 < step) (enough : 6 < bound + step * span) (length : 0 ≤ span)
    (eq : ∀ time ∈ Icc (-span) span, HasDerivAt path (rate time) time)
    (push : ∀ time ∈ Icc (-span) span, bound ≤ |path time| → step < rate time)
    (small : ∀ time ∈ Icc (-span) span, |path time| ≤ 6) : |path 0| < bound := by
  have fwd : Icc 0 span ⊆ Icc (-span) span := Icc_subset_Icc (neg_nonpos.mpr length) le_rfl
  have back (time : ℝ) (member : time ∈ Icc 0 span) : -time ∈ Icc (-span) span :=
    ⟨neg_le_neg member.2, (neg_nonpos.mpr member.1).trans length⟩
  have upperBound := fence_above growth enough length (fun time member => eq time (fwd member))
    (fun time member large => push time (fwd member) (large.trans (le_abs_self _)))
    ((le_abs_self _).trans (small span (fwd (right_mem_Icc.mpr length))))
  have lowerBound := fence_above (path := fun time => -path (-time)) (rate := fun time => rate (-time))
    growth enough length (fun time member => ((eq _ (back time member)).comp time (hasDerivAt_id' time).neg).neg.congr_deriv
      (by simp)) (fun time member large => push _ (back time member) (large.trans (neg_le_abs _)))
    ((neg_le_abs _).trans (small _ (back span (right_mem_Icc.mpr length))))
  rw [neg_zero] at lowerBound
  exact abs_lt.mpr ⟨neg_lt.mp lowerBound, upperBound⟩

theorem range_bound (large : 1 ≤ base) (room : 2 * base ≤ cap) (wide : span ≤ base)
    (above : ∀ depth ∈ Icc 0 cap, |path (-depth)| ≤ wall depth) :
    ∀ time ∈ Icc (-span) span, |localPath base path time| ≤ 6 := by
  intro time member
  have pos := zero_lt_one.trans_le large
  have root := Real.sqrt_pos_of_pos pos
  have size := le_mul_of_one_le_right pos.le (Real.one_le_sqrt.mpr large)
  have low : -base ≤ time / √base := (le_div_iff₀ root).mpr (by linarith [member.1])
  have high : time / √base ≤ base := (div_le_iff₀ root).mpr (by linarith [member.2])
  have near : -localLevel base time ∈ Icc 0 (2 * base) := by
    unfold localLevel
    constructor <;> linarith
  have estimate := (above _ ⟨near.1, near.2.trans room⟩).trans (wall_mono near.2)
  rw [neg_neg] at estimate
  have bound : √(1 + 2 * base) ≤ 2 * √base := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt pos.le]; linarith⟩
  rw [localPath, abs_div, abs_of_pos root, div_le_iff₀ root]
  unfold wall at estimate
  linarith

theorem moving_rates (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (span : ℝ) (growth : 0 < step) :
    ∀ᶠ data : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), ∀ time ∈ Icc (-span) span, ∀ value : ℝ, |value| ≤ 6 →
      -1 + value ^ 2 / 2 - step < slope fast slow fold (moving data.1 data.2.1 data.2.2) time value := by
  let good := {input : (ℝ × ℝ × ℝ) × Plane | -1 + input.2.2 ^ 2 / 2 - step <
    slope fast slow fold (moving input.1.1 input.1.2.1 input.1.2.2) input.2.1 input.2.2}
  have near : {(0, 0, 0)} ×ˢ (Icc (-span) span ×ˢ Icc (-6) 6) ⊆ interior good := by
    rintro ⟨data, time, coord⟩ ⟨same, _⟩
    change data = (0, 0, 0) at same
    subst data
    have smooth := (rhs_smooth shape control).contDiffAt ((domain_open control).mem_nhds
      (show (moving 0 0 0, time, coord) ∈ domain slow fold from by
        change 0 < speed slow fold (moving 0 0 0) coord
        rw [moving, zero_speed units]; norm_num))
    have actual := smooth.continuousAt.snd.comp (x := ((0, 0, 0), time, coord))
      (f := fun input : (ℝ × ℝ × ℝ) × Plane => (moving input.1.1 input.1.2.1 input.1.2.2, input.2))
      (by unfold moving; fun_prop)
    have model : Continuous (fun input : (ℝ × ℝ × ℝ) × Plane => -1 + input.2.2 ^ 2 / 2 - step) := by fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    exact model.continuousAt.eventually_lt actual (by
      simp only [moving, zero_width shape units, zero_mul, add_zero]
      linarith)
  obtain ⟨params, _, opened, _, included, covers, bound⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) isOpen_interior near
  filter_upwards [opened.mem_nhds (included (mem_singleton _))] with data inside
  intro time member value small
  exact interior_subset (bound (a := (data, time, value)) ⟨inside, covers ⟨member, abs_le.mp small⟩⟩)

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases centers : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Escape.direction_bounds (center : Escape along deltas biases caps centers)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) (larger : √2 < bound) :
    ∀ᶠ idx in along, |paths idx (-centers idx) / √(centers idx)| < bound := by
  have pos := (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).trans larger
  have gt := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) pos.le).mp larger
  let step := (bound ^ 2 / 2 - 1) / 2
  have growth : 0 < step := by unfold step; linarith
  let span := 7 / step
  have enough : 6 < bound + step * span := by unfold span; rw [mul_div_cancel₀ _ growth.ne']; linarith
  have params := center.widthSmall.prodMk_nhds (center.biasSmall.prodMk_nhds center.rateSmall)
  filter_upwards [solutions, center.windows (-span) span, center.recedes.eventually_ge_atTop 1,
    center.room, center.recedes.eventually_ge_atTop span, params.eventually (moving_rates shape control units span growth)]
    with idx solution inside large room wide rates
  have eq := scaled_equation solution.equation (zero_lt_one.trans_le large) inside
  have bounded := range_bound large room wide solution.above
  have main : |localPath (centers idx) (paths idx) 0| < bound := by
    refine fence_both growth enough (by unfold span; positivity) eq ?_ bounded
    intro time member hit
    apply lt_of_le_of_lt _ (rates time member _ (bounded time member))
    have sq := pow_le_pow_left₀ pos.le hit 2
    rw [sq_abs] at sq
    unfold step
    linarith
  simpa [localPath, localLevel] using main

end LongestPeriod.Passage

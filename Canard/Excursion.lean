module

public import Canard.MovingLimit

@[expose] public section
noncomputable section
open Filter Set Topology Metric Asymptotics
namespace LongestPeriod.Passage

def leastCoord (cap : ℝ) (path : ℝ → ℝ) := sInf (path '' Icc (-cap) 0)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base : ℝ}

theorem Crossing.least (crossing : Crossing fast slow fold delta bias cap base path) :
    IsLeast (path '' Icc (-cap) 0) (leastCoord cap path) := by
  have cont := HasDerivAt.continuousOn crossing.equation
  have order := neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2)
  exact (isCompact_Icc.image_of_continuousOn cont).isLeast_sInf ((nonempty_Icc.mpr order).image _)

theorem Crossing.minimum_location (crossing : Crossing fast slow fold delta bias cap base path)
    (positive : 0 < base) : ∃ level ∈ Ioc (-base) 0, path level = leastCoord cap path := by
  have half : base / 2 ∈ Icc 0 cap := ⟨half_pos positive |>.le, (half_lt_self positive).le.trans crossing.whereAt.2⟩
  have negative := crossing.negative _ half (half_lt_self positive) (half_pos positive)
  have neg : leastCoord cap path < 0 := (crossing.least.2
    (mem_image_of_mem _ (show -(base / 2) ∈ Icc (-cap) 0 from ⟨neg_le_neg half.2, neg_nonpos.mpr half.1⟩))).trans_lt negative
  obtain ⟨level, inside, same⟩ := crossing.least.1
  refine ⟨level, ⟨?_, inside.2⟩, same⟩
  rcases lt_trichotomy (-base) level with later | equal | early
  · exact later
  · rw [← equal, crossing.initial] at same
    exact False.elim (neg.ne same.symm)
  · have pos := crossing.positive (-level) ⟨neg_nonneg.mpr inside.2, neg_le.mp inside.1⟩ (lt_neg.mpr early)
    rw [neg_neg, same] at pos
    exact False.elim (not_lt.mpr pos.le neg)

theorem Crossing.minimum_bounds (crossing : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (positive : 0 < base) :
    |leastCoord cap path| ≤ wall base ∧
      leastCoord cap path ^ 2 * phi fast fold (delta * leastCoord cap path) ≤ base := by
  obtain ⟨level, inside, same⟩ := crossing.minimum_location positive
  have lowerDepth := neg_lt.mp inside.1
  have earlier := lowerDepth.trans_le crossing.whereAt.2
  have member : level ∈ Icc (-cap) 0 := ⟨(neg_le_neg crossing.whereAt.2).trans inside.1.le, inside.2⟩
  have bound := (crossing.above (-level) ⟨neg_nonneg.mpr inside.2, earlier.le⟩).trans (wall_mono lowerDepth.le)
  rw [neg_neg, same] at bound
  refine ⟨bound, ?_⟩
  have nonpos : slope fast slow fold (inner delta bias) level (path level) ≤ 0 := by
    by_contra! pos
    have slopes := (crossing.equation level member).tendsto_slope.eventually (lt_mem_nhds pos)
    obtain ⟨point, greater, before, after⟩ := ((slopes.filter_mono (nhdsLT_le_nhdsNE level)).and
      (eventually_mem_nhdsWithin.and ((eventually_gt_nhds inside.1).filter_mono nhdsWithin_le_nhds))).exists
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr before), zero_mul, same] at greater
    have pointIn : point ∈ Icc (-cap) 0 := ⟨(neg_le_neg crossing.whereAt.2).trans after.le,
      le_trans (le_of_lt before) inside.2⟩
    exact (not_lt.mpr (crossing.least.2 (mem_image_of_mem _ pointIn))) (sub_neg.mp greater)
  rw [slope, div_le_iff₀ (crossing.regular box member), zero_mul, numerator, same] at nonpos
  simp only [inner, one_mul, zero_add] at nonpos
  linarith [inside.1]

theorem wall_ratio (large : 1 ≤ base) : wall base ≤ 6 * √base := by
  have pos : 0 < base := zero_lt_one.trans_le large
  have root : √(1 + base) ≤ 2 * √base := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt pos.le]; linarith⟩
  unfold wall
  linarith

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Escape.minimum_offset (escape : Escape along deltas biases caps bases)
    (boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx))
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    Tendsto (fun idx => deltas idx * leastCoord (caps idx) (paths idx)) along (𝓝 0) := by
  have limit := escape.widthSmall.const_mul 6
  rw [mul_zero] at limit
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ limit
  filter_upwards [boxes, solutions, escape.positive, escape.recedes.eventually_ge_atTop 1]
    with idx box solution pos large
  have bound := (solution.minimum_bounds box (zero_lt_one.trans_le large)).1.trans (wall_ratio large)
  simp only [Function.comp_apply, abs_mul, abs_of_pos pos]
  linarith [mul_le_mul_of_nonneg_left bound pos.le]

theorem Escape.minimum_limit (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx))
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    Tendsto (fun idx => -leastCoord (caps idx) (paths idx) / √(bases idx)) along (𝓝 (√2)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro bound below
    obtain ⟨clock, better⟩ := (Equator.crossing_end.eventually_lt_const (neg_lt_neg below)).exists
    have close := (escape.moving_at shape control units solutions clock).eventually_lt_const better
    filter_upwards [solutions, close, escape.windows clock clock] with idx solution small inside
    have le := solution.least.2 (mem_image_of_mem _ (inside (show clock ∈ Icc clock clock from ⟨le_rfl, le_rfl⟩)))
    have divided := div_le_div_of_nonneg_right le (Real.sqrt_nonneg (bases idx))
    rw [neg_div]
    unfold localPath at small
    linarith
  · intro bound larger
    have factor := (shape.phi_smooth.continuous.tendsto 0).comp (escape.minimum_offset boxes solutions)
    rw [shape.phi_zero units] at factor
    have pos : (0 : ℝ) < 1 / 2 := by norm_num
    have estimate := (factor.inv₀ pos.ne').sqrt
    rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at estimate
    filter_upwards [solutions, boxes, escape.recedes.eventually_gt_atTop 0,
      factor.eventually_const_lt pos, estimate.eventually_lt_const larger] with idx solution box large good small
    let coord := leastCoord (caps idx) (paths idx)
    have valid : 0 < phi fast fold (deltas idx * coord) := good
    have le : coord ^ 2 ≤ bases idx / phi fast fold (deltas idx * coord) :=
      (le_div_iff₀ valid).mpr (solution.minimum_bounds box large).2
    have square : (-coord / √(bases idx)) ^ 2 ≤ (phi fast fold (deltas idx * coord))⁻¹ := by
      rw [div_pow, neg_sq, Real.sq_sqrt large.le, div_le_iff₀ large, inv_mul_eq_div]
      exact le
    refine lt_of_le_of_lt ?_ small
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt square)

theorem Escape.excursion (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx))
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    (fun idx => fold - (fold + deltas idx * leastCoord (caps idx) (paths idx))) ~[along]
      (fun idx => √(2 * (deltas idx ^ 2 * bases idx))) := by
  have positive := escape.positive.and (escape.recedes.eventually_gt_atTop 0)
  apply (isEquivalent_iff_tendsto_one (positive.mono fun idx both => by
    have := both.1; have := both.2; positivity)).mpr
  have limit := (escape.minimum_limit shape control units boxes solutions).div_const (√2)
  rw [div_self (by positivity : √2 ≠ (0 : ℝ))] at limit
  apply limit.congr'
  filter_upwards [positive] with idx both
  simp only [Pi.div_apply, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq both.1.le]
  have := both.1
  have := both.2
  field_simp
  ring

end LongestPeriod.Passage

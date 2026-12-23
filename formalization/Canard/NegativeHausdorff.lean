module

public import Canard.DirectionBounds
public import Canard.ArcTopology

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage
open Blowup

def negativeLimit := equatorArc ∪ innerPoint '' Iic 0

theorem negative_compact : IsCompact negativeLimit := by
  have regular := inner_continuous.mono (Iio_subset_Iio Airy.attracting_branch.1.le)
  have atZero := inner_continuous.continuousAt (Iio_mem_nhds Airy.attracting_branch.1)
  have closed := compact_from_limits regular incoming (atZero.continuousWithinAt (s := Iio 0))
  have endpoint : equatorPoint (-√2) ∈ equatorArc :=
    mem_image_of_mem _ (left_mem_Icc.mpr (neg_le_self (Real.sqrt_nonneg _)))
  rw [← image_insert_eq, insert_Iio] at closed
  have both := equator_compact.union closed
  rwa [union_insert, insert_eq_of_mem (mem_union_left _ endpoint)] at both

theorem negative_nonempty : negativeLimit.Nonempty :=
  ⟨innerPoint 0, mem_union_right _ (mem_image_of_mem _ self_mem_Iic)⟩

theorem equator_tube {region : Set Space} (opened : IsOpen region) (covers : equatorArc ⊆ region) :
    ∃ bound > √2, ∀ᶠ data : Plane in 𝓝 (0, 0), ∀ coord : ℝ, |coord| < bound →
      chartLift (data.1, coord, -1, data.2) ∈ region := by
  let sample := fun input : Plane × ℝ => chartLift (input.1.1, input.2, -1, input.1.2)
  have regular (coord : ℝ) (_ : coord ∈ Icc (-√2) √2) : ContinuousAt sample ((0, 0), coord) :=
    (chartLift_continuous (chart_lower_ne _ _)).comp
      (f := fun input : Plane × ℝ => (input.1.1, input.2, -1, input.1.2)) (by fun_prop)
  have inside (coord : ℝ) (mem : coord ∈ Icc (-√2) √2) : sample ((0, 0), coord) ∈ region := by
    simpa [sample, chartLift, equatorPoint, lowerChart] using covers (mem_image_of_mem _ mem)
  obtain ⟨params, near, times, openTimes, included, tube⟩ := compact_tube isCompact_Icc opened regular inside
  have order := neg_le_self (Real.sqrt_nonneg (2 : ℝ))
  obtain ⟨lower, _, left, wide⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (openTimes.mem_nhds (included (left_mem_Icc.mpr order)))
  obtain ⟨_, upper, right, long⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (openTimes.mem_nhds (included (right_mem_Icc.mpr order)))
  refine ⟨min (-lower) upper, lt_min (by linarith [left.1]) right.2, ?_⟩
  filter_upwards [near] with data hit
  intro coord bounded
  apply tube data hit coord
  obtain ⟨low, high⟩ := abs_lt.mp bounded
  rcases lt_or_ge coord (-√2) with small | large
  · exact wide ⟨by linarith [min_le_left (-lower) upper], small.trans left.2⟩
  rcases le_or_gt coord √2 with small | large'
  · exact included ⟨large, small⟩
  · exact long ⟨right.1.trans large', high.trans_le (min_le_right _ _)⟩

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base cut : ℝ}

theorem Crossing.restrict (crossing : Crossing fast slow fold delta bias cap base path)
    (after : base ≤ cut) (inside : cut ≤ cap) : Crossing fast slow fold delta bias cut base path := by
  have subset := Icc_subset_Icc (le_refl (0 : ℝ)) inside
  exact ⟨⟨crossing.whereAt.1, after⟩, crossing.initial,
    fun level mem => crossing.equation level (Icc_subset_Icc (neg_le_neg inside) le_rfl mem),
    fun depth mem => crossing.above depth (subset mem), fun depth mem => crossing.below depth (subset mem),
    fun depth mem => crossing.positive depth (subset mem), fun depth mem => crossing.negative depth (subset mem),
    crossing.nonpositive⟩

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases cuts centers : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Escape.mono (escape : Escape along deltas biases caps bases) {sub : Filter Index} (finer : sub ≤ along) :
    Escape sub deltas biases caps bases :=
  ⟨escape.positive.filter_mono finer, escape.biasSmall.mono_left finer, escape.recedes.mono_left finer,
    escape.shallow.mono_left finer, escape.room.filter_mono finer⟩

theorem Escape.between (escape : Escape along deltas biases caps cuts)
    (grows : Tendsto centers along atTop) (inside : ∀ᶠ idx in along, centers idx ≤ cuts idx) :
    Escape along deltas biases caps centers := by
  refine ⟨escape.positive, escape.biasSmall, grows,
    tendsto_const_nhds.squeeze' escape.shallow ?_ ?_, ?_⟩
  · filter_upwards [grows.eventually_ge_atTop 0] with idx nonneg
    exact mul_nonneg (sq_nonneg _) nonneg
  · exact inside.mono fun _ bound => mul_le_mul_of_nonneg_left bound (sq_nonneg _)
  · exact (inside.and escape.room).mono fun _ both => (mul_le_mul_of_nonneg_left both.1 (by norm_num)).trans both.2

theorem Escape.near_equator (center : Escape along deltas biases caps centers)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) {region : Set Space} (opened : IsOpen region) (covers : equatorArc ⊆ region) :
    ∀ᶠ idx in along, arcPoint fold height (deltas idx) (biases idx) (paths idx) (-centers idx) ∈ region := by
  obtain ⟨bound, large, near⟩ := equator_tube opened covers
  filter_upwards [center.positive, center.recedes.eventually_gt_atTop 0,
    center.direction_bounds shape control units solutions large,
    (center.widthSmall.prodMk_nhds center.rateSmall).eventually near] with idx width depth bounded tube
  rw [arcPoint_lower width depth]
  exact tube _ bounded

theorem Escape.negative_upper (escape : Escape along deltas biases cuts bases)
    (outer : Escape along deltas biases caps cuts)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    Contained along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-cuts idx) 0))
      negativeLimit := by
  simp only [arcPoint_image]
  apply exclude_escape
  intro sub finer nontrivial levels member region opened covers misses
  have grows : Tendsto (fun idx => -levels idx) sub atTop := by
    apply Filter.tendsto_atTop.mpr
    intro radius
    have tracks := crossing_tracks shape control units escape.small escape.biasSmall escape.recedes solutions radius
    have innerCover : innerPoint '' Icc (-radius) 0 ⊆ region :=
      (image_mono Icc_subset_Iic_self).trans (subset_union_right.trans covers)
    have near := compact_interior (fold := fold) (height := height) (biases := biases) escape.positive escape.small
      isCompact_Icc (Icc_subset_Iic_self.trans (Iic_subset_Iio.mpr Airy.attracting_branch.1)) tracks opened innerCover
    filter_upwards [near.filter_mono finer, member, misses] with idx good inside fails
    exact le_of_not_gt fun lt => fails (good _ ⟨by linarith, inside.2⟩)
  have center := (outer.mono finer).between grows (member.mono fun _ mem => neg_le.mp mem.1)
  have near := center.near_equator shape control units (solutions.filter_mono finer) opened (subset_union_left.trans covers)
  obtain ⟨idx, inside, outside⟩ := (near.and misses).exists
  exact outside (by simpa using inside)

theorem Escape.negative_hausdorff (escape : Escape along deltas biases cuts bases)
    (outer : Escape along deltas biases caps cuts)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    Tendsto (fun idx => hausdorffDist
      (liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-cuts idx) 0)) negativeLimit) along (𝓝 0) := by
  have restricted : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (cuts idx)
      (bases idx) (paths idx) := by
    filter_upwards [solutions, escape.room, outer.room] with idx solution innerRoom outerRoom
    apply solution.restrict <;> linarith [solution.whereAt.1]
  refine eventual_hausdorff ?_ negative_compact negative_nonempty
    (escape.negative_upper outer shape control units solutions) ?_
  · filter_upwards [restricted, escape.positive] with idx solution width
    have zero : (0 : ℝ) ∈ Icc (-cuts idx) 0 := right_mem_Icc.mpr (neg_nonpos.mpr
      (solution.whereAt.1.trans solution.whereAt.2))
    exact ⟨liftedArc_compact width isCompact_Icc
      (fun level mem => (solution.equation level mem).continuousAt.continuousWithinAt),
      ((Set.nonempty_of_mem zero).image _).image _⟩
  · rintro point (member | ⟨level, below, rfl⟩)
    · exact escape.equatorial_arc shape control units restricted _ member
    · exact escape.interior_left shape control units restricted level below

end LongestPeriod.Passage

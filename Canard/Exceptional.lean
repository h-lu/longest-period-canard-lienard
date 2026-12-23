module

public import Canard.AiryNormalization
public import Canard.Blowup
public import Canard.Equator

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Blowup
open Airy

def lowerChart (coord energy : ℝ) : Ray := direction (coord, -1, energy)

def innerChart (abscissa height : ℝ) : Ray := direction (abscissa, height, 1)

def equatorPoint (coord : ℝ) : Space := (0, lowerChart coord 0)

def innerPoint (height : ℝ) : Space := (0, innerChart (airyX height) height)

def horizontal : Space := (0, 1, 0, 0)

def equatorArc : Set Space := equatorPoint '' Icc (-√2) (√2)

def airyArc : Set Space := closure (innerPoint '' Iio airyPole)

theorem chart_lower_ne (coord energy : ℝ) : (coord, -1, energy) ≠ (0 : Ray) := by simp

theorem chart_inner_ne (abscissa height : ℝ) : (abscissa, height, 1) ≠ (0 : Ray) := by simp

theorem lower_rescale (abscissa height energy : ℝ) (negative : height < 0) :
    direction (abscissa, height, energy) = lowerChart (abscissa / √(-height)) (energy / √(-height) ^ 3) := by
  have positive := Real.sqrt_pos_of_pos (neg_pos.mpr negative)
  have eq : dilate (√(-height)) (abscissa / √(-height), -1, energy / √(-height) ^ 3) =
      (abscissa, height, energy) := by
    simp only [dilate, mul_div_cancel₀ _ positive.ne', Real.sq_sqrt (neg_nonneg.mpr negative.le),
      mul_div_cancel₀ _ (pow_ne_zero 3 positive.ne')]
    simp
  exact (congrArg direction eq.symm).trans (direction_dilate positive (chart_lower_ne _ _))

theorem inner_rescale (abscissa height delta : ℝ) (positive : 0 < delta) :
    direction (abscissa, height, delta ^ 3) = innerChart (abscissa / delta) (height / delta ^ 2) := by
  have eq : dilate delta (abscissa / delta, height / delta ^ 2, 1) = (abscissa, height, delta ^ 3) := by
    simp [dilate, mul_div_cancel₀ _ positive.ne', mul_div_cancel₀ _ (pow_ne_zero 2 positive.ne')]
  exact (congrArg direction eq.symm).trans (direction_dilate positive (chart_inner_ne _ _))

theorem right_rescale (abscissa height energy : ℝ) (positive : 0 < abscissa) :
    direction (abscissa, height, energy) = direction (1, height / abscissa ^ 2, energy / abscissa ^ 3) := by
  have eq : dilate abscissa (1, height / abscissa ^ 2, energy / abscissa ^ 3) =
      (abscissa, height, energy) := by
    simp [dilate, mul_div_cancel₀ _ (pow_ne_zero 2 positive.ne'), mul_div_cancel₀ _ (pow_ne_zero 3 positive.ne')]
  exact (congrArg direction eq.symm).trans (direction_dilate positive (by simp))

theorem horizontal_eq : direction (1, 0, 0) = (1, 0, 0) := by
  rw [direction, gain_unique (by simp) one_pos (by norm_num [gauge]), dilate_one]

theorem equator_continuous : Continuous equatorPoint := by
  refine continuous_iff_continuousAt.mpr fun point => continuousAt_const.prodMk ?_
  exact (direction_continuous (chart_lower_ne point 0)).comp (f := fun coord => (coord, -1, 0))
    (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))

theorem equator_compact : IsCompact equatorArc := isCompact_Icc.image equator_continuous

theorem equator_covered : closure (range (equatorPoint ∘ Equator.crossing)) = equatorArc := by
  rw [range_comp, Equator.crossing_range]
  refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) equator_compact.isClosed) ?_
  have ne : -√2 ≠ √2 := by linarith [Equator.root_gt]
  rw [equatorArc, ← closure_Ioo ne]
  exact image_closure_subset_closure_image equator_continuous

theorem inner_continuous : ContinuousOn innerPoint (Iio airyPole) := by
  intro height member
  have diff := attracting_branch.2.1 height member
  exact (continuousAt_const.prodMk ((direction_continuous (chart_inner_ne (airyX height) height)).comp
    (f := fun point => (airyX point, point, 1))
    (diff.continuousAt.prodMk (continuousAt_id.prodMk continuousAt_const)))).continuousWithinAt

theorem incoming : Tendsto innerPoint atBot (𝓝 (equatorPoint (-√2))) := by
  have tracks := attracting_branch.2.2.1
  have growth := Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have small : Tendsto (fun height : ℝ => 1 / √(-height) ^ 3) atBot (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp growth).const_div_atTop 1
  have limit := (direction_continuous (chart_lower_ne (-√2) 0)).tendsto.comp
    (tracks.prodMk_nhds ((tendsto_const_nhds (x := (-1 : ℝ))).prodMk_nhds small))
  refine ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds limit).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with point below
  exact Prod.ext rfl (lower_rescale (airyX point) point 1 below).symm

theorem outgoing : Tendsto innerPoint (𝓝[<] airyPole) (𝓝 horizontal) := by
  have pole := attracting_branch.2.2.2.1
  have first : Tendsto (fun height => height / airyX height ^ 2) (𝓝[<] airyPole) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_atTop
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp pole)
  have second : Tendsto (fun height => 1 / airyX height ^ 3) (𝓝[<] airyPole) (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp pole).const_div_atTop 1
  have limit := (direction_continuous (vec := (1, 0, 0)) (by simp)).tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds (first.prodMk_nhds second))
  rw [horizontal_eq] at limit
  refine ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds limit).congr' ?_
  filter_upwards [pole.eventually_gt_atTop 0] with point pos
  exact Prod.ext rfl (right_rescale (airyX point) point 1 pos).symm

theorem endpoints : equatorPoint (-√2) ∈ airyArc ∧ horizontal ∈ airyArc := by
  exact ⟨mem_closure_of_tendsto incoming ((eventually_lt_atBot airyPole).mono
    fun _ below => mem_image_of_mem _ below), mem_closure_of_tendsto outgoing
      (eventually_mem_nhdsWithin.mono fun _ below => mem_image_of_mem _ below)⟩

theorem compact_from_limits {Target : Type} [TopologicalSpace Target]
    {path : ℝ → Target} {start finish : Target} {limit : ℝ}
    (regular : ContinuousOn path (Iio limit)) (lower : Tendsto path atBot (𝓝 start))
    (upper : Tendsto path (𝓝[<] limit) (𝓝 finish)) :
    IsCompact (insert start (insert finish (path '' Iio limit))) := by
  classical
  apply isCompact_of_finite_subcover
  intro Index cover opened covers
  rw [insert_subset_iff, insert_subset_iff] at covers
  obtain ⟨left, first⟩ := mem_iUnion.mp covers.1
  obtain ⟨right, last⟩ := mem_iUnion.mp covers.2.1
  obtain ⟨early, before⟩ := mem_atBot_sets.mp (lower ((opened left).mem_nhds first))
  obtain ⟨late, below, after⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (upper ((opened right).mem_nhds last))
  have sub : Icc early late ⊆ Iio limit := fun _ member => member.2.trans_lt below
  obtain ⟨indices, middle⟩ := (isCompact_Icc.image_of_continuousOn (regular.mono sub)).elim_finite_subcover
    cover opened ((image_mono sub).trans covers.2.2)
  refine ⟨insert left (insert right indices), ?_⟩
  rw [insert_subset_iff, insert_subset_iff]
  refine ⟨mem_iUnion₂.mpr ⟨left, by simp, first⟩, mem_iUnion₂.mpr ⟨right, by simp, last⟩, ?_⟩
  rintro _ ⟨point, member, rfl⟩
  apply mem_iUnion₂.mpr
  rcases le_or_gt point early with initial | later
  · exact ⟨left, by simp, before point initial⟩
  rcases le_or_gt point late with earlier | final
  · obtain ⟨index, chosen, used⟩ := mem_iUnion₂.mp
      (middle (mem_image_of_mem path ⟨later.le, earlier⟩))
    exact ⟨index, by simp [chosen], used⟩
  · exact ⟨right, by simp, after ⟨final, member⟩⟩

theorem airy_arc_eq : airyArc =
    insert (equatorPoint (-√2)) (insert horizontal (innerPoint '' Iio airyPole)) := by
  refine Subset.antisymm (closure_minimal ?_ (compact_from_limits inner_continuous incoming outgoing).isClosed) ?_
  · exact fun _ member => Or.inr (Or.inr member)
  · exact insert_subset_iff.mpr ⟨endpoints.1, insert_subset_iff.mpr ⟨endpoints.2, subset_closure⟩⟩

theorem airy_compact : IsCompact airyArc := by
  rw [airy_arc_eq]
  exact compact_from_limits inner_continuous incoming outgoing

theorem boundary_intersection : equatorArc ∩ airyArc = {equatorPoint (-√2)} := by
  apply Subset.antisymm
  · rintro point ⟨⟨coord, _, rfl⟩, member⟩
    rw [airy_arc_eq] at member
    rcases member with equal | equal | ⟨height, _, equal⟩
    · exact equal
    · have neg := (gain_spec (chart_lower_ne coord 0)).1
      have bad := congrArg (fun vec : Space => vec.2.2.1) equal
      simp [equatorPoint, lowerChart, direction, dilate, horizontal, neg.ne'] at bad
    · have pos := (gain_spec (chart_inner_ne (airyX height) height)).1
      have bad := congrArg (fun vec : Space => vec.2.2.2) equal
      simp [innerPoint, innerChart, equatorPoint, lowerChart, direction, dilate, pos.ne'] at bad
  · exact singleton_subset_iff.mpr ⟨mem_image_of_mem _ ⟨le_rfl, by linarith [Equator.root_gt]⟩,
      endpoints.1⟩

end LongestPeriod.Blowup

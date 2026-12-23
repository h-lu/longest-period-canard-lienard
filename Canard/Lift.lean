module

public import Canard.Exceptional
public import Canard.FoldTaylor

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Blowup

def displacement (fold height eps : ℝ) (point : Plane) : Ray :=
  (point.1 - fold, point.2 - height, eps)

def liftSet (fold height eps : ℝ) (trace : Set Plane) : Set Space :=
  (embed ∘ displacement fold height eps) '' trace

def shadow (fold height : ℝ) (point : Space) : Plane :=
  (fold + (projection point).1, height + (projection point).2.1)

def liftedLimit (fast : ℝ → ℝ) (fold height : ℝ) : Set Space :=
  liftSet fold height 0 (gamma fast fold height \ {(fold, height)}) ∪ (equatorArc ∪ airyArc)

def sectionRay (factor : ℝ → ℝ) (fold pos : ℝ) : Ray := (1, -factor (pos - fold), 0)

def sectionLift (factor : ℝ → ℝ) (fold pos : ℝ) : Space :=
  ((pos - fold) / gain (sectionRay factor fold pos), direction (sectionRay factor fold pos))

variable {fast slow factor : ℝ → ℝ} {fold height eps pos : ℝ} {trace : Set Plane}

theorem radius_continuous : Continuous (fun vec => (embed vec).1) := by
  apply continuous_iff_continuousAt.mpr
  intro vec
  by_cases regular : vec = 0
  · subst vec
    apply continuousWithinAt_compl_self.mp
    have zero : (embed 0).1 = 0 := by simp [embed, gain]
    simp only [ContinuousWithinAt, zero]
    exact radius_zero (data := id) (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin
  · exact (embed_continuous regular).fst

theorem displacement_regular (positive : 0 < eps) (point : Plane) :
    displacement fold height eps point ≠ 0 := by simp [displacement, positive.ne']

theorem lift_continuous (positive : 0 < eps) : Continuous (embed ∘ displacement fold height eps) := by
  have cont : Continuous (displacement fold height eps) := by unfold displacement; fun_prop
  exact continuous_iff_continuousAt.mpr fun point =>
    (embed_continuous (displacement_regular positive point)).comp (f := displacement fold height eps)
      cont.continuousAt

theorem lift_compact (positive : 0 < eps) (compact : IsCompact trace) :
    IsCompact (liftSet fold height eps trace) := compact.image (lift_continuous positive)

theorem shadow_continuous (fold height : ℝ) : Continuous (shadow fold height) := by
  unfold shadow projection dilate
  fun_prop

theorem shadow_embed (fold height eps : ℝ) (point : Plane) :
    shadow fold height (embed (displacement fold height eps point)) = point := by
  have proj : projection (embed (displacement fold height eps point)) = displacement fold height eps point := by
    by_cases regular : displacement fold height eps point = 0
    · rw [regular]; simp [projection, embed, direction, dilate]
    · exact project_embed regular
  rw [shadow, proj]
  simp [displacement]

theorem shadow_lift (fold height eps : ℝ) (trace : Set Plane) :
    shadow fold height '' liftSet fold height eps trace = trace := by
  rw [liftSet, image_image]
  simp [shadow_embed]

theorem exceptional_zero {point : Space} (member : point ∈ equatorArc ∪ airyArc) : point.1 = 0 := by
  rw [airy_arc_eq] at member
  rcases member with ⟨_, _, rfl⟩ | rfl | rfl | ⟨_, _, rfl⟩ <;> rfl

theorem shadow_limit (shape : H1 fast fold height) :
    shadow fold height '' liftedLimit fast fold height = gamma fast fold height := by
  have jump : (fold, height) ∈ gamma fast fold height :=
    Or.inr ⟨⟨le_rfl, (shape.negative.trans shape.right_pos).le⟩, rfl⟩
  have collapse : shadow fold height '' (equatorArc ∪ airyArc) = {(fold, height)} := by
    apply Subset.antisymm
    · rintro _ ⟨point, member, rfl⟩
      simp [shadow, projection, exceptional_zero member, dilate_zero]
    · exact singleton_subset_iff.mpr ⟨horizontal, Or.inr endpoints.2, by
        simp [shadow, horizontal, exceptional]⟩
  rw [liftedLimit, image_union, shadow_lift, collapse, sdiff_union_of_subset (singleton_subset_iff.mpr jump)]

theorem section_ne (factor : ℝ → ℝ) (fold pos : ℝ) : sectionRay factor fold pos ≠ 0 := by
  simp [sectionRay]

theorem section_continuous (cont : Continuous factor) (fold : ℝ) : Continuous (sectionLift factor fold) := by
  have ray : Continuous (sectionRay factor fold) := by unfold sectionRay; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro pos
  have reg := section_ne factor fold pos
  exact ((continuousAt_id.sub continuousAt_const).div
    ((gain_continuous reg).comp (f := sectionRay factor fold) ray.continuousAt) (gain_spec reg).1.ne').prodMk
    ((direction_continuous reg).comp (f := sectionRay factor fold) ray.continuousAt)

theorem section_agrees (beyond : fold < pos) (factor : ℝ → ℝ) :
    sectionLift factor fold pos = embed (pos - fold, -(pos - fold) ^ 2 * factor (pos - fold), 0) := by
  have eq : (pos - fold, -(pos - fold) ^ 2 * factor (pos - fold), (0 : ℝ)) =
      dilate (pos - fold) (sectionRay factor fold pos) := by simp [sectionRay, dilate]
  have positive := sub_pos.mpr beyond
  rw [eq, embed, direction_dilate positive (section_ne _ _ _), gain_dilate positive (section_ne _ _ _)]
  simp [sectionLift]

theorem graph_section (shape : H1 fast fold height) (beyond : fold < pos) :
    sectionLift (phi fast fold) fold pos = embed (displacement fold height 0 (pos, fast pos)) := by
  have eq := shape.fold_expand (pos - fold)
  rw [add_sub_cancel] at eq
  rw [section_agrees beyond]
  simp [displacement, eq]

theorem flat_section (height : ℝ) (beyond : fold < pos) :
    sectionLift (fun _ => 0) fold pos = embed (displacement fold height 0 (pos, height)) := by
  simp [section_agrees beyond, displacement]

theorem graph_end (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    sectionLift (phi fast fold) fold fold = equatorPoint (√2) := by
  have positive : 0 < √2 := by positivity
  have eq : dilate (√2) (1, -(1/2), 0) = (√2, -1, 0) := by
    norm_num [dilate, Real.sq_sqrt]
  simp only [sectionLift, sectionRay, sub_self, zero_div, shape.phi_zero units, equatorPoint, lowerChart]
  rw [← eq, direction_dilate positive (by simp)]

theorem flat_end (fold : ℝ) : sectionLift (fun _ => 0) fold fold = horizontal := by
  simp [sectionLift, sectionRay, horizontal_eq, horizontal]

theorem limit_sections (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    liftedLimit fast fold height =
      (sectionLift (phi fast fold) fold '' Icc fold (right fast height) ∪
        sectionLift (fun _ => 0) fold '' Icc fold (right fast height)) ∪ (equatorArc ∪ airyArc) := by
  apply Subset.antisymm
  · refine union_subset (fun point member => Or.inl ?_) (fun _ member => Or.inr member)
    rcases member with ⟨⟨pos, level⟩, ⟨onPath, away⟩, rfl⟩
    rcases onPath with ⟨coord, range, equal⟩ | ⟨range, atTop⟩
    · cases equal
      have beyond : fold < pos := range.1.lt_of_ne (by
        rintro rfl
        exact away (by simp [shape.top]))
      exact Or.inl ⟨pos, range, graph_section shape beyond⟩
    · change level = height at atTop
      subst level
      have beyond : fold < pos := range.1.lt_of_ne (by rintro rfl; exact away rfl)
      exact Or.inr ⟨pos, range, flat_section height beyond⟩
  · refine union_subset ?_ (fun _ member => Or.inr member)
    rintro _ (⟨pos, range, rfl⟩ | ⟨pos, range, rfl⟩)
    · rcases range.1.eq_or_lt with same | beyond
      · rw [← same, graph_end shape units]
        exact Or.inr (Or.inl (mem_image_of_mem _ ⟨by linarith [Equator.root_gt], le_rfl⟩))
      · exact Or.inl ⟨(pos, fast pos), ⟨Or.inl ⟨pos, range, rfl⟩, by simp [beyond.ne']⟩,
          (graph_section shape beyond).symm⟩
    · rcases range.1.eq_or_lt with same | beyond
      · rw [← same, flat_end]
        exact Or.inr (Or.inr endpoints.2)
      · exact Or.inl ⟨(pos, height), ⟨Or.inr ⟨range, rfl⟩, by simp [beyond.ne']⟩,
          (flat_section height beyond).symm⟩

theorem limit_compact (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    IsCompact (liftedLimit fast fold height) := by
  rw [limit_sections shape units]
  exact ((isCompact_Icc.image (section_continuous shape.phi_smooth.continuous _)).union
    (isCompact_Icc.image (section_continuous continuous_const _))).union (equator_compact.union airy_compact)

theorem limit_nonempty (fast : ℝ → ℝ) (fold height : ℝ) :
    (liftedLimit fast fold height).Nonempty := ⟨horizontal, Or.inr (Or.inr endpoints.2)⟩

theorem limit_fiber (fast : ℝ → ℝ) (fold height : ℝ) :
    liftedLimit fast fold height ∩ {point | point.1 = 0} = equatorArc ∪ airyArc := by
  apply Subset.antisymm
  · rintro point ⟨(⟨⟨pos, level⟩, member, rfl⟩ | inside), zero⟩
    · have regular : displacement fold height 0 (pos, level) ≠ 0 := by
        simpa [displacement, sub_eq_zero] using (show (pos, level) ≠ (fold, height) from member.2)
      exact False.elim ((inv_pos.mpr (gain_spec regular).1).ne' zero)
    · exact inside
  · exact fun _ member => ⟨Or.inr member, exceptional_zero member⟩

end LongestPeriod.Blowup

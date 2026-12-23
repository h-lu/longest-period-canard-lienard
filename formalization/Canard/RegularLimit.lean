module

public import Canard.ClosingCriterion

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod

variable {Index Source Target Param : Type*} [MetricSpace Source] [MetricSpace Target] [TopologicalSpace Param]
  {along : Filter Index} {family other : Index → Set Source} {limit second : Set Source}

structure SetLimit (along : Filter Index) (family : Index → Set Source) (limit : Set Source) : Prop where
  upper : Contained along family limit
  lower : ∀ point ∈ limit, Approached along family point

theorem SetLimit.union (one : SetLimit along family limit) (two : SetLimit along other second) :
    SetLimit along (fun idx => family idx ∪ other idx) (limit ∪ second) := by
  refine ⟨one.upper.union two.upper, ?_⟩
  rintro point (first | latter)
  · exact (one.lower _ first).mono (Eventually.of_forall fun _ => subset_union_left)
  · exact (two.lower _ latter).mono (Eventually.of_forall fun _ => subset_union_right)

theorem SetLimit.congr (one : SetLimit along family limit) (same : family =ᶠ[along] other) :
    SetLimit along other limit := by
  constructor
  · intro region opened covers
    filter_upwards [one.upper region opened covers, same] with idx included eq
    rwa [← eq]
  · exact fun point mem => (one.lower point mem).mono (same.mono fun _ eq => eq.subset)

theorem SetLimit.hausdorff (converges : SetLimit along family limit)
    (regular : ∀ᶠ idx in along, IsCompact (family idx) ∧ (family idx).Nonempty)
    (compact : IsCompact limit) (inhabited : limit.Nonempty) :
    Tendsto (fun idx => hausdorffDist (family idx) limit) along (𝓝 0) :=
  eventual_hausdorff regular compact inhabited converges.upper converges.lower

theorem SetLimit.image (converges : SetLimit along family limit) (compact : IsCompact limit)
    {params : Index → Param} {center : Param} (small : Tendsto params along (𝓝 center))
    {func : Param → Source → Target} (regular : ∀ point ∈ limit, ContinuousAt (Function.uncurry func) (center, point)) :
    SetLimit along (fun idx => func (params idx) '' family idx) (func center '' limit) := by
  constructor
  · intro region opened covers
    have subset : {center} ×ˢ limit ⊆ interior (Function.uncurry func ⁻¹' region) := by
      rintro ⟨param, point⟩ ⟨rfl : param = center, inside⟩
      exact mem_interior_iff_mem_nhds.mpr ((regular _ inside).preimage_mem_nhds
        (opened.mem_nhds (covers (mem_image_of_mem _ inside))))
    obtain ⟨near, around, openNear, openAround, here, there, sub⟩ := generalized_tube_lemma
      isCompact_singleton compact isOpen_interior subset
    filter_upwards [small (openNear.mem_nhds (here (mem_singleton _))), converges.upper around openAround there]
      with idx good points
    rintro _ ⟨point, mem, rfl⟩
    exact interior_subset (s := Function.uncurry func ⁻¹' region) (sub (a := (params idx, point)) ⟨good, points mem⟩)
  · rintro _ ⟨point, mem, rfl⟩ region opened inside
    have near := (regular point mem).preimage_mem_nhds (opened.mem_nhds inside)
    rw [nhds_prod_eq] at near
    obtain ⟨first, here, last, there, together⟩ := mem_prod_iff.mp near
    filter_upwards [small here, converges.lower point mem (interior last) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr there)] with idx good hit
    obtain ⟨value, entry, localMem⟩ := hit
    exact ⟨func (params idx) value, mem_image_of_mem _ entry,
      together (a := (params idx, value)) ⟨good, interior_subset localMem⟩⟩

theorem SetLimit.lift {traces : Index → Set Plane} {part : Set Plane} {eps : Index → ℝ} {fold height : ℝ}
    (converges : SetLimit along traces part) (compact : IsCompact part) (small : Tendsto eps along (𝓝 0))
    (away : (fold, height) ∉ part) :
    SetLimit along (fun idx => Blowup.liftSet fold height (eps idx) (traces idx)) (Blowup.liftSet fold height 0 part) := by
  apply converges.image compact small (func := fun value => Blowup.embed ∘ Blowup.displacement fold height value)
  intro point mem
  have ne : Blowup.displacement fold height 0 point ≠ 0 := by
    intro eq
    have same : point = (fold, height) := Prod.ext (sub_eq_zero.mp (congrArg Prod.fst eq))
      (sub_eq_zero.mp (congrArg (fun vec => vec.2.1) eq))
    exact away (same ▸ mem)
  exact (Blowup.embed_continuous ne).comp (f := Function.uncurry (Blowup.displacement fold height))
    (by unfold Function.uncurry Blowup.displacement; fun_prop)

def graphPiece (func : ℝ → ℝ) (start stop : ℝ) := (fun pos => (pos, func pos)) '' Icc start stop

theorem graphPiece_compact {func : ℝ → ℝ} (cont : Continuous func) (start stop : ℝ) :
    IsCompact (graphPiece func start stop) := isCompact_Icc.image (continuous_id'.prodMk cont)

theorem graph_perturbation {func : ℝ → ℝ} {start stop : ℝ} {errors : Index → ℝ → ℝ} {bounds : Index → ℝ}
    (cont : Continuous func) (small : Tendsto bounds along (𝓝 0))
    (estimate : ∀ᶠ idx in along, ∀ pos ∈ Icc start stop, |errors idx pos| ≤ bounds idx) :
    SetLimit along (fun idx => graphPiece (fun pos => func pos - errors idx pos) start stop)
      (graphPiece func start stop) := by
  constructor
  · intro region opened covers
    obtain ⟨params, near, times, _, interval, good⟩ := compact_tube (center := (0 : ℝ))
      (sample := fun pair : ℝ × ℝ => (pair.2, func pair.2 - pair.1)) isCompact_Icc opened
      (fun _ _ => by fun_prop) (fun pos mem => by simpa using covers (mem_image_of_mem _ mem))
        (window := Icc start stop)
    obtain ⟨radius, positive, included⟩ := Metric.mem_nhds_iff.mp near
    filter_upwards [estimate, small.eventually (gt_mem_nhds positive)] with idx bound tiny
    rintro _ ⟨pos, mem, rfl⟩
    exact good (errors idx pos) (included (by simpa [Real.dist_eq] using (bound pos mem).trans_lt tiny)) _ (interval mem)
  · rintro _ ⟨pos, mem, rfl⟩
    have tiny : Tendsto (fun idx => errors idx pos) along (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa [Real.dist_eq] using squeeze_zero' (Eventually.of_forall fun idx => abs_nonneg (errors idx pos))
        (estimate.mono fun _ bound => bound pos mem) small
    refine approached_of_tendsto (select := fun idx => (pos, func pos - errors idx pos))
      (Eventually.of_forall fun _ => ⟨pos, mem, rfl⟩) ?_
    simpa only [sub_zero] using (tendsto_const_nhds (x := pos)).prodMk_nhds (tiny.const_sub (func pos))

theorem Central.segment_limit {fast slow : ℝ → ℝ} {fold height cap low high : ℝ}
    {eps biases : Index → ℝ} {paths : Index → ℝ → ℝ} (shape : H1 fast fold height)
    (band : Central.Band slow cap low high) (inside : fold < -cap) (limit : Tendsto eps along (𝓝[>] 0))
    (segments : ∀ᶠ idx in along, Central.Segment fast slow (eps idx) (biases idx) cap low high (paths idx)) :
    SetLimit along (fun idx => Blowup.liftSet fold height (eps idx) (Central.trace fast (eps idx) cap (paths idx)))
      (Blowup.liftSet fold height 0 (graphPiece fast (-cap) cap)) := by
  have small := limit.mono_right nhdsWithin_le_nhds
  have upper := small.mul_const high
  rw [zero_mul] at upper
  refine SetLimit.lift (traces := fun idx => Central.trace fast (eps idx) cap (paths idx))
    (graph_perturbation (errors := fun idx pos => eps idx * paths idx pos) shape.smooth.continuous upper ?_)
    (graphPiece_compact shape.smooth.continuous _ _) small ?_
  · filter_upwards [segments, limit.eventually eventually_mem_nhdsWithin] with idx segment positive
    have pos : 0 < eps idx := positive
    intro coord member
    have bounds := segment.bounded member
    rw [abs_of_pos (mul_pos pos (band.positive.trans_le bounds.1))]
    exact mul_le_mul_of_nonneg_left bounds.2 pos.le
  · rintro ⟨coord, mem, eq⟩
    have same : coord = fold := congrArg Prod.fst eq
    linarith [mem.1]

end LongestPeriod

module

public import Canard.Lift
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section
noncomputable section
open Set Topology Filter Metric TopologicalSpace
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {Target : Type*} [MetricSpace Target]

def Approached (along : Filter Index) (family : Index → Set Target) (point : Target) : Prop :=
  ∀ region : Set Target, IsOpen region → point ∈ region →
    ∀ᶠ idx in along, (family idx ∩ region).Nonempty

def Contained (along : Filter Index) (family : Index → Set Target) (limit : Set Target) : Prop :=
  ∀ region : Set Target, IsOpen region → limit ⊆ region → ∀ᶠ idx in along, family idx ⊆ region

variable {family : Index → Set Target} {limit : Set Target}

theorem approached_of_tendsto {point : Target} {select : Index → Target}
    (inside : ∀ᶠ idx in along, select idx ∈ family idx) (converges : Tendsto select along (𝓝 point)) :
    Approached along family point := by
  intro region opened member
  filter_upwards [inside, converges (opened.mem_nhds member)] with idx belongs hit
  exact ⟨select idx, belongs, hit⟩

theorem approached_closure (lower : ∀ point ∈ limit, Approached along family point) :
    ∀ point ∈ closure limit, Approached along family point := by
  intro point member region opened inside
  obtain ⟨nearby, near, belongs⟩ := mem_closure_iff.mp member region opened inside
  exact lower nearby belongs region opened near

theorem hausdorff_iff (compact : ∀ idx, IsCompact (family idx)) (inhabited : ∀ idx, (family idx).Nonempty)
    (closedLimit : IsCompact limit) (nonempty : limit.Nonempty) :
    Tendsto (fun idx => hausdorffDist (family idx) limit) along (𝓝 0) ↔
      Contained along family limit ∧ ∀ point ∈ limit, Approached along family point := by
  let inputs : Index → NonemptyCompacts Target := fun idx => ⟨⟨family idx, compact idx⟩, inhabited idx⟩
  let result : NonemptyCompacts Target := ⟨⟨limit, closedLimit⟩, nonempty⟩
  change Tendsto (fun idx => dist (inputs idx) result) along (𝓝 0) ↔ _
  rw [← tendsto_iff_dist_tendsto_zero]
  constructor
  · intro converges
    constructor
    · intro region opened covers
      exact converges ((NonemptyCompacts.isOpen_subsets_of_isOpen opened).mem_nhds covers)
    · intro point member region opened inside
      exact converges ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen opened).mem_nhds
        ⟨point, member, inside⟩)
  · rintro ⟨upper, lower⟩
    apply tendsto_def.mpr
    intro neighborhood member
    obtain ⟨_, ⟨regions, ⟨finite, _, opened⟩, rfl⟩, ⟨covered, hits⟩, sub⟩ :=
      NonemptyCompacts.isTopologicalBasis.mem_nhds_iff.mp member
    have allHits : ∀ᶠ idx in along, ∀ region ∈ regions, (family idx ∩ region).Nonempty := by
      refine (eventually_all_finite finite).mpr ?_
      intro region used
      obtain ⟨point, belongs, inside⟩ := hits region used
      exact lower point belongs region (opened region used) inside
    filter_upwards [upper _ (isOpen_sUnion opened) covered, allHits] with idx small meets
    exact sub (show inputs idx ∈ _ from ⟨small, meets⟩)

namespace Blowup

variable {fast slow : ℝ → ℝ} {fold height : ℝ} {eps : Index → ℝ} {traces : Index → Set Plane}

theorem planar_of_lifted (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (positive : ∀ idx, 0 < eps idx) (compact : ∀ idx, IsCompact (traces idx))
    (inhabited : ∀ idx, (traces idx).Nonempty)
    (lifted : Tendsto (fun idx => hausdorffDist (liftSet fold height (eps idx) (traces idx))
      (liftedLimit fast fold height)) along (𝓝 0)) :
    Tendsto (fun idx => hausdorffDist (traces idx) (gamma fast fold height)) along (𝓝 0) := by
  let inputs : Index → NonemptyCompacts Space := fun idx =>
    ⟨⟨liftSet fold height (eps idx) (traces idx), lift_compact (positive idx) (compact idx)⟩,
      (inhabited idx).image _⟩
  let result : NonemptyCompacts Space := ⟨⟨liftedLimit fast fold height, limit_compact shape units⟩,
    limit_nonempty fast fold height⟩
  have convergence : Tendsto inputs along (𝓝 result) := tendsto_iff_dist_tendsto_zero.mpr lifted
  have projected := ((shadow_continuous fold height).nonemptyCompacts_map.tendsto result).comp convergence
  rw [tendsto_iff_dist_tendsto_zero] at projected
  simp only [Function.comp_apply, TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_map] at projected
  change Tendsto (fun idx => hausdorffDist (shadow fold height '' liftSet fold height (eps idx) (traces idx))
    (shadow fold height '' liftedLimit fast fold height)) along (𝓝 0) at projected
  simpa only [shadow_limit shape, shadow_lift] using projected

theorem lift_criterion {sets : Index → Set Space}
    (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (compact : ∀ idx, IsCompact (sets idx)) (inhabited : ∀ idx, (sets idx).Nonempty)
    (upper : Contained along sets (liftedLimit fast fold height))
    (regular : ∀ point ∈ gamma fast fold height \ {(fold, height)},
      Approached along sets (embed (displacement fold height 0 point)))
    (boundary : ∀ clock, Approached along sets (equatorPoint (Equator.crossing clock)))
    (inner : ∀ level < Airy.airyPole, Approached along sets (innerPoint level)) :
    Tendsto (fun idx => hausdorffDist (sets idx) (liftedLimit fast fold height)) along (𝓝 0) := by
  apply (hausdorff_iff compact inhabited (limit_compact shape units) (limit_nonempty _ _ _)).mpr
  refine ⟨upper, ?_⟩
  rintro point (⟨base, regularBase, rfl⟩ | arc | interior)
  · exact regular base regularBase
  · rw [← equator_covered] at arc
    refine approached_closure ?_ _ arc
    rintro _ ⟨clock, rfl⟩
    exact boundary clock
  · refine approached_closure ?_ _ interior
    rintro _ ⟨level, below, rfl⟩
    exact inner level below

end Blowup
end LongestPeriod

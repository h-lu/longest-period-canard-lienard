module

public import Canard.ShallowGap
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section
noncomputable section
open Set Filter Topology Metric TopologicalSpace
namespace LongestPeriod

abbrev PairSpace := ℝ × NonemptyCompacts Plane

def compactTrace (orbit : Set Plane) : NonemptyCompacts Plane := by
  classical
  exact if good : IsCompact orbit ∧ orbit.Nonempty then ⟨⟨orbit, good.1⟩, good.2⟩
    else ⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty _⟩

theorem compactTrace_eq {orbit : Set Plane} (compact : IsCompact orbit) (nonempty : orbit.Nonempty) :
    (compactTrace orbit : Set Plane) = orbit := by
  rw [compactTrace, dite_eq_left ⟨compact, nonempty⟩]
  rfl

theorem Cycle.trace_eq {rhs : Plane → Plane} {orbit : Set Plane} {duration : ℝ} (cycle : Cycle rhs orbit duration) :
    (compactTrace orbit : Set Plane) = orbit := compactTrace_eq cycle.compact cycle.nonempty

theorem PairSpace.separation {fast : ℝ → ℝ} {fold height : ℝ} (shape : H1 fast fold height) (pair : PairSpace) :
    dist pair (Competitor.transition shape) = Competitor.separation fast fold height pair.1 pair.2 := by
  rw [Prod.dist_eq, Real.dist_eq]
  change max |pair.1 - 0| (hausdorffDist (pair.2 : Set Plane) (gamma fast fold height)) = _
  rw [sub_zero]; rfl

theorem periods.image {path : ℝ → Plane} {duration span : ℝ} (period : duration ∈ periods path)
    (wide : duration ≤ span) : path '' Icc 0 span = range path := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  have full := period.2.image_Icc period.1 0
  rw [zero_add] at full
  exact full ▸ image_mono (f := path) (Icc_subset_Icc_right wide)

variable {Index : Type*} {along : Filter Index} {paths : Index → ℝ → Plane} {path : ℝ → Plane}
  {span duration : ℝ}

theorem uniform_of_joint {value : ℝ} (continuous : ContinuousAt path value)
    (joint : Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2) (along ×ˢ 𝓝 value) (𝓝 (path value))) :
    TendstoUniformlyOnFilter paths path along (𝓝 value) := by
  have limit := (continuous.tendsto.comp (tendsto_snd (f := along))).dist joint
  rw [dist_self] at limit
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun _ pos => limit.eventually_lt_const pos

theorem trace_limit (continuous : Continuous path) (period : duration ∈ periods path) (wide : duration ≤ span)
    (full : ∀ᶠ idx in along, ∃ time ∈ periods (paths idx), time ≤ span)
    (joint : ∀ time ∈ Icc 0 span,
      Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2) (along ×ˢ 𝓝 time) (𝓝 (path time))) :
    Tendsto (fun idx => hausdorffDist (range (paths idx)) (range path)) along (𝓝 0) := by
  have uniform : TendstoUniformlyOn paths path along (Icc 0 span) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      (tendstoLocallyUniformlyOn_iff_filter.mpr fun time mem =>
        (uniform_of_joint continuous.continuousAt (joint time mem)).mono_right nhdsWithin_le_nhds)
  apply tendsto_order.mpr
  refine ⟨fun _ low => .of_forall fun _ => low.trans_le hausdorffDist_nonneg, ?_⟩
  intro tol pos
  filter_upwards [full, Metric.tendstoUniformlyOn_iff.mp uniform _ (half_pos pos)] with idx complete close
  obtain ⟨time, good, small⟩ := complete
  rw [← periods.image good small, ← periods.image period wide]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos pos).le ?_ ?_) (half_lt_self pos)
  · rintro _ ⟨clock, inside, rfl⟩
    exact ⟨_, mem_image_of_mem path inside, (dist_comm _ _).trans_le (close _ inside).le⟩
  rintro _ ⟨clock, inside, rfl⟩
  exact ⟨_, mem_image_of_mem (paths idx) inside, (close _ inside).le⟩

end LongestPeriod

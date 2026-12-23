module

public import Canard.SolutionCluster

@[expose] public section
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
namespace LongestPeriod
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper eps duration radius : ℝ}
  {Index : Type*} {along : Ultrafilter Index} {pairs : Index → PairSpace} {times : Index → ℝ}

theorem transition_tube (shape : H1 fast fold height) (radius : ℝ) :
    ∃ region : Set Plane, IsCompact region ∧ ∀ pair : PairSpace, dist pair (transition shape) < radius →
      (pair.2 : Set Plane) ⊆ region := by
  obtain ⟨size, bound⟩ := shape.gamma_compact.isBounded.subset_closedBall 0
  refine ⟨_, isCompact_closedBall 0 (radius + size), ?_⟩
  intro pair close point inside
  rw [PairSpace.separation shape] at close
  have finite := hausdorffEDist_ne_top_of_nonempty_of_bounded pair.2.nonempty shape.gamma_nonempty
    pair.2.isCompact.isBounded shape.gamma_compact.isBounded
  obtain ⟨other, member, short⟩ := exists_dist_lt_of_hausdorffDist_lt inside ((le_max_right _ _).trans_lt close) finite
  exact (dist_triangle point other 0).trans (add_le_add short.le (bound member))

theorem transition_varies {path : ℝ → Plane} (shape : H1 fast fold height) (compact : IsCompact (range path))
    (near : hausdorffDist (range path) (gamma fast fold height) < height / 2) :
    ∃ time, path time ≠ path 0 := by
  by_contra! fixed
  have finite := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty path) shape.gamma_nonempty
    compact.isBounded shape.gamma_compact.isBounded
  have base : ((0 : ℝ), (0 : ℝ)) ∈ gamma fast fold height :=
    Or.inl ⟨0, ⟨shape.negative.le, shape.right_pos.le⟩, Prod.ext rfl shape.bottom⟩
  have top : (fold, height) ∈ gamma fast fold height :=
    Or.inr ⟨⟨le_rfl, (shape.negative.trans shape.right_pos).le⟩, rfl⟩
  obtain ⟨_, ⟨first, rfl⟩, one⟩ := exists_dist_lt_of_hausdorffDist_lt' base near finite
  obtain ⟨_, ⟨last, rfl⟩, two⟩ := exists_dist_lt_of_hausdorffDist_lt' top near finite
  rw [fixed first, Prod.dist_eq] at one
  rw [fixed last, Prod.dist_eq] at two
  have low := (le_max_right _ _).trans_lt one
  have high := (le_max_right _ _).trans_lt two
  simp only [Real.dist_eq, sub_zero] at low high
  linarith [(abs_lt.mp low).2, (abs_lt.mp high).1]

theorem cycle_cluster (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (small : radius < height / 2) (positive : 0 < duration)
    (timeLimit : Tendsto times (along : Filter Index) (𝓝 duration))
    (actual : ∀ᶠ idx in (along : Filter Index), (pairs idx).1 ∈ Icc lower upper ∧
      Cycle (field fast slow eps (pairs idx).1) (pairs idx).2 (times idx) ∧ dist (pairs idx) (transition shape) < radius) :
    ∃ pair : PairSpace, Tendsto pairs (along : Filter Index) (𝓝 pair) ∧ dist pair (transition shape) ≤ radius ∧
      ∃ least, Cycle (field fast slow eps pair.1) pair.2 least := by
  obtain ⟨region, compact, tube⟩ := transition_tube shape radius
  obtain ⟨bias, _, near⟩ := compact_ultralimit (along := along) (values := fun idx => (pairs idx).1)
    isCompact_Icc (actual.mono fun _ data => data.1)
  obtain ⟨paths, runs⟩ := Passage.eventually_select (actual.mono fun _ data => data.2.1)
  have bounded : ∀ᶠ idx in (along : Filter Index), ∀ time, paths idx time ∈ region := by
    filter_upwards [runs, actual] with idx sol valid time
    exact tube _ valid.2.2 (sol.2.1 ▸ mem_range_self time)
  have pool : IsCompact {path : ℝ → Plane | ∀ time, path time ∈ region} := isCompact_pi_infinite fun _ => compact
  obtain ⟨path, _, pointwise⟩ := compact_ultralimit (along := along) (values := paths) pool bounded
  obtain ⟨bound, lip⟩ := compact_speeds (eps := eps) (paths := paths) (biases := fun idx => (pairs idx).1)
    shape control compact ((actual.and (runs.and bounded)).mono fun _ data => ⟨data.1.1, data.2.1.1, data.2.2⟩)
  obtain ⟨continuous, joint⟩ := joint_path pointwise lip
  have sol := solution_limit (eps := eps) shape control near pointwise (runs.mono fun _ data => data.1) continuous joint
  have period : duration ∈ periods path := ⟨positive, periodic_limit timeLimit
    (runs.mono fun _ data => data.2.2.2.1.2) joint⟩
  have full := (runs.and (timeLimit.eventually_lt_const (lt_add_one _))).mono
    (fun _ data => show ∃ time ∈ periods _, time ≤ duration + 1 from ⟨_, data.1.2.2.2.1, data.2.le⟩)
  have trace := trace_limit continuous period (lt_add_one _).le full (fun time _ => joint time)
  have packed := compactTrace_eq (sol.compact period) (range_nonempty path)
  have converges : Tendsto (fun idx => (pairs idx).2) (along : Filter Index) (𝓝 (compactTrace (range path))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr (trace.congr' ?_)
    filter_upwards [runs] with idx info
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, packed, info.2.1]
  have limit : Tendsto pairs (along : Filter Index) (𝓝 (bias, compactTrace (range path))) := near.prodMk_nhds converges
  have close := le_of_tendsto (limit.dist (tendsto_const_nhds (x := transition shape))) (actual.mono fun _ data => data.2.2.le)
  refine ⟨_, limit, close, ?_⟩
  rw [PairSpace.separation shape] at close
  dsimp only at close ⊢
  rw [packed] at close ⊢
  have moves := transition_varies shape (sol.compact period) ((le_max_right _ _).trans_lt (close.trans_lt small))
  obtain ⟨least, minimal⟩ := sol.exists_least ((smooth_field shape.smooth control.smooth eps bias).of_le
    (show 1 ≤ (∞ : WithTop ℕ∞) by simp)) period moves
  exact ⟨least, path, sol, rfl, moves, minimal⟩

end LongestPeriod

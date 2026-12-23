module

public import Canard.LinearInterval
public import Canard.I41Flow

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace LongestPeriod

variable {flow : ℝ → ℝ → ℝ} {start stop bottom top initial : ℝ}
  {left right leftRate rightRate : ℝ → ℝ}

def BoxRegular (flow : ℝ → ℝ → ℝ) (start stop bottom top : ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry flow) (Icc start stop ×ˢ Icc bottom top)

theorem BoxRegular.lipschitz (regular : BoxRegular flow start stop bottom top) :
    ∃ bound : ℝ≥0, ∀ time ∈ Icc start stop, LipschitzOnWith bound (flow time) (Icc bottom top) := by
  obtain ⟨bound, all⟩ := ContDiffOn.exists_lipschitzOnWith regular one_ne_zero
    ((convex_Icc ..).prod (convex_Icc ..)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨bound, fun time member => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro first firstIn second secondIn
  simpa only [Function.uncurry_apply_pair, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
    all.dist_le_mul (time, first) ⟨member, firstIn⟩ (time, second) ⟨member, secondIn⟩

theorem scalar_comparison (order : start ≤ stop) {bound : ℝ≥0}
    (lower : ∀ time ∈ Icc start stop, HasDerivAt left (leftRate time) time)
    (upper : ∀ time ∈ Icc start stop, HasDerivAt right (rightRate time) time)
    (initialOrder : left start ≤ right start)
    (lowerBound : ∀ time ∈ Icc start stop, leftRate time ≤ flow time (left time))
    (upperBound : ∀ time ∈ Icc start stop, flow time (right time) ≤ rightRate time)
    (lip : ∀ time ∈ Icc start stop,
      dist (flow time (left time)) (flow time (right time)) ≤ bound * dist (left time) (right time)) :
    ∀ time ∈ Icc start stop, left time ≤ right time := by
  refine I41.scalar_ode_barrier_le (F := flow) order bound.coe_nonneg (HasDerivAt.continuousOn lower)
    (HasDerivAt.continuousOn upper) (fun time member => (lower time member).hasDerivWithinAt)
    (fun time member => (upper time member).hasDerivWithinAt) initialOrder ?_ ?_
  · intro time member
    exact (sub_nonpos.mpr (lowerBound time member)).trans (sub_nonneg.mpr (upperBound time member))
  · simpa only [Real.dist_eq] using lip

theorem BoxRegular.compare (regular : BoxRegular flow start stop bottom top) (order : start ≤ stop)
    (lower : ∀ time ∈ Icc start stop, HasDerivAt left (leftRate time) time)
    (upper : ∀ time ∈ Icc start stop, HasDerivAt right (rightRate time) time)
    (initialOrder : left start ≤ right start)
    (leftIn : MapsTo left (Icc start stop) (Icc bottom top))
    (rightIn : MapsTo right (Icc start stop) (Icc bottom top))
    (lowerBound : ∀ time ∈ Icc start stop, leftRate time ≤ flow time (left time))
    (upperBound : ∀ time ∈ Icc start stop, flow time (right time) ≤ rightRate time) :
    ∀ time ∈ Icc start stop, left time ≤ right time := by
  obtain ⟨bound, lip⟩ := regular.lipschitz
  exact scalar_comparison (bound := bound) order lower upper initialOrder lowerBound upperBound
    fun time member => (lip time member).dist_le_mul _ (leftIn member) _ (rightIn member)

theorem BoxRegular.clipped_solution (regular : BoxRegular flow start stop bottom top)
    (order : start ≤ stop) (bounds : bottom ≤ top) (initial : ℝ) :
    let clipped := fun time value => flow time (projIcc bottom top bounds value)
    ∃ path : ℝ → ℝ, path start = initial ∧
      (∀ time ∈ Icc start stop, HasDerivAt path (clipped time (path time)) time) ∧
      ∃ bound : ℝ≥0, ∀ time ∈ Icc start stop, LipschitzWith bound (clipped time) := by
  obtain ⟨bound, lip⟩ := regular.lipschitz
  let clipped := fun time value => flow time (projIcc bottom top bounds value)
  have global (time : ℝ) (member : time ∈ Icc start stop) : LipschitzWith bound (clipped time) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    refine ((lip time member).dist_le_mul _ (projIcc bottom top bounds first).property
      _ (projIcc bottom top bounds second).property).trans (mul_le_mul_of_nonneg_left ?_ bound.coe_nonneg)
    have short := (LipschitzWith.projIcc bounds).dist_le_mul first second
    rw [NNReal.coe_one, one_mul] at short
    exact short
  have continuous : Continuous (fun pair : Icc start stop × ℝ => clipped pair.1 pair.2) := by
    exact (ContDiffOn.continuousOn regular).comp_continuous
      (f := fun pair : Icc start stop × ℝ => ((pair.1 : ℝ), (projIcc bottom top bounds pair.2 : ℝ)))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd).subtype_val)
      (fun pair => ⟨pair.1.property, (projIcc bottom top bounds pair.2).property⟩)
  let system : NavierStokes.TangentODE.IntervalSystem ℝ :=
    ⟨start, stop, order, initial, clipped, bound, global, continuous⟩
  obtain ⟨path, first, eq⟩ := system.exists_solution
  exact ⟨path, first, eq, bound, global⟩

theorem BoxRegular.trapped_solution (regular : BoxRegular flow start stop bottom top)
    (order : start ≤ stop) (bounds : bottom ≤ top)
    (lower : ∀ time ∈ Icc start stop, HasDerivAt left (leftRate time) time)
    (upper : ∀ time ∈ Icc start stop, HasDerivAt right (rightRate time) time)
    (initialOrder : initial ∈ Icc (left start) (right start))
    (leftIn : MapsTo left (Icc start stop) (Icc bottom top))
    (rightIn : MapsTo right (Icc start stop) (Icc bottom top))
    (lowerBound : ∀ time ∈ Icc start stop, leftRate time ≤ flow time (left time))
    (upperBound : ∀ time ∈ Icc start stop, flow time (right time) ≤ rightRate time) :
    ∃ path : ℝ → ℝ, path start = initial ∧
      (∀ time ∈ Icc start stop, HasDerivAt path (flow time (path time)) time) ∧
      ∀ time ∈ Icc start stop, path time ∈ Icc (left time) (right time) := by
  let clipped := fun time value => flow time (projIcc bottom top bounds value)
  have unchanged (time value : ℝ) (member : value ∈ Icc bottom top) : clipped time value = flow time value := by
    simp [clipped, projIcc_of_mem bounds member]
  obtain ⟨path, first, eq, bound, global⟩ := regular.clipped_solution order bounds initial
  have above := scalar_comparison (flow := clipped) (bound := bound) order lower eq
    (initialOrder.1.trans_eq first.symm)
    (fun time member => (lowerBound time member).trans_eq (unchanged _ _ (leftIn member)).symm)
    (fun _ _ => le_rfl) (fun time member => (global time member).dist_le_mul _ _)
  have below := scalar_comparison (flow := clipped) (bound := bound) order eq upper
    (first.trans_le initialOrder.2) (fun _ _ => le_rfl)
    (fun time member => (unchanged _ _ (rightIn member)).trans_le (upperBound time member))
    (fun time member => (global time member).dist_le_mul _ _)
  refine ⟨path, first, ?_, fun time member => ⟨above time member, below time member⟩⟩
  intro time member
  exact (eq time member).congr_deriv (unchanged _ _
    ⟨(leftIn member).1.trans (above time member), (below time member).trans (rightIn member).2⟩)

end LongestPeriod

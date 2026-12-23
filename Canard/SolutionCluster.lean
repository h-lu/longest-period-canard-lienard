module

public import Canard.SmoothStrand

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace LongestPeriod

theorem compact_ultralimit {Index Target : Type*} [TopologicalSpace Target] {along : Ultrafilter Index}
    {values : Index → Target} {region : Set Target} (compact : IsCompact region)
    (stay : ∀ᶠ idx in (along : Filter Index), values idx ∈ region) :
    ∃ value ∈ region, Tendsto values (along : Filter Index) (𝓝 value) := by
  obtain ⟨value, inside, limit⟩ := compact.ultrafilter_le_nhds' (Ultrafilter.map values along)
    (Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp stay))
  rw [Ultrafilter.coe_map] at limit
  exact ⟨value, inside, limit⟩

variable {Index : Type*} {along : Filter Index} {paths : Index → ℝ → Plane} {path : ℝ → Plane}
  {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {region : Set Plane}
  {biases times : Index → ℝ}

theorem joint_path [along.NeBot] {bound : ℝ≥0} (pointwise : Tendsto paths along (𝓝 path))
    (uniform : ∀ᶠ idx in along, LipschitzWith bound (paths idx)) :
    Continuous path ∧ ∀ time, Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2)
      (along ×ˢ 𝓝 time) (𝓝 (path time)) := by
  have lip : LipschitzWith bound path := by
    apply LipschitzWith.of_dist_le_mul
    intro first last
    exact le_of_tendsto ((pointwise.apply_nhds first).dist (pointwise.apply_nhds last))
      (uniform.mono fun _ good => good.dist_le_mul _ _)
  refine ⟨lip.continuous, fun time => ?_⟩
  have small := (tendsto_const_nhds (x := time)).dist (tendsto_snd (f := along) (g := 𝓝 time))
  rw [dist_self] at small
  have target := small.const_mul (bound : ℝ)
  rw [mul_zero] at target
  apply ((pointwise.apply_nhds time).comp tendsto_fst).congr_dist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds target (.of_forall fun _ => dist_nonneg)
    ((tendsto_fst.eventually uniform).mono fun _ lip => lip.dist_le_mul _ _)

theorem compact_speeds (shape : H1 fast fold height) (control : H2 slow fold lower upper) (compact : IsCompact region)
    (runs : ∀ᶠ idx in along, biases idx ∈ Icc lower upper ∧ Solves (field fast slow eps (biases idx)) (paths idx) ∧
      ∀ time, paths idx time ∈ region) :
    ∃ bound, ∀ᶠ idx in along, LipschitzWith bound (paths idx) := by
  obtain ⟨cap, bounded⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn
    (s := Icc lower upper ×ˢ region) (biased_smooth shape control eps).continuous.continuousOn
  refine ⟨⟨|cap|, abs_nonneg _⟩, ?_⟩
  filter_upwards [runs] with idx data
  apply lipschitzWith_of_nnNorm_deriv_le (fun time => (data.2.1 time).differentiableAt)
  intro time
  rw [(data.2.1 time).deriv]
  exact NNReal.coe_le_coe.mp ((bounded (biases idx, paths idx time) ⟨data.1, data.2.2 time⟩).trans (le_abs_self _))

theorem solution_limit [along.NeBot] (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (near : Tendsto biases along (𝓝 bias)) (pointwise : Tendsto paths along (𝓝 path))
    (runs : ∀ᶠ idx in along, Solves (field fast slow eps (biases idx)) (paths idx))
    (continuous : Continuous path)
    (joint : ∀ time, Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2) (along ×ˢ 𝓝 time) (𝓝 (path time))) :
    Solves (field fast slow eps bias) path := by
  intro time
  have differential := (biased_smooth shape control eps).continuous
  have rate := (differential.tendsto (bias, path time)).comp
    ((near.comp tendsto_fst).prodMk_nhds (joint time))
  have cont : Continuous (fun tick => field fast slow eps bias (path tick)) :=
    differential.comp (continuous_const.prodMk continuous)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := paths)
    (f' := fun idx tick => field fast slow eps (biases idx) (paths idx tick))
    (g' := fun tick => field fast slow eps bias (path tick))
    (uniform_of_joint cont.continuousAt rate) ?_ (.of_forall fun tick => pointwise.apply_nhds tick)
  exact (tendsto_fst.eventually runs).mono fun pair sol => sol pair.2

theorem periodic_limit [along.NeBot] (small : Tendsto times along (𝓝 duration))
    (periodic : ∀ᶠ idx in along, Function.Periodic (paths idx) (times idx))
    (joint : ∀ time, Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2) (along ×ˢ 𝓝 time) (𝓝 (path time))) :
    Function.Periodic path duration := by
  intro time
  have before := (joint time).comp (tendsto_id.prodMk tendsto_const_nhds)
  have after := (joint (time + duration)).comp (tendsto_id.prodMk (small.const_add time))
  exact tendsto_nhds_unique after (before.congr' (periodic.mono fun _ valid => (valid time).symm))

end LongestPeriod

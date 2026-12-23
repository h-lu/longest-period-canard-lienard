module

public import Canard.ShallowRates

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

theorem Varying.mapping {Index State : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    {along : Filter Index} {base : Index → ℝ} {inputs : Index → ℝ → State} {velocities : Index → State}
    {result : Index × ℝ → ℝ} {point gain : State} {field : State → ℝ}
    (approach : Tendsto (fun idx => inputs idx (base idx)) along (𝓝 point))
    (derivatives : ∀ᶠ idx in along, HasDerivAt (inputs idx) (velocities idx) (base idx))
    (limit : Tendsto velocities along (𝓝 gain)) (smooth : ContDiffAt ℝ ∞ field point)
    (same : ∀ᶠ idx in along, ∀ᶠ value in 𝓝 (base idx), field (inputs idx value) = result (idx, value)) :
    Response along base result (fderiv ℝ field point gain) := by
  have reg := approach.eventually ((contDiffAt_infty.mp smooth 1).eventually (by simp))
  have change := (smooth.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp approach
  have applied := isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ field point, gain)
  have calculated : ∀ᶠ idx in along, HasDerivAt (fun value => result (idx, value))
      (fderiv ℝ field (inputs idx (base idx)) (velocities idx)) (base idx) := by
    filter_upwards [reg, derivatives, same] with idx ready diff eq
    exact ((ready.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ diff).congr_of_eventuallyEq
      (eq.mono fun _ equal => equal.symm)
  apply (response_iff (calculated.mono fun _ good => good.differentiableAt)).mpr
  exact (applied.comp (change.prodMk_nhds limit)).congr' (calculated.mono fun _ diff => diff.deriv.symm)

namespace Competitor
open Passage Varying

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height} {charts : Sample → Outlet.ChartData}

def launch (charts : Sample → Outlet.ChartData) (sample : Sample) (level : ℝ) : Jump.Params :=
  (sample.delta ^ 3, level, (charts sample).solve level)

def launchDrift (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (sample : Sample) :
    Jump.Params := (0, 1, deriv (charts sample).solve (outlet route sample))

namespace Catalog
variable (family : Catalog route lower upper boundary size price charts)
include family

theorem launch_limit : Tendsto (fun sample => launch charts sample (outlet route sample))
    (shallow fast slow fold height lower upper boundary) (𝓝 (0, height, 0)) := by
  have small := (Branch.cube_pos_limit family.limits.delta).mono_right nhdsWithin_le_nhds
  have bias := family.limits.bias_limit
  rw [family.control.zero] at bias
  have actual := small.prodMk_nhds ((family.limits.leave_limit route.departure).prodMk_nhds bias)
  apply actual.congr'
  filter_upwards [family.covers] with sample record
  rw [launch, record.solved.sectionEq.center]
  rfl

theorem launch_deriv : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
    HasDerivAt (launch charts sample) (launchDrift route charts sample) (outlet route sample) := by
  filter_upwards [family.covers] with sample record
  have diff := (record.solved.sectionEq.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk diff)

theorem jump_change : Response (shallow fast slow fold height lower upper boundary) (outlet route) (entry route charts) 1 ∧
    Response (shallow fast slow fold height lower upper boundary) (outlet route) (jumpCost route charts) 0 ∧
    Tendsto (entry route charts) (trialFilter route lower upper boundary) (𝓝 height) := by
  obtain ⟨solve, center, smooth, nearby⟩ := route.channel.chart family.shape family.control
  have approach := family.launch_limit
  have diff := family.launch_deriv
  have speed : Tendsto (launchDrift route charts) (shallow fast slow fold height lower upper boundary) (𝓝 (0, 1, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds family.bias_change)
  have agree : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      ∀ᶠ level in 𝓝 (outlet route sample), solve (launch charts sample level) =
        (entry route charts (sample, level), jumpCost route charts (sample, level)) := by
    filter_upwards [family.covers, diff, approach.eventually nearby.eventually_nhds] with sample record tangent near
    filter_upwards [record.solved.follows, tangent.continuousAt.tendsto.eventually near] with level pair seg
    exact seg.read family.shape pair.1.raw.jump
  have actual := route.channel.derivative smooth nearby 1
  have first := Varying.mapping (result := entry route charts) approach diff speed smooth.fst
    (agree.mono fun _ near => near.mono fun _ eq => congrArg Prod.fst eq)
  have second := Varying.mapping (result := jumpCost route charts) approach diff speed smooth.snd
    (agree.mono fun _ near => near.mono fun _ eq => congrArg Prod.snd eq)
  have one := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp _ (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
  have two := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _ (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at one two
  rw [one, ContinuousLinearMap.comp_apply, actual] at first
  rw [two, ContinuousLinearMap.comp_apply, actual] at second
  refine ⟨first, second, Varying.limit (base := outlet route) ?_ ?_⟩
  · filter_upwards [family.covers] with sample record
    have good := record.solved.follows.self_of_nhds
    exact (good.1.entry.comp _ good.2.2).continuousAt
  have bound := smooth.continuousAt.tendsto.comp approach
  rw [center] at bound
  exact bound.fst_nhds.congr' (agree.mono fun _ near => congrArg Prod.fst near.self_of_nhds)

end Catalog
end Competitor
end LongestPeriod

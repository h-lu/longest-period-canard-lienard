module

public import Canard.ImplicitSection
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
noncomputable section
open Filter Set Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod

variable {project selector : ℝ → ℝ} {point : ℝ}

def LinearChange (selector : ℝ → ℝ) (point : ℝ) :=
  (fun value => selector value - selector point) =O[𝓝 point] (fun value => value - point)

theorem LinearChange.continuous (bound : LinearChange selector point) : ContinuousAt selector point := by
  have shift := (tendsto_id : Tendsto id (𝓝 point) (𝓝 point)).sub_const point
  rw [sub_self] at shift
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using
    ((IsBigO.trans_tendsto bound shift).add_const (selector point))

theorem LinearChange.projection (bound : LinearChange selector point)
    (regular : DifferentiableAt ℝ project (selector point))
    (sectionEq : ∀ᶠ value in 𝓝 point, project (selector value) = value) : deriv project (selector point) ≠ 0 := by
  intro zero
  have diff := regular.hasDerivAt
  rw [zero] at diff
  have small := hasDerivAt_iff_isLittleO.mp diff
  simp only [smul_zero, sub_zero] at small
  have composed := (small.comp_tendsto bound.continuous.tendsto).trans_isBigO bound
  have flat : HasDerivAt id (0 : ℝ) point := by
    apply HasDerivAt.of_isLittleO
    apply composed.congr' _ EventuallyEq.rfl
    filter_upwards [sectionEq] with value eq
    simp only [Function.comp_apply, sectionEq.self_of_nhds, eq, id_eq, smul_zero, sub_zero]
  exact zero_ne_one (flat.unique (hasDerivAt_id point))

theorem LinearChange.inverse (bound : LinearChange selector point)
    (smooth : ∀ᶠ param in 𝓝 (selector point), ContDiffAt ℝ ∞ project param)
    (sectionEq : ∀ᶠ value in 𝓝 point, project (selector value) = value) :
    ∀ᶠ value in 𝓝 point, ContDiffAt ℝ ∞ selector value ∧ deriv selector value ≠ 0 := by
  let equation := fun pair : Plane => project pair.2 - pair.1
  have regular : ∀ᶠ pair in 𝓝 (point, selector point), ContDiffAt ℝ ∞ equation pair := by
    filter_upwards [continuousAt_snd.tendsto.eventually smooth] with pair good
    exact (good.comp pair contDiffAt_snd).sub contDiffAt_fst
  have diff := smooth.self_of_nhds.differentiableAt (by simp)
  obtain ⟨solve, branch⟩ := implicit_section regular (diff.hasDerivAt.sub_const point)
    (bound.projection diff sectionEq)
  have approach : Tendsto (fun value => (value, selector value)) (𝓝 point) (𝓝 (point, selector point)) :=
    tendsto_id.prodMk_nhds bound.continuous
  have agree : selector =ᶠ[𝓝 point] solve := by
    filter_upwards [approach.eventually branch.unique, sectionEq] with value unique eq
    exact (unique.mp (by simp only [equation, eq, sectionEq.self_of_nhds, sub_self])).symm
  filter_upwards [branch.smooth, agree.eventuallyEq_nhds, sectionEq.eventually_nhds,
    bound.continuous.tendsto.eventually smooth] with value good same identity reg
  have actual := good.congr_of_eventuallyEq same
  refine ⟨actual, ?_⟩
  have inverse := (reg.differentiableAt (by simp)).hasDerivAt.comp value (actual.differentiableAt (by simp)).hasDerivAt
  have slope := inverse.unique ((hasDerivAt_id value).congr_of_eventuallyEq identity)
  intro zero
  rw [zero, mul_zero] at slope
  exact zero_ne_one slope

theorem LinearChange.retract (bound : LinearChange selector point)
    (smooth : ∀ᶠ param in 𝓝 (selector point), ContDiffAt ℝ ∞ project param)
    (sectionEq : ∀ᶠ value in 𝓝 point, project (selector value) = value) :
    ∀ᶠ param in 𝓝 (selector point), selector (project param) = param := by
  obtain ⟨reg, nonzero⟩ := (bound.inverse smooth sectionEq).self_of_nhds
  have diff := reg.hasStrictDerivAt (reg.differentiableAt (by simp)).hasDerivAt (by simp)
  rw [← diff.map_nhds_eq nonzero, eventually_map]
  exact sectionEq.mono fun _ eq => congrArg selector eq

end LongestPeriod

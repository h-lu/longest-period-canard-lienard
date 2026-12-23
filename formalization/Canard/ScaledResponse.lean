module

public import Canard.PeriodSplit
public import Canard.ExitUniformJet

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

variable {State Output : Type} [NormedAddCommGroup State] [NormedSpace ℝ State]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

structure ScaledResponse (scale : Plane → ℝ) (values : ℝ → ℝ → State) (point gain : State) : Prop where
  approaches : Tendsto (fun data : Plane => values data.1 data.2) escaping (𝓝 point)
  regular : ∀ᶠ data in escaping, DifferentiableAt ℝ (values data.1) data.2
  response : Tendsto (fun data => (scale data)⁻¹ • deriv (values data.1) data.2) escaping (𝓝 gain)

namespace ScaledResponse
variable {scale : Plane → ℝ} {values other : ℝ → ℝ → State} {point gain : State}
  {outputs : ℝ → ℝ → Output} {target result : Output}

theorem congr (first : ScaledResponse scale values point gain)
    (same : ∀ᶠ data in escaping, values data.1 data.2 = other data.1 data.2) :
    ScaledResponse scale other point gain := by
  refine ⟨first.approaches.congr' same, ?_, first.response.congr' ?_⟩
  · filter_upwards [first.regular, escape_near same] with data reg near
    exact reg.congr_of_eventuallyEq (show values data.1 =ᶠ[𝓝 data.2] other data.1 from near).symm
  · filter_upwards [escape_near same] with data near
    rw [(show values data.1 =ᶠ[𝓝 data.2] other data.1 from near).deriv_eq]

theorem const {family : ℝ → State} (small : Tendsto family (𝓝[>] 0) (𝓝 point)) (scale : Plane → ℝ) :
    ScaledResponse scale (fun delta _ => family delta) point 0 := by
  have limits : Tendsto (Prod.fst : Plane → ℝ) escaping (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨universal_scale.small, universal_scale.positive⟩
  refine ⟨small.comp limits, Eventually.of_forall fun _ => differentiableAt_const _, ?_⟩
  simpa using (tendsto_const_nhds (x := (0 : State)) (f := escaping))

theorem pair (first : ScaledResponse scale values point gain) (second : ScaledResponse scale outputs target result) :
    ScaledResponse scale (fun delta label => (values delta label, outputs delta label)) (point, target) (gain, result) := by
  refine ⟨first.approaches.prodMk_nhds second.approaches, ?_, (first.response.prodMk_nhds second.response).congr' ?_⟩
  · filter_upwards [first.regular, second.regular] with data left right
    exact left.prodMk right
  filter_upwards [first.regular, second.regular] with data left right
  rw [(left.hasDerivAt.prodMk right.hasDerivAt).deriv]
  rfl

theorem map (first : ScaledResponse scale values point gain) {field : State → Output}
    (smooth : ContDiffAt ℝ ∞ field point) :
    ScaledResponse scale (fun delta label => field (values delta label)) (field point)
      (fderiv ℝ field point gain) := by
  have reg := first.approaches.eventually ((contDiffAt_infty.mp smooth 1).eventually (by simp))
  have limit := (smooth.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp first.approaches
  have applied := isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ field point, gain)
  refine ⟨smooth.continuousAt.tendsto.comp first.approaches, ?_,
    (applied.comp (limit.prodMk_nhds first.response)).congr' ?_⟩
  · filter_upwards [first.regular, reg] with data regular near
    exact (near.differentiableAt (by simp)).comp _ regular
  filter_upwards [first.regular, reg] with data regular near
  have eq := ((near.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt data.2 regular.hasDerivAt).deriv
  change fderiv ℝ field (values data.1 data.2) ((scale data)⁻¹ • deriv (values data.1) data.2) =
    (scale data)⁻¹ • deriv (field ∘ values data.1) data.2
  rw [eq, map_smul]

theorem real {values : ℝ → ℝ → ℝ} {point gain : ℝ} (first : ScaledResponse scale values point gain) :
    Tendsto (fun data => deriv (values data.1) data.2 / scale data) escaping (𝓝 gain) := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using first.response

theorem mk_real {values : ℝ → ℝ → ℝ} {point gain : ℝ}
    (approaches : Tendsto (fun data : Plane => values data.1 data.2) escaping (𝓝 point))
    (regular : ∀ᶠ data in escaping, DifferentiableAt ℝ (values data.1) data.2)
    (response : Tendsto (fun data => deriv (values data.1) data.2 / scale data) escaping (𝓝 gain)) :
    ScaledResponse scale values point gain :=
  ⟨approaches, regular, by simpa only [div_eq_inv_mul, smul_eq_mul] using response⟩

theorem fst {values : ℝ → ℝ → State × Output} {point gain : State × Output}
    (first : ScaledResponse scale values point gain) :
    ScaledResponse scale (fun delta label => (values delta label).1) point.1 gain.1 := by
  let linear := ContinuousLinearMap.fst ℝ State Output
  have mapped := first.map (field := linear) linear.contDiff.contDiffAt
  rw [linear.hasFDerivAt.fderiv] at mapped
  exact mapped

theorem snd {values : ℝ → ℝ → State × Output} {point gain : State × Output}
    (first : ScaledResponse scale values point gain) :
    ScaledResponse scale (fun delta label => (values delta label).2) point.2 gain.2 := by
  let linear := ContinuousLinearMap.snd ℝ State Output
  have mapped := first.map (field := linear) linear.contDiff.contDiffAt
  rw [linear.hasFDerivAt.fderiv] at mapped
  exact mapped

end ScaledResponse
end LongestPeriod.Passage

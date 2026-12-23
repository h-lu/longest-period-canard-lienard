module

public import Canard.FlowPatch

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias start stop time base : ℝ}
  {path : ℝ → Plane} {evolve : Evolution}

namespace FlowPatch

def evaluation (evolve : Evolution) (bias : ℝ) (data : Plane × ℝ) := evolve (bias, data.1) data.2

theorem eval_diff (flow : FlowPatch fast slow eps bias start stop path evolve) (inside : time ∈ Ioo start stop) :
    DifferentiableAt ℝ (evaluation evolve bias) (path 0, time) := by
  have regular := (flow.smooth.self_of_nhds time inside).differentiableAt (by simp)
  exact regular.comp (path 0, time) (f := fun pair : Plane × ℝ => (pair.2, bias, pair.1)) (by fun_prop)

theorem fixed_diff (flow : FlowPatch fast slow eps bias start stop path evolve) (inside : time ∈ Ioo start stop) :
    HasFDerivAt (fun point => evolve (bias, point) time) (transport evolve bias (path 0) time) (path 0) :=
  ((flow.eval_diff inside).comp (path 0) (f := fun point => (point, time)) (by fun_prop)).hasFDerivAt

theorem transport_tangent (flow : FlowPatch fast slow eps bias start stop path evolve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (sol : Solves (field fast slow eps bias) path) (inside : time ∈ Ioo start stop) :
    transport evolve bias (path 0) time (field fast slow eps bias (path 0)) = field fast slow eps bias (path time) := by
  have diff := (flow.fixed_diff inside).comp_hasDerivAt 0 (sol 0)
  have right : HasDerivAt (fun shift => path (time + shift)) (field fast slow eps bias (path time)) 0 := by
    exact (show HasDerivAt path (field fast slow eps bias (path time)) (time + 0) by
      rw [add_zero]; exact sol _).comp_const_add time 0
  have near : Tendsto (fun shift => (bias, path shift)) (𝓝 0) (𝓝 (bias, path 0)) :=
    tendsto_const_nhds.prodMk_nhds (sol 0).continuousAt
  apply HasDerivAt.unique diff
  apply right.congr_of_eventuallyEq
  filter_upwards [near.eventually flow.paths] with shift good
  have smooth : ContDiff ℝ 1 (field fast slow eps bias) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  exact Follows.agree isOpen_Ioo isPreconnected_Ioo good.2
    (second := fun clock => path (clock + shift)) (fun clock _ => sol.shift shift clock)
    (fun _ _ => smooth.contDiffAt) (show (0 : ℝ) ∈ Ioo start stop from ⟨flow.before, flow.after⟩)
    (by simpa only [zero_add] using good.1) inside

theorem moving_diff (flow : FlowPatch fast slow eps bias start stop path evolve)
    (inside : time ∈ Ioo start stop) {initial : ℝ → Plane} {clock : ℝ → ℝ} {tangent : Plane} {rate : ℝ}
    (first : initial base = path 0) (last : clock base = time)
    (initialDiff : HasDerivAt initial tangent base) (clockDiff : HasDerivAt clock rate base) :
    HasDerivAt (fun param => evolve (bias, initial param) (clock param))
      (transport evolve bias (path 0) time tangent + rate • field fast slow eps bias (path time)) base := by
  let jac := fderiv ℝ (evaluation evolve bias) (path 0, time)
  have diff : HasFDerivAt (evaluation evolve bias) jac (path 0, time) := (flow.eval_diff inside).hasFDerivAt
  have space : jac (tangent, 0) = transport evolve bias (path 0) time tangent := by
    have split := (hasFDerivAt_id (𝕜 := ℝ) (path 0)).prodMk (hasFDerivAt_const time (path 0))
    have unique := (diff.comp (g := evaluation evolve bias) (f := fun point => (point, time))
      (path 0) split).unique (flow.fixed_diff inside)
    exact DFunLike.congr_fun unique tangent
  have temporal : jac (0, 1) = field fast slow eps bias (path time) := by
    have partialTime := diff.comp_hasDerivAt time ((hasDerivAt_const time (path 0)).prodMk (hasDerivAt_id' time))
    have ode := flow.paths.self_of_nhds.2 time inside
    rw [flow.center inside] at ode
    exact partialTime.unique ode
  have atBase : HasFDerivAt (evaluation evolve bias) jac (initial base, clock base) := by
    rw [first, last]; exact diff
  refine (atBase.comp_hasDerivAt base (initialDiff.prodMk clockDiff)).congr_deriv ?_
  rw [show (tangent, rate) = (tangent, (0 : ℝ)) + rate • ((0, 1) : Plane × ℝ) by ext <;> simp,
    map_add, map_smul, space, temporal]

theorem determinant (flow : FlowPatch fast slow eps bias start stop path evolve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (sol : Solves (field fast slow eps bias) path) (inside : time ∈ Ioo start stop) (tangent : Plane) (rate : ℝ) :
    I41.det2 (field fast slow eps bias (path time))
      (transport evolve bias (path 0) time tangent + rate • field fast slow eps bias (path time)) =
      Real.exp (-(∫ clock in (0 : ℝ)..time, deriv fast (path clock).1)) *
        I41.det2 (field fast slow eps bias (path 0)) tangent := by
  have invariant (vector other : Plane) : I41.det2 vector (other + rate • vector) = I41.det2 vector other := by
    simp only [I41.det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [invariant, ← flow.transport_tangent shape control sol inside, I41.det2_map_eq_det2_mul,
    flow.volume time inside]

end FlowPatch
end LongestPeriod

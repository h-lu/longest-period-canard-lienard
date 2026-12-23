module

public import Canard.I41Flow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {Param Input Output : Type}
  [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup Input] [NormedSpace ℝ Input]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

def fiber (field : Param × Input → Output) (param : Param) (value : Input) := field (param, value)

theorem fiber_derivative {point : Param × Input} {field : Param × Input → Output}
    (smooth : ContDiffAt ℝ ∞ field point) :
    ContDiffAt ℝ ∞ (fun arg : Param × Input => fderiv ℝ (fiber field arg.1) arg.2) point := by
  let family := fun arg : Param × Input => fiber field arg.1
  have reg : ContDiffAt ℝ ∞ (Function.uncurry family) (point, point.2) :=
    smooth.comp (f := fun pair : (Param × Input) × Input => (pair.1.1, pair.2))
      (point, point.2) (by fun_prop)
  exact reg.fderiv (f := family) (g := Prod.snd) contDiffAt_snd (by simp)

theorem fiber_jet {point : Param × Input} {field : Param × Input → Output}
    (smooth : ContDiffAt ℝ ∞ field point) (order : ℕ) :
    ContDiffAt ℝ ∞ (fun arg : Param × Input => iteratedFDeriv ℝ order (fiber field arg.1) arg.2) point := by
  induction order with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Input Output).symm.contDiff.contDiffAt.comp point smooth
  | succ order prev =>
    let transform := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (order + 1) => Input) Output).symm
    exact transform.contDiff.contDiffAt.comp point (fiber_derivative prev)

theorem fiber_iterated {point : Param × ℝ} {field : Param × ℝ → Output}
    (smooth : ContDiffAt ℝ ∞ field point) (order : ℕ) :
    ContDiffAt ℝ ∞ (fun arg : Param × ℝ => iteratedDeriv order (fiber field arg.1) arg.2) point := by
  simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin order) Output).symm.contDiff.contDiffAt.comp
    point (fiber_jet smooth order)

theorem fiber_local {point : Param × Input} {field : Param × Input → Output}
    (smooth : ContDiffAt ℝ ∞ field point) (order : ℕ) :
    ∀ᶠ arg in 𝓝 point, ContDiffAt ℝ order (fiber field arg.1) arg.2 := by
  filter_upwards [(contDiffAt_infty.mp smooth order).eventually (by simp)] with arg near
  exact near.comp (f := fun value => (arg.1, value)) arg.2 (contDiffAt_const.prodMk contDiffAt_id)

end LongestPeriod

module

public import Canard.OutletPulse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet

def horizontal (func : Plane → ℝ) (param level : ℝ) := fderiv ℝ func (param, level) (1, 0)

def vertical (func : Plane → ℝ) (param level : ℝ) := fderiv ℝ func (param, level) (0, 1)

variable {func : Plane → ℝ} {param level slope value : ℝ} {target levels : ℝ → ℝ}

theorem horizontal_diff (smooth : ContDiffAt ℝ ∞ func (param, level)) :
    HasDerivAt (fun input => func (input, level)) (horizontal func param level) param :=
  (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := func) param
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem vertical_eq (smooth : ContDiffAt ℝ ∞ func (param, level))
    (diff : HasDerivAt (fun point => func (param, point)) value level) : vertical func param level = value :=
  ((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := func) level
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).unique diff

theorem moving_zero (smooth : ContDiffAt ℝ ∞ func (param, levels param))
    (diff : HasDerivAt (fun point => func (param, point)) slope (levels param))
    (motion : HasDerivAt levels value param) {fixed : ℝ}
    (same : ∀ᶠ input in 𝓝 param, func (input, levels input) = fixed) :
    horizontal func param (levels param) + value * slope = 0 := by
  have linear := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (l := func) param
    ((hasDerivAt_id' _).prodMk motion)
  have zero := linear.unique ((hasDerivAt_const param fixed).congr_of_eventuallyEq same)
  rw [← vertical_eq smooth diff, horizontal, vertical]
  rw [show ((1, value) : Plane) = (1, 0) + value • ((0, 1) : Plane) by ext <;> simp, map_add, map_smul,
    smul_eq_mul] at zero
  exact zero

theorem exchange (smooth : ∀ᶠ input in 𝓝 param, ContDiffAt ℝ ∞ func (input, level))
    (law : ∀ᶠ input in 𝓝 param, HasDerivAt (fun point => func (input, point)) (target input) level)
    (diff : HasDerivAt target slope param) : HasDerivAt (horizontal func param) slope level := by
  have reg := smooth.self_of_nhds
  have twice := (reg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have first := (twice.hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ func) param
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).clm_apply (hasDerivAt_const _ ((0, 1) : Plane))
  have second := (twice.hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ func) level
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).clm_apply (hasDerivAt_const _ ((1, 0) : Plane))
  have same : (fun input => vertical func input level) =ᶠ[𝓝 param] target :=
    (smooth.and law).mono fun _ both => vertical_eq both.1 both.2
  have coeff := first.unique (diff.congr_of_eventuallyEq same)
  apply second.congr_deriv
  simp only [map_zero, add_zero] at coeff ⊢
  exact (reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _).trans coeff

end LongestPeriod.Outlet

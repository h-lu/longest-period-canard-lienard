module

public import Canard.PhysicalTest

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def graphSlope (fast slow : ℝ → ℝ) (data : Plane) (pos : ℝ) := (data.2 - fast pos) * density slow data.1 pos

def curvature (fast slow : ℝ → ℝ) (point : Sample) := deriv (deriv (graphSlope fast slow point.1)) point.2

def slopeBend (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  deriv (deriv (slope fast slow fold (inner delta bias) level)) (path level)

def priceSlope (slow : ℝ → ℝ) (point : Sample) := deriv (density slow point.1.1) point.2

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias level coord pos : ℝ} {point : Sample}

theorem partial_smooth {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {func : Space → ℝ → ℝ} {point : Space × ℝ}
    (reg : ContDiffAt ℝ ∞ (fun input : Space × ℝ => func input.1 input.2) point) :
    ContDiffAt ℝ ∞ (fun input : Space × ℝ => deriv (func input.1) input.2) point := by
  have lift : ContDiffAt ℝ ∞ (fun pair : (Space × ℝ) × ℝ => (pair.1.1, pair.2)) (point, point.2) := by fun_prop
  have joint : ContDiffAt ℝ ∞ (Function.uncurry (fun pair : Space × ℝ => func pair.1)) (point, point.2) :=
    reg.comp (g := fun input : Space × ℝ => func input.1 input.2) (point, point.2) lift
  have partialReg := joint.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
  exact partialReg.clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem price_smooth (control : H2 slow fold lower upper) (good : 0 < point.1.1 - slow point.2) :
    ContDiffAt ℝ ∞ (fun input : Sample => density slow input.1.1 input.2) point := by
  have reg := control.smooth
  exact (show ContDiffAt ℝ ∞ (fun input : Sample => input.1.1 - slow input.2) point by fun_prop).fun_inv good.ne'

theorem price_regular (control : H2 slow fold lower upper) : RegularTest slow (priceSlope slow) :=
  fun _ good => (partial_smooth (func := fun data : Plane => density slow data.1) (price_smooth control good)).continuousAt

theorem slope_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (good : 0 < point.1.1 - slow point.2) :
    ContDiffAt ℝ ∞ (fun input : Sample => graphSlope fast slow input.1 input.2) point := by
  have reg := shape.smooth
  exact (show ContDiffAt ℝ ∞ (fun input : Sample => input.1.2 - fast input.2) point by fun_prop).mul
    (price_smooth control good)

theorem curvature_regular (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    RegularTest slow (curvature fast slow) := fun _ good =>
  (partial_smooth (func := fun data => deriv (graphSlope fast slow data))
    (partial_smooth (func := graphSlope fast slow) (slope_smooth shape control good))).continuousAt

theorem price_deriv (control : H2 slow fold lower upper) (good : 0 < bias - slow pos) :
    HasDerivAt (density slow bias) (deriv slow pos / (bias - slow pos) ^ 2) pos := by
  have term := ((contDiff_infty_iff_deriv.mp control.smooth).1 pos).hasDerivAt
  exact ((term.const_sub bias).fun_inv good.ne').congr_deriv (by rw [neg_neg])

theorem curvature_fold (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : curvature fast slow ((0, height), fold) = 1 := by
  have pos : 0 < 0 - slow fold := by rw [zero_sub, units.2]; exact zero_lt_one
  have price := price_deriv control pos
  have first := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp shape.smooth).2).1
  have reg : ContDiffAt ℝ ∞ (deriv (density slow 0)) fold :=
    (partial_smooth (func := fun pair : Plane => density slow pair.1)
      (price_smooth (point := ((0, height), fold)) control pos)).comp fold
      (f := fun arg => ((0, height), arg)) (by fun_prop)
  have diff := ((first fold).hasDerivAt.neg.fun_mul price).fun_add
    (((shape.diff fold).hasDerivAt.const_sub height).fun_mul (reg.differentiableAt (by simp)).hasDerivAt)
  have near := (continuous_const.sub control.smooth.continuous (f := fun _ => (0 : ℝ))).continuousAt.eventually
    (lt_mem_nhds pos)
  have same : deriv (graphSlope fast slow (0, height)) =ᶠ[𝓝 fold] (fun arg =>
      -(deriv fast arg) * density slow 0 arg + (height - fast arg) * deriv (density slow 0) arg) := by
    filter_upwards [near] with arg safe
    have step := ((shape.diff arg).hasDerivAt.const_sub height).fun_mul (price_deriv control safe)
    rw [(price_deriv control safe).deriv]
    exact step.deriv
  unfold curvature
  dsimp only
  simp only [Pi.neg_apply] at diff
  rw [same.deriv_eq, diff.deriv]
  simp [shape.top, (shape.stationary fold).mpr (Or.inl rfl), density, units.1, units.2]

theorem slope_scale (shape : H1 fast fold height) (pos : 0 < delta) (slow : ℝ → ℝ) (bias level : ℝ) :
    slope fast slow fold (inner delta bias) level = fun value =>
      graphSlope fast slow (bias, height + delta ^ 2 * level) (fold + delta * value) / delta ^ 2 := by
  funext value
  simp only [graphSlope, density, shape.fold_expand, slope, numerator, speed, inner, one_mul, zero_add]
  field_simp
  ring

theorem scale_chain (func : ℝ → ℝ) (fold delta : ℝ) :
    deriv (fun value => func (fold + delta * value)) = fun value => delta * deriv func (fold + delta * value) := by
  funext value
  rw [deriv_comp_mul_left delta (fun offset => func (fold + offset)), deriv_comp_const_add, smul_eq_mul]

theorem slopeBend_eq (shape : H1 fast fold height) (pos : 0 < delta) (slow path : ℝ → ℝ) (bias level : ℝ) :
    slopeBend fast slow fold delta bias path level = curvature fast slow (sample fold height delta bias path level) := by
  let func := graphSlope fast slow (bias, height + delta ^ 2 * level)
  have first : deriv (slope fast slow fold (inner delta bias) level) =
      fun value => deriv func (fold + delta * value) / delta := by
    funext value
    rw [slope_scale shape pos, deriv_div_const, scale_chain]
    unfold func
    field_simp
  rw [slopeBend, first, deriv_div_const, scale_chain, mul_div_cancel_left₀ _ pos.ne']
  rfl

end LongestPeriod.Passage

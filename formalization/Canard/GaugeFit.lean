module

public import Canard.PotentialGauge

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def charge (slow : ℝ → ℝ) (origin : ℝ) (bias pos : Stencil ℝ) :=
  ((bias.pair pos).map (fun data => potential slow origin data.1 data.2)).total

def fareTotal (slow : ℝ → ℝ) (bias pos : Stencil ℝ) :=
  ((bias.pair pos).map (fun data => density slow data.1 data.2)).total

def mismatch (bias : Stencil ℝ) (radius step : ℝ) := |bias.total| + radius * step

structure GaugeFit (domain : Set Plane) (bias pos : Stencil ℝ) (width radius step : ℝ) : Prop where
  inside : (bias.center, pos.center) ∈ domain
  param : bias.Close radius step
  position : pos.Close radius step
  short : radius ≤ width

variable {fast slow : ℝ → ℝ} {domain : Set Plane} {origin width size radius step : ℝ} {bias pos : Stencil ℝ}

namespace PotentialGauge
variable (gauge : PotentialGauge fast slow origin domain width size)
  (fit : GaugeFit domain bias pos width radius step)
include gauge fit

theorem potential_error : |charge slow origin bias pos - (bias.center - slow pos.center) * pos.total| ≤
    size * mismatch bias radius step := by
  have diff : HasDerivAt (potential slow origin bias.center) (bias.center - slow pos.center) pos.center := by
    apply ((((hasDerivAt_id' pos.center).sub_const origin).const_mul bias.center).sub
      (Branch.primitive_diff gauge.last.continuous 0 pos.center)).congr_deriv
    ring
  exact gauge.primitive.coordinate fit.inside fit.param fit.position fit.short
    ((smooth_potential gauge.last origin).differentiable (by simp) _) diff

theorem curve_error : |(pos.map fast).total - deriv fast pos.center * pos.total| ≤
    size * mismatch bias radius step :=
  gauge.curve.coordinate fit.inside fit.param fit.position fit.short
    ((gauge.first.comp contDiff_snd).differentiable (by simp) _)
    ((gauge.first.differentiable (by simp) pos.center).hasDerivAt)

theorem feedback_error : |(pos.map fast).total - feedbackRate fast slow bias.center pos.center *
    charge slow origin bias pos| ≤ (1 + size) * (size * mismatch bias radius step) := by
  have same : deriv fast pos.center * pos.total = feedbackRate fast slow bias.center pos.center *
      ((bias.center - slow pos.center) * pos.total) := by
    rw [feedbackRate, ← mul_assoc, div_mul_cancel₀ _ (gauge.safe _ fit.inside)]
  rw [add_mul, one_mul]
  apply (abs_sub_le _ (deriv fast pos.center * pos.total) _).trans
  refine add_le_add (gauge.curve_error fit) ?_
  rw [same, ← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul (gauge.rate _ fit.inside) (gauge.potential_error fit) (abs_nonneg _) gauge.curve.nonneg

theorem position_bound {bound : ℝ} (control : |charge slow origin bias pos| ≤ bound) :
    |pos.total| ≤ size * (bound + size * mismatch bias radius step) := by
  have eq : pos.total = density slow bias.center pos.center * ((bias.center - slow pos.center) * pos.total) := by
    rw [density, inv_mul_cancel_left₀ (gauge.safe _ fit.inside)]
  rw [eq, abs_mul]
  apply mul_le_mul (gauge.inverse _ fit.inside) _ (abs_nonneg _) gauge.curve.nonneg
  have diff := abs_sub_abs_le_abs_sub ((bias.center - slow pos.center) * pos.total) (charge slow origin bias pos)
  rw [abs_sub_comm] at diff
  linarith only [control, diff, gauge.potential_error fit]

theorem price_bound {bound : ℝ} (control : |pos.total| ≤ bound) :
    |fareTotal slow bias pos| ≤ size * (bound + mismatch bias radius step) := by
  have estimate := gauge.price.estimate fit.inside (fit.param.pair fit.position) fit.short
  rw [Real.norm_eq_abs, Stencil.total_pair, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at estimate
  refine estimate.trans (mul_le_mul_of_nonneg_left ?_ gauge.price.nonneg)
  rw [mismatch, ← add_assoc]
  exact add_le_add_left (max_le (le_add_of_nonneg_left ((abs_nonneg _).trans control))
    (control.trans (le_add_of_nonneg_right (abs_nonneg _)))) _

end PotentialGauge
end LongestPeriod.Passage

module

public import Canard.PeriodReduction
public import Canard.DampedTail

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def heightDefect (fast slow : ℝ → ℝ) (fold offset : ℝ) :=
  -slow (fold + offset) - 2 * phi fast fold offset - foldCorrection fast slow fold * offset * phi fast fold offset

def weightRise (slow weight : ℝ → ℝ) (fold offset : ℝ) :=
  weight (fold + offset) + weight fold * slow (fold + offset)

def weightDefect (fast slow weight : ℝ → ℝ) (fold offset : ℝ) :=
  weightRise slow weight fold offset - 2 * deriv (weighted slow weight 0) fold * offset * phi fast fold offset

variable {fast slow weight func : ℝ → ℝ} {fold height lower upper radius : ℝ}

theorem quadratic_cost (smooth : ContDiff ℝ ∞ func) (zero : func 0 = 0) (flat : deriv func 0 = 0)
    (pos : 0 ≤ radius) : ∃ size ≥ 0, ∀ offset, |offset| ≤ radius → |func offset| ≤ size * offset ^ 2 := by
  obtain ⟨size, nonneg, bound⟩ := chord_cost (smooth_dslope smooth 0) pos
  refine ⟨size, nonneg, ?_⟩
  intro offset mem
  have first := bound _ mem
  rw [dslope_same, flat, sub_zero] at first
  have eq := chord_mul func 0 offset
  rw [zero, sub_zero, sub_zero] at eq
  rw [← eq, abs_mul]
  exact (mul_le_mul_of_nonneg_left first (abs_nonneg _)).trans_eq (by rw [mul_left_comm, ← sq, sq_abs])

theorem scaled_phi_diff (shape : H1 fast fold height) (units : Normalized fast slow fold) (scale : ℝ) :
    HasDerivAt (fun offset => scale * offset * phi fast fold offset) (scale / 2) 0 := by
  have change := (shape.phi_smooth.differentiable (by simp) 0).hasDerivAt
  apply (((hasDerivAt_id' (0 : ℝ)).const_mul scale).fun_mul change).congr_deriv
  rw [shape.phi_zero units]
  ring

theorem height_defect_cost (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 ≤ radius) :
    ∃ size ≥ 0, ∀ offset, |offset| ≤ radius → |heightDefect fast slow fold offset| ≤ size * offset ^ 2 := by
  have first := control.smooth
  have second := shape.phi_smooth
  refine quadratic_cost (by unfold heightDefect; fun_prop) ?_ ?_ pos
  · norm_num [heightDefect, units.2, shape.phi_zero units]
  have drift := (first.differentiable (by simp) (fold + 0)).hasDerivAt.comp (0 : ℝ)
    ((hasDerivAt_id' 0).const_add fold)
  have curve := (second.differentiable (by simp) 0).hasDerivAt.const_mul 2
  have diff : HasDerivAt (heightDefect fast slow fold) _ 0 :=
    (drift.neg.fun_sub curve).fun_sub (scaled_phi_diff shape units (foldCorrection fast slow fold))
  rw [diff.deriv, shape.phi_deriv, add_zero, foldCorrection]
  ring

theorem rise_smooth (control : H2 slow fold lower upper) (reg : ContDiff ℝ ∞ weight) :
    ContDiff ℝ ∞ (weightRise slow weight fold) := by
  have := control.smooth
  unfold weightRise
  fun_prop

theorem rise_zero (units : Normalized fast slow fold) (weight : ℝ → ℝ) : weightRise slow weight fold 0 = 0 := by
  simp [weightRise, show slow fold = -1 by linarith [units.2]]

theorem rise_diff (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (reg : ContDiff ℝ ∞ weight) : HasDerivAt (weightRise slow weight fold) (deriv (weighted slow weight 0) fold) 0 := by
  have good : 0 < 0 - slow fold := by rw [zero_sub, units.2]; norm_num
  have diff : HasDerivAt (weighted slow weight 0) _ fold :=
    (reg.differentiable (by simp) fold).hasDerivAt.fun_mul (price_deriv control good)
  have shift := (hasDerivAt_id' (0 : ℝ)).const_add fold
  have one := (reg.differentiable (by simp) (fold + 0)).hasDerivAt.comp (0 : ℝ) shift
  have two := (control.smooth.differentiable (by simp) (fold + 0)).hasDerivAt.comp (0 : ℝ) shift
  apply (one.fun_add (two.const_mul (weight fold))).congr_deriv
  rw [diff.deriv, add_zero, density, zero_sub, units.2]
  ring

theorem weight_defect_cost (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (reg : ContDiff ℝ ∞ weight) (pos : 0 ≤ radius) :
    ∃ size ≥ 0, ∀ offset, |offset| ≤ radius → |weightDefect fast slow weight fold offset| ≤ size * offset ^ 2 := by
  have first := rise_smooth control reg
  have second := shape.phi_smooth
  refine quadratic_cost (by unfold weightDefect; fun_prop) ?_ ?_ pos
  · simp [weightDefect, rise_zero units]
  have diff := (rise_diff control units reg).fun_sub (scaled_phi_diff shape units (2 * deriv (weighted slow weight 0) fold))
  exact diff.deriv.trans (by ring)

end LongestPeriod.Passage

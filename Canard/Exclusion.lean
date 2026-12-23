module

public import Canard.Model
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Function
namespace LongestPeriod

theorem periodic_monotone_constant {value : ℝ → ℝ} {period : ℝ} (positive : 0 < period)
    (repeats : Periodic value period) (mono : Monotone value) (first second : ℝ) :
    value first = value second := by
  obtain ⟨point, inside, same⟩ := repeats.exists_mem_Ico positive first second
  rw [same]
  exact le_antisymm ((mono inside.2.le).trans_eq (repeats second)) (mono inside.1)

theorem periodic_derivative_zero {value rate : ℝ → ℝ} {period : ℝ} (positive : 0 < period)
    (repeats : Periodic value period) (derivative : ∀ time, HasDerivAt value (rate time) time)
    (nonneg : ∀ time, 0 ≤ rate time) (time : ℝ) : rate time = 0 := by
  have fixed := periodic_monotone_constant positive repeats
    (monotone_of_hasDerivAt_nonneg derivative nonneg)
  exact (derivative time).unique ((hasDerivAt_const time (value time)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun point => fixed point time))

theorem cubic_derivative (pos : ℝ) : HasDerivAt cubic (pos + pos ^ 2) pos := by
  have base := hasDerivAt_id' pos
  exact (((base.fun_pow 2).div_const 2).add ((base.fun_pow 3).div_const 3)).congr_deriv
    (by norm_num)

theorem Solves.horizontal {fast slow : ℝ → ℝ} {eps bias : ℝ} {path : ℝ → Plane}
    (sol : Solves (field fast slow eps bias) path) (time : ℝ) :
    HasDerivAt (fun point => (path point).1) ((path time).2 - fast (path time).1) time :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time (sol time)

theorem Solves.vertical {fast slow : ℝ → ℝ} {eps bias : ℝ} {path : ℝ → Plane}
    (sol : Solves (field fast slow eps bias) path) (time : ℝ) :
    HasDerivAt (fun point => (path point).2) (eps * (bias - slow (path time).1)) time :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time (sol time)

def energy (eps coeff offset speed : ℝ) :=
  (eps + coeff * speed) * Real.exp (-(coeff * speed + coeff ^ 2 * offset ^ 2 / 2) / eps)

theorem energy_derivative {eps coeff damping time : ℝ} (positive : 0 < eps)
    {offset speed : ℝ → ℝ} (position : HasDerivAt offset (speed time) time)
    (acceleration : HasDerivAt speed
      (-eps * offset time - (damping + coeff * offset time + offset time ^ 2) * speed time) time) :
    HasDerivAt (fun point => energy eps coeff (offset point) (speed point))
      (coeff ^ 2 / eps * (damping + offset time ^ 2) * speed time ^ 2 *
        Real.exp (-(coeff * speed time + coeff ^ 2 * offset time ^ 2 / 2) / eps)) time := by
  have scaled := acceleration.const_mul coeff
  have quadratic := ((position.fun_pow 2).const_mul (coeff ^ 2)).div_const 2
  apply ((scaled.const_add eps).mul (((scaled.add quadratic).neg.div_const eps).exp)).congr_deriv
  norm_num
  field_simp
  ring

theorem vdp_nonnegative_constant {eps bias duration : ℝ} (positive : 0 < eps)
    (nonneg : 0 ≤ bias) {path : ℝ → Plane} (sol : Solves (field cubic id eps bias) path)
    (period : duration ∈ periods path) (time : ℝ) : path time = path 0 := by
  let offset := fun point => (path point).1 - bias
  let speed := fun point => (path point).2 - cubic (path point).1
  let coeff := 1 + 2 * bias
  let damping := bias + bias ^ 2
  have position (point : ℝ) : HasDerivAt offset (speed point) point :=
    (sol.horizontal point).sub_const bias
  have acceleration (point : ℝ) : HasDerivAt speed
      (-eps * offset point - (damping + coeff * offset point + offset point ^ 2) * speed point)
      point := by
    have slope := (cubic_derivative _).comp point (sol.horizontal point)
    apply ((sol.vertical point).sub slope).congr_deriv
    dsimp [coeff, damping, offset, speed]
    ring
  have repeats : Periodic (fun point => energy eps coeff (offset point) (speed point)) duration :=
    fun point => by simp only [offset, speed, period.2 point]
  have coeffPos : 0 < coeff := by unfold coeff; positivity
  have dampingNonneg : 0 ≤ damping := by unfold damping; positivity
  have zero := periodic_derivative_zero period.1 repeats
    (fun point => energy_derivative positive (position point) (acceleration point))
    (fun point => by positivity)
  have third (point : ℝ) : HasDerivAt (fun arg => offset arg ^ 3) 0 point := by
    apply ((position point).fun_pow 3).congr_deriv
    have vanish := zero point
    have factor : damping + offset point ^ 2 = 0 ∨ speed point = 0 := by
      by_contra! failure
      have pos := lt_of_le_of_ne (add_nonneg dampingNonneg (sq_nonneg (offset point)))
        (Ne.symm failure.1)
      have vel := sq_pos_of_ne_zero failure.2
      exact (ne_of_gt (by positivity)) vanish
    rcases factor with null | rest
    · have offsetZero : offset point = 0 := by nlinarith [sq_nonneg (offset point)]
      norm_num [offsetZero]
    · simp [rest]
  have fixed (point : ℝ) : (path point).1 = (path 0).1 := by
    have same : offset point ^ 3 = offset 0 ^ 3 := is_const_of_deriv_eq_zero
      (fun arg => (third arg).differentiableAt) (fun arg => (third arg).deriv) point 0
    have equal : offset point = offset 0 := (show Odd 3 by decide).pow_inj.mp same
    exact sub_left_inj.mp equal
  have stopped (point : ℝ) : (path point).2 = cubic (path point).1 := by
    apply sub_eq_zero.mp
    exact (sol.horizontal point).unique ((hasDerivAt_const point (path 0).1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fixed))
  exact Prod.ext (fixed time) (by rw [stopped time, stopped 0, fixed time])

theorem vdp_no_cycle {eps bias duration : ℝ} (positive : 0 < eps) (nonneg : 0 ≤ bias)
    (trace : Set Plane) : ¬ Cycle (field cubic id eps bias) trace duration := by
  rintro ⟨path, sol, _, ⟨time, changed⟩, least⟩
  exact changed (vdp_nonnegative_constant positive nonneg sol least.1 time)

theorem vdp_halfline_iff {eps bias duration : ℝ} (positive : 0 < eps) (trace : Set Plane) :
    (-1/2 ≤ bias ∧ Cycle (field cubic id eps bias) trace duration) ↔
    (bias ∈ Icc (-1/2) (1/2) ∧ Cycle (field cubic id eps bias) trace duration) := by
  constructor
  · rintro ⟨lower, cycle⟩
    have neg := lt_of_not_ge fun nonneg => vdp_no_cycle positive nonneg trace cycle
    exact ⟨⟨lower, by linarith⟩, cycle⟩
  · exact fun pair => ⟨pair.1.1, pair.2⟩

end LongestPeriod

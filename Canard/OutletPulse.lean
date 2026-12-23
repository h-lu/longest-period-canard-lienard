module

public import Canard.OutletDelay

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet
open Passage

def current (fast path : ℝ → ℝ) (delta level : ℝ) := (level - fast (path level)) / delta ^ 3

structure Pulse (fast slow : ℝ → ℝ) (start delta bias exit : ℝ) (path weight : ℝ → ℝ) : Prop where
  terminal : weight exit = current fast path delta exit
  equation : ∀ level ∈ Icc start exit, HasDerivAt weight
    (damping fast slow bias path level / delta ^ 3 * weight level) level

variable {fast slow path weight : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level : ℝ}

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (pulse : Pulse fast slow start delta bias exit path weight)
include arc

theorem continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (damping fast slow bias path) (Icc start exit) := by
  have cont := HasDerivAt.continuousOn arc.equation
  exact ((contDiff_infty_iff_deriv.mp shape.smooth).2.continuous.comp_continuousOn cont).neg.div
    (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)) (fun _ mem => (arc.speed mem).ne')

theorem flux (control : H2 slow fold lower upper) (mem : level ∈ Icc start exit) :
    HasDerivAt (fun point => potential slow fold bias (path point)) (current fast path delta level) level := by
  have pos := arc.positive
  have speed := arc.speed mem
  apply ((potential_diff control bias _).comp level (arc.equation _ mem)).congr_deriv
  unfold approachRate current
  field_simp

theorem flux_mass (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    (∫ level in start..exit, current fast path delta level) ≤ 4 * cut := by
  have cont : ContinuousOn (current fast path delta) (Icc start exit) := by
    have smooth := HasDerivAt.continuousOn arc.equation
    exact (continuousOn_id.sub (shape.smooth.continuous.comp_continuousOn smooth)).div_const _
  have prim : ∀ point ∈ uIcc start exit, HasDerivAt (fun arg => potential slow fold bias (path arg))
      (current fast path delta point) point := by
    rw [uIcc_of_le arc.order.le]; exact fun _ mem => arc.flux control mem
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim (cont.intervalIntegrable_of_Icc arc.order.le)]
  have fits (point : ℝ) (inside : point ∈ Icc start exit) : path point ∈ Icc (fold - radius) (fold + radius) := by
    have bound := abs_le.mp ((arc.range inside).trans arc.narrow)
    constructor <;> linarith [bound.1, bound.2]
  have slope := Branch.secant_bounds (show Differentiable ℝ (potential slow fold bias) from
    fun _ => (potential_diff control _ _).differentiableAt) (fun point here => by
      rw [(potential_diff control bias point).deriv]
      exact arc.bounds.drift _ arc.close _ (abs_le.mpr ⟨by linarith [here.1], by linarith [here.2]⟩))
    (fits _ (left_mem_Icc.mpr arc.order.le)) (fits _ (right_mem_Icc.mpr arc.order.le))
  have limits := arc.inside _ (left_mem_Icc.mpr arc.order.le)
  rw [← chord_mul, arc.hit]
  rw [arc.hit] at slope
  linarith only [mul_le_mul_of_nonneg_left slope.2 (show 0 ≤ fold + cut - path start by linarith [limits.2]),
    limits.1, arc.small]

include shape control pulse

theorem pulse_formula (mem : level ∈ Icc start exit) :
    weight exit = Real.exp (∫ point in level..exit, damping fast slow bias path point / delta ^ 3) * weight level := by
  have sub : Icc level exit ⊆ Icc start exit := Icc_subset_Icc_left mem.1
  have eq := I41.ode_integrating_factor mem.2 (((arc.continuous shape control).mono sub).div_const (delta ^ 3))
    (continuousOn_const (c := (0 : ℝ))) ((HasDerivAt.continuousOn pulse.equation).mono sub)
    (fun point here => by rw [add_zero]; exact (pulse.equation _ (sub (Ico_subset_Icc_self here))).hasDerivWithinAt)
    exit (right_mem_Icc.mpr mem.2)
  simpa using eq

theorem pulse_pos (above : fast (fold + cut) < exit) (mem : level ∈ Icc start exit) : 0 < weight level := by
  have pos : 0 < weight exit := by
    rw [pulse.terminal, current, arc.hit]
    exact div_pos (sub_pos.mpr above) (pow_pos arc.positive 3)
  rw [arc.pulse_formula shape control pulse mem] at pos
  exact pos_of_mul_pos_right pos (Real.exp_pos _).le

omit control in
theorem pulse_delay : Delay (damping fast slow bias path) start delta exit
    (fun point => weight point - current fast path delta point) := by
  refine ⟨sub_eq_zero.mpr pulse.terminal, ?_⟩
  intro point mem
  have diff := ((hasDerivAt_id' point).sub ((shape.diff _).hasDerivAt.comp point (arc.equation _ mem))).div_const
    (delta ^ 3)
  apply ((pulse.equation _ mem).sub diff).congr_deriv
  unfold current damping approachRate
  rw [div_mul_eq_div_div]
  ring

theorem pulse_mass : (∫ point in start..exit, weight point) ≤ (4 * rootBound size + 4) * cut := by
  have cont := HasDerivAt.continuousOn arc.equation
  have reg : ContinuousOn (current fast path delta) (Icc start exit) :=
    (continuousOn_id.sub (shape.smooth.continuous.comp_continuousOn cont)).div_const _
  have result := arc.delay_integral (arc.pulse_delay shape pulse)
  rw [intervalIntegral.integral_sub ((HasDerivAt.continuousOn pulse.equation).intervalIntegrable_of_Icc arc.order.le)
    (reg.intervalIntegrable_of_Icc arc.order.le)] at result
  linarith only [result, arc.flux_mass shape control]

end Controlled
end LongestPeriod.Outlet

module

public import Canard.OutletMotion

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Outlet.Controlled
open Passage

variable {fast slow path weight : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level
    step change : ℝ} {graph clock : Plane → ℝ}
  (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (move : Motion fast slow start (fold + cut) delta bias exit step change path graph clock)
include arc move

theorem force_end : force slow (fold + cut) bias change path graph exit = step * current fast path delta exit := by
  have pos := arc.positive
  have speed := arc.speed (right_mem_Icc.mpr arc.order.le)
  have endRate := (move.last arc.order.le).1
  unfold force current
  rw [eq_neg_of_add_eq_zero_left endRate, show fold + cut - path exit = 0 by rw [arc.hit, sub_self], mul_zero, add_zero]
  unfold approachRate
  field_simp

include shape control

theorem force_diff (mem : level ∈ Icc start exit) :
    HasDerivAt (force slow (fold + cut) bias change path graph)
      (damping fast slow bias path level / delta ^ 3 *
        (force slow (fold + cut) bias change path graph level - change * (fold + cut - path level))) level := by
  have pos := arc.positive
  have speed := arc.speed mem
  have vel := ((contDiff_infty_iff_deriv.mp control.smooth).1 _).hasDerivAt.comp level (arc.equation level mem)
  have diff := move.position_diff shape control pos mem speed
  apply ((((vel.const_sub bias).neg).mul diff).add (((arc.equation _ mem).const_sub (fold + cut)).const_mul
    change)).congr_deriv
  simp only [force, damping, priceRate, approachRate, Function.comp_apply, Pi.neg_apply]
  field_simp
  ring

theorem price_cont : ContinuousOn (priceRate slow bias change path graph) (Icc start exit) := by
  have cont := HasDerivAt.continuousOn arc.equation
  have reg := HasDerivAt.continuousOn (fun point (mem : point ∈ Icc start exit) =>
    move.position_diff shape control arc.positive mem (arc.speed mem))
  exact (((control.smooth.continuous_deriv (by simp)).comp_continuousOn cont).mul reg |>.sub continuousOn_const).div
    ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)).pow 2)
    fun _ mem => (pow_pos (arc.speed mem) 2).ne'

theorem cost_diff : HasDerivAt (fun param => -clock (param, start))
    (step * density slow bias (fold + cut) + ∫ level in start..exit, priceRate slow bias change path graph level) 0 := by
  have diff := (horizontal_diff (move.smooth _ (left_mem_Icc.mpr arc.order.le)).self_of_nhds.2).neg
  have prim : ∀ point ∈ uIcc start exit, HasDerivAt (horizontal clock 0) (priceRate slow bias change path graph point)
      point := by
    rw [uIcc_of_le arc.order.le]
    exact fun _ mem => move.price_diff control mem (arc.speed mem)
  apply diff.congr_deriv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim
    ((arc.price_cont shape control move).intervalIntegrable_of_Icc arc.order.le), ← arc.hit]
  linarith only [(move.last arc.order.le).2]

omit move in
theorem exit_pulse (drift : Motion fast slow start (fold + cut) delta bias exit 1 0 path graph clock) :
    Pulse fast slow start delta bias exit path (force slow (fold + cut) bias 0 path graph) := by
  refine ⟨by simpa using arc.force_end drift, ?_⟩
  intro point mem
  simpa only [zero_mul, sub_zero] using arc.force_diff shape control drift mem

end LongestPeriod.Outlet.Controlled

module

public import Canard.FoldIntegral
public import Canard.ExitTime

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {fast slow weight path : ℝ → ℝ}
  {fold height lower upper eta delta bias cap base start stop radius bound : ℝ}
  {deltas biases bases caps bounds stops : Index → ℝ} {paths : Index → ℝ → ℝ}

namespace Jump

def integral (fast weight path : ℝ → ℝ) (start stop : ℝ) :=
  ∫ pos in start..stop, weight pos / (path pos - fast pos)

theorem integral_time (fast path : ℝ → ℝ) (start stop : ℝ) :
    integral fast (fun _ => 1) path start stop = time fast path start stop := by simp [integral, time, one_div]

theorem Channel.integral_bound (channel : Channel fast slow height start stop) (shape : H1 fast fold height)
    (regular : Continuous weight) : ∃ size : ℝ, 0 ≤ size ∧ ∀ eps bias entry path,
    channel.Run eps bias entry path → |integral fast weight path start stop| ≤ size := by
  let expr := fun point : Plane => weight point.1 / (point.2 - fast point.1)
  have smooth := shape.smooth.continuous
  have cont : ContinuousOn expr (Icc start stop ×ˢ band height channel.margin) := by
    unfold expr
    exact ContinuousOn.div₀ (by fun_prop) (by fun_prop) (fun _ mem =>
      sub_ne_zero.mpr ((channel.gap _ mem.1).trans_le mem.2.1).ne')
  obtain ⟨size, all⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cont
  refine ⟨|size| * |stop - start|, by positivity, ?_⟩
  intro eps bias entry path run
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro pos active
  have mem : pos ∈ Icc start stop := by simpa only [uIcc_of_le channel.order.le] using uIoc_subset_uIcc active
  exact (all (pos, path pos) ⟨mem, run.bounded mem⟩).trans (le_abs_self _)

end Jump

namespace Passage

theorem integrand_continuous (control : H2 slow fold lower upper) (regular : Continuous weight)
    (cont : ContinuousOn path (Icc start stop))
    (safe : ∀ time ∈ Icc start stop, 0 < speed slow fold (inner delta bias) (path time)) :
    ContinuousOn (integrand slow weight fold delta bias path) (Icc start stop) := by
  have coords : ContinuousOn (fun time => fold + delta * path time) (Icc start stop) :=
    continuousOn_const.add (continuousOn_const.mul cont)
  exact (regular.comp_continuousOn coords).mul
    ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn coords)).inv₀
      (fun _ mem => (safe _ mem).ne'))

theorem cost_add (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path)
    (box : FoldBox fast slow fold delta bias cap) (out : ExitBox fast slow fold delta bias bound)
    (control : H2 slow fold lower upper) (regular : Continuous weight) :
    cost slow weight fold delta bias path (-cap) stop = cost slow weight fold delta bias path (-cap) 0 +
      cost slow weight fold delta bias path 0 stop := by
  have before := integrand_continuous control regular (HasDerivAt.continuousOn crossing.equation)
    (fun _ mem => crossing.regular box mem)
  have after := integrand_continuous control regular (HasDerivAt.continuousOn exit.equation)
    (delta := delta) (bias := bias) (fun _ mem => (show (0 : ℝ) < 1 / 2 by norm_num).trans_le
      (out.drift _ (exit.bounded mem)).1)
  rw [cost, cost, cost, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (before.intervalIntegrable_of_Icc (neg_nonpos.mpr box.nonneg)) (after.intervalIntegrable_of_Icc exit.pos.le)]

theorem cost_time (slow path : ℝ → ℝ) (fold delta bias start stop : ℝ) (positive : 0 < delta) :
    cost slow (fun _ => 1) fold delta bias path start stop =
      delta ^ 3 * (delta⁻¹ * elapsed slow fold delta bias path start stop) := by
  simp only [cost, integrand, weighted, one_mul, density, inner, elapsed, speed]
  field_simp

theorem ThroughFold.departure_bound
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : Continuous weight) :
    (fun idx => cost slow weight fold (deltas idx) (biases idx) (paths idx) 0 (stops idx)) =O[along]
      (fun idx => deltas idx ^ 2) := by
  obtain ⟨size, all⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (regular.continuousOn (s := Icc (fold - radius) (fold + radius)))
  refine IsBigO.of_bound (2 * |size| * (Airy.airyPole + 1)) ?_
  filter_upwards [passage.departure.solutions, passage.departure.boxes, passage.departure.positive,
    passage.fixed, (passage.stop_limit shape control units).eventually_lt_const (lt_add_one _)]
    with idx exit box pos fixed short
  have estimate (time : ℝ) (inside : time ∈ uIoc 0 (stops idx)) :
      ‖integrand slow weight fold (deltas idx) (biases idx) (paths idx) time‖ ≤ 2 * |size| := by
    have mem : time ∈ Icc 0 (stops idx) := by simpa only [uIcc_of_le exit.pos.le] using uIoc_subset_uIcc inside
    have bounded := exit.bounded mem
    have good := (box.drift _ bounded).1
    have safe := (show (0 : ℝ) < 1/2 by norm_num).trans_le good
    have small : |deltas idx * paths idx time| ≤ radius := by
      rw [abs_mul, abs_of_pos pos]
      exact (mul_le_mul_of_nonneg_left bounded pos.le).trans_eq fixed
    have place : fold + deltas idx * paths idx time ∈ Icc (fold - radius) (fold + radius) :=
      ⟨by linarith [(abs_le.mp small).1], by linarith [(abs_le.mp small).2]⟩
    have bound : |(speed slow fold (inner (deltas idx) (biases idx)) (paths idx time))⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr safe), inv_le_iff_one_le_mul₀ safe]
      linarith
    rw [integrand, weighted, norm_mul, mul_comm]
    exact mul_le_mul bound ((all _ place).trans (le_abs_self _)) (norm_nonneg _) (by norm_num)
  have result := intervalIntegral.norm_integral_le_of_norm_le_const estimate
  rw [sub_zero, abs_of_pos exit.pos] at result
  rw [cost, norm_mul, mul_comm _ ‖deltas idx ^ 2‖]
  exact mul_le_mul_of_nonneg_left (result.trans (mul_le_mul_of_nonneg_left short.le (by positivity))) (norm_nonneg _)

theorem ThroughFold.integral_limit
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : Continuous weight) :
    Tendsto (fun idx => cost slow weight fold (deltas idx) (biases idx) (paths idx) (-caps idx) (stops idx)) along
      (𝓝 (∫ pos in fold..middle fast fold (height - eta), weight pos * clockRate fast slow pos)) := by
  have before := passage.entrance.integral_limit shape control regular
  have after := (passage.departure_bound shape control units regular).trans_tendsto
    (by simpa using passage.departure.small.pow 2)
  have both := before.add after
  rw [add_zero] at both
  apply both.congr'
  filter_upwards [passage.entrance.boxes, passage.departure.boxes, passage.entrance.solutions,
    passage.departure.solutions] with idx box out crossing exit
  exact (cost_add crossing exit box out control regular).symm

end Passage
end LongestPeriod

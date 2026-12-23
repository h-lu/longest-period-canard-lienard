module

public import Canard.OutletBarriers

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet

structure Delay (rate : ℝ → ℝ) (start delta exit : ℝ) (val : ℝ → ℝ) : Prop where
  terminal : val exit = 0
  equation : ∀ level ∈ Icc start exit, HasDerivAt val ((rate level * val level - 1) / delta ^ 3) level

variable {fast slow path val rate fence slope : ℝ → ℝ}
  {fold height start stop radius price cut size delta bias exit level : ℝ}

theorem Delay.below (data : Delay rate start delta exit val) (mem : level ∈ Icc start stop) (last : stop ≤ exit)
    (terminal : val stop < fence stop)
    (diff : ∀ point ∈ Icc level stop, HasDerivAt fence (slope point) point)
    (strict : ∀ point ∈ Icc level stop, slope point < (rate point * fence point - 1) / delta ^ 3) :
    val level < fence level := by
  have sub := Icc_subset_Icc mem.1 last
  have cont := (HasDerivAt.continuousOn data.equation).mono sub
  apply sub_neg.mp
  apply backward_strict (val := fun point => val point - fence point) mem.2
    (cont.sub (HasDerivAt.continuousOn diff)) (sub_neg.mpr terminal)
  intro point here contact
  refine ⟨_, (data.equation _ (sub here)).sub (diff _ here), ?_⟩
  rw [sub_eq_zero.mp contact]
  exact sub_pos.mpr (strict _ here)

theorem root_fence_integral (order : start ≤ stop) (below : stop < height) (wide : 4 ≤ size) :
    IntervalIntegrable (rootFence height size) volume start stop ∧
    (∫ point in start..stop, rootFence height size point) ≤ 2 * rootBound size * √(height - start) := by
  have int := (HasDerivAt.continuousOn (fun point (here : point ∈ Icc start stop) =>
    root_diff (here.2.trans_lt below) size)).intervalIntegrable_of_Icc (μ := volume) order
  have prim : ∀ point ∈ uIcc start stop, HasDerivAt (fun arg => -(2 * rootBound size) * √(height - arg))
      (rootFence height size point) point := by
    rw [uIcc_of_le order]
    intro point mem
    have pos := sub_pos.mpr (mem.2.trans_lt below)
    apply ((((hasDerivAt_id' point).const_sub height).sqrt pos.ne').const_mul _).congr_deriv
    have good := Real.sqrt_pos_of_pos pos
    unfold rootFence
    field_simp
  refine ⟨int, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim int]
  have pos : 0 < rootBound size := by linarith [rootBound_large wide]
  linarith only [mul_nonneg pos.le (Real.sqrt_nonneg (height - stop))]

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (data : Delay (damping fast slow bias path) start delta exit val)
include arc data

theorem delay_top (mem : level ∈ Icc start exit) : val level < topFence size delta exit level := by
  apply data.below mem le_rfl _ (fun _ _ => top_diff arc.positive _ _ _)
  · intro point here
    exact top_strict arc.wide arc.positive here.2 (arc.weak (Icc_subset_Icc_left mem.1 here))
  rw [data.terminal]
  exact div_pos (Real.exp_pos _) arc.positive

theorem delay_root (mem : level ∈ Icc start exit) (early : level ≤ pin height size delta) :
    val level < rootFence height size level := by
  let last := min (pin height size delta) exit
  have pos := arc.positive
  have big : 0 < size := by linarith [arc.wide]
  have high : pin height size delta < height := sub_lt_self height (pow_pos (mul_pos big pos) 2)
  have order : level ≤ last := le_min early mem.2
  have first : last ≤ pin height size delta := min_le_left ..
  have second : last ≤ exit := min_le_right ..
  have terminal : val last < rootFence height size last := by
    rcases min_choice (pin height size delta) exit with eq | eq
    · change last = pin height size delta at eq
      have estimate := (arc.delay_top data ⟨mem.1.trans order, second⟩).trans_le
        (top_upper arc.wide pos eq.ge arc.low)
      refine estimate.trans ?_
      rw [rootFence, eq, pin, sub_sub_cancel, Real.sqrt_sq (mul_pos big pos).le, rootBound]
      field_simp
      linarith
    change last = exit at eq
    rw [show val last = val exit by rw [eq], data.terminal]
    exact div_pos (by linarith [rootBound_large arc.wide] : 0 < rootBound size)
      (Real.sqrt_pos_of_pos (sub_pos.mpr (first.trans_lt high)))
  apply data.below ⟨mem.1, order⟩ second terminal (fun _ here => root_diff (here.2.trans_lt (first.trans_lt high)) _)
  intro point here
  have far : (size * delta) ^ 2 ≤ height - point := by
    have le := here.2.trans first
    unfold pin at le; linarith
  exact root_strict arc.wide pos far (arc.strong (Icc_subset_Icc mem.1 second here) far)

theorem delay_integral : (∫ point in start..exit, val point) ≤ 4 * rootBound size * cut := by
  let last := min (pin height size delta) exit
  have pos := arc.positive
  have big : 0 < size := by linarith [arc.wide]
  have high : pin height size delta < height := sub_lt_self height (pow_pos (mul_pos big pos) 2)
  have order : start ≤ last := le_min (by unfold pin; linarith [arc.deep]) arc.order.le
  have first : last ≤ pin height size delta := min_le_left ..
  have second : last ≤ exit := min_le_right ..
  have left : Icc start last ⊆ Icc start exit := Icc_subset_Icc_right second
  have right : Icc last exit ⊆ Icc start exit := Icc_subset_Icc_left order
  have cont := HasDerivAt.continuousOn data.equation
  have one := (cont.mono left).intervalIntegrable_of_Icc (μ := volume) order
  have two := (cont.mono right).intervalIntegrable_of_Icc (μ := volume) second
  have large : 0 < rootBound size := by linarith [rootBound_large arc.wide]
  obtain ⟨int, bound⟩ := root_fence_integral order (first.trans_lt high) arc.wide
  have early := (intervalIntegral.integral_mono_on order one int
    (fun _ mem => (arc.delay_root data (left mem) (mem.2.trans first)).le)).trans (bound.trans
      (mul_le_mul_of_nonneg_left (arc.root_bound (left_mem_Icc.mpr arc.order.le)) (by positivity)))
  have late : (∫ point in last..exit, val point) ≤ 2 * rootBound size * cut := by
    rcases min_choice (pin height size delta) exit with eq | eq
    · change last = pin height size delta at eq
      have estimate := intervalIntegral.integral_mono_on second two
        (intervalIntegrable_const (c := topBound size / delta)) (fun _ mem =>
          (arc.delay_top data (right mem)).le.trans (top_upper arc.wide pos (eq.ge.trans mem.1) arc.low))
      rw [intervalIntegral.integral_const, smul_eq_mul] at estimate
      refine estimate.trans ?_
      have upper : exit - last ≤ 2 * (size * delta) ^ 2 := by rw [eq, pin]; linarith [arc.low]
      refine (mul_le_mul_of_nonneg_right upper (div_pos (topBound_pos size) pos).le).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left arc.small (show 0 ≤ 2 * rootBound size by positivity))
      unfold rootBound
      field_simp
      linarith
    change last = exit at eq
    rw [eq, intervalIntegral.integral_same]
    exact mul_nonneg (by positivity) arc.cut_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals one two]
  linarith only [early, late]

end Controlled
end LongestPeriod.Outlet

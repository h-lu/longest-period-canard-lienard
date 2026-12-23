module

public import Canard.ForwardStability

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow curve other : ℝ → ℝ}
  {fold height lower upper port eps bias target cut finish second last start level : ℝ}

theorem Approach.near_cut (arc : Approach fast slow fold height start eps bias cut curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (here : level ∈ Icc start cut) :
    |curve level - fold| ≤ 2 * height / eps * |level - cut| := by
  have sub := Icc_subset_Icc_right (b := start) arc.atCut.2
  have diff := fun point mem => arc.equation point (sub mem)
  have bounded (point : ℝ) (mem : point ∈ Icc start cut) : |deriv curve point| ≤ 2 * height / eps := by
    have den := arc.denom (sub mem)
    have below := arc.below shape control mem
    have top := (shape.mid_anti.antitoneOn (left_mem_Icc.mpr shape.negative.le) below below.1).trans_eq shape.top
    have order := arc.gap_nonneg shape control mem
    rw [(diff _ mem).deriv, approachRate, abs_div, abs_of_pos den, abs_of_nonpos (sub_nonpos.mpr order),
      div_le_div_iff₀ den arc.positive]
    have small : -(point - fast (curve point)) ≤ 2 * height * (bias - slow (curve point)) := by
      linarith [mul_le_mul_of_nonneg_left (arc.drift _ (sub mem)).1 shape.positive.le, arc.inside.1, mem.1]
    linarith only [mul_le_mul_of_nonneg_right small arc.positive.le]
  have result := (convex_Icc start cut).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := curve) (C := 2 * height / eps)
    (fun _ mem => (diff _ mem).differentiableAt) (fun _ mem => bounded _ mem) (right_mem_Icc.mpr arc.atCut.1) here
  rw [arc.crosses] at result
  exact result

theorem Approach.entry_shift (arc : Approach fast slow fold height start eps bias cut curve)
    (next : Approach fast slow fold height start eps target second other)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    |curve start - other start| ≤ 3 * (2 * height / eps * |cut - second|) + 4 * (-fold) * |bias - target| := by
  have common := le_min arc.atCut.1 next.atCut.1
  have left := min_le_left cut second
  have right := min_le_right cut second
  apply (arc.backwards next shape control ⟨common, left⟩ ⟨common, right⟩).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total cut second with early | late
  · rw [min_eq_left early, arc.crosses, abs_sub_comm]
    exact next.near_cut shape control ⟨arc.atCut.1, early⟩
  · rw [min_eq_right late, next.crosses, abs_sub_comm cut]
    exact arc.near_cut shape control ⟨next.atCut.1, late⟩

namespace Forward

variable (arc : Forward fast slow fold height port eps bias cut finish curve)
  (next : Forward fast slow fold height port eps target second last other)
  (box : HeightControl fast slow fold height port)
include arc

theorem near_cut (tiny : |bias| ≤ box.width) (here : level ∈ Icc cut finish) :
    |curve level - fold| ≤ box.span / eps * |level - cut| := by
  have bounded (point : ℝ) (mem : point ∈ Icc cut finish) : |deriv curve point| ≤ box.span / eps := by
    have rate := box.bounded _ (arc.mapped box tiny mem)
    rw [(arc.equation _ mem).deriv, approachRate, mul_comm eps, ← div_div, abs_div, abs_of_pos arc.positive]
    exact div_le_div_of_nonneg_right rate arc.positive.le
  have result := (convex_Icc cut finish).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := curve) (C := box.span / eps)
    (fun _ mem => (arc.equation _ mem).differentiableAt) (fun _ mem => bounded _ mem)
    (left_mem_Icc.mpr (here.1.trans here.2)) here
  rw [arc.initial] at result
  exact result

include next

theorem exit_shift (shape : H1 fast fold height) (neg : port < 0) (tiny : |bias| ≤ box.width)
    (near : |target| ≤ box.width) :
    |finish - last| ≤ max |bias - target| (box.span / eps * |cut - second|) *
      Real.exp (box.size * (finish - cut) / eps) := by
  have begin := max_le arc.start.2 next.start.2
  have late := le_min arc.after.le next.after.le
  have first := le_max_left cut second
  have final := le_max_right cut second
  have result := arc.distance next box tiny near first final (begin.trans late) (min_le_left ..) (min_le_right ..)
  have initial : |curve (max cut second) - other (max cut second)| ≤ box.span / eps * |cut - second| := by
    rcases le_total cut second with before | later
    · rw [max_eq_right before, next.initial, abs_sub_comm cut]
      exact arc.near_cut box tiny ⟨before, next.start.2.trans arc.after.le⟩
    · rw [max_eq_left later, arc.initial, abs_sub_comm]
      exact next.near_cut box near ⟨later, arc.start.2.trans next.after.le⟩
  have length := sub_le_sub (min_le_left finish last) first
  refine (arc.hit_gap next shape neg).trans (result.trans (mul_le_mul (max_le_max le_rfl initial)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg _))))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left length box.size.coe_nonneg) arc.positive.le

end Forward
end LongestPeriod.Passage

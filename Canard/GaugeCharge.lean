module

public import Canard.GaugeError

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow path pos rate : ℝ → ℝ} {fold height lower upper delta bias cap base depth top eta size side start stop : ℝ}

theorem SameWing.dust_eq (here : SameWing side pos depth) (positive : 0 < depth) :
    dust side pos depth = (pos depth ^ 2 - 2 * depth) / (2 * depth * (pos depth + rim side depth) ^ 2) := by
  have nonzero := here.nonzero positive
  rw [dust, rim_sq here.unit positive.le]
  field_simp
  linear_combination -rim_sq here.unit positive.le

theorem SameWing.swing_eq (here : SameWing side pos depth) (positive : 0 < depth) (rate : ℝ → ℝ) :
    pos depth - rim side depth - swing side pos rate depth =
      (pos depth ^ 2 - 2 * depth + 2 * rate depth) / (pos depth + rim side depth) := by
  have nonzero := here.nonzero positive
  rw [swing]
  field_simp
  linear_combination -rim_sq here.unit positive.le

theorem rim_continuous (side : ℝ) : Continuous (rim side) := by unfold rim; fun_prop

theorem dust_continuous (cont : ContinuousOn pos (Icc start stop)) (big : 1 ≤ start)
    (wing : ∀ point ∈ Icc start stop, SameWing side pos point) : ContinuousOn (dust side pos) (Icc start stop) := by
  have smooth := (rim_continuous side).continuousOn (s := Icc start stop)
  refine (cont.sub smooth).div₀ ((smooth.pow 2).mul (cont.add smooth)) ?_
  intro point mem
  have positive := zero_lt_one.trans_le (big.trans mem.1)
  exact mul_ne_zero (pow_ne_zero 2 (rim_ne (wing _ mem).unit positive)) ((wing _ mem).nonzero positive)

theorem swing_continuous (cont : ContinuousOn pos (Icc start stop)) (reg : ContinuousOn rate (Icc start stop))
    (big : 1 ≤ start) (wing : ∀ point ∈ Icc start stop, SameWing side pos point) :
    ContinuousOn (swing side pos rate) (Icc start stop) :=
  (continuousOn_const.mul reg).div₀ (cont.add (rim_continuous side).continuousOn)
    fun _ mem => (wing _ mem).nonzero (zero_lt_one.trans_le (big.trans mem.1))

def rootWeight (depth : ℝ) := 1 / √depth

theorem root_cont (big : 1 ≤ start) : ContinuousOn rootWeight (Icc start stop) := by
  exact continuousOn_const.div₀ continuousOn_id.sqrt fun _ (mem : _ ∈ Icc start stop) =>
    (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (big.trans mem.1))).ne'

theorem root_integral (big : 1 ≤ start) (order : start ≤ stop) :
    (∫ point in start..stop, rootWeight point) ≤ 2 * √stop := by
  have prim : ∀ point ∈ uIcc start stop, HasDerivAt (fun arg => 2 * √arg) (rootWeight point) point := by
    rw [uIcc_of_le order]
    intro point mem
    have pos := zero_lt_one.trans_le (big.trans mem.1)
    apply ((Real.hasDerivAt_sqrt pos.ne').const_mul 2).congr_deriv
    unfold rootWeight
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim ((root_cont big).intervalIntegrable_of_Icc order)]
  exact sub_le_self _ (by positivity)

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
include test

theorem swing_bound (mem : depth ∈ Icc 0 cap) (big : 1 ≤ depth) (here : SameWing side (trail path) depth) :
    |trail path depth - rim side depth - swing side (trail path) (pace fast slow fold delta bias path) depth| ≤
      196 * size * delta * depth := by
  have positive := zero_lt_one.trans_le big
  have good := test.size_pos
  have width := test.strip.pos
  rw [here.swing_eq positive, abs_div, div_le_iff₀ (abs_pos.mpr (here.nonzero positive))]
  apply (test.scaled_gap mem big le_rfl).trans
  exact le_trans (le_of_eq (by ring : 196 * depth * (size * delta * √depth) = 196 * size * delta * depth * √depth))
    (mul_le_mul_of_nonneg_left (here.lower mem.1) (by positivity))

theorem dust_bound (mem : depth ∈ Icc 0 cap) (big : 1 ≤ depth) (here : SameWing side (trail path) depth) :
    |dust side (trail path) depth| ≤ 36 * size * delta * rootWeight depth +
      3 * (thinWeight depth * |pace fast slow fold delta bias path depth|) := by
  have positive := zero_lt_one.trans_le big
  have good := test.size_pos
  have width := test.strip.pos
  have den : depth ^ 2 ≤ 2 * depth * (trail path depth + rim side depth) ^ 2 := by
    have square := pow_le_pow_left₀ (Real.sqrt_nonneg _) (here.lower mem.1) 2
    rw [Real.sq_sqrt mem.1, sq_abs] at square
    rw [sq depth]
    exact mul_le_mul (by linarith) square positive.le (by positivity)
  rw [here.dust_eq positive, abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos positive 2) den)]
  apply (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos positive 2) den).trans
  apply (div_le_div_of_nonneg_right (test.energy_gap mem big) (sq_nonneg depth)).trans_eq
  rw [add_div, rootWeight, thinWeight]
  congr 1
  · field_simp
    exact Real.sq_sqrt mem.1
  field_simp

end GaugeControl
end LongestPeriod.Passage

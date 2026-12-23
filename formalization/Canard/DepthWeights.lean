module

public import Canard.DepthVariation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def thinWeight (depth : ℝ) := 1 / depth ^ 2

def thinRate (depth : ℝ) := -(2 / depth ^ 3)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base start stop depth : ℝ}

theorem thin_diff (big : 1 ≤ depth) : HasDerivAt thinWeight (thinRate depth) depth := by
  have pos := zero_lt_one.trans_le big
  apply ((hasDerivAt_const depth (1 : ℝ)).fun_div ((hasDerivAt_id' depth).pow 2) (pow_pos pos 2).ne').congr_deriv
  simp only [thinRate, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  ring

theorem thin_cont (big : 1 ≤ start) : ContinuousOn thinWeight (Icc start stop) :=
  HasDerivAt.continuousOn fun _ mem => thin_diff (big.trans mem.1)

theorem thin_rate_cont (big : 1 ≤ start) : ContinuousOn thinRate (Icc start stop) := by
  exact (continuousOn_const.div₀ (continuousOn_id.pow 3) (fun _ (mem : _ ∈ Icc start stop) =>
    (pow_pos (zero_lt_one.trans_le (big.trans mem.1)) 3).ne')).neg

theorem thin_integral (big : 1 ≤ start) (order : start ≤ stop) : (∫ point in start..stop, thinWeight point) ≤ 1 := by
  have prim : ∀ point ∈ uIcc start stop, HasDerivAt (fun arg => -(1 / arg)) (thinWeight point) point := by
    rw [uIcc_of_le order]
    intro point mem
    have pos := zero_lt_one.trans_le (big.trans mem.1)
    apply ((hasDerivAt_const point (1 : ℝ)).fun_div (hasDerivAt_id' point) pos.ne').neg.congr_deriv
    simp [thinWeight, neg_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim ((thin_cont big).intervalIntegrable_of_Icc order), sub_neg_eq_add]
  have pos := zero_lt_one.trans_le (big.trans order)
  exact (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))).trans ((one_div_le_one_div_of_le zero_lt_one big)
    |>.trans_eq (by norm_num))

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include arc

theorem thin_end (big : 1 ≤ depth) (high : depth ≤ cap) : |thinWeight depth * trail path depth| ≤ 6 := by
  have pos := zero_lt_one.trans_le big
  rw [abs_mul, thinWeight, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ (pow_pos pos 2), mul_comm _ (6 : ℝ)]
  exact (arc.trail_bound big high).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_self_iff.mpr (Or.inr big)).trans (le_self_pow₀ big (by decide))) (by norm_num))

theorem thin_fee (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap) :
    |∫ depth in start..stop, thinRate depth * trail path depth| ≤ 12 := by
  have smooth : ContinuousOn (fun point => thinRate point * trail path point) (Icc start stop) :=
    (thin_rate_cont big).mul (arc.depth_continuous.mono (Icc_subset_Icc (zero_le_one.trans big) high))
  apply (intervalIntegral.abs_integral_le_integral_abs order).trans
  apply (intervalIntegral.integral_mono_on order (smooth.abs.intervalIntegrable_of_Icc order)
    (((thin_cont big).intervalIntegrable_of_Icc order).const_mul (12 : ℝ)) ?_).trans
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (thin_integral big order) (by norm_num : (0 : ℝ) ≤ 12)).trans_eq (mul_one _)
  intro point mem
  have size := big.trans mem.1
  have pos := zero_lt_one.trans_le size
  rw [abs_mul, thinRate, abs_neg, abs_of_pos (by positivity), thinWeight]
  calc
    _ ≤ 2 / point ^ 3 * (6 * point) := mul_le_mul_of_nonneg_left
      ((arc.trail_bound size (mem.2.trans high)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.mpr (Or.inr size)) (by norm_num))) (by positivity)
    _ = _ := by field_simp; ring

include box shape control

theorem trail_weighted (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap) :
    (∫ depth in start..stop, thinWeight depth * |pace fast slow fold delta bias path depth|) ≤ 48 := by
  have sub := Icc_subset_Icc (zero_le_one.trans big) high
  have cont := arc.pace_continuous box shape control
  rw [show (48 : ℝ) = 2 * 24 by norm_num]
  apply one_change_bound order (cont.mono sub) (thin_cont big)
    (fun _ first _ last le => arc.pace_sign box shape control (sub first) (sub last) le)
  intro first left last right le
  have low := big.trans left.1
  have tall := right.2.trans high
  have part : uIcc first last ⊆ Icc 0 cap := uIcc_subset_Icc (sub left) (sub right)
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun point mem => thin_diff (show 1 ≤ point by rw [uIcc_of_le le] at mem; exact low.trans mem.1))
    (fun _ mem => arc.trail_diff (part mem)) ((thin_rate_cont low).intervalIntegrable_of_Icc le)
    ((cont.mono part).intervalIntegrable (μ := volume))
  rw [eq]
  apply (abs_sub _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add (arc.thin_end (big.trans right.1) tall)
    (arc.thin_end low (left.2.trans high)))) (arc.thin_fee low le tall)).trans (by norm_num)

end Crossing
end LongestPeriod.Passage

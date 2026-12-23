module

public import Canard.ActionRemainder
public import Canard.FoldIntegral

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def wingBranch (fast : ℝ → ℝ) (fold side : ℝ) :=
  if side = 1 then middle fast fold else left fast fold

def turnRoot (fast : ℝ → ℝ) (fold height delta side depth : ℝ) :=
  (wingBranch fast fold side (height - delta ^ 2 * depth) - fold) / delta

structure RootAt (fast : ℝ → ℝ) (fold delta side depth coord : ℝ) : Prop where
  unit : |side| = 1
  positive : 0 ≤ depth
  same : coord = side * |coord|
  bounds : |coord| ∈ Icc (√depth) (2 * √depth)
  equal : balance fast fold delta coord = depth

variable {fast slow : ℝ → ℝ} {fold height eta delta bias cap side depth coord : ℝ}

theorem root_wall (depth : ℝ) : 2 * √depth ≤ wall depth := by
  unfold wall
  exact mul_le_mul (by norm_num) (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
    (Real.sqrt_nonneg _) (by norm_num)

theorem RootAt.inside (root : RootAt fast fold delta side depth coord) : |coord| ≤ wall depth :=
  root.bounds.2.trans (root_wall _)

theorem wingBranch_continuous (shape : H1 fast fold height) (side : ℝ) :
    ContinuousOn (wingBranch fast fold side) (Icc 0 height) := by
  unfold wingBranch
  split
  · exact shape.mid_continuous
  exact shape.left_continuous

theorem turnRoot_coord (fast : ℝ → ℝ) (fold height side depth : ℝ) (pos : 0 < delta) :
    fold + delta * turnRoot fast fold height delta side depth =
      wingBranch fast fold side (height - delta ^ 2 * depth) := by
  rw [turnRoot, mul_div_cancel₀ _ pos.ne', add_sub_cancel]

theorem balance_diff (shape : H1 fast fold height) (delta coord : ℝ) :
    HasDerivAt (balance fast fold delta) (coord * bend fast fold (fold + delta * coord)) coord := by
  rw [show balance fast fold delta = numerator fast fold (inner delta 0) 0 by
    funext pos; simp [numerator, inner, balance]]
  exact numerator_partial shape delta 0 0 coord

namespace StripData
variable (strip : StripData fast slow fold eta delta bias cap)
include strip

theorem short_wall (big : 1 ≤ cap) (small : 6 * √eta ≤ -fold) : delta * wall cap ≤ 3 / 4 * (-fold) := by
  have sharp : wall cap ≤ 9 / 2 * √cap := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [wall_sq (zero_le_one.trans big), mul_pow, Real.sq_sqrt (zero_le_one.trans big)]
    linarith
  exact (mul_le_mul_of_nonneg_left sharp strip.pos.le).trans (by linarith only [strip.sqrt_bound le_rfl, small])

theorem root (shape : H1 fast fold height) (unit : |side| = 1) (mem : depth ∈ Icc 0 cap) :
    RootAt fast fold delta side depth (turnRoot fast fold height delta side depth) := by
  let curve := fun arg => balance fast fold delta (side * arg)
  have cont : Continuous curve := (continuous_iff_continuousAt.mpr fun point =>
    (balance_diff shape delta point).continuousAt).comp (continuous_const.mul continuous_id')
  have nonneg := Real.sqrt_nonneg depth
  have order : √depth ≤ 2 * √depth := by linarith
  have fits {arg : ℝ} (inside : arg ∈ Icc (√depth) (2 * √depth)) : |side * arg| ≤ wall cap := by
    rw [abs_mul, unit, one_mul, abs_of_nonneg (nonneg.trans inside.1)]
    exact inside.2.trans ((root_wall _).trans (wall_mono mem.2))
  have square : side ^ 2 = 1 := by rw [← sq_abs, unit, one_pow]
  have cover : depth ∈ Icc (curve √depth) (curve (2 * √depth)) := by
    have low := (strip.box.curve _ (fits (left_mem_Icc.mpr order))).2
    have high := (strip.box.curve _ (fits (right_mem_Icc.mpr order))).1
    dsimp only [curve, balance]
    rw [mul_pow, square, one_mul, Real.sq_sqrt mem.1, mul_pow, square, one_mul, mul_pow, Real.sq_sqrt mem.1]
    exact ⟨mul_le_of_le_one_right mem.1 (low.trans (by norm_num)),
      by linarith only [mem.1, mul_le_mul_of_nonneg_left high mem.1]⟩
  obtain ⟨arg, inside, eq⟩ := intermediate_value_Icc order cont.continuousOn cover
  have value := balance_identity shape delta (side * arg)
  change balance fast fold delta (side * arg) = depth at eq
  rw [eq] at value
  have bound := mul_le_mul_of_nonneg_left (fits inside) strip.pos.le
  have sign := nonneg.trans inside.1
  have real : wingBranch fast fold side (height - delta ^ 2 * depth) = fold + delta * (side * arg) := by
    rw [show height - delta ^ 2 * depth = fast (fold + delta * (side * arg)) by linarith only [value]]
    rcases (abs_eq zero_le_one).mp unit with rfl | rfl
    · rw [wingBranch, ite_eq_left rfl]
      apply shape.mid_inverse
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 * arg)] at bound
      exact ⟨le_add_of_nonneg_right (mul_nonneg strip.pos.le (by positivity)), by linarith only [strip.narrow, bound]⟩
    rw [wingBranch, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
    exact shape.left_inverse (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos strip.pos.le (by simpa)))
  rw [turnRoot, real, add_sub_cancel_left, mul_div_cancel_left₀ _ strip.pos.ne']
  have size : |side * arg| = arg := by rw [abs_mul, unit, one_mul, abs_of_nonneg sign]
  exact ⟨unit, mem.1, by rw [size], size.symm ▸ inside, eq⟩

end StripData
end LongestPeriod.Passage

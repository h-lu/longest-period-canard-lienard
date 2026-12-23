module

public import Canard.DepthWeights

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def rim (side depth : ℝ) := side * √(2 * depth)

def depthGauge (side : ℝ) (pos : ℝ → ℝ) (depth : ℝ) :=
  -2 * Real.log (pos depth + rim side depth) + Real.log (rim side depth)

def swing (side : ℝ) (pos rate : ℝ → ℝ) (depth : ℝ) := -2 * rate depth / (pos depth + rim side depth)

def dust (side : ℝ) (pos : ℝ → ℝ) (depth : ℝ) :=
  (pos depth - rim side depth) / (rim side depth ^ 2 * (pos depth + rim side depth))

def SameWing (side : ℝ) (pos : ℝ → ℝ) (depth : ℝ) :=
  0 ≤ pos depth ∧ side = 1 ∨ pos depth ≤ 0 ∧ side = -1

variable {side start stop depth : ℝ} {pos rate : ℝ → ℝ}

theorem rim_abs (unit : |side| = 1) (depth : ℝ) : |rim side depth| = √(2 * depth) := by
  rw [rim, abs_mul, unit, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem rim_sq (unit : |side| = 1) (nonneg : 0 ≤ depth) : rim side depth ^ 2 = 2 * depth := by
  rw [← sq_abs, rim_abs unit, Real.sq_sqrt (by positivity)]

theorem rim_ne (unit : |side| = 1) (positive : 0 < depth) : rim side depth ≠ 0 :=
  abs_pos.mp (by rw [rim_abs unit]; positivity)

theorem rim_diff (unit : |side| = 1) (positive : 0 < depth) :
    HasDerivAt (rim side) (1 / rim side depth) depth := by
  have step := ((hasDerivAt_id' depth).const_mul 2).sqrt (by positivity)
  apply (step.const_mul side).congr_deriv
  rw [rim]
  have ne : side ≠ 0 := abs_pos.mp (unit.trans_gt zero_lt_one)
  have eq : side ^ 2 = 1 := by rw [← sq_abs, unit, one_pow]
  field_simp
  nlinarith only [eq]

namespace SameWing
variable (sideAt : SameWing side pos depth)
include sideAt

theorem unit : |side| = 1 := by
  rcases sideAt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

theorem sum : |pos depth + rim side depth| = |pos depth| + √(2 * depth) := by
  rw [← rim_abs sideAt.unit, abs_add_eq_add_abs_iff]
  rcases sideAt with ⟨nonneg, rfl⟩ | ⟨nonpos, rfl⟩
  · exact Or.inl ⟨nonneg, by unfold rim; positivity⟩
  exact Or.inr ⟨nonpos, by simp [rim]⟩

theorem lower (nonneg : 0 ≤ depth) : √depth ≤ |pos depth + rim side depth| := by
  rw [sideAt.sum]
  exact (Real.sqrt_le_sqrt (by linarith : depth ≤ 2 * depth)).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem nonzero (positive : 0 < depth) : pos depth + rim side depth ≠ 0 :=
  abs_pos.mp ((Real.sqrt_pos_of_pos positive).trans_le (sideAt.lower positive.le))

theorem endpoint (positive : 0 < depth) (bounded : |pos depth| ≤ 6 * √depth) :
    |depthGauge side pos depth + Real.log √depth| ≤ 18 := by
  have root := Real.sqrt_pos_of_pos positive
  have upper : √(2 * depth) ≤ 2 * √depth := (Real.sqrt_le_left (by positivity)).mpr
    (by rw [mul_pow, Real.sq_sqrt positive.le]; linarith)
  have first := Real.log_le_log root (sideAt.lower positive.le)
  have last := Real.log_le_log (abs_pos.mpr (sideAt.nonzero positive))
    (show |pos depth + rim side depth| ≤ 8 * √depth by rw [sideAt.sum]; linarith)
  rw [Real.log_abs] at first
  rw [Real.log_abs, Real.log_mul (by norm_num) root.ne'] at last
  have scale := Real.log_le_log root (show √depth ≤ |rim side depth| by
    rw [rim_abs sideAt.unit]; exact Real.sqrt_le_sqrt (by linarith))
  have high := Real.log_le_log (abs_pos.mpr (rim_ne sideAt.unit positive))
    (show |rim side depth| ≤ 2 * √depth by rwa [rim_abs sideAt.unit])
  rw [Real.log_abs] at scale
  rw [Real.log_abs, Real.log_mul (by norm_num) root.ne'] at high
  unfold depthGauge
  have eight := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 8)
  have two := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  exact abs_le.mpr (by constructor <;> linarith only [first, last, scale, high, eight, two])

theorem gauge_diff (positive : 0 < depth) (diff : HasDerivAt pos (rate depth) depth) :
    HasDerivAt (depthGauge side pos) (swing side pos rate depth + dust side pos depth) depth := by
  have step := rim_diff sideAt.unit positive
  have nonzero := sideAt.nonzero positive
  have ne := rim_ne sideAt.unit positive
  apply ((((diff.add step).log nonzero).const_mul (-2)).add (step.log ne)).congr_deriv
  simp only [Pi.add_apply, swing, dust]
  field_simp
  ring

end SameWing
end LongestPeriod.Passage

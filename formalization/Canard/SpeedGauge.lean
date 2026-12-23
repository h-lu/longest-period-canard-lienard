module

public import Canard.RestoringSlope

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

def gauge (threshold value : ℝ) := √(value ^ 2 + threshold ^ 2)

variable {coord price : ℝ → ℝ} {start stop cost threshold value : ℝ}

theorem gauge_positive (positive : 0 < threshold) (value : ℝ) : 0 < gauge threshold value := by
  unfold gauge; positivity

theorem gauge_large (threshold value : ℝ) : |value| ≤ gauge threshold value := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem gauge_floor (threshold value : ℝ) : threshold ≤ gauge threshold value := by
  simpa [gauge, add_comm] using (le_abs_self threshold).trans (gauge_large value threshold)

theorem gauge_small (positive : 0 < threshold) (small : |value| ≤ threshold) :
    gauge threshold value ≤ 3 / 2 * threshold := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_le_sq.mpr (small.trans (le_abs_self _))]⟩

theorem gauge_deriv (positive : 0 < threshold) {speed : ℝ} (diff : HasDerivAt price speed start) :
    HasDerivAt (fun time => gauge threshold (price time)) (price start * speed / gauge threshold (price start)) start := by
  apply (((diff.fun_pow 2).add_const (threshold ^ 2)).sqrt (by dsimp; positivity)).congr_deriv
  simp only [gauge, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem ratio_bound_forward (ordered : start < stop) (horizontal : Differentiable ℝ coord)
    (vertical : Differentiable ℝ price)
    (bound : ∀ time ∈ Ioo start stop, deriv coord time ≠ 0 ∧ |deriv price time| ≤ cost * |deriv coord time|) :
    |price stop - price start| ≤ cost * |coord stop - coord start| := by
  obtain ⟨point, mem, eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope price (deriv price) ordered
    vertical.continuous.continuousOn (fun point _ => (vertical point).hasDerivAt) coord (deriv coord)
    horizontal.continuous.continuousOn (fun point _ => (horizontal point).hasDerivAt)
  obtain ⟨nonzero, le⟩ := bound _ mem
  apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr nonzero)).mp
  rw [← abs_mul, ← eq, abs_mul, mul_comm cost, mul_assoc]
  exact mul_le_mul_of_nonneg_left le (abs_nonneg _)

theorem ratio_bound (horizontal : Differentiable ℝ coord) (vertical : Differentiable ℝ price)
    (bound : ∀ time ∈ uIoo start stop, deriv coord time ≠ 0 ∧ |deriv price time| ≤ cost * |deriv coord time|) :
    |price stop - price start| ≤ cost * |coord stop - coord start| := by
  rcases lt_trichotomy start stop with before | same | after
  · rw [uIoo_of_lt before] at bound
    exact ratio_bound_forward before horizontal vertical bound
  · simp [same]
  rw [uIoo_comm, uIoo_of_lt after] at bound
  rw [abs_sub_comm, abs_sub_comm (coord stop)]
  exact ratio_bound_forward after horizontal vertical bound

theorem gauge_ratio {speed accel mass rate : ℝ} (positive : 0 < threshold) (nonneg : 0 ≤ mass)
    (large : 0 ≤ rate) (bound : |accel| ≤ mass * threshold + rate * |speed|) :
    |speed * accel / gauge threshold speed| ≤ (mass + rate) * |speed| := by
  rw [abs_div, abs_of_pos (gauge_positive positive _), abs_mul, div_le_iff₀ (gauge_positive positive _),
    mul_comm (mass + rate), mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (bound.trans (add_le_add
    (mul_le_mul_of_nonneg_left (gauge_floor _ _) nonneg)
    (mul_le_mul_of_nonneg_left (gauge_large _ _) large))) (abs_nonneg _)

theorem gauge_propagates (positive : 0 < threshold) (horizontal : Differentiable ℝ coord)
    (vertical : Differentiable ℝ price) (initial : 2 * threshold ≤ |price start|)
    (bound : ∀ time ∈ uIoo start stop, deriv coord time ≠ 0 ∧
      |price time * deriv price time / gauge threshold (price time)| ≤ cost * |deriv coord time|)
    (short : cost * |coord stop - coord start| ≤ threshold / 4) : threshold ≤ |price stop| := by
  let lifted := fun time => gauge threshold (price time)
  have diff (time : ℝ) : HasDerivAt lifted (price time * deriv price time / gauge threshold (price time)) time :=
    gauge_deriv positive (vertical time).hasDerivAt
  have le := ratio_bound (start := start) (stop := stop) (cost := cost) horizontal
    (show Differentiable ℝ lifted from fun time => (diff time).differentiableAt) (by
      intro time here
      rw [(diff time).deriv]
      exact bound time here)
  by_contra! small
  have width := (abs_sub_le_iff.mp (le.trans short)).2
  unfold lifted at width
  linarith [gauge_small positive small.le, gauge_large threshold (price start)]

end LongestPeriod.Competitor

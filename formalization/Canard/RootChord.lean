module

public import Canard.FoldRoot

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure RootControl (fast : ℝ → ℝ) (fold scale : ℝ) : Prop where
  large : 1 ≤ scale
  curve : ∀ offset, |offset| ≤ -fold → |1 - 2 * phi fast fold offset| ≤ scale * |offset|
  slope : ∀ offset, |offset| ≤ -fold → |bend fast fold (fold + offset) - 1| ≤ scale * |offset|
  lower : ∀ offset, |offset| ≤ 3 / 4 * (-fold) → 1 ≤ scale * bend fast fold (fold + offset)

variable {fast slow path : ℝ → ℝ} {fold height lower upper eta delta bias cap side depth coord scale first last : ℝ}

theorem root_control (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : ∃ scale, RootControl fast fold scale := by
  have small : 3 / 4 * (-fold) ∈ Ioo 0 (-fold) := by constructor <;> linarith [shape.negative]
  obtain ⟨low, pos, _, _, all⟩ := bend_bounds shape small
  obtain ⟨bound, nonneg, estimates⟩ := fold_deviation shape control units
  let scale := 1 + bound + 1 / low
  have good : 0 < 1 / low := by positivity
  have large : bound ≤ scale := by unfold scale; linarith
  refine ⟨scale, by unfold scale; linarith, fun offset mem => ((estimates offset mem).1.trans
    (mul_le_mul_of_nonneg_right large (abs_nonneg _))), fun offset mem => ((estimates offset mem).2.1.trans
    (mul_le_mul_of_nonneg_right large (abs_nonneg _))), ?_⟩
  intro offset mem
  have inside := abs_le.mp mem
  have floor := (all (fold + offset) ⟨by linarith [inside.1], by linarith [inside.2]⟩).1
  exact (div_le_iff₀ (pos.trans_le floor)).mp ((one_div_le_one_div_of_le pos floor).trans (by unfold scale; linarith))

theorem RootControl.positive (profile : RootControl fast fold scale) : 0 < scale := zero_lt_one.trans_le profile.large

theorem RootAt.approx (root : RootAt fast fold delta side depth coord) (profile : RootControl fast fold scale)
    (pos : 0 < delta) (small : |delta * coord| ≤ -fold) :
    |coord - rim side depth| ≤ 4 * scale * delta * depth := by
  have nonneg := root.positive
  have good := profile.positive
  have bound := profile.curve _ small
  rw [abs_mul, abs_of_pos pos] at bound
  have near : |coord| ^ 2 ≤ 4 * depth := by
    have high := pow_le_pow_left₀ (abs_nonneg _) root.bounds.2 2
    rwa [mul_pow, Real.sq_sqrt nonneg, show (2 : ℝ) ^ 2 = 4 by norm_num] at high
  rw [show coord - rim side depth = side * (|coord| - √(2 * depth)) by
    rw [rim, mul_sub, ← root.same], abs_mul, root.unit, one_mul]
  rcases (abs_nonneg coord).eq_or_lt with zero | positive
  · have trivial : depth = 0 := by simpa [balance, abs_eq_zero.mp zero.symm] using root.equal.symm
    simp [trivial, zero.symm]
  apply le_of_mul_le_mul_right _ (show 0 < |coord| + √(2 * depth) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ |coord| + √(2 * depth) by positivity), ← abs_mul,
    show (|coord| - √(2 * depth)) * (|coord| + √(2 * depth)) = |coord| ^ 2 * (1 - 2 * phi fast fold (delta * coord)) by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), sq_abs]
      have eq := root.equal
      unfold balance at eq
      linarith only [eq],
    abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (show 0 ≤ |coord| + √(2 * depth) by positivity)]
  apply (mul_le_mul near bound (abs_nonneg _) (by positivity)).trans
  rw [show 4 * depth * (scale * (delta * |coord|)) = 4 * scale * delta * depth * |coord| by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)

theorem balance_chord (shape : H1 fast fold height) (delta : ℝ)
    (same : 0 ≤ first ∧ 0 ≤ last ∨ first ≤ 0 ∧ last ≤ 0) :
    ∃ point ∈ uIcc first last, (first - last) * (first + last) * bend fast fold (fold + delta * point) =
      2 * (balance fast fold delta first - balance fast fold delta last) := by
  have inc {first last : ℝ} (order : first < last) (sign : 0 ≤ first ∨ last ≤ 0) :
      ∃ point ∈ Icc first last, (first - last) * (first + last) * bend fast fold (fold + delta * point) =
        2 * (balance fast fold delta first - balance fast fold delta last) := by
    have square (arg : ℝ) : HasDerivAt (fun point => point ^ 2) (2 * arg) arg := by
      simpa using (hasDerivAt_id' arg).fun_pow 2
    obtain ⟨point, mem, eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (balance fast fold delta)
      (fun arg => arg * bend fast fold (fold + delta * arg)) order
      (HasDerivAt.continuousOn (fun arg _ => balance_diff shape delta arg)) (fun arg _ => balance_diff shape delta arg)
      (fun arg => arg ^ 2) (fun arg => 2 * arg) (by fun_prop) (fun arg _ => square arg)
    have nonzero : point ≠ 0 := sign.elim (fun low => (low.trans_lt mem.1).ne') (fun high => (mem.2.trans_le high).ne)
    refine ⟨point, Ioo_subset_Icc_self mem, mul_right_cancel₀ nonzero ?_⟩
    linear_combination -eq
  rcases lt_trichotomy first last with before | rfl | after
  · rw [uIcc_of_le before.le]
    exact inc before (same.imp And.left And.right)
  · exact ⟨_, left_mem_uIcc, by ring⟩
  obtain ⟨point, mem, eq⟩ := inc after (same.imp And.right And.left)
  rw [uIcc_of_ge after.le]
  exact ⟨point, mem, by linear_combination -eq⟩

theorem same_sign (here : SameWing side path depth) (root : RootAt fast fold delta side depth coord) :
    0 ≤ path depth ∧ 0 ≤ coord ∨ path depth ≤ 0 ∧ coord ≤ 0 := by
  rcases here with ⟨pos, rfl⟩ | ⟨neg, rfl⟩
  · exact Or.inl ⟨pos, (show 0 ≤ 1 * |coord| by positivity).trans_eq root.same.symm⟩
  exact Or.inr ⟨neg, root.same.trans_le (by simp)⟩

end LongestPeriod.Passage

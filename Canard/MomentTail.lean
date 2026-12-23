module

public import Canard.MomentWindow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height delta bias cap base eta clock size decay value : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths family : Index → ℝ → ℝ}

theorem Crossing.local_bound (arc : Crossing fast slow fold delta bias cap base path)
    (big : 1 ≤ base) (mem : clock ∈ pulseWindow base cap) :
    localPath base path clock ^ 2 ≤ 9 * (2 + |clock|) := by
  have positive := zero_lt_one.trans_le big
  have here := depth_mem_of_level (pulse_maps positive mem)
  have bound := arc.above _ here
  rw [neg_neg] at bound
  have square := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs, wall_sq here.1] at square
  have short : -(clock / √base) ≤ |clock| := (neg_le_abs _).trans (by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr big))
  rw [localPath, div_pow, Real.sq_sqrt positive.le, div_le_iff₀ positive]
  apply square.trans
  unfold localLevel
  nlinarith only [big, short, mul_nonneg (sub_nonneg.mpr big) (abs_nonneg clock)]

theorem moment_envelope (order : ℕ) (pos : 0 < decay) (nonneg : 0 ≤ size) :
    ∃ larger ≥ 0, ∀ dist ≥ (0 : ℝ),
      (9 * (2 + dist)) ^ order * (size * Real.exp (-(decay * dist))) ≤
        larger * Real.exp (-(decay / 2 * dist)) := by
  have fact : (0 : ℝ) < order.factorial := by positivity
  have half := half_pos pos
  refine ⟨(9 / (decay / 2)) ^ order * order.factorial * size * Real.exp decay, by positivity, ?_⟩
  intro dist low
  have est := (div_le_iff₀ fact).mp (Real.pow_div_factorial_le_exp (decay / 2 * (2 + dist)) (by positivity) order)
  have eq : 9 * (2 + dist) = 9 / (decay / 2) * (decay / 2 * (2 + dist)) := by field_simp
  rw [eq, mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (9 / (decay / 2)) ^ order))
    (by positivity : 0 ≤ size * Real.exp (-(decay * dist)))).trans_eq ?_
  have exp : Real.exp (decay / 2 * (2 + dist)) * Real.exp (-(decay * dist)) =
      Real.exp decay * Real.exp (-(decay / 2 * dist)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (9 / (decay / 2)) ^ order * order.factorial * size * exp

theorem Entrance.moment_tail (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (order : ℕ) (core : Localized along bases caps family value) :
    ∃ size ≥ 0, ∃ decay > 0, ∀ᶠ idx in along, ∀ point ∈ pulseWindow (bases idx) (caps idx),
      |localPath (bases idx) (paths idx) point ^ (2 * order) * family idx point| ≤
        size * Real.exp (-(decay * |point|)) := by
  obtain ⟨size, pos, decay, good, tail⟩ := core.tail
  obtain ⟨larger, nonneg, bound⟩ := moment_envelope order good pos.le
  refine ⟨larger, nonneg, decay / 2, half_pos good, ?_⟩
  filter_upwards [tail, entrance.solutions, entrance.escape.recedes.eventually_ge_atTop 1] with idx small arc big
  intro point mem
  rw [abs_mul, abs_pow, pow_mul, sq_abs]
  exact (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (arc.local_bound big mem) order) (small point mem)
    (abs_nonneg _) (by positivity)).trans (bound _ (abs_nonneg point))

end LongestPeriod.Passage

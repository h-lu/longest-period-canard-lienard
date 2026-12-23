module

public import Canard.BiasSeries

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Central

def squareIndices (order : ℕ) := Finset.range (order + 1) ×ˢ Finset.range (order + 1)

def productTerm (terms : ℕ → ℝ → ℝ) (eps pos : ℝ) (pair : ℕ × ℕ) :=
  eps ^ (pair.1 + pair.2 + 1) * (terms pair.1 pos * deriv (terms pair.2) pos)

def tailSum (terms : ℕ → ℝ → ℝ) (order : ℕ) (eps pos : ℝ) :=
  ∑ pair ∈ squareIndices order with ¬pair.1 + pair.2 < order,
    eps ^ (pair.1 + pair.2 - order) * (terms pair.1 pos * deriv (terms pair.2) pos)

def correction (terms : ℕ → ℝ → ℝ) (order : ℕ) (eps pos : ℝ) :=
  ∑ index ∈ Finset.range order, eps ^ index * terms (index + 1) pos

variable {fast slow : ℝ → ℝ} {cap pos : ℝ} {terms : ℕ → ℝ → ℝ}

theorem triangle_sum (order : ℕ) (summand : ℕ × ℕ → ℝ) :
    (∑ degree ∈ Finset.range order, ∑ index ∈ Finset.range (degree + 1), summand (index, degree - index)) =
      ∑ pair ∈ squareIndices order with pair.1 + pair.2 < order, summand pair := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun entry _ => (entry.2, entry.1 - entry.2))
    (fun pair _ => ⟨pair.1 + pair.2, pair.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨degree, index⟩ mem
    simp only [Finset.mem_sigma, Finset.mem_range, squareIndices, Finset.mem_product, Finset.mem_filter] at *
    omega
  · rintro ⟨first, second⟩ mem
    simp only [Finset.mem_sigma, Finset.mem_range, squareIndices, Finset.mem_product, Finset.mem_filter] at *
    omega
  · rintro ⟨degree, index⟩ mem
    simp only [Finset.mem_sigma, Finset.mem_range] at mem
    dsimp
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ mem.2)]
  · rintro ⟨first, second⟩ _
    simp

theorem Series.low_terms (series : Series fast slow cap terms) (order : ℕ) (eps : ℝ)
    (inside : pos ∈ Icc (-cap) cap) :
    deriv fast pos * partialSlope terms order eps pos + partialBias terms order eps - slow pos =
      ∑ pair ∈ squareIndices order with pair.1 + pair.2 < order, productTerm terms eps pos pair := by
  rw [partialSlope, Finset.sum_range_succ', pow_zero, one_mul, mul_add, series.leading pos inside,
    partialBias, add_right_comm, add_sub_cancel_right, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← triangle_sum]
  refine Finset.sum_congr rfl fun degree _ => ?_
  change deriv fast pos * (eps ^ (degree + 1) * terms (degree + 1) pos) +
    eps ^ (degree + 1) * convolution terms degree 0 = _
  rw [mul_left_comm, ← mul_add, series.equation _ _ inside, convolution, Finset.mul_sum]
  refine Finset.sum_congr rfl fun index mem => ?_
  simp only [productTerm, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp mem))]

theorem Series.all_terms (series : Series fast slow cap terms) (order : ℕ) (eps pos : ℝ) :
    eps * partialSlope terms order eps pos * deriv (partialSlope terms order eps) pos =
      ∑ pair ∈ squareIndices order, productTerm terms eps pos pair := by
  rw [series.partialSlope_deriv, partialSlope, Finset.mul_sum _ _ eps, Finset.sum_mul, squareIndices,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun first _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun second _ => ?_
  simp only [productTerm, pow_succ, pow_add]
  ring

theorem Series.residual_eq (series : Series fast slow cap terms) (order : ℕ) (eps : ℝ)
    (inside : pos ∈ Icc (-cap) cap) :
    residual fast slow eps (partialBias terms order eps) (partialSlope terms order eps) pos =
      -(eps ^ (order + 1)) * tailSum terms order eps pos := by
  rw [residual, series.low_terms order eps inside, series.all_terms,
    ← Finset.sum_filter_add_sum_filter_not (squareIndices order) (fun pair => pair.1 + pair.2 < order),
    sub_add_cancel_left, neg_mul, tailSum, Finset.mul_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun pair mem => ?_
  have degree := (Finset.mem_filter.mp mem).2
  rw [← mul_assoc, ← pow_add, show order + 1 + (pair.1 + pair.2 - order) = pair.1 + pair.2 + 1 by omega]
  rfl

theorem Series.correction_eq (series : Series fast slow cap terms) (order : ℕ) (eps : ℝ)
    (inside : pos ∈ Icc (-cap) cap) :
    partialSlope terms order eps pos - principal fast slow pos = eps * correction terms order eps pos := by
  rw [partialSlope, Finset.sum_range_succ', pow_zero, one_mul, series.initial inside,
    add_sub_cancel_right, correction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun index _ => by rw [pow_succ', mul_assoc]

theorem Series.tail_continuous (series : Series fast slow cap terms) (order : ℕ) :
    Continuous (Function.uncurry (tailSum terms order)) := by
  unfold Function.uncurry tailSum
  refine continuous_finsetSum _ fun pair _ => ?_
  exact (continuous_fst.pow _).mul (((series.smooth pair.1).continuous.comp continuous_snd).mul
    ((contDiff_infty_iff_deriv.mp (series.smooth pair.2)).2.continuous.comp continuous_snd))

theorem Series.correction_continuous (series : Series fast slow cap terms) (order : ℕ) :
    Continuous (Function.uncurry (correction terms order)) := by
  unfold Function.uncurry correction
  exact continuous_finsetSum _ fun index _ => (continuous_fst.pow _).mul
    ((series.smooth (index + 1)).continuous.comp continuous_snd)

theorem uniform_bound {func : ℝ → ℝ → ℝ} (continuous : Continuous (Function.uncurry func)) (cap : ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ eps ∈ Icc (0 : ℝ) 1, ∀ pos ∈ Icc (-cap) cap, |func eps pos| ≤ bound := by
  obtain ⟨bound, all⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuous.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (-cap) cap))
  refine ⟨max bound 1, lt_max_of_lt_right zero_lt_one, fun eps mem pos inside => ?_⟩
  simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using
    (all (eps, pos) ⟨mem, inside⟩).trans (le_max_left bound 1)

end LongestPeriod.Central

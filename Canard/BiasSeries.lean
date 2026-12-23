module

public import Canard.CentralBand
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Central

def convolution (terms : ℕ → ℝ → ℝ) (order : ℕ) (pos : ℝ) :=
  ∑ index ∈ Finset.range (order + 1), terms index pos * deriv (terms (order - index)) pos

def formalTerms (base divisor : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => base
  | order + 1 => fun pos =>
      dslope (convolution (fun index => if _ : index ≤ order then formalTerms base divisor index else 0) order)
        0 pos / divisor pos
termination_by order => order

structure Series (fast slow : ℝ → ℝ) (cap : ℝ) (terms : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ order, ContDiff ℝ ∞ (terms order)
  initial : EqOn (terms 0) (principal fast slow) (Icc (-cap) cap)
  leading : ∀ pos ∈ Icc (-cap) cap, deriv fast pos * terms 0 pos = slow pos
  equation : ∀ order pos, pos ∈ Icc (-cap) cap →
    deriv fast pos * terms (order + 1) pos + convolution terms order 0 = convolution terms order pos

def partialSlope (terms : ℕ → ℝ → ℝ) (order : ℕ) (eps pos : ℝ) :=
  ∑ index ∈ Finset.range (order + 1), eps ^ index * terms index pos

def partialBias (terms : ℕ → ℝ → ℝ) (order : ℕ) (eps : ℝ) :=
  ∑ index ∈ Finset.range order, eps ^ (index + 1) * convolution terms index 0

variable {fast slow base divisor : ℝ → ℝ} {fold height lower upper cap : ℝ} {terms : ℕ → ℝ → ℝ}

theorem formalTerms_next (base divisor : ℝ → ℝ) (order : ℕ) :
    formalTerms base divisor (order + 1) = fun pos =>
      dslope (convolution (formalTerms base divisor) order) 0 pos / divisor pos := by
  rw [formalTerms]
  have agree : convolution (fun index => if _ : index ≤ order then formalTerms base divisor index else 0) order =
      convolution (formalTerms base divisor) order := by
    funext pos
    apply Finset.sum_congr rfl
    intro index mem
    have small := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
    simp only [dite_eq_left small, dite_eq_left (Nat.sub_le order index)]
  rw [agree]

theorem convolution_smooth {order : ℕ} (smooth : ∀ index ≤ order, ContDiff ℝ ∞ (terms index)) :
    ContDiff ℝ ∞ (convolution terms order) := by
  unfold convolution
  refine ContDiff.sum fun index mem => ?_
  exact (smooth index (Nat.le_of_lt_succ (Finset.mem_range.mp mem))).mul
    (contDiff_infty_iff_deriv.mp (smooth _ (Nat.sub_le order index))).2

theorem formalTerms_smooth (initial : ContDiff ℝ ∞ base) (smooth : ContDiff ℝ ∞ divisor)
    (nonzero : ∀ pos, divisor pos ≠ 0) (order : ℕ) : ContDiff ℝ ∞ (formalTerms base divisor order) := by
  induction order using Nat.strong_induction_on with
  | ind order previous =>
    cases order with
    | zero => rwa [formalTerms]
    | succ order =>
      rw [formalTerms_next]
      exact (smooth_dslope (convolution_smooth (fun index mem => previous index (Nat.lt_succ_of_le mem)))
        0).fun_div smooth nonzero

theorem local_extension (length : 0 < cap) (inside : fold < -cap) :
    ∃ restrict : ℝ → ℝ, ContDiff ℝ ∞ restrict ∧ (∀ pos, fold < restrict pos) ∧
      EqOn restrict id (Icc (-cap) cap) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨cap, -fold, length, by linarith⟩
  have smooth : ContDiff ℝ ∞ bump := bump.contDiff
  refine ⟨fun pos => bump pos * pos, smooth.mul contDiff_id, ?_, ?_⟩
  · intro pos
    change fold < bump pos * pos
    by_cases outside : bump.rOut ≤ dist pos 0
    · rw [bump.zero_of_le_dist outside, zero_mul]; linarith
    have bound : |pos| < -fold := by simpa [bump, Real.dist_eq] using lt_of_not_ge outside
    have close : |bump pos * pos| < -fold := by
      rw [abs_mul, abs_of_nonneg bump.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans_lt bound
    linarith [(abs_lt.mp close).1]
  · intro pos mem
    have member : pos ∈ closedBall (0 : ℝ) bump.rIn := by
      simpa [mem_closedBall, Real.dist_eq, bump] using (abs_le.mpr mem : |pos| ≤ cap)
    simp only [bump.one_of_mem_closedBall member, one_mul, id_eq]

theorem series_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (length : 0 < cap) (inside : fold < -cap) : ∃ terms, Series fast slow cap terms := by
  obtain ⟨restrict, smooth, above, same⟩ := local_extension length inside
  let base := principal fast slow ∘ restrict
  let divisor := dslope (deriv fast) 0 ∘ restrict
  have initial : ContDiff ℝ ∞ base := contDiff_iff_contDiffAt.mpr fun pos =>
    (principal_smooth shape control (above pos)).comp pos smooth.contDiffAt
  have regular := (smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 0).comp smooth
  have nonzero (pos : ℝ) : divisor pos ≠ 0 := by
    have product := mul_pos (clock_positive shape control (above pos)) (control.divided_pos (restrict pos))
    rw [clockRate, div_mul_cancel₀ _ (control.divided_pos _).ne'] at product
    exact product.ne'
  have start : EqOn (formalTerms base divisor 0) (principal fast slow) (Icc (-cap) cap) := by
    rw [formalTerms]
    exact fun _ mem => congrArg (principal fast slow) (same mem)
  refine ⟨formalTerms base divisor, formalTerms_smooth initial regular nonzero, start, ?_, ?_⟩
  · intro pos mem
    rw [start mem, principal_identity shape control (inside.trans_le mem.1)]
  · intro order pos mem
    have rate : deriv fast pos = pos * divisor pos := by
      have step := chord_mul (deriv fast) 0 pos
      rw [(shape.stationary 0).mpr (Or.inr rfl), sub_zero, sub_zero] at step
      simp only [divisor, Function.comp_apply, same mem, id_eq, step]
    rw [formalTerms_next, rate, mul_assoc, mul_div_cancel₀ _ (nonzero pos)]
    have step := chord_mul (convolution (formalTerms base divisor) order) 0 pos
    rw [sub_zero] at step
    exact eq_sub_iff_add_eq.mp step

theorem Series.partialSlope_smooth (series : Series fast slow cap terms) (order : ℕ) (eps : ℝ) :
    ContDiff ℝ ∞ (partialSlope terms order eps) := by
  unfold partialSlope
  exact ContDiff.sum fun index _ => (contDiff_const (c := eps ^ index)).mul (series.smooth index)

theorem Series.partialSlope_deriv (series : Series fast slow cap terms) (order : ℕ) (eps pos : ℝ) :
    deriv (partialSlope terms order eps) pos =
      ∑ index ∈ Finset.range (order + 1), eps ^ index * deriv (terms index) pos := by
  apply HasDerivAt.deriv
  unfold partialSlope
  exact HasDerivAt.fun_sum fun index _ =>
    (((contDiff_infty_iff_deriv.mp (series.smooth index)).1 pos).hasDerivAt).const_mul (eps ^ index)

end LongestPeriod.Central

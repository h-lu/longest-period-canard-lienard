module

public import Canard.Projection
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

def StationaryThrough (period : ℝ → ℝ) (point : ℝ) (order : ℕ) :=
  ∀ degree < order, iteratedDeriv degree (deriv period) point = 0

def CriticalOrder (period : ℝ → ℝ) (point : ℝ) (order : ℕ) :=
  0 < order ∧ StationaryThrough period point order ∧ iteratedDeriv order (deriv period) point ≠ 0

def NegativeCurvature (period : ℝ → ℝ) (point : ℝ) :=
  deriv period point = 0 ∧ deriv (deriv period) point < 0

variable {period curve coord : ℝ → ℝ} {point : ℝ} {order : ℕ}

theorem stationary_leading (smooth : ∀ᶠ value in 𝓝 (coord point), ContDiffAt ℝ ∞ period value)
    (regular : ∀ᶠ value in 𝓝 point, ContDiffAt ℝ ∞ coord value)
    (flat : StationaryThrough period (coord point) order) :
    iteratedDeriv order (deriv (period ∘ coord)) point =
      iteratedDeriv order (deriv period) (coord point) * deriv coord point ^ (order + 1) := by
  induction order using Nat.strong_induction_on generalizing period with
  | ind order earlier =>
    have input := regular.self_of_nhds
    have chain : deriv (period ∘ coord) =ᶠ[𝓝 point] (deriv period ∘ coord) * deriv coord := by
      filter_upwards [regular, input.continuousAt.tendsto.eventually smooth] with value first last
      exact ((last.differentiableAt (by simp)).hasDerivAt.comp value (first.differentiableAt (by simp)).hasDerivAt).deriv
    have next : ∀ᶠ value in 𝓝 (coord point), ContDiffAt ℝ ∞ (deriv period) value :=
      smooth.mono fun _ here => here.derivWithin (by simp)
    have leading (degree : ℕ) (fits : degree ≤ order) : iteratedDeriv degree (deriv period ∘ coord) point =
        iteratedDeriv degree (deriv period) (coord point) * deriv coord point ^ degree := by
      cases degree with
      | zero => simp
      | succ degree =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        apply earlier degree fits next
        intro index low
        rw [← iteratedDeriv_succ']
        exact flat _ (by omega)
    have comp := next.self_of_nhds.comp point input
    have rate : ContDiffAt ℝ ∞ (deriv coord) point := input.derivWithin (by simp)
    rw [chain.iteratedDeriv_eq, iteratedDeriv_mul (comp.of_le (by simp)) (rate.of_le (by simp)),
      Finset.sum_eq_single_of_mem order (Finset.mem_range.mpr (Nat.lt_succ_self order))]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, leading order le_rfl]
      ring
    · intro degree mem ne
      have below := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp mem)) ne
      rw [leading _ below.le, flat _ below, zero_mul, mul_zero, zero_mul]

structure PeriodChange (period coord curve : ℝ → ℝ) (point : ℝ) : Prop where
  smooth : ∀ᶠ value in 𝓝 (coord point), ContDiffAt ℝ ∞ period value
  regular : ∀ᶠ value in 𝓝 point, ContDiffAt ℝ ∞ coord value
  nonzero : deriv coord point ≠ 0
  same : curve =ᶠ[𝓝 point] period ∘ coord

namespace PeriodChange

variable (change : PeriodChange period coord curve point)
include change

theorem leading (flat : StationaryThrough period (coord point) order) :
    iteratedDeriv order (deriv curve) point = iteratedDeriv order (deriv period) (coord point) *
      deriv coord point ^ (order + 1) :=
  (change.same.deriv.iteratedDeriv_eq order).trans (stationary_leading change.smooth change.regular flat)

theorem stationary (order : ℕ) : StationaryThrough curve point order ↔ StationaryThrough period (coord point) order := by
  constructor
  · intro flat degree below
    induction degree using Nat.strong_induction_on with
    | ind degree earlier =>
      have lower : StationaryThrough period (coord point) degree := fun index low => earlier index low (low.trans below)
      have zero := flat _ below
      rw [change.leading lower] at zero
      exact (mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ change.nonzero)
  · intro flat degree below
    rw [change.leading (show StationaryThrough period (coord point) degree from fun _ low => flat _ (low.trans below)),
      flat _ below, zero_mul]

theorem multiplicity (order : ℕ) : CriticalOrder curve point order ↔ CriticalOrder period (coord point) order := by
  rw [CriticalOrder, CriticalOrder, change.stationary]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro flat
  rw [change.leading flat]
  exact not_congr (mul_eq_zero_iff_right (pow_ne_zero _ change.nonzero))

theorem critical : deriv curve point = 0 ↔ deriv period (coord point) = 0 := by
  have first := change.leading (order := 0) (by intro degree low; omega)
  simp only [iteratedDeriv_zero, zero_add, pow_one] at first
  rw [first, mul_eq_zero_iff_right change.nonzero]

theorem curvature : NegativeCurvature curve point ↔ NegativeCurvature period (coord point) := by
  rw [NegativeCurvature, NegativeCurvature, change.critical]
  apply and_congr_right
  intro flat
  have first := change.leading (order := 1) (by
    intro degree low
    have eq : degree = 0 := by omega
    rw [eq, iteratedDeriv_zero]; exact flat)
  rw [iteratedDeriv_one, iteratedDeriv_one] at first
  rw [first]
  simpa only [zero_mul] using (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero change.nonzero)
    (b := deriv (deriv period) (coord point)) (c := 0))

end PeriodChange
end LongestPeriod

module

public import Canard.FoldPair

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace LongestPeriod

theorem integral_pair_error {plus minus left right : ℝ → ℝ} {start stop error : ℝ}
    (order : start ≤ stop) (one : ContinuousOn plus (Icc start stop)) (two : ContinuousOn minus (Icc start stop))
    (first : ContinuousOn right (Icc start stop)) (last : ContinuousOn left (Icc start stop))
    (bound : ∀ point ∈ Icc start stop, |(plus point - right point) + (minus point - left point)| ≤ error) :
    |((∫ point in start..stop, plus point) - (∫ point in start..stop, right point)) +
      ((∫ point in start..stop, minus point) - (∫ point in start..stop, left point))| ≤ error * (stop - start) := by
  have forward := one.intervalIntegrable_of_Icc (μ := volume) order
  have backward := two.intervalIntegrable_of_Icc (μ := volume) order
  have rightInt := first.intervalIntegrable_of_Icc (μ := volume) order
  have leftInt := last.intervalIntegrable_of_Icc (μ := volume) order
  rw [← intervalIntegral.integral_sub forward rightInt, ← intervalIntegral.integral_sub backward leftInt,
    ← intervalIntegral.integral_add (forward.sub rightInt) (backward.sub leftInt), ← Real.norm_eq_abs]
  have result := intervalIntegral.norm_integral_le_of_norm_le_const (a := start) (b := stop) (C := error)
    (f := fun point => (plus point - right point) + (minus point - left point))
    (fun _ mem => (Real.norm_eq_abs _).trans_le (bound _ ((uIcc_of_le order).subset (uIoc_subset_uIcc mem))))
  rwa [abs_of_nonneg (sub_nonneg.mpr order)] at result

namespace Passage

def rowError (func : Observable) (delta cap : ℝ) (center plus minus : Plane) :=
  (func delta plus.2 cap plus.1 - func delta center.2 cap plus.1) +
    (func delta minus.2 cap minus.1 - func delta center.2 cap minus.1)

def entranceFare (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (data : Plane) (time : ℝ) :=
  density slow data.2 (positionAt fast slow fold delta cap data time)

variable {fast slow : ℝ → ℝ} {fold height lower upper eta delta cap radius step time width size : ℝ}
  {center plus minus : Plane} {lip : ℝ≥0}

theorem StripData.fare_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (strip : StripData fast slow fold eta delta center.2 cap) (valid : center.1 ∈ Ioo 0 cap) :
    ContinuousOn (entranceFare fast slow fold delta cap center) (Icc (-cap) 0) :=
  (strip.box.price_weight control).along (shot_spec shape control strip.box (Ioo_subset_Icc_self valid))

theorem entrance_fare_eq (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (data : Plane) :
    entranceCost fast slow fold delta data.2 cap data.1 =
      delta ^ 2 * ∫ time in (-cap)..0, entranceFare fast slow fold delta cap data time := by
  simp only [entranceCost, cost, integrand, weighted, one_mul, entranceFare, positionAt, lateral, Prod.mk.eta]

namespace FoldPair
variable (pair : FoldPair fast slow fold eta delta cap center plus minus width radius step)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (gauge : PotentialGauge fast slow fold (driftRegion slow fold) width size)
  (bound : LipschitzOnWith lip fast (Icc (2 * fold) 0))
include pair shape control gauge bound

theorem entry_error : |rowError (entryShot fast slow fold) delta cap center plus minus| ≤
    rowPosBound lip size delta cap radius step (mismatch (rowBias center plus minus) radius step) :=
  pair.position_bound shape control gauge bound (left_mem_Icc.mpr (neg_nonpos.mpr pair.first.central.box.nonneg))

theorem exit_error : |rowError (exitDatum fast slow fold) delta cap center plus minus| ≤
    rowPosBound lip size delta cap radius step (mismatch (rowBias center plus minus) radius step) / delta := by
  rw [le_div_iff₀ pair.first.central.pos, mul_comm, ← abs_of_pos pair.first.central.pos, ← abs_mul]
  have estimate := pair.position_bound shape control gauge bound
    (right_mem_Icc.mpr (neg_nonpos.mpr pair.first.central.box.nonneg))
  rw [abs_of_pos pair.first.central.pos]
  refine le_trans (le_of_eq ?_) estimate
  congr 1
  simp only [rowPos, Stencil.total, positionAt, lateral, rowError, exitDatum, fixedParam, Prod.mk.eta]
  ring

theorem price_error : |rowError (entranceCost fast slow fold) delta cap center plus minus| ≤
    eta * (size * (rowPosBound lip size delta cap radius step (mismatch (rowBias center plus minus) radius step) +
      mismatch (rowBias center plus minus) radius step)) := by
  let error := mismatch (rowBias center plus minus) radius step
  let amount := size * (rowPosBound lip size delta cap radius step error + error)
  have estimate := integral_pair_error (error := amount) (neg_nonpos.mpr pair.first.central.box.nonneg)
    (pair.first.shifted.fare_continuous shape control pair.first.current)
    (pair.last.shifted.fare_continuous shape control pair.last.current)
    (pair.first.central.fare_continuous (center := fixedParam center plus) shape control pair.first.current)
    (pair.last.central.fare_continuous (center := fixedParam center minus) shape control pair.last.current)
    (fun _ mem => gauge.price_bound (pair.fit shape control mem) (pair.position_bound shape control gauge bound mem))
  simp only [zero_sub, neg_neg] at estimate
  have pinned (edge : Plane) : entranceCost fast slow fold delta center.2 cap edge.1 =
      delta ^ 2 * ∫ time in (-cap)..0, entranceFare fast slow fold delta cap (fixedParam center edge) time :=
    entrance_fare_eq fast slow fold delta cap (fixedParam center edge)
  rw [rowError, entrance_fare_eq _ _ _ _ _ plus, pinned plus, entrance_fare_eq _ _ _ _ _ minus, pinned minus,
    ← mul_sub, ← mul_sub, ← mul_add, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left estimate (sq_nonneg delta)).trans_eq
  rw [← pair.first.central.depth, mul_comm amount, mul_assoc (delta ^ 2)]

end FoldPair
end Passage
end LongestPeriod

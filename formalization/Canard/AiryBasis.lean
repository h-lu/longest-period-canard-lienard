module

public import Canard.AiryEquation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Airy

variable {value slope : ℝ → ℝ}

theorem Equation.product_mono (eq : Equation value slope) :
    MonotoneOn (fun point => value point * slope point) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (eq.continuous.mul eq.slope_continuous).continuousOn
    (fun point _ => ((eq.first point).mul (eq.second point)).hasDerivWithinAt) ?_
  intro point inside
  have nonneg : 0 ≤ point := interior_subset inside
  nlinarith only [sq_nonneg (slope point), mul_nonneg nonneg (sq_nonneg (value point))]

theorem Equation.product_nonneg (eq : Equation value slope) (initial : 0 ≤ value 0 * slope 0)
    (point : ℝ) (nonneg : 0 ≤ point) : 0 ≤ value point * slope point :=
  initial.trans (eq.product_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr nonneg) nonneg)

theorem lower_bound_of_square {func : ℝ → ℝ} (continuous : Continuous func)
    (mono : MonotoneOn (fun point => func point ^ 2) (Ici 0)) (initial : func 0 = 1)
    (point : ℝ) (nonneg : 0 ≤ point) : 1 ≤ func point := by
  have bound (arg : ℝ) (inside : 0 ≤ arg) : 1 ≤ func arg ^ 2 := by
    simpa only [initial, one_pow] using mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr inside) inside
  have positive : 0 < func point := by
    by_contra! contrary
    obtain ⟨arg, inside, zero⟩ := intermediate_value_Icc' nonneg continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (func point) (func 0) from ⟨contrary, by rw [initial]; norm_num⟩)
    have absurd := bound arg inside.1
    norm_num [zero] at absurd
  nlinarith [bound point nonneg]

theorem Equation.even_lower (eq : Equation value slope) (start : value 0 = 1) (flat : slope 0 = 0) :
    ∀ point ≥ 0, 1 ≤ value point := by
  apply lower_bound_of_square eq.continuous _ start
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (eq.continuous.pow 2).continuousOn (fun point _ => ((eq.first point).fun_pow 2).hasDerivWithinAt) ?_
  intro point inside
  norm_num
  nlinarith only [eq.product_nonneg (by simp [flat]) point (interior_subset inside)]

theorem Equation.odd_lower (eq : Equation value slope) (start : value 0 = 0) (unit : slope 0 = 1) :
    ∀ point ≥ 0, 1 ≤ slope point := by
  apply lower_bound_of_square eq.slope_continuous _ unit
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (eq.slope_continuous.pow 2).continuousOn
    (fun point _ => ((eq.second point).fun_pow 2).hasDerivWithinAt) ?_
  intro point inside
  have nonneg : 0 ≤ point := interior_subset inside
  norm_num
  nlinarith only [mul_nonneg nonneg (eq.product_nonneg (by simp [start]) point nonneg)]

structure Basis where
  first : ℝ → ℝ
  firstRate : ℝ → ℝ
  second : ℝ → ℝ
  secondRate : ℝ → ℝ
  eqFirst : Equation first firstRate
  eqSecond : Equation second secondRate
  firstAt : first 0 = 1
  firstRateAt : firstRate 0 = 0
  secondAt : second 0 = 0
  secondRateAt : secondRate 0 = 1

theorem basis_exists : Nonempty Basis := by
  obtain ⟨first, firstRate, eqFirst, start, flat⟩ := exists_solution 1 0
  obtain ⟨second, secondRate, eqSecond, vanish, unit⟩ := exists_solution 0 1
  exact ⟨first, firstRate, second, secondRate, eqFirst, eqSecond, start, flat, vanish, unit⟩

namespace Basis
variable (basis : Basis)

theorem det (point : ℝ) : basis.first point * basis.secondRate point -
    basis.firstRate point * basis.second point = 1 := by
  simpa [basis.firstAt, basis.secondAt, basis.firstRateAt, basis.secondRateAt] using
    basis.eqFirst.wronskian basis.eqSecond point 0

theorem first_lower (point : ℝ) (nonneg : 0 ≤ point) : 1 ≤ basis.first point :=
  basis.eqFirst.even_lower basis.firstAt basis.firstRateAt point nonneg

theorem rate_lower (point : ℝ) (nonneg : 0 ≤ point) : 1 ≤ basis.secondRate point :=
  basis.eqSecond.odd_lower basis.secondAt basis.secondRateAt point nonneg

theorem rate_pos (point : ℝ) (nonneg : 0 ≤ point) : 0 < basis.secondRate point :=
  zero_lt_one.trans_le (basis.rate_lower point nonneg)

theorem second_lower (point : ℝ) (nonneg : 0 ≤ point) : point ≤ basis.second point := by
  have result := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    basis.eqSecond.continuous.continuousOn
    (fun arg _ => (basis.eqSecond.first arg).differentiableAt.differentiableWithinAt)
    (C := 1) (fun arg inside => by
      rw [(basis.eqSecond.first arg).deriv]
      exact basis.rate_lower arg (interior_subset inside))
    0 (mem_Ici.mpr le_rfl) point nonneg nonneg
  simpa [basis.secondAt] using result

theorem second_pos (point : ℝ) (positive : 0 < point) : 0 < basis.second point :=
  positive.trans_le (basis.second_lower point positive.le)

def ratio (point : ℝ) := basis.first point / basis.second point

def slopeRatio (point : ℝ) := basis.firstRate point / basis.secondRate point

theorem gap (point : ℝ) (positive : 0 < point) : basis.slopeRatio point < basis.ratio point := by
  rw [slopeRatio, ratio, div_lt_div_iff₀ (basis.rate_pos point positive.le)
    (basis.second_pos point positive)]
  linarith [basis.det point]

theorem ratio_anti : StrictAntiOn basis.ratio (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi ..) (basis.eqFirst.continuous.continuousOn.div
    basis.eqSecond.continuous.continuousOn (fun point member => (basis.second_pos point member).ne')) ?_
  intro point inside
  have positive : 0 < point := interior_subset inside
  have nonzero := (basis.second_pos point positive).ne'
  have derivEq : deriv basis.ratio point = _ :=
    ((basis.eqFirst.first point).div (basis.eqSecond.first point) nonzero).deriv
  rw [derivEq]
  exact div_neg_of_neg_of_pos (by linarith [basis.det point]) (sq_pos_of_ne_zero nonzero)

theorem slopeRatio_mono : StrictMonoOn basis.slopeRatio (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici ..) (basis.eqFirst.slope_continuous.continuousOn.div
    basis.eqSecond.slope_continuous.continuousOn (fun point member => (basis.rate_pos point member).ne')) ?_
  intro point inside
  rw [interior_Ici] at inside
  have positive : 0 < point := inside
  have nonzero := (basis.rate_pos point positive.le).ne'
  have derivEq : deriv basis.slopeRatio point = _ :=
    ((basis.eqFirst.second point).div (basis.eqSecond.second point) nonzero).deriv
  rw [derivEq]
  exact div_pos (by nlinarith only [congrArg (point * ·) (basis.det point), positive])
    (sq_pos_of_ne_zero nonzero)

theorem between {first second : ℝ} (nonneg : 0 ≤ first) (positive : 0 < second) :
    basis.slopeRatio first < basis.ratio second := by
  rcases le_total first second with le | ge
  · exact (basis.slopeRatio_mono.monotoneOn nonneg positive.le le).trans_lt (basis.gap _ positive)
  · exact (basis.gap _ (positive.trans_le ge)).trans_le
      (basis.ratio_anti.antitoneOn positive (positive.trans_le ge) ge)

def critical := sInf (basis.ratio '' Ioi 0)

theorem critical_lt (point : ℝ) (positive : 0 < point) : basis.critical < basis.ratio point := by
  have bounded : BddBelow (basis.ratio '' Ioi 0) := by
    refine ⟨basis.slopeRatio 0, ?_⟩
    rintro _ ⟨arg, inside, rfl⟩
    exact (basis.between le_rfl inside).le
  have greater : point < point + 1 := by linarith
  exact lt_of_le_of_lt (csInf_le bounded (mem_image_of_mem _ (mem_Ioi.mpr (positive.trans greater))))
    (basis.ratio_anti positive (positive.trans greater) greater)

theorem lt_critical (point : ℝ) (nonneg : 0 ≤ point) : basis.slopeRatio point < basis.critical := by
  have greater : point < point + 1 := by linarith
  have next := nonneg.trans greater.le
  apply lt_of_lt_of_le (basis.slopeRatio_mono nonneg next greater)
  apply le_csInf (nonempty_Ioi.image basis.ratio)
  rintro _ ⟨arg, inside, rfl⟩
  exact (basis.between next inside).le

end Basis

structure Principal where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  equation : Equation value slope
  unit : value 0 = 1
  positive : ∀ point ≥ 0, 0 < value point
  decreasing : ∀ point ≥ 0, slope point < 0

theorem principal_exists : Nonempty Principal := by
  obtain ⟨basis⟩ := basis_exists
  refine ⟨_, _, basis.eqFirst.subtract basis.eqSecond basis.critical,
    by simp [basis.firstAt, basis.secondAt], ?_, ?_⟩
  · intro point nonneg
    rcases nonneg.eq_or_lt with rfl | positive
    · simp [basis.firstAt, basis.secondAt]
    · exact sub_pos.mpr ((lt_div_iff₀ (basis.second_pos point positive)).mp (basis.critical_lt _ positive))
  · intro point nonneg
    exact sub_neg.mpr ((div_lt_iff₀ (basis.rate_pos point nonneg)).mp (basis.lt_critical _ nonneg))

end LongestPeriod.Airy

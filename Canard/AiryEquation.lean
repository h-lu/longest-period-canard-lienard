module

public import Canard.LinearInterval
public import Canard.Riccati
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set Filter Topology NavierStokes.TangentODE
namespace LongestPeriod

section Linear

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] [CompleteSpace Space]

theorem exists_linear_forward (operator : ℝ → Space →L[ℝ] Space) (continuous : Continuous operator)
    (initial : Space) : ∃ path : ℝ → Space, path 0 = initial ∧ ∀ time ≥ 0,
      HasDerivWithinAt path (operator time (path time)) (Ici 0) time := by
  choose curves start solve using fun stop : ℝ => exists_linear_solution (le_max_left 0 stop)
    operator (fun _ => 0) continuous.continuousOn continuousOn_const initial
  let path := fun time => curves (time + 1) time
  have agree {time stop : ℝ} (nonneg : 0 ≤ time) (before : time ≤ stop) : path time = curves stop time := by
    apply linear_solution_unique nonneg operator (fun _ => 0) continuous.continuousOn
      (u := curves (time + 1)) (w := curves stop) _ _ ((start _).trans (start _).symm)
      (right_mem_Icc.mpr nonneg)
    · exact fun _ member => solve _ _ ⟨member.1, member.2.trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_max_right ..))⟩
    · exact fun _ member => solve _ _ ⟨member.1, member.2.trans (before.trans (le_max_right ..))⟩
  refine ⟨path, start _, ?_⟩
  intro time nonneg
  have inside : time ≤ time + 1 := le_add_of_nonneg_right zero_le_one
  have diff := solve (time + 1) time ⟨nonneg, inside.trans (le_max_right ..)⟩
  rw [add_zero, ← agree nonneg inside] at diff
  refine diff.hasDerivWithinAt.congr_of_eventuallyEq ?_ (agree nonneg inside)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show time < time + 1 by linarith)).filter_mono nhdsWithin_le_nhds]
    with point above below using agree above below.le

theorem exists_linear_global (operator : ℝ → Space →L[ℝ] Space) (continuous : Continuous operator)
    (initial : Space) : ∃ path : ℝ → Space, path 0 = initial ∧ ∀ time,
      HasDerivAt path (operator time (path time)) time := by
  obtain ⟨future, futureAt, futureDiff⟩ := exists_linear_forward operator continuous initial
  obtain ⟨past, pastAt, pastDiff⟩ := exists_linear_forward (fun time => -operator (-time))
    (continuous.comp continuous_neg).neg initial
  let path := fun time : ℝ => if 0 ≤ time then future time else past (-time)
  have next (time : ℝ) (positive : 0 ≤ time) : path time = future time := ite_eq_left positive
  have prev (time : ℝ) (negative : time ≤ 0) : path time = past (-time) := by
    rcases negative.eq_or_lt with rfl | below
    · simp [path, pastAt, futureAt]
    · exact ite_eq_right below.not_ge
  have after (time : ℝ) (nonneg : 0 ≤ time) :
      HasDerivWithinAt path (operator time (path time)) (Ici 0) time := by
    rw [next time nonneg]
    exact (futureDiff time nonneg).congr next (next time nonneg)
  have before (time : ℝ) (nonpos : time ≤ 0) :
      HasDerivWithinAt path (operator time (path time)) (Iic 0) time := by
    have diff := (pastDiff (-time) (neg_nonneg.mpr nonpos)).scomp time
      (h := fun arg : ℝ => -arg) ((hasDerivAt_id' time).neg.hasDerivWithinAt (s := Iic 0))
      (fun _ bound => neg_nonneg.mpr bound)
    simp only [neg_neg, neg_apply, neg_smul, one_smul] at diff
    rw [prev time nonpos]
    exact diff.congr prev (prev time nonpos)
  refine ⟨path, (next 0 le_rfl).trans futureAt, fun time => ?_⟩
  rcases lt_trichotomy time 0 with neg | rfl | pos
  · exact (before time neg.le).hasDerivAt (Iic_mem_nhds neg)
  · exact ((after 0 le_rfl).union (before 0 le_rfl)).hasDerivAt (by simp [Ici_union_Iic])
  · exact (after time pos.le).hasDerivAt (Ici_mem_nhds pos)

end Linear

namespace Airy

structure Equation (value slope : ℝ → ℝ) : Prop where
  first : ∀ arg, HasDerivAt value (slope arg) arg
  second : ∀ arg, HasDerivAt slope (arg * value arg) arg

def matrix (arg : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (arg • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem exists_solution (start rate : ℝ) : ∃ value slope, Equation value slope ∧
    value 0 = start ∧ slope 0 = rate := by
  have continuous : Continuous matrix := (ContinuousLinearMap.prodL ℝ (𝕜 := ℝ)
    (E := ℝ × ℝ) (F := ℝ) (G := ℝ)).continuous.comp
      ((continuous_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMk
        (continuous_id'.smul (continuous_const (y := ContinuousLinearMap.fst ℝ ℝ ℝ))))
  obtain ⟨path, eq, diff⟩ := exists_linear_global matrix continuous (start, rate)
  refine ⟨fun arg => (path arg).1, fun arg => (path arg).2, ⟨?_, ?_⟩,
    congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · exact fun arg => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt arg (diff arg)
  · exact fun arg => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt arg (diff arg)

variable {value slope other rate : ℝ → ℝ}

theorem Equation.continuous (eq : Equation value slope) : Continuous value :=
  continuous_iff_continuousAt.mpr fun arg => (eq.first arg).continuousAt

theorem Equation.slope_continuous (eq : Equation value slope) : Continuous slope :=
  continuous_iff_continuousAt.mpr fun arg => (eq.second arg).continuousAt

theorem Equation.wronskian (eq : Equation value slope) (eqOther : Equation other rate)
    (arg base : ℝ) : value arg * rate arg - slope arg * other arg =
      value base * rate base - slope base * other base := by
  have zero (point : ℝ) : HasDerivAt (fun arg => value arg * rate arg - slope arg * other arg) 0 point := by
    apply (((eq.first point).mul (eqOther.second point)).sub
      ((eq.second point).mul (eqOther.first point))).congr_deriv
    ring
  exact is_const_of_deriv_eq_zero (fun point => (zero point).differentiableAt)
    (fun point => (zero point).deriv) arg base

theorem Equation.subtract (eq : Equation value slope) (eqOther : Equation other rate) (factor : ℝ) :
    Equation (fun arg => value arg - factor * other arg) (fun arg => slope arg - factor * rate arg) := by
  constructor
  · exact fun arg => (eq.first arg).sub ((eqOther.first arg).const_mul factor)
  · intro arg
    apply ((eq.second arg).sub ((eqOther.second arg).const_mul factor)).congr_deriv
    ring

theorem Equation.unique (eq : Equation value slope) (eqOther : Equation other rate) {base : ℝ}
    (same : value base = other base) (sameSlope : slope base = rate base) :
    value = other ∧ slope = rate := by
  obtain ⟨first, firstRate, firstEq, firstAt, firstInit⟩ := exists_solution 1 0
  obtain ⟨second, secondRate, secondEq, secondAt, secondInit⟩ := exists_solution 0 1
  have equal (point : ℝ) : value point = other point ∧ slope point = rate point := by
    have det := firstEq.wronskian secondEq point 0
    rw [firstAt, firstInit, secondAt, secondInit] at det
    have diff := eq.subtract eqOther 1
    have rowA := diff.wronskian firstEq point base
    have rowB := diff.wronskian secondEq point base
    simp only [same, sameSlope, one_mul, sub_self, zero_mul] at rowA rowB
    constructor
    · linear_combination first point * rowB - second point * rowA - (value point - other point) * det
    · linear_combination firstRate point * rowB - secondRate point * rowA - (slope point - rate point) * det
  exact ⟨funext fun arg => (equal arg).1, funext fun arg => (equal arg).2⟩

end Airy
end LongestPeriod

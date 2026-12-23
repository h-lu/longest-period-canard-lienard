module

public import Canard.I41Flow

public section
open Set
namespace LongestPeriod

theorem forced_separation {left right : ℝ} (ordered : left ≤ right) (forcing : ℝ → ℝ)
    {first second : ℝ → ℝ}
    (firstODE : ∀ height ∈ Icc left right,
      HasDerivAt first (forcing height + first height ^ 2 / 2) height)
    (secondODE : ∀ height ∈ Icc left right,
      HasDerivAt second (forcing height + second height ^ 2 / 2) height) :
    ∀ height ∈ Icc left right, first height - second height =
      Real.exp (∫ level in left..height, (first level + second level) / 2) *
        (first left - second left) := by
  have firstCont : ContinuousOn first (Icc left right) :=
    fun height member => (firstODE height member).continuousAt.continuousWithinAt
  have secondCont : ContinuousOn second (Icc left right) :=
    fun height member => (secondODE height member).continuousAt.continuousWithinAt
  have identity := I41.ode_integrating_factor (a := fun level => (first level + second level) / 2)
    (b := fun _ => 0) (y := first - second) ordered ((firstCont.add secondCont).div_const 2)
    continuousOn_const (firstCont.sub secondCont) (by
      intro height member
      have inside := Ico_subset_Icc_self member
      convert ((firstODE height inside).sub (secondODE height inside)).hasDerivWithinAt using 1
      simp only [Pi.sub_apply]
      ring)
  simpa using identity

theorem riccati_separation {left right : ℝ} (ordered : left ≤ right)
    {first second : ℝ → ℝ}
    (firstODE : ∀ height ∈ Icc left right,
      HasDerivAt first (height + first height ^ 2 / 2) height)
    (secondODE : ∀ height ∈ Icc left right,
      HasDerivAt second (height + second height ^ 2 / 2) height) :
    ∀ height ∈ Icc left right, first height - second height =
      Real.exp (∫ level in left..height, (first level + second level) / 2) *
        (first left - second left) :=
  forced_separation ordered id firstODE secondODE

end LongestPeriod

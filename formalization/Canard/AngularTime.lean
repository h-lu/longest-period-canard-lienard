module

public import Canard.AngularControl

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height eps bias center duration mass cost direction start stop first last : ℝ}
  {path : ℝ → Plane}

theorem increment_closure {value : ℝ → ℝ} {bound : ℝ} (ordered : start < stop) (cont : Continuous value)
    (interiorBound : ∀ one ∈ Ioo start stop, ∀ two ∈ Ioo one stop, value two - value one ≤ bound) :
    value stop - value start ≤ bound := by
  apply le_of_tendsto ((tendsto_const_nhds (x := value stop)).sub
    ((cont.tendsto start).mono_left (nhdsWithin_le_nhds (s := Ioi start))))
  filter_upwards [Ioo_mem_nhdsGT ordered] with one inside
  apply le_of_tendsto (((cont.tendsto stop).mono_left (nhdsWithin_le_nhds (s := Iio stop))).sub_const (value one))
  filter_upwards [Ioo_mem_nhdsLT inside.2] with two mid
  exact interiorBound _ inside _ mid

structure Stroke (fast : ℝ → ℝ) (duration start stop direction : ℝ) (path : ℝ → Plane) : Prop where
  bounds : Icc start stop ⊆ Icc 0 duration
  unit : |direction| = 1
  regular : ∀ time ∈ Ioo start stop, velocity fast path time ≠ 0 ∧ direction * velocity fast path time = |velocity fast path time|

theorem Stroke.restrict (stroke : Stroke fast duration start stop direction path) (one : first ∈ Icc start stop)
    (two : last ∈ Icc start stop) : Stroke fast duration first last direction path :=
  ⟨(Icc_subset_Icc one.1 two.2).trans stroke.bounds, stroke.unit,
    fun _ mem => stroke.regular _ (Ioo_subset_Ioo one.1 two.2 mem)⟩

theorem Angular.time_bound (estimate : Angular fast eps center duration mass cost path)
    (shape : H1 fast fold height) (root : slow center = bias) (sol : Solves (field fast slow eps bias) path)
    (stroke : Stroke fast duration start stop direction path) (order : start ≤ stop) :
    eps * mass * (stop - start) ≤ √eps * π + cost * |abscissa path stop - abscissa path start| := by
  have nonneg := estimate.upper
  rcases order.eq_or_lt with same | ordered
  · rw [same, sub_self, mul_zero]; positivity
  let angle := phase fast eps center path
  let bill := fun time => eps * mass * time - cost * (direction * abscissa path time)
  let balance := fun time => √eps * angle time - bill time
  have cont : Continuous bill := by
    have horizontal : Continuous (abscissa path) := sol.continuous.fst
    unfold bill
    fun_prop
  have diff (time : ℝ) (mem : time ∈ Ioo start stop) : HasDerivAt balance
      (√eps * deriv angle time - (eps * mass - cost * (direction * velocity fast path time))) time := by
    have reg : DifferentiableAt ℝ angle time :=
      (phase_diff shape estimate.positive root sol (stroke.regular time mem).1).differentiableAt
    have linear : HasDerivAt (fun point => eps * mass * point) (eps * mass) time := by
      simpa using (hasDerivAt_id' time).const_mul (eps * mass)
    exact (reg.hasDerivAt.const_mul (√eps)).sub (linear.sub (((sol.horizontal time).const_mul direction).const_mul cost))
  have monotone : MonotoneOn balance (Ioo start stop) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
      (fun time mem => (diff time mem).continuousAt.continuousWithinAt)
      (fun time mem => (diff time (interior_subset mem)).hasDerivWithinAt) ?_
    intro time here
    have mem := interior_subset here
    obtain ⟨regular, eq⟩ := stroke.regular time mem
    rw [eq]
    exact sub_nonneg.mpr (sub_le_iff_le_add.mpr (estimate.rate time (stroke.bounds (Ioo_subset_Icc_self mem)) regular))
  have step : bill stop - bill start ≤ √eps * π := by
    apply increment_closure ordered cont
    intro early one late two
    have le := monotone one ⟨one.1.trans two.1, two.2⟩ two.1.le
    have high : angle late < π / 2 := (phase_bound _ _ _ _ _).2
    have low : -(π / 2) < angle early := (phase_bound _ _ _ _ _).1
    unfold balance at le
    linarith [mul_le_mul_of_nonneg_left (show angle late - angle early ≤ π by linarith) (sqrt_nonneg eps)]
  have bound := le_abs_self (direction * (abscissa path stop - abscissa path start))
  rw [abs_mul, stroke.unit, one_mul] at bound
  unfold bill at step
  linarith [mul_le_mul_of_nonneg_left bound nonneg.le]

namespace Turns
variable {peak west east : ℝ} (turns : Turns fast slow eps bias center duration peak west east path)
include turns

theorem first_stroke : Stroke fast duration 0 west (-1) path := by
  refine ⟨Icc_subset_Icc_right (turns.outward.inside.2.trans turns.inside.2).le, by simp, ?_⟩
  intro time mem
  have negative := turns.outward.before time (Ioo_subset_Ico_self mem)
  exact ⟨negative.ne, by rw [abs_of_neg negative, neg_one_mul]⟩

theorem second_stroke : Stroke fast duration west east 1 path := by
  refine ⟨Icc_subset_Icc turns.outward.inside.1.le turns.inward.inside.2.le, abs_one, ?_⟩
  intro time mem
  have positive := turns.eastward mem
  exact ⟨positive.ne', by rw [abs_of_pos positive, one_mul]⟩

theorem third_stroke : Stroke fast duration east duration (-1) path := by
  refine ⟨Icc_subset_Icc_left (turns.inside.1.trans turns.inward.inside.1).le, by simp, ?_⟩
  intro time mem
  have negative := turns.final_leg (Ioo_subset_Ioc_self mem)
  exact ⟨negative.ne, by rw [abs_of_neg negative, neg_one_mul]⟩

end Turns
end LongestPeriod.Competitor

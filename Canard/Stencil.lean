module

public import Canard.CriticalJet

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace LongestPeriod

structure Stencil (Space : Type*) where
  center : Space
  plus : Space
  minus : Space
  right : Space
  left : Space

namespace Stencil

variable {Space Target : Type*}

def centered (center plus minus : Space) : Stencil Space := ⟨center, plus, minus, center, center⟩

def map (test : Stencil Space) (func : Space → Target) : Stencil Target :=
  ⟨func test.center, func test.plus, func test.minus, func test.right, func test.left⟩

def pair (test : Stencil Space) (other : Stencil Target) : Stencil (Space × Target) :=
  ⟨(test.center, other.center), (test.plus, other.plus), (test.minus, other.minus),
    (test.right, other.right), (test.left, other.left)⟩

def total [AddCommGroup Space] (test : Stencil Space) := (test.plus - test.right) + (test.minus - test.left)

theorem total_pair [AddCommGroup Space] [AddCommGroup Target] (test : Stencil Space) (other : Stencil Target) :
    (test.pair other).total = (test.total, other.total) := rfl

theorem total_centered (center plus minus : ℝ) : (centered center plus minus).total =
    Passage.secondStep center plus minus := by simp only [centered, total, Passage.secondStep]; ring

structure Close [PseudoMetricSpace Space] (test : Stencil Space) (radius step : ℝ) : Prop where
  plus : dist test.plus test.center ≤ radius
  minus : dist test.minus test.center ≤ radius
  right : dist test.right test.center ≤ radius
  left : dist test.left test.center ≤ radius
  forward : dist test.plus test.right ≤ step
  backward : dist test.minus test.left ≤ step

variable [PseudoMetricSpace Space] [PseudoMetricSpace Target]
  {test : Stencil Space} {other : Stencil Target} {radius step wide large : ℝ}

theorem Close.mono (close : test.Close radius step) (one : radius ≤ wide) (two : step ≤ large) :
    test.Close wide large :=
  ⟨close.plus.trans one, close.minus.trans one, close.right.trans one, close.left.trans one,
    close.forward.trans two, close.backward.trans two⟩

theorem Close.pair (first : test.Close radius step) (last : other.Close radius step) :
    (test.pair other).Close radius step := by
  constructor <;> simp only [Stencil.pair, Prod.dist_eq, max_le_iff]
  · exact ⟨first.plus, last.plus⟩
  · exact ⟨first.minus, last.minus⟩
  · exact ⟨first.right, last.right⟩
  · exact ⟨first.left, last.left⟩
  · exact ⟨first.forward, last.forward⟩
  · exact ⟨first.backward, last.backward⟩

theorem centered_close {center plus minus : Space} (first : dist plus center ≤ radius)
    (last : dist minus center ≤ radius) : (centered center plus minus).Close radius radius :=
  ⟨first, last, (dist_self center).trans_le (dist_nonneg.trans first),
    (dist_self center).trans_le (dist_nonneg.trans first), first, last⟩

end Stencil

variable {Space Target : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

structure QuadraticBound (func : Space → Target) (domain : Set Space) (width size : ℝ) : Prop where
  wide : 0 < width
  nonneg : 0 ≤ size
  linear : ∀ point ∈ domain, ‖fderiv ℝ func point‖ ≤ size
  quadratic : ∀ {test : Stencil Space} {radius step : ℝ}, test.center ∈ domain → test.Close radius step →
    radius ≤ width → ‖(test.map func).total - fderiv ℝ func test.center test.total‖ ≤ size * (radius * step)

namespace QuadraticBound
variable {func : Space → Target} {domain region : Set Space} {width size radius step : ℝ} {test : Stencil Space}

theorem estimate (bound : QuadraticBound func domain width size) (inside : test.center ∈ domain)
    (close : test.Close radius step) (short : radius ≤ width) :
    ‖(test.map func).total‖ ≤ size * (‖test.total‖ + radius * step) := by
  rw [mul_add, add_comm]
  exact (norm_le_norm_sub_add _ (fderiv ℝ func test.center test.total)).trans
    (add_le_add (bound.quadratic inside close short) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (bound.linear _ inside) (norm_nonneg _))))

theorem of_lipschitz {constant : ℝ≥0} (wide : 0 < width) (nonneg : 0 ≤ size)
    (inside : ∀ point ∈ domain, closedBall point width ⊆ region)
    (regular : ∀ point ∈ region, DifferentiableAt ℝ func point)
    (bounded : ∀ point ∈ domain, ‖fderiv ℝ func point‖ ≤ size)
    (lip : LipschitzOnWith constant (fderiv ℝ func) region) :
    QuadraticBound func domain width (size + 2 * constant) := by
  refine ⟨wide, by positivity, fun _ mem => (bounded _ mem).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro data rad inc mem near short
  have pos := dist_nonneg.trans near.plus
  have small := dist_nonneg.trans near.forward
  have sub := (closedBall_subset_closedBall short).trans (inside data.center mem)
  have current := sub (mem_closedBall_self pos)
  have control (point : Space) (here : point ∈ closedBall data.center rad) :
      ‖fderiv ℝ func point - fderiv ℝ func data.center‖ ≤ constant * rad := by
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul _ (sub here) _ current).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp here)
      constant.coe_nonneg)
  have remainder {first last : Space} (one : dist first data.center ≤ rad) (two : dist last data.center ≤ rad)
      (distance : dist first last ≤ inc) :
      ‖func first - func last - fderiv ℝ func data.center (first - last)‖ ≤ constant * rad * inc := by
    apply ((convex_closedBall data.center rad).norm_image_sub_le_of_norm_fderiv_le'
      (fun _ here => regular _ (sub here)) control (mem_closedBall.mpr two) (mem_closedBall.mpr one)).trans
    exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (by positivity)
  simp only [Stencil.total, Stencil.map, map_add]
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  refine (add_le_add (remainder near.plus near.right near.forward) (remainder near.minus near.left near.backward)).trans ?_
  linarith only [mul_nonneg nonneg (mul_nonneg pos small)]

theorem compact [ProperSpace Space] (compact : IsCompact domain)
    (smooth : ∀ point ∈ domain, ContDiffAt ℝ 2 func point) :
    ∃ width size, QuadraticBound func domain width size := by
  let good := {point | ContDiffAt ℝ 2 func point}
  have opened : IsOpen good := isOpen_iff_mem_nhds.mpr fun _ mem => (show ContDiffAt ℝ 2 func _ from mem).eventually (by simp)
  obtain ⟨width, wide, inside⟩ := compact.exists_cthickening_subset_open opened (fun _ mem => smooth _ mem)
  have localLip : LocallyLipschitzOn (cthickening width domain) (fderiv ℝ func) := by
    intro point mem
    have reg : ContDiffAt ℝ 2 func point := inside mem
    obtain ⟨constant, neighborhood, around, lip⟩ := (reg.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨constant, neighborhood, mem_nhdsWithin_of_mem_nhds around, lip⟩
  obtain ⟨constant, lip⟩ := localLip.exists_lipschitzOnWith_of_compact compact.cthickening
  have cont : ContinuousOn (fderiv ℝ func) domain := fun _ mem =>
    ((smooth _ mem).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨size, bound⟩ := compact.exists_bound_of_continuousOn cont
  exact ⟨_, _, of_lipschitz wide (abs_nonneg size) (fun _ mem => closedBall_subset_cthickening mem _)
    (fun _ mem => (show ContDiffAt ℝ 2 func _ from inside mem).differentiableAt (by norm_num))
    (fun _ mem => (bound _ mem).trans (le_abs_self size)) lip⟩

end QuadraticBound
end LongestPeriod

module

public import Canard.Stencil

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

theorem QuadraticBound.relax {Space Target : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {func : Space → Target} {domain : Set Space}
    {width size small large : ℝ} (bound : QuadraticBound func domain width size)
    (pos : 0 < small) (narrow : small ≤ width) (le : size ≤ large) : QuadraticBound func domain small large := by
  refine ⟨pos, bound.nonneg.trans le, fun _ mem => (bound.linear _ mem).trans le, ?_⟩
  intro test radius step inside close short
  exact (bound.quadratic inside close (short.trans narrow)).trans (mul_le_mul_of_nonneg_right le
    (mul_nonneg (dist_nonneg.trans close.plus) (dist_nonneg.trans close.forward)))

variable {values : Plane → ℝ} {domain : Set Plane} {width size radius step rate : ℝ}
  {bias pos : Stencil ℝ}

theorem QuadraticBound.coordinate (bound : QuadraticBound values domain width size)
    (inside : (bias.center, pos.center) ∈ domain) (first : bias.Close radius step)
    (second : pos.Close radius step) (short : radius ≤ width)
    (reg : DifferentiableAt ℝ values (bias.center, pos.center))
    (partialDeriv : HasDerivAt (fun coord => values (bias.center, coord)) rate pos.center) :
    |((bias.pair pos).map values).total - rate * pos.total| ≤ size * (|bias.total| + radius * step) := by
  let linear := fderiv ℝ values (bias.center, pos.center)
  have one : linear (0, 1) = rate :=
    (reg.hasFDerivAt.comp_hasDerivAt pos.center
      ((hasDerivAt_const pos.center bias.center).prodMk (hasDerivAt_id' pos.center))).unique partialDeriv
  have two : linear (bias.total, pos.total) = linear (bias.total, 0) + rate * pos.total := by
    rw [show ((bias.total, pos.total) : Plane) = (bias.total, 0) + pos.total • ((0, 1) : Plane) by simp,
      map_add, map_smul, one, smul_eq_mul, mul_comm pos.total]
  have err := bound.quadratic inside (first.pair second) short
  rw [Real.norm_eq_abs, Stencil.total_pair] at err
  have term : |linear (bias.total, 0)| ≤ size * |bias.total| := by
    have result := (linear.le_opNorm (bias.total, 0)).trans
      (mul_le_mul_of_nonneg_right (bound.linear _ inside) (norm_nonneg _))
    simpa only [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_left (abs_nonneg bias.total)] using result
  apply (abs_sub_le _ (linear (bias.total, pos.total)) _).trans
  rw [two, add_sub_cancel_right, ← two, mul_add, add_comm (size * |bias.total|)]
  exact add_le_add err term

namespace Passage

def feedbackRate (fast slow : ℝ → ℝ) (bias pos : ℝ) := deriv fast pos / (bias - slow pos)

structure PotentialGauge (fast slow : ℝ → ℝ) (origin : ℝ) (domain : Set Plane) (width size : ℝ) : Prop where
  first : ContDiff ℝ ∞ fast
  last : ContDiff ℝ ∞ slow
  safe : ∀ data ∈ domain, data.1 - slow data.2 ≠ 0
  inverse : ∀ data ∈ domain, |density slow data.1 data.2| ≤ size
  rate : ∀ data ∈ domain, |feedbackRate fast slow data.1 data.2| ≤ size
  curve : QuadraticBound (fun data : Plane => fast data.2) domain width size
  primitive : QuadraticBound (fun data : Plane => potential slow origin data.1 data.2) domain width size
  price : QuadraticBound (fun data : Plane => density slow data.1 data.2) domain width size

variable {fast slow : ℝ → ℝ} {origin : ℝ}

theorem smooth_potential (smooth : ContDiff ℝ ∞ slow) (origin : ℝ) :
    ContDiff ℝ ∞ (fun data : Plane => potential slow origin data.1 data.2) := by
  have reg := Branch.primitive_smooth smooth 0
  unfold potential
  fun_prop

theorem potential_gauge (first : ContDiff ℝ ∞ fast) (last : ContDiff ℝ ∞ slow) (origin : ℝ)
    (compact : IsCompact domain) (safe : ∀ data ∈ domain, data.1 - slow data.2 ≠ 0) :
    ∃ width size, PotentialGauge fast slow origin domain width size := by
  have reg (data : Plane) (mem : data ∈ domain) :
      ContDiffAt ℝ 2 (fun arg : Plane => density slow arg.1 arg.2) data :=
    ((show ContDiffAt ℝ ∞ (fun arg : Plane => arg.1 - slow arg.2) data by fun_prop).of_le
      (by simp)).fun_inv (safe data mem)
  have rate : ContinuousOn (fun data : Plane => feedbackRate fast slow data.1 data.2) domain :=
    ((contDiff_infty_iff_deriv.mp first).2.continuous.comp continuous_snd).continuousOn.div₀
      (continuous_fst.sub (last.continuous.comp continuous_snd)).continuousOn safe
  have cont : ContinuousOn (fun data : Plane => density slow data.1 data.2) domain :=
    fun _ mem => (reg _ mem).continuousAt.continuousWithinAt
  obtain ⟨large, slope⟩ := compact.exists_bound_of_continuousOn rate
  obtain ⟨limit, price⟩ := compact.exists_bound_of_continuousOn cont
  obtain ⟨width, size, one⟩ := QuadraticBound.compact compact (func := fun data : Plane => fast data.2)
    (fun _ _ => (first.comp contDiff_snd).contDiffAt.of_le (by simp))
  obtain ⟨span, bound, two⟩ := QuadraticBound.compact compact
    (fun _ _ => (smooth_potential last origin).contDiffAt.of_le (by simp))
  obtain ⟨room, high, three⟩ := QuadraticBound.compact compact reg
  let constant := max (max large limit) (max size (max bound high))
  have low := lt_min one.wide (lt_min two.wide three.wide)
  refine ⟨_, constant, first, last, safe, ?_, ?_, one.relax low (by simp) (by simp [constant]),
    two.relax low (by simp) (by simp [constant]), three.relax low (by simp) (by simp [constant])⟩
  · intro data mem
    rw [← Real.norm_eq_abs]
    exact (price data mem).trans (by simp [constant])
  · intro data mem
    rw [← Real.norm_eq_abs]
    exact (slope data mem).trans (by simp [constant])

end Passage
end LongestPeriod

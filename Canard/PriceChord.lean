module

public import Canard.RootTracking
public import Canard.CentralTime

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def priceBand (fold : ℝ) := Icc (fold - 3 / 4 * (-fold)) (fold + 3 / 4 * (-fold))

structure PriceControl (slow weight : ℝ → ℝ) (fold bound : ℝ) : Prop where
  nonneg : 0 ≤ bound
  weightBound : ∀ pos ∈ priceBand fold, |weight pos| ≤ bound
  diff : ∀ pos ∈ priceBand fold, DifferentiableAt ℝ (weighted slow weight 0) pos
  chord : ∀ pos ∈ priceBand fold,
    |deriv (weighted slow weight 0) pos - deriv (weighted slow weight 0) fold| ≤ bound * |pos - fold|

variable {fast slow weight func : ℝ → ℝ}
  {fold height lower upper eta delta bias cap pos coord bound radius top : ℝ}

theorem price_control (neg : fold < 0) (control : H2 slow fold lower upper) (reg : ContDiff ℝ ∞ weight) :
    ∃ bound, PriceControl slow weight fold bound := by
  have center : fold ∈ priceBand fold := by constructor <;> linarith
  have regular (pos : ℝ) (mem : pos ∈ priceBand fold) : ContDiffAt ℝ ∞ (weighted slow weight 0) pos := by
    have nonzero := sub_ne_zero.mpr ((control.sign control.zero_in control.zero pos).1
      (by linarith [mem.2])).ne'
    exact reg.contDiffAt.mul ((contDiffAt_const.sub control.smooth.contDiffAt).fun_inv nonzero)
  have smooth : ContDiffOn ℝ 1 (deriv (weighted slow weight 0)) (priceBand fold) :=
    fun pos mem => ((regular pos mem).derivWithin (m := 1) (by simp)).contDiffWithinAt
  obtain ⟨lip, all⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  obtain ⟨size, high⟩ := (show IsCompact (priceBand fold) from isCompact_Icc).exists_bound_of_continuousOn
    reg.continuous.continuousOn
  refine ⟨max (lip : ℝ) size, lip.coe_nonneg.trans (le_max_left ..), ?_,
    fun pos mem => (regular pos mem).differentiableAt (by simp), ?_⟩
  · intro pos mem
    rw [← Real.norm_eq_abs]
    exact (high _ mem).trans (le_max_right ..)
  intro pos mem
  rw [← Real.dist_eq, ← Real.dist_eq]
  exact (all.dist_le_mul _ mem _ center).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

theorem centered_chord {first last center slope : ℝ} (size : 0 ≤ bound)
    (diff : ∀ point ∈ uIcc last first, DifferentiableAt ℝ func point)
    (near : ∀ point ∈ uIcc last first, |deriv func point - slope| ≤ bound * |point - center|)
    (before : |first - center| ≤ radius) (after : |last - center| ≤ radius) :
    |func first - func last - slope * (first - last)| ≤ bound * radius * |first - last| := by
  have sub : uIcc last first ⊆ Icc (center - radius) (center + radius) :=
    uIcc_subset_Icc ⟨by linarith [(abs_le.mp after).1], by linarith [(abs_le.mp after).2]⟩
      ⟨by linarith [(abs_le.mp before).1], by linarith [(abs_le.mp before).2]⟩
  have change : ∀ point ∈ uIcc last first,
      HasDerivWithinAt (fun arg => func arg - slope * arg) (deriv func point - slope) (uIcc last first) point := by
    intro point mem
    simpa only [mul_one] using ((diff point mem).hasDerivAt.fun_sub
      ((hasDerivAt_id' point).const_mul slope)).hasDerivWithinAt
  have close : ∀ point ∈ uIcc last first, ‖deriv func point - slope‖ ≤ bound * radius := by
    intro point mem
    rw [Real.norm_eq_abs]
    exact (near point mem).trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [(sub mem).1], by linarith [(sub mem).2]⟩) size)
  have result := (convex_uIcc last first).norm_image_sub_le_of_norm_hasDerivWithin_le change close
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show func first - slope * first - (func last - slope * last) = func first - func last - slope * (first - last) by ring]
    at result
  exact result

namespace PriceControl
variable (price : PriceControl slow weight fold bound)
include price

theorem shift (mem : pos ∈ priceBand fold) (small : |bias| ≤ 1 / 4) (good : 1 / 2 ≤ bias - slow pos) :
    |weighted slow weight bias pos - weighted slow weight 0 pos| ≤ 16 * bound * |bias| := by
  have result := Central.reciprocal_bound (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 1 / 4 ≤ bias - slow pos)
    (by linarith [(abs_le.mp small).2] : 1 / 4 ≤ 0 - slow pos) (price.weightBound _ mem)
  rw [sub_sub_sub_cancel_right, sub_zero, show bound / (1 / 4) ^ 2 = 16 * bound by ring] at result
  simpa only [div_eq_mul_inv, weighted, density] using result

theorem linear (width : 0 < delta) (one : fold + delta * pos ∈ priceBand fold)
    (two : fold + delta * coord ∈ priceBand fold) (first : |pos| ≤ 6 * √top) (last : |coord| ≤ 6 * √top) :
    |(weighted slow weight 0 (fold + delta * pos) - weighted slow weight 0 (fold + delta * coord)) / delta -
      deriv (weighted slow weight 0) fold * (pos - coord)| ≤ 6 * bound * delta * (|pos - coord| * √top) := by
  have sub : uIcc (fold + delta * coord) (fold + delta * pos) ⊆ priceBand fold := uIcc_subset_Icc two one
  have result := centered_chord price.nonneg (fun _ mem => price.diff _ (sub mem))
    (fun _ mem => price.chord _ (sub mem)) (radius := delta * (6 * √top))
    (by rw [add_sub_cancel_left, abs_mul, abs_of_pos width]; exact mul_le_mul_of_nonneg_left first width.le)
    (by rw [add_sub_cancel_left, abs_mul, abs_of_pos width]; exact mul_le_mul_of_nonneg_left last width.le)
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos width] at result
  apply le_of_mul_le_mul_right _ width
  rw [← abs_of_pos width, ← abs_mul, abs_of_pos width, sub_mul, div_mul_cancel₀ _ width.ne',
    mul_assoc (deriv _ _), mul_comm (pos - coord) delta]
  exact result.trans_eq (by ring)

end PriceControl
end LongestPeriod.Passage

module

public import Canard.MaximizerLimits

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

structure Bounds (fast slow : ℝ → ℝ) (fold height radius price : ℝ) : Prop where
  wide : 0 < radius
  positive : 0 < price
  drift : ∀ bias, |bias| ≤ radius → ∀ pos, |pos - fold| ≤ radius → bias - slow pos ∈ Icc (1/2) 2
  slope : ∀ pos, |pos - fold| ≤ radius → |deriv slow pos| ≤ price
  fall : ∀ pos, |pos - fold| ≤ radius → height - fast pos ≤ (pos - fold) ^ 2
  factor : ∀ pos, |pos - fold| ≤ radius → ∃ coeff ∈ Icc (1/2 : ℝ) 2, -deriv fast pos = coeff * (pos - fold)

structure Stroke (fast slow : ℝ → ℝ) (fold height start cut size delta bias exit : ℝ) (path : ℝ → ℝ) : Prop where
  positive : 0 < delta
  wide : 4 ≤ size
  small : size * delta ≤ cut
  deep : (size * delta) ^ 2 ≤ height - start
  short : height - start ≤ cut ^ 2
  order : start < exit
  low : exit ≤ height + (size * delta) ^ 2
  hit : path exit = fold + cut
  inside : ∀ level ∈ Icc start exit, path level ∈ Icc (fold - size * delta) (fold + cut)
  right : ∀ level ∈ Icc start exit, height - (size * delta) ^ 2 / 2 ≥ level → fold ≤ path level
  equation : ∀ level ∈ Icc start exit, HasDerivAt path (approachRate fast slow (delta ^ 3) bias path level) level

def damping (fast slow : ℝ → ℝ) (bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  -deriv fast (path level) / (bias - slow (path level))

variable {fast slow path : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level : ℝ}

theorem bounds_exist (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : ∃ radius price, Bounds fast slow fold height radius price := by
  obtain ⟨room, large, tube⟩ := fold_neighborhood shape control units
  have curv := (bend_continuous shape).tendsto fold
  rw [show bend fast fold fold = 1 by rw [bend, dslope_same, units.1]] at curv
  let price := |deriv slow fold| + 1
  have smooth := (control.smooth.continuous_deriv (by simp)).abs.tendsto fold
  obtain ⟨span, good, near⟩ := Metric.eventually_nhds_iff.mp
    ((curv.eventually (Ioo_mem_nhds (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))).and
      (smooth.eventually_lt_const (show |deriv slow fold| < price by unfold price; linarith)))
  obtain ⟨radius, pos, small⟩ := exists_between (lt_min large (lt_min good (by norm_num : (0 : ℝ) < 1/4)))
  obtain ⟨one, rest⟩ := lt_min_iff.mp small
  obtain ⟨two, three⟩ := lt_min_iff.mp rest
  have fits (point : ℝ) (mem : |point - fold| ≤ radius) := near (show dist point fold < span by
    rw [Real.dist_eq]; exact mem.trans_lt two)
  refine ⟨radius, price, pos, by unfold price; positivity, ?_, fun point mem => (fits _ mem).2.le, ?_, ?_⟩
  · intro param narrow point mem
    have speed := (tube _ (mem.trans_lt one)).2
    rw [add_sub_cancel] at speed
    constructor <;> linarith [speed.1, speed.2, abs_le.mp narrow]
  · intro point mem
    have eq := shape.fold_expand (point - fold)
    rw [add_sub_cancel] at eq
    linarith only [eq, mul_le_mul_of_nonneg_left ((tube _ (mem.trans_lt one)).1.2.trans
      (by norm_num : (3/5 : ℝ) ≤ 1)) (sq_nonneg (point - fold))]
  intro point mem
  refine ⟨_, Ioo_subset_Icc_self (fits _ mem).1, ?_⟩
  have eq := chord_mul (deriv fast) fold point
  rw [(shape.stationary _).mpr (Or.inl rfl), sub_zero] at eq
  unfold bend
  linarith only [eq]

namespace Stroke
variable (arc : Stroke fast slow fold height start cut size delta bias exit path)
include arc

theorem cut_pos : 0 < cut := (mul_pos (by linarith [arc.wide] : 0 < size) arc.positive).trans_le arc.small

theorem range (mem : level ∈ Icc start exit) : |path level - fold| ≤ cut := by
  have bounds := arc.inside level mem
  exact abs_le.mpr ⟨by linarith [bounds.1, arc.small], by linarith [bounds.2]⟩

theorem root_bound (mem : level ∈ Icc start exit) : √(height - level) ≤ cut :=
  Real.sqrt_le_iff.mpr ⟨arc.cut_pos.le, (sub_le_sub_left mem.1 _).trans arc.short⟩

end Stroke
end LongestPeriod.Outlet

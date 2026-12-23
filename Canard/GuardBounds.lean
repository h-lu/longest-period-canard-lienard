module

public import Canard.OrbitEnergy

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

structure Guard (fast slow : ℝ → ℝ) (eps bias center radius cap : ℝ) : Prop where
  small : eps ∈ Ioc 0 1
  positive : 0 < radius
  large : radius + 1 ≤ cap
  inside : |center| < radius
  offset : ∀ pos, |eps * modifier radius pos| < 1
  outer : ∀ pos, radius ≤ |pos| → (bias - slow pos) * (fast pos - eps * modifier radius pos) < 0
  localBound : ∀ pos, |pos| ≤ radius + 1 → |fast pos| ≤ cap ∧ |bias - slow pos| ≤ cap

variable {fast slow : ℝ → ℝ} {eps bias center radius cap fold height lower upper pos level : ℝ}

theorem field_bounds (shape : H1 fast fold height) (control : H2 slow fold lower upper) (size : ℝ) :
    ∃ cap ≥ size, ∀ bias ∈ Icc lower upper, ∀ pos, |pos| ≤ size → |fast pos| ≤ cap ∧ |bias - slow pos| ≤ cap := by
  have cont : Continuous (fun point : Plane => |fast point.2| + |point.1 - slow point.2|) :=
    (shape.smooth.continuous.comp continuous_snd).abs.add
      (continuous_fst.sub (control.smooth.continuous.comp continuous_snd)).abs
  obtain ⟨bound, all⟩ := ((isCompact_Icc (a := lower) (b := upper)).prod
    (isCompact_Icc (a := -size) (b := size))).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max size bound, le_max_left _ _, ?_⟩
  intro bias mem pos small
  have le : |fast pos| + |bias - slow pos| ≤ bound := by
    have valid := all (bias, pos) ⟨mem, abs_le.mp small⟩
    rw [Real.norm_eq_abs] at valid
    exact (le_abs_self _).trans valid
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (le.trans (le_max_right _ _)),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le.trans (le_max_right _ _))⟩

theorem uniform_guard (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ radius > 0, ∃ cap > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ center,
      slow center = bias → Guard fast slow eps bias center radius cap := by
  obtain ⟨radius, positive, far⟩ := far_field shape control
  obtain ⟨size, big, bound⟩ := modifier_bounded positive
  obtain ⟨cap, large, near⟩ := field_bounds shape control (radius + 1)
  refine ⟨radius, positive, cap, (by linarith), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1 / size by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps pos tiny small
  have pos : 0 < eps := pos
  have offset (point : ℝ) : |eps * modifier radius point| < 1 := by
    rw [abs_mul, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left (bound point) pos.le).trans_lt ((lt_div_iff₀ big).mp tiny)
  rintro _ mem base rfl
  exact ⟨⟨pos, (show eps < 1 from small).le⟩, positive, large, (far _ mem).1, offset,
    fun point outside => (far _ mem).2 _ outside _ (offset point), near _ mem⟩

theorem high_dissipation {value : ℝ} (positive : 0 < cap) (bound : |value| ≤ cap) (high : 3 * cap < |level|) :
    level * (value - level) < -(2 * cap ^ 2) := by
  have upper : level * value ≤ |level| * cap := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left bound (abs_nonneg _))
  nlinarith [sq_abs level, mul_pos (show 0 < |level| - 3 * cap by linarith) (show 0 < |level| + cap by positivity)]

namespace Guard
variable (guard : Guard fast slow eps bias center radius cap)
include guard

theorem one : 1 < cap := by linarith [guard.positive, guard.large]

theorem stationary {point : Plane} (zero : drift fast slow eps bias radius point = 0) :
    |point.1| ≤ radius + 1 ∧ |point.2| ≤ 3 * cap := by
  have inner : |point.1| ≤ radius + 1 := by
    by_contra! bad
    have neg := guard.outer point.1 (by linarith)
    rw [drift, taper_zero bad.le, zero_mul, add_zero] at zero
    exact neg.ne zero
  refine ⟨inner, ?_⟩
  by_contra! high
  have pos := zero_lt_one.trans guard.one
  obtain ⟨bounded, speed⟩ := guard.localBound _ inner
  have decay := high_dissipation pos bounded high
  unfold drift at zero
  rcases le_total radius |point.1| with far | near
  · have neg := guard.outer _ far
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ taper radius point.1 from le_max_left _ _)
      (decay.le.trans (neg_nonpos.mpr (by positivity)))
    exact (add_neg_of_neg_of_nonpos neg nonpos).ne zero
  have large : 1 ≤ taper radius point.1 := le_max_of_le_right (by linarith)
  have drop := mul_le_mul_of_nonneg_right large (by positivity : (0 : ℝ) ≤ 2 * cap ^ 2)
  have less := mul_lt_mul_of_pos_left decay (zero_lt_one.trans_le large)
  have width : |fast point.1 - eps * modifier radius point.1| ≤ 2 * cap :=
    (abs_sub _ _).trans (by linarith [guard.offset point.1, guard.one])
  have estimate := mul_le_mul speed width (abs_nonneg _) pos.le
  rw [← abs_mul] at estimate
  linarith [(le_abs_self _).trans estimate]

theorem potential_upper (inside : |pos| ≤ radius + 1) : potential slow bias center pos ≤ 2 * cap ^ 2 := by
  have root : |center| ≤ radius + 1 := by linarith [guard.inside]
  have all (point : ℝ) (mem : point ∈ uIoc center pos) : ‖slow point - bias‖ ≤ cap := by
    have small := uIcc_subset_Icc (abs_le.mp root) (abs_le.mp inside) (uIoc_subset_uIcc mem)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (guard.localBound _ (abs_le.mpr small)).2
  have upper := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun point => slow point - bias) all
  rw [Real.norm_eq_abs] at upper
  have width : |pos - center| ≤ 2 * cap := (abs_sub _ _).trans (by linarith [guard.large])
  exact ((le_abs_self _).trans upper).trans ((mul_le_mul_of_nonneg_left width
    (zero_lt_one.trans guard.one).le).trans_eq (by ring))

theorem stationary_energy {point : Plane} (zero : drift fast slow eps bias radius point = 0) :
    guarded slow eps bias center radius point ≤ 10 * cap ^ 2 := by
  obtain ⟨inside, low⟩ := guard.stationary zero
  have high := guard.potential_upper inside
  have prod := (mul_le_mul_of_nonneg_left high guard.small.1.le).trans
    (mul_le_mul_of_nonneg_right guard.small.2 (by positivity))
  have le := mul_le_mul (guard.offset point.1).le low (abs_nonneg _) zero_le_one
  rw [← abs_mul] at le
  unfold guarded energy
  rw [sub_zero]
  nlinarith [sq_le_sq.mpr (low.trans (le_abs_self _)), (abs_le.mp le).1, guard.one]

theorem level_bound (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper) (root : slow center = bias)
    {point : Plane} (bound : guarded slow eps bias center radius point ≤ 10 * cap ^ 2) : |point.2| ≤ 7 * cap := by
  have pos := zero_lt_one.trans guard.one
  apply abs_le_of_sq_le_sq _ (by positivity)
  unfold guarded energy at bound
  rw [sub_zero] at bound
  have small : (eps * modifier radius point.1) ^ 2 < 1 ^ 2 := sq_lt_sq.mpr ((guard.offset _).trans_le (le_abs_self _))
  nlinarith [sq_nonneg (point.2 - 2 * (eps * modifier radius point.1)), guard.one,
    mul_nonneg guard.small.1.le (potential_nonneg control member root point.1)]

end Guard
end LongestPeriod.Competitor

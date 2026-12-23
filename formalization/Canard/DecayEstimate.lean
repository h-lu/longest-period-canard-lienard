module

public import Canard.ScalarBox

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace LongestPeriod

variable {path rate source : ℝ → ℝ} {start stop decay radius error : ℝ}

def envelope (decay radius error start time : ℝ) :=
  radius * Real.exp (-(decay * (time - start))) + error / decay

theorem envelope_diff (positive : 0 < decay) (radius error start time : ℝ) :
    HasDerivAt (envelope decay radius error start)
      (-decay * envelope decay radius error start time + error) time := by
  have step := (((hasDerivAt_id' time).sub_const start).const_mul decay).neg.exp
  apply ((step.const_mul radius).add_const (error / decay)).congr_deriv
  unfold envelope
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem linear_decay_upper (order : start ≤ stop) (positive : 0 < decay) (size : 0 ≤ radius)
    (nonneg : 0 ≤ error) (initial : path start ≤ radius)
    (smooth : ContinuousOn rate (Icc start stop))
    (eq : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time)
    (contract : ∀ time ∈ Icc start stop, rate time ≤ -decay)
    (small : ∀ time ∈ Icc start stop, source time ≤ error) :
    ∀ time ∈ Icc start stop, path time ≤ envelope decay radius error start time := by
  obtain ⟨bound, bounds⟩ := isCompact_Icc.bddAbove_image smooth.abs
  have boundNonneg : 0 ≤ bound := (abs_nonneg _).trans (bounds (mem_image_of_mem _ (left_mem_Icc.mpr order)))
  let flow := fun time value => rate time * value + source time
  refine scalar_comparison (flow := flow) (bound := ⟨bound, boundNonneg⟩) order eq
    (fun time _ => envelope_diff positive radius error start time) ?_ (fun _ _ => le_rfl) ?_ ?_
  · simp only [envelope, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact initial.trans (le_add_of_nonneg_right (div_nonneg nonneg positive.le))
  · intro time member
    have good : 0 ≤ envelope decay radius error start time := by unfold envelope; positivity
    exact add_le_add (mul_le_mul_of_nonneg_right (contract time member) good) (small time member)
  · intro time member
    simp only [flow, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (bounds (mem_image_of_mem _ member)) (abs_nonneg _)

theorem linear_decay (order : start ≤ stop) (positive : 0 < decay) (initial : |path start| ≤ radius)
    (smooth : ContinuousOn rate (Icc start stop))
    (eq : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time)
    (contract : ∀ time ∈ Icc start stop, rate time ≤ -decay)
    (small : ∀ time ∈ Icc start stop, |source time| ≤ error) :
    ∀ time ∈ Icc start stop, |path time| ≤ envelope decay radius error start time := by
  have size := (abs_nonneg _).trans initial
  have nonneg := (abs_nonneg _).trans (small start (left_mem_Icc.mpr order))
  have upper := linear_decay_upper order positive size nonneg ((le_abs_self _).trans initial)
    smooth eq contract (fun time member => (le_abs_self _).trans (small time member))
  have lower := linear_decay_upper (path := -path) (source := -source) order positive size nonneg
    ((neg_le_abs _).trans initial) smooth (fun time member => (eq time member).neg.congr_deriv
      (by simp only [Pi.neg_apply]; ring)) contract
    (fun time member => (neg_le_abs _).trans (small time member))
  exact fun time member => abs_le.mpr ⟨neg_le.mp (lower time member), upper time member⟩

theorem decay_linear (positive : 0 < decay) (factor : ℝ) :
    Tendsto (fun length => factor * length * Real.exp (-(decay * length))) atTop (𝓝 0) := by
  have step := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop positive)).const_mul (factor / decay)
  rw [mul_zero] at step
  refine step.congr (fun length => ?_)
  simp only [Function.comp_apply, id_eq, pow_one]
  field_simp

end LongestPeriod

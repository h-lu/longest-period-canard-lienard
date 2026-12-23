module

public import Canard.MovingIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def graphBox (cap : ℝ) := Icc (-cap) 0 ×ˢ Icc (-wall cap) (wall cap)

def StripWeight (cap : ℝ) (func : ℝ → ℝ → ℝ) : Prop :=
  ∀ point ∈ graphBox cap, ContDiffAt ℝ ∞ (fun pair : Plane => func pair.1 pair.2) point

variable {fast slow path : ℝ → ℝ} {func : ℝ → ℝ → ℝ} {fold height lower upper delta bias cap base level : ℝ}

theorem Crossing.in_graphBox (arc : Crossing fast slow fold delta bias cap base path)
    (mem : level ∈ Icc (-cap) 0) : (level, path level) ∈ graphBox cap := by
  have inside := depth_mem_of_level mem
  have short := (arc.above _ inside).trans (wall_mono inside.2)
  rw [neg_neg] at short
  exact ⟨mem, abs_le.mp short⟩

theorem StripWeight.partial_reg (reg : StripWeight cap func) : StripWeight cap (fun level => deriv (func level)) :=
  fun _ mem => partial_smooth (func := func) (reg _ mem)

theorem StripWeight.along (reg : StripWeight cap func) (arc : Crossing fast slow fold delta bias cap base path) :
    ContinuousOn (fun level => func level (path level)) (Icc (-cap) 0) := by
  intro level mem
  exact ((reg _ (arc.in_graphBox mem)).continuousAt.comp (f := fun level => (level, path level))
    (continuousAt_id.prodMk (arc.equation _ mem).continuousAt)).continuousWithinAt

theorem StripWeight.bound (reg : StripWeight cap func) : ∃ large ≥ 0, ∀ point ∈ graphBox cap,
    ‖func point.1 point.2‖ ≤ large := by
  have cont : ContinuousOn (fun pair : Plane => func pair.1 pair.2) (graphBox cap) :=
    fun _ mem => (reg _ mem).continuousAt.continuousWithinAt
  obtain ⟨large, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cont
  exact ⟨|large|, abs_nonneg _, fun _ mem => (bound _ mem).trans (le_abs_self _)⟩

theorem FoldBox.slope_weight (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) : StripWeight cap (slope fast slow fold (inner delta bias)) := by
  intro point mem
  have good := (box.drift _ (abs_le.mpr mem.2)).1
  have first := shape.phi_smooth
  have second := control.smooth
  refine ContDiffAt.fun_div ?_ ?_ (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) good))
  · unfold numerator; fun_prop
  · unfold speed; fun_prop

theorem FoldBox.price_weight (box : FoldBox fast slow fold delta bias cap) (control : H2 slow fold lower upper) :
    StripWeight cap (fun _ coord => density slow bias (fold + delta * coord)) := by
  intro point mem
  have good := (box.drift _ (abs_le.mpr mem.2)).1
  have reg := control.smooth
  exact (show ContDiffAt ℝ ∞ (fun pair : Plane => bias - slow (fold + delta * pair.2)) point by fun_prop).fun_inv
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) good))

theorem Crossing.sensitivity_formula (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap) (mem : level ∈ Icc (-cap) 0) :
    sensitivity fast slow fold delta bias cap base level = base / (bias - slow fold) *
      Real.exp (∫ clock in (-base)..level, linearRate fast slow fold delta bias path clock) := by
  have diff := arc.shot_diff box shape control valid (depth_mem_of_level mem)
  rw [neg_neg] at diff
  rw [sensitivity, diff.deriv, neg_neg]
  simp [driftAt, arc.initial, speed, inner]

theorem FoldBox.sensitivity_bound (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) : ∃ bound, ∀ label ∈ Ioo 0 cap, ∀ level ∈ Icc (-cap) 0,
      ‖sensitivity fast slow fold delta bias cap label level‖ ≤ bound := by
  obtain ⟨large, nonneg, bound⟩ := (box.slope_weight shape control).partial_reg.bound
  refine ⟨cap / (bias - slow fold) * Real.exp (large * cap), ?_⟩
  intro label valid clock mem
  have arc := shot_spec shape control box (Ioo_subset_Icc_self valid)
  have start : -label ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos box arc.whereAt
  rw [arc.sensitivity_formula box shape control valid mem, Real.norm_eq_abs,
    abs_of_pos (mul_pos (div_pos valid.1 good) (Real.exp_pos _))]
  refine mul_le_mul (div_le_div_of_nonneg_right valid.2.le good.le) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (div_nonneg box.nonneg good.le)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := large) (fun _ here =>
    bound _ (arc.in_graphBox (uIcc_subset_Icc start mem (uIoc_subset_uIcc here))))).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [mem.1, start.2], by linarith [mem.2, start.1]⟩) nonneg

end LongestPeriod.Passage

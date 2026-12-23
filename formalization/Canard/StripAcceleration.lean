module

public import Canard.ResponsePrimitive
public import Canard.TransmissionLog

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def startRate (slow : ℝ → ℝ) (fold delta bias base : ℝ) :=
  1 / base + -(delta * base * deriv slow fold) / (bias - slow fold) ^ 2

def accumulatedBend (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  responseIntegral fast slow fold delta bias cap base (slopeBend fast slow fold delta bias path) (-base) level

def stripAcceleration (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  sensitivity fast slow fold delta bias cap base level *
    (startRate slow fold delta bias base - accumulatedBend fast slow fold delta bias cap base path level)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base level : ℝ}

theorem StripFamily.moving_to {value change : ℝ → ℝ → ℝ} (family : StripFamily cap value change)
    (valid : base ∈ Ioo 0 cap) (mem : level ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => ∫ time in (-label)..level, value label time)
      (value base (-base) + ∫ time in (-base)..level, change base time) base := by
  have stop := right_mem_Icc.mpr (mem.1.trans mem.2)
  have start (label : ℝ) (inside : label ∈ Ioo 0 cap) : -label ∈ Icc (-cap) 0 :=
    ⟨neg_le_neg inside.2.le, neg_nonpos.mpr inside.1.le⟩
  have diff := (family.moving valid).add (family.fixed valid stop mem)
  rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
    ((family.variation _ valid).mono (uIcc_subset_Icc (start _ valid) stop)).intervalIntegrable
    ((family.variation _ valid).mono (uIcc_subset_Icc stop mem)).intervalIntegrable] at diff
  apply diff.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label inside
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((family.regular _ inside).mono (uIcc_subset_Icc (start _ inside) stop)).intervalIntegrable
    ((family.regular _ inside).mono (uIcc_subset_Icc stop mem)).intervalIntegrable).symm

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
include arc box shape control valid

theorem rate_diff_to (mem : level ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => ∫ time in (-label)..level,
      linearRate fast slow fold delta bias (shot fast slow fold delta cap (label, bias)) time)
    (linearRate fast slow fold delta bias path (-base) - accumulatedBend fast slow fold delta bias cap base path level)
      base := by
  have left : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have reg := (box.slope_weight shape control).partial_reg
  apply ((reg.family box shape control).moving_to valid mem).congr_deriv
  rw [arc.response_eq box shape control valid _ left mem, arc.shot_eq box shape control valid left, sub_eq_add_neg]
  rfl

theorem sensitivity_diff (mem : level ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => sensitivity fast slow fold delta bias cap label level)
      (stripAcceleration fast slow fold delta bias cap base path level) base := by
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos box arc.whereAt
  have reg := arc.rate_diff_to box shape control valid mem
  have logDiff := (((hasDerivAt_id' base).log valid.1.ne').sub_const (Real.log (bias - slow fold))).add reg
  have identity : HasDerivAt (fun label => Real.log (sensitivity fast slow fold delta bias cap label level))
      (startRate slow fold delta bias base - accumulatedBend fast slow fold delta bias cap base path level) base := by
    apply (logDiff.congr_deriv (by rw [arc.initial_rate box shape control, startRate]; ring)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label inside
    have sol := shot_spec shape control box (Ioo_subset_Icc_self inside)
    rw [sol.sensitivity_formula box shape control inside mem, Real.log_mul (div_pos inside.1 good).ne'
      (Real.exp_pos _).ne', Real.log_div inside.1.ne' good.ne', Real.log_exp]
    rfl
  have positive (label : ℝ) (inside : label ∈ Ioo 0 cap) :
      0 < sensitivity fast slow fold delta bias cap label level := by
    rw [(shot_spec shape control box (Ioo_subset_Icc_self inside)).sensitivity_formula box shape control inside mem]
    exact mul_pos (div_pos inside.1 good) (Real.exp_pos _)
  have result := identity.exp
  rw [Real.exp_log (positive _ valid)] at result
  apply result.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label inside
  exact (Real.exp_log (positive label inside)).symm

theorem bend_regular : ContinuousOn (accumulatedBend fast slow fold delta bias cap base path) (Icc (-cap) 0) :=
  primitive_regular (((box.slope_weight shape control).partial_reg.partial_reg.along arc).fun_mul
    (arc.sensitivity_continuous box shape control valid)) ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩

theorem acceleration_regular : ContinuousOn (stripAcceleration fast slow fold delta bias cap base path)
    (Icc (-cap) 0) :=
  (arc.sensitivity_continuous box shape control valid).fun_mul
    (continuousOn_const.sub (arc.bend_regular box shape control valid))

end Crossing
end LongestPeriod.Passage

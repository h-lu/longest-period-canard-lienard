module

public import Canard.StripWeight

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {func : ℝ → ℝ → ℝ} {fold height lower upper delta bias cap base first last : ℝ}

theorem StripWeight.family (reg : StripWeight cap func) (box : FoldBox fast slow fold delta bias cap)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    StripFamily cap (fun label level => func level (shot fast slow fold delta cap (label, bias) level))
      (fun label level => -(deriv (func level) (shot fast slow fold delta cap (label, bias) level) *
        sensitivity fast slow fold delta bias cap label level)) := by
  have sol (label : ℝ) (valid : label ∈ Ioo 0 cap) := shot_spec shape control box (Ioo_subset_Icc_self valid)
  refine ⟨fun _ valid => reg.along (sol _ valid), ?_, ?_, ?_⟩
  · intro label valid
    exact ((reg.partial_reg.along (sol label valid)).fun_mul
      ((sol label valid).sensitivity_continuous box shape control valid)).neg
  · intro label valid level mem
    have arc := sol label valid
    have diff := arc.shot_diff box shape control valid (depth_mem_of_level mem)
    rw [neg_neg] at diff
    let coord := shot fast slow fold delta cap (label, bias) level
    have smooth : ContDiffAt ℝ ∞ (func level) coord := (reg _ (arc.in_graphBox mem)).comp coord
      (f := fun input => (level, input)) (by fun_prop)
    have chain := (smooth.differentiableAt (by simp)).hasDerivAt.comp label diff.differentiableAt.hasDerivAt
    exact chain.congr_deriv (by simp [sensitivity, coord])
  · obtain ⟨size, nonneg, bound⟩ := reg.partial_reg.bound
    obtain ⟨large, short⟩ := box.sensitivity_bound shape control
    refine ⟨size * large, fun label valid level mem => ?_⟩
    rw [norm_neg, norm_mul]
    exact mul_le_mul (bound _ ((sol label valid).in_graphBox mem)) (short _ valid _ mem) (norm_nonneg _) nonneg

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
include arc box shape control valid

theorem shot_eq : EqOn (shot fast slow fold delta cap (base, bias)) path (Icc (-cap) 0) :=
  (shot_spec shape control box arc.whereAt).unique shape control box valid arc.equation arc.initial

theorem response_eq (func : ℝ → ℝ → ℝ) (left : first ∈ Icc (-cap) 0) (right : last ∈ Icc (-cap) 0) :
    (∫ level in first..last, -(deriv (func level) (shot fast slow fold delta cap (base, bias) level) *
      sensitivity fast slow fold delta bias cap base level)) =
    -responseIntegral fast slow fold delta bias cap base (fun level => deriv (func level) (path level)) first last := by
  rw [intervalIntegral.integral_neg, responseIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro level mem
  dsimp only
  rw [arc.shot_eq box shape control valid (uIcc_subset_Icc left right mem)]

theorem integral_diff (reg : StripWeight cap func) (left : first ∈ Icc (-cap) 0) (right : last ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => ∫ level in first..last, func level (shot fast slow fold delta cap (label, bias) level))
      (-responseIntegral fast slow fold delta bias cap base (fun level => deriv (func level) (path level)) first last)
      base :=
  ((reg.family box shape control).fixed valid left right).congr_deriv
    (arc.response_eq box shape control valid func left right)

theorem rate_diff : HasDerivAt (fun label => ∫ level in (-label)..0,
      linearRate fast slow fold delta bias (shot fast slow fold delta cap (label, bias)) level)
    (linearRate fast slow fold delta bias path (-base) - responseIntegral fast slow fold delta bias cap base
      (slopeBend fast slow fold delta bias path) (-base) 0) base := by
  have left : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have right : (0 : ℝ) ∈ Icc (-cap) 0 := right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg)
  have reg := (box.slope_weight shape control).partial_reg
  apply ((reg.family box shape control).moving valid).congr_deriv
  rw [arc.response_eq box shape control valid _ left right, arc.shot_eq box shape control valid left,
    sub_eq_add_neg]
  rfl

theorem cost_diff : HasDerivAt (fun label => cost slow (fun _ => 1) fold delta bias
      (shot fast slow fold delta cap (label, bias)) (-cap) 0)
    (-(delta ^ 3) * responseIntegral fast slow fold delta bias cap base
      (densityRate slow fold delta bias path) (-cap) 0) base := by
  have order := neg_nonpos.mpr box.nonneg
  have diff := arc.integral_diff box shape control valid (box.price_weight control)
    (left_mem_Icc.mpr order) (right_mem_Icc.mpr order)
  simp only [cost, integrand, weighted, one_mul]
  apply (diff.const_mul (delta ^ 2)).congr_deriv
  simp only [responseIntegral, scale_chain, densityRate, mul_assoc, intervalIntegral.integral_const_mul]
  ring

end Crossing
end LongestPeriod.Passage

module

public import Canard.ChordTransport

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage
open Inward

def crossingFlux (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  (bias - slow (lateral fold delta path level)) * sensitivity fast slow fold delta bias cap base level

def crossingDrop (fast : ℝ → ℝ) (fold height delta : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  height - fast (lateral fold delta path level)

def instantDrop (delta level : ℝ) := -(delta ^ 2) * level

variable {fast slow path rate : ℝ → ℝ} {fold height lower upper delta bias base cap level : ℝ}

theorem mirrored_kernel (reg : ContinuousOn rate (Icc 0 cap)) (start : base ∈ Icc 0 cap)
    (mem : level ∈ Ioo (-cap) 0) : HasDerivAt (fun time => base * kernel rate base (-time))
      (rate (-level) * (base * kernel rate base (-level))) level := by
  have inside : -level ∈ Ioo 0 cap := ⟨neg_pos.mpr mem.2, neg_lt.mp mem.1⟩
  have diff := intervalIntegral.integral_hasDerivAt_right
    (reg.mono (uIcc_subset_Icc start (Ioo_subset_Icc_self inside))).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (reg.mono Ioo_subset_Icc_self) _ inside)
    (reg.continuousAt (Icc_mem_nhds inside.1 inside.2))
  apply (((diff.comp level (hasDerivAt_id' level).neg).neg.exp).const_mul base).congr_deriv
  simp only [Pi.neg_apply, Function.comp_apply, kernel]
  ring

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
include arc box shape control valid

theorem flux_eq (mem : level ∈ Icc (-cap) 0) : crossingFlux fast slow fold delta bias cap base path level =
    base * kernel (responseRate fast slow fold delta bias path) base (-level) := by
  have eq := arc.sensitivity_eq box shape control valid (depth_mem_of_level mem)
  rw [neg_neg, pulse, driftAt, neg_neg] at eq
  have pos := arc.regular box mem
  rw [crossingFlux, eq, ← mul_assoc, show bias - slow (lateral fold delta path level) =
    speed slow fold (inner delta bias) (path level) from rfl, mul_div_cancel₀ _ pos.ne']

theorem flux_diff (mem : level ∈ Ioo (-cap) 0) :
    HasDerivAt (crossingFlux fast slow fold delta bias cap base path)
      (responseRate fast slow fold delta bias path (-level) * crossingFlux fast slow fold delta bias cap base path level)
      level := by
  rw [arc.flux_eq box shape control valid (Ioo_subset_Icc_self mem)]
  apply (mirrored_kernel (arc.response_continuous box shape control) arc.whereAt mem).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds mem.1 mem.2] with arg here
  exact arc.flux_eq box shape control valid here

omit control valid in
theorem flux_rate (mem : level ∈ Icc (-cap) 0) :
    delta * (responseRate fast slow fold delta bias path (-level) * crossingFlux fast slow fold delta bias cap base path level) =
      -deriv fast (lateral fold delta path level) * sensitivity fast slow fold delta bias cap base level := by
  have reg := arc.regular box mem
  have chord := chord_mul (deriv fast) fold (lateral fold delta path level)
  rw [(shape.stationary fold).mpr (Or.inl rfl), sub_zero] at chord
  rw [← chord]
  simp only [responseRate, driftAt, neg_neg, crossingFlux, lateral, add_sub_cancel_left, bend, speed, inner] at reg ⊢
  field_simp

omit box shape control valid in
theorem position_diff (mem : level ∈ Icc (-cap) 0) : HasDerivAt (lateral fold delta path)
    (delta * slope fast slow fold (inner delta bias) level (path level)) level :=
  ((arc.equation _ mem).const_mul delta).const_add fold

omit control valid in
theorem flux_motion (mem : level ∈ Icc (-cap) 0) :
    delta * crossingFlux fast slow fold delta bias cap base path level *
      (delta * slope fast slow fold (inner delta bias) level (path level)) =
      (crossingDrop fast fold height delta path level - instantDrop delta level) *
        sensitivity fast slow fold delta bias cap base level := by
  have reg := arc.regular box mem
  simp only [crossingFlux, crossingDrop, instantDrop, lateral, shape.fold_expand, slope, numerator, speed, inner] at reg ⊢
  field_simp
  ring

theorem flux_transport {func : ℝ → ℝ} (smooth : ContDiff ℝ ∞ func) (mem : level ∈ Ioo (-cap) 0) :
    HasDerivAt (fun time => delta * crossingFlux fast slow fold delta bias cap base path time *
      dslope func (instantDrop delta time) (crossingDrop fast fold height delta path time))
      (-deriv fast (lateral fold delta path level) * sensitivity fast slow fold delta bias cap base level *
        deriv func (crossingDrop fast fold height delta path level) -
        delta ^ 3 * crossingFlux fast slow fold delta bias cap base path level *
          chordFirst func (instantDrop delta level) (crossingDrop fast fold height delta path level)) level := by
  have here := Ioo_subset_Icc_self mem
  have low : HasDerivAt (instantDrop delta) (-(delta ^ 2)) level := by
    exact ((hasDerivAt_id' level).const_mul (-(delta ^ 2))).congr_deriv (mul_one _)
  have top := (((shape.diff _).hasDerivAt.comp level (arc.position_diff here)).const_sub height)
  refine chord_transport smooth low top (arc.flux_diff box shape control valid mem) (arc.flux_rate box shape here) ?_
  have motion := arc.flux_motion box shape here
  change _ * -(deriv fast (lateral fold delta path level) * _) =
    (crossingDrop fast fold height delta path level - instantDrop delta level) * _
  linear_combination -deriv fast (lateral fold delta path level) * motion

end Crossing
end LongestPeriod.Passage

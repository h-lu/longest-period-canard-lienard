module

public import Canard.OutwardError

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal ContDiff
namespace LongestPeriod.Passage

def driftRegion (slow : ℝ → ℝ) (fold : ℝ) :=
  (Icc (-1) 1 ×ˢ Icc (2 * fold) 0) ∩ {point : Plane | 1/2 ≤ point.1 - slow point.2}

def fixedParam (center edge : Plane) : Plane := (edge.1, center.2)

def positionAt (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (data : Plane) :=
  lateral fold delta (shot fast slow fold delta cap data)

def fieldAt (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (data : Plane) :=
  onPath slow fold delta data.2 (shot fast slow fold delta cap data)

structure FoldSide (fast slow : ℝ → ℝ) (fold eta delta cap : ℝ) (center edge : Plane) (radius step : ℝ) : Prop where
  central : StripData fast slow fold eta delta center.2 cap
  shifted : StripData fast slow fold eta delta edge.2 cap
  valid : center.1 ∈ Ioo 0 cap
  current : edge.1 ∈ Ioo 0 cap
  short : |edge.1 - center.1| ≤ radius
  tiny : |edge.2 - center.2| ≤ step
  order : step ≤ radius
  close : ∀ time ∈ Icc (-cap) 0,
    dist (positionAt fast slow fold delta cap edge time) (positionAt fast slow fold delta cap center time) ≤ radius ∧
    dist (positionAt fast slow fold delta cap (fixedParam center edge) time)
      (positionAt fast slow fold delta cap center time) ≤ radius ∧
    dist (positionAt fast slow fold delta cap edge time)
      (positionAt fast slow fold delta cap (fixedParam center edge) time) ≤ step

variable {fast slow : ℝ → ℝ} {fold height lower upper eta delta cap radius step time : ℝ}
  {center edge : Plane} {lip : ℝ≥0}

theorem drift_gauge (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ width size, PotentialGauge fast slow fold (driftRegion slow fold) width size := by
  apply potential_gauge shape.smooth control.smooth
  · exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
      (continuous_fst.sub (control.smooth.continuous.comp continuous_snd)))
  · exact fun _ mem => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) mem.2).ne'

theorem StripData.position_inside (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (strip : StripData fast slow fold eta delta center.2 cap) (valid : center.1 ∈ Ioo 0 cap)
    (here : time ∈ Icc (-cap) 0) :
    (center.2, positionAt fast slow fold delta cap center time) ∈ driftRegion slow fold := by
  have arc := shot_spec shape control strip.box (Ioo_subset_Icc_self valid)
  have mem := strip.sample_mem arc height here
  exact ⟨⟨strip.bounded, mem.1.2⟩, mem.2⟩

theorem StripData.field_diff (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (strip : StripData fast slow fold eta delta center.2 cap) (valid : center.1 ∈ Ioo 0 cap)
    (here : time ∈ Icc (-cap) 0) : HasDerivAt (fieldAt fast slow fold delta cap center)
      ((height + delta ^ 2 * time - fast (positionAt fast slow fold delta cap center time)) / delta) time :=
  strip.potential_rate (shot_spec shape control strip.box (Ioo_subset_Icc_self valid)) shape control here

namespace FoldSide
variable (side : FoldSide fast slow fold eta delta cap center edge radius step)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include side shape control

theorem centered_rate (here : time ∈ Icc (-cap) 0) :
    HasDerivAt (fun level => fieldAt fast slow fold delta cap edge level -
      fieldAt fast slow fold delta cap (fixedParam center edge) level)
    ((fast (positionAt fast slow fold delta cap (fixedParam center edge) time) -
      fast (positionAt fast slow fold delta cap edge time)) / delta) time := by
  apply ((side.shifted.field_diff shape control side.current here).fun_sub
    (side.central.field_diff (center := fixedParam center edge) shape control side.current here)).congr_deriv
  ring

theorem contact (bound : LipschitzOnWith lip fast (Icc (2 * fold) 0)) :
    |fieldAt fast slow fold delta cap edge (-center.1) -
      fieldAt fast slow fold delta cap (fixedParam center edge) (-center.1)| ≤
    lip * step / delta * radius := by
  let gap := fun level => fieldAt fast slow fold delta cap edge level -
    fieldAt fast slow fold delta cap (fixedParam center edge) level
  have first : -edge.1 ∈ Icc (-cap) 0 := ⟨neg_le_neg side.current.2.le, neg_nonpos.mpr side.current.1.le⟩
  have last : -center.1 ∈ Icc (-cap) 0 := ⟨neg_le_neg side.valid.2.le, neg_nonpos.mpr side.valid.1.le⟩
  have actual : shot fast slow fold delta cap edge (-edge.1) = 0 :=
    (shot_spec shape control side.shifted.box (Ioo_subset_Icc_self side.current)).initial
  have fixed : shot fast slow fold delta cap (fixedParam center edge) (-edge.1) = 0 :=
    (shot_spec shape control side.central.box (Ioo_subset_Icc_self side.current)).initial
  have shared : gap (-edge.1) = 0 := by simp [gap, fieldAt, onPath, lateral, potential, actual, fixed]
  have pos := side.central.pos
  have small := (abs_nonneg _).trans side.tiny
  have derivative (level : ℝ) (here : level ∈ Icc (-cap) 0) :
      ‖(fast (positionAt fast slow fold delta cap (fixedParam center edge) level) -
        fast (positionAt fast slow fold delta cap edge level)) / delta‖ ≤ lip * step / delta := by
    have one := (side.shifted.position_inside shape control side.current here).1.2
    have two := (side.central.position_inside (center := fixedParam center edge) shape control side.current here).1.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, abs_sub_comm, ← Real.dist_eq]
    exact div_le_div_of_nonneg_right ((bound.dist_le_mul _ one _ two).trans
      (mul_le_mul_of_nonneg_left (side.close level here).2.2 lip.coe_nonneg)) pos.le
  have change := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le (f := gap)
    (fun _ mem => (side.centered_rate shape control mem).hasDerivWithinAt) derivative first last
  rw [shared, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, neg_sub_neg] at change
  exact change.trans (mul_le_mul_of_nonneg_left side.short (by positivity))

end FoldSide
end LongestPeriod.Passage

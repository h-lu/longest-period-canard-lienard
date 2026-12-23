module

public import Canard.ExitDefect

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def tailDamping (slow : ℝ → ℝ) (fold delta bias coord target : ℝ) :=
  (speed slow fold (inner delta bias) coord * (target + coord ^ 2 / 2))⁻¹

def heightOffset (fast slow : ℝ → ℝ) (fold delta level coord target : ℝ) :=
  level - target - foldCorrection fast slow fold * delta * Real.log coord

def heightRate (fast slow : ℝ → ℝ) (fold delta bias level coord target : ℝ) :=
  let velocity := slope fast slow fold (inner delta bias) level coord
  1 - (target + coord ^ 2 / 2)⁻¹ * velocity - foldCorrection fast slow fold * delta * (velocity / coord)

def timeRate (fast slow weight : ℝ → ℝ) (fold delta bias level coord : ℝ) :=
  weighted slow weight bias (fold + delta * coord) - weight fold -
    2 * deriv (weighted slow weight 0) fold * delta * (slope fast slow fold (inner delta bias) level coord / coord)

structure ExitPoint (slow : ℝ → ℝ) (fold radius delta bias limit level coord : ℝ) : Prop where
  pos : 0 < delta
  small : |bias| ≤ delta
  inside : |delta * coord| ≤ radius
  high : 1 ≤ coord
  short : level ∈ Icc 0 limit
  drift : 1 / 2 ≤ speed slow fold (inner delta bias) coord

variable {fast slow weight : ℝ → ℝ} {fold radius delta bias limit level coord target : ℝ}

namespace ExitPoint
variable (point : ExitPoint slow fold radius delta bias limit level coord)
include point

theorem coord_pos : 0 < coord := zero_lt_one.trans_le point.high

theorem safe : 0 < speed slow fold (inner delta bias) coord := (by norm_num : (0 : ℝ) < 1/2).trans_le point.drift

theorem elapsed_div : |level / coord| ≤ limit := by
  rw [abs_of_nonneg (div_nonneg point.short.1 point.coord_pos.le)]
  exact (div_le_self point.short.1 point.high).trans point.short.2

theorem large_den (good : 0 ≤ target) : 0 < target + coord ^ 2 / 2 := by
  have := point.coord_pos
  positivity

theorem damping_pos (good : 0 ≤ target) : 0 < tailDamping slow fold delta bias coord target :=
  inv_pos.mpr (mul_pos point.safe (point.large_den good))

theorem height_identity (fast : ℝ → ℝ) (good : 0 ≤ target) :
    heightRate fast slow fold delta bias level coord target +
      tailDamping slow fold delta bias coord target * heightOffset fast slow fold delta level coord target =
    (bias + heightDefect fast slow fold (delta * coord) - foldCorrection fast slow fold * delta * (level / coord) -
      ((1 - 2 * phi fast fold (delta * coord)) * target + foldCorrection fast slow fold * delta * Real.log coord) /
      (target + coord ^ 2 / 2)) / speed slow fold (inner delta bias) coord := by
  have den : 0 < bias - slow (fold + delta * coord) := point.safe
  have large := point.large_den good
  have pos := point.coord_pos
  simp only [heightRate, heightOffset, tailDamping, heightDefect, slope, numerator, speed, inner, zero_add, one_mul]
  rw [show bias + (-slow (fold + delta * coord) - 2 * phi fast fold (delta * coord) -
    foldCorrection fast slow fold * (delta * coord) * phi fast fold (delta * coord)) =
      bias - slow (fold + delta * coord) - 2 * phi fast fold (delta * coord) -
        foldCorrection fast slow fold * (delta * coord) * phi fast fold (delta * coord) by ring]
  generalize bias - slow (fold + delta * coord) = drift at den ⊢
  generalize eq : target + coord ^ 2 / 2 = standard at large ⊢
  field_simp
  rw [← eq]
  ring

theorem time_identity (fast weight : ℝ → ℝ) :
    timeRate fast slow weight fold delta bias level coord =
      (weightDefect fast slow weight fold (delta * coord) - weight fold * bias -
        2 * deriv (weighted slow weight 0) fold * delta * (level / coord)) /
        speed slow fold (inner delta bias) coord := by
  have den : 0 < bias - slow (fold + delta * coord) := point.safe
  have := point.coord_pos
  simp only [timeRate, weightDefect, weightRise, weighted, density, slope, numerator, speed, inner, zero_add, one_mul]
  field_simp
  ring

theorem height_tail {factor curve cost : ℝ} (nonneg : 0 ≤ cost) (valid : target ∈ Icc 0 limit)
    (approx : |1 - 2 * curve| ≤ cost * |delta * coord|) :
    |((1 - 2 * curve) * target + factor * delta * Real.log coord) / (target + coord ^ 2 / 2)| ≤
      2 * (cost * limit + |factor|) * delta := by
  have size := point.coord_pos
  have width := point.pos
  have short := valid.1.trans valid.2
  rw [abs_div, abs_of_pos (point.large_den valid.1), div_le_iff₀ (point.large_den valid.1)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (factor * _), abs_mul factor, abs_of_pos width, abs_of_nonneg valid.1,
    abs_of_nonneg (Real.log_nonneg point.high)]
  rw [abs_of_pos (mul_pos width size)] at approx
  apply (add_le_add (mul_le_mul approx valid.2 valid.1 (by positivity))
    (mul_le_mul_of_nonneg_left (Real.log_le_self size.le) (by positivity : 0 ≤ |factor| * delta))).trans
  rw [show cost * (delta * coord) * limit + |factor| * delta * coord = (cost * limit + |factor|) * delta * coord by ring,
    show 2 * (cost * limit + |factor|) * delta * (target + coord ^ 2 / 2) =
      (cost * limit + |factor|) * delta * (2 * target + coord ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [point.high, valid.1]) (by positivity)

end ExitPoint
end LongestPeriod.Passage

module

public import Canard.PhaseRate

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace LongestPeriod.Competitor

def phaseCharge (eps center offset speed limit mass cost : ℝ) : Prop :=
  eps * (limit * |center| * |offset| * |speed|) ≤
    eps * mass * radial eps offset speed + cost * |speed| * radial eps offset speed

def phaseRatio (limit mass : ℝ) := (limit / mass) ^ 2

variable {eps center offset speed limit mass cost width amount chord slope : ℝ}

theorem cross_small (positive : 0 < eps) (offset speed : ℝ) :
    √eps * |offset| * |speed| ≤ radial eps offset speed := by
  have le := sq_nonneg (√eps * |offset| - |speed|)
  rw [sub_sq, mul_pow, sq_sqrt positive.le, sq_abs, sq_abs] at le
  unfold radial
  nlinarith only [le, sq_nonneg speed, mul_nonneg positive.le (sq_nonneg offset)]

theorem charge_small (positive : 0 < eps) (nonneg : 0 < mass) (large : 0 ≤ cost) (regular : speed ≠ 0)
    (small : phaseRatio limit mass * center ^ 2 ≤ eps) : phaseCharge eps center offset speed limit mass cost := by
  have upper : limit * |center| ≤ mass * √eps := by
    have width : limit / mass * |center| ≤ √eps := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rwa [mul_pow, sq_abs, sq_sqrt positive.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ nonneg] at width
    rwa [mul_comm mass]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg large (abs_nonneg _)) (radial_pos positive regular _).le)
  rw [mul_assoc eps mass]
  apply mul_le_mul_of_nonneg_left _ positive.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper (abs_nonneg _)) (abs_nonneg _)).trans
    ((show mass * √eps * |offset| * |speed| = mass * (√eps * |offset| * |speed|) by ring).trans_le
      (mul_le_mul_of_nonneg_left (cross_small positive _ _) nonneg.le))

theorem charge_outer (positive : 0 < eps) (nonneg : 0 < mass) (large : 0 < limit) (regular : speed ≠ 0)
    (wide : 0 < width) (price : limit / width ≤ cost) (outside : width * |center| ≤ |offset|) :
    phaseCharge eps center offset speed limit mass cost := by
  have cap := (div_le_iff₀ wide).mp price
  have pos := (div_pos large wide).trans_le price
  have bound : limit * |center| * |offset| ≤ cost * offset ^ 2 := by
    calc
      _ ≤ cost * width * |center| * |offset| := by gcongr
      _ = cost * (width * |center|) * |offset| := by ring
      _ ≤ cost * |offset| * |offset| := by gcongr
      _ = _ := by rw [mul_assoc, abs_mul_abs_self]; ring
  apply le_add_of_nonneg_of_le (mul_nonneg (mul_pos positive nonneg).le (radial_pos positive regular _).le)
  calc
    _ ≤ eps * (cost * offset ^ 2 * |speed|) := by gcongr
    _ = cost * |speed| * (eps * offset ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem charge_inner (positive : 0 < eps) (nonneg : 0 < mass) (large : 0 < limit) (regular : speed ≠ 0)
    (pos : 0 < amount) (price : phaseRatio limit mass * limit / amount ^ 2 ≤ cost)
    (scale : eps ≤ phaseRatio limit mass * center ^ 2) (near : |offset| ≤ |center|)
    (fast : amount * center ^ 2 ≤ |speed|) : phaseCharge eps center offset speed limit mass cost := by
  have ratio : 0 < phaseRatio limit mass := by unfold phaseRatio; positivity
  have cap := (div_le_iff₀ (by positivity : 0 < amount ^ 2)).mp price
  have big := (div_pos (mul_pos ratio large) (pow_pos pos 2)).trans_le price
  have sq := (sq_le_sq₀ (by positivity) (abs_nonneg speed)).mpr fast
  rw [sq_abs] at sq
  apply le_add_of_nonneg_of_le (mul_nonneg (mul_pos positive nonneg).le (radial_pos positive regular _).le)
  calc
    _ ≤ phaseRatio limit mass * center ^ 2 * (limit * |center| * |center| * |speed|) := by gcongr
    _ = phaseRatio limit mass * limit * (center ^ 2) ^ 2 * |speed| := by
      rw [mul_assoc limit, abs_mul_abs_self]; ring
    _ ≤ cost * amount ^ 2 * (center ^ 2) ^ 2 * |speed| := by gcongr
    _ = cost * |speed| * (amount * center ^ 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq.trans (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem angular_payment (positive : 0 < eps) (large : 0 < limit) (regular : speed ≠ 0)
    (one : 2 * mass ≤ 1) (restores : 2 * mass ≤ chord)
    (derivative : |slope| ≤ limit * (|offset| + |center|))
    (charge : phaseCharge eps center offset speed limit mass cost) :
    eps * mass ≤ eps * torque eps chord slope offset speed / radial eps offset speed + (limit + cost) * |speed| := by
  have positivePart : 2 * mass * radial eps offset speed ≤ speed ^ 2 + eps * chord * offset ^ 2 := by
    unfold radial
    nlinarith only [mul_le_mul_of_nonneg_right one (sq_nonneg speed),
      mul_le_mul_of_nonneg_right restores (mul_nonneg positive.le (sq_nonneg offset))]
  have cross : -(slope * offset * speed) ≤ limit * (|offset| + |center|) * |offset| * |speed| := by
    apply (neg_le_abs _).trans
    rw [abs_mul, abs_mul]
    gcongr
  have radialPart : eps * (limit * |offset| * |offset| * |speed|) ≤ limit * |speed| * radial eps offset speed := by
    rw [mul_assoc limit, abs_mul_abs_self]
    unfold radial
    nlinarith only [mul_nonneg (mul_nonneg large.le (abs_nonneg speed)) (sq_nonneg speed)]
  rw [← sub_le_iff_le_add, le_div_iff₀ (radial_pos positive regular _)]
  unfold torque
  unfold phaseCharge at charge
  linarith only [charge, radialPart, mul_le_mul_of_nonneg_left positivePart positive.le,
    mul_le_mul_of_nonneg_left cross positive.le]

end LongestPeriod.Competitor

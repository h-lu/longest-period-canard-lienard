module

public import Canard.OutletBias

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet

def motionBudget (size cut : ℝ) := 2 * (cap size cut + 2 * cut)

def timeBudget (size cut price : ℝ) := 4 * (price * motionBudget size cut + 1) * (2 * cut ^ 2)

variable {fast slow path : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level : ℝ}
  {graph clock : Plane → ℝ}

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (move : Motion fast slow start (fold + cut) delta bias exit 0 1 path graph clock)
include arc shape control move

theorem bias_force : Forced (damping fast slow bias path) path (fold + cut) start delta exit
    (force slow (fold + cut) bias 1 path graph) := by
  refine ⟨by simpa using arc.force_end move, ?_⟩
  intro point mem
  simpa only [one_mul] using arc.force_diff shape control move mem

theorem bias_motion (mem : level ∈ Icc start exit) : |horizontal graph 0 level| ≤ motionBudget size cut := by
  obtain ⟨sign, unit, chosen⟩ := Central.choose_sign (force slow (fold + cut) bias 1 path graph level)
  have estimate := arc.forced_bound (arc.bias_force shape control move) unit mem
  rw [chosen, force, one_mul] at estimate
  have bound := abs_le.mp estimate
  have speed := arc.drift mem
  have pos := arc.cut_pos
  have small := abs_le.mp (arc.range mem)
  have limit : |(bias - slow (path level)) * horizontal graph 0 level| ≤ cap size cut + 2 * cut :=
    abs_le.mpr ⟨by linarith [bound.2, small.1], by linarith [bound.1, small.2]⟩
  rw [abs_mul, abs_of_pos (arc.speed mem)] at limit
  unfold motionBudget
  linarith only [limit, mul_le_mul_of_nonneg_right speed.1 (abs_nonneg (horizontal graph 0 level))]

theorem bias_cost : |deriv (fun param => -clock (param, start)) 0| ≤ timeBudget size cut price := by
  have pos := arc.cut_pos
  have large := arc.bounds.positive
  have broad : 0 < motionBudget size cut := by unfold motionBudget; linarith [cap_large arc.wide pos]
  rw [(arc.cost_diff shape control move).deriv, zero_mul, zero_add, ← Real.norm_eq_abs]
  have len : |exit - start| ≤ 2 * cut ^ 2 := by
    rw [abs_of_pos (sub_pos.mpr arc.order)]
    have small := pow_le_pow_left₀ (mul_nonneg (by linarith [arc.wide] : 0 ≤ size) arc.positive.le) arc.small 2
    linarith only [arc.low, arc.short, small]
  unfold timeBudget
  apply le_trans _ (mul_le_mul_of_nonneg_left len (by positivity))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro point here
  have mem := uIoc_subset_uIcc here
  rw [uIcc_of_le arc.order.le] at mem
  have reg := arc.bounds.slope _ ((arc.range mem).trans arc.narrow)
  have bound : |deriv slow (path point) * horizontal graph 0 point - 1| ≤ price * motionBudget size cut + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add_left (mul_le_mul reg (arc.bias_motion shape control move mem) (abs_nonneg _) large.le) _
  rw [Real.norm_eq_abs, priceRate, abs_div, abs_of_pos (pow_pos (arc.speed mem) 2), div_le_iff₀ (pow_pos (arc.speed mem) 2)]
  have square := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (arc.drift mem).1 2
  linarith only [bound, mul_le_mul_of_nonneg_left square (show 0 ≤ price * motionBudget size cut + 1 by positivity)]

end Controlled
end LongestPeriod.Outlet

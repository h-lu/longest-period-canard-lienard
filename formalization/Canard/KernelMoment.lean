module

public import Canard.Gaussian

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Inward

variable {path rate source : ℝ → ℝ} {stop time decay loss scale : ℝ}

def momentCost (decay loss : ℝ) := Real.exp loss * (1 + 4 / decay) ^ 2 * (decay / 2)⁻¹

theorem moment_cost_nonneg (positive : 0 < decay) (loss : ℝ) : 0 ≤ momentCost decay loss := by
  unfold momentCost
  positivity

theorem absorb_square (positive : 0 < decay) (nonneg : 0 ≤ time) :
    (1 + time) ^ 2 ≤ (1 + 4 / decay) ^ 2 * Real.exp (decay / 2 * time) := by
  have pos : 0 ≤ decay / 4 * time := by positivity
  have term : time ≤ 4 / decay * Real.exp (decay / 4 * time) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ positive]
    linarith only [Real.add_one_le_exp (decay / 4 * time)]
  have bound : 1 + time ≤ (1 + 4 / decay) * Real.exp (decay / 4 * time) := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_exp_iff.mpr pos) term
  have sq := pow_le_pow_left₀ (by positivity) bound 2
  rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (decay / 4 * time) = decay / 2 * time by ring] at sq

theorem moment_major (positive : 0 < decay) (nonneg : 0 ≤ time) (small : 0 ≤ scale)
    (decays : kernel rate 0 time ≤ Real.exp (loss - decay * time)) (bounded : -source time ≤ scale * (1 + time) ^ 2) :
    -(kernel rate 0 time * source time) ≤
      scale * (Real.exp loss * (1 + 4 / decay) ^ 2) * Real.exp (-(decay / 2 * (time - 0))) := by
  rw [← mul_neg, sub_zero]
  apply (mul_le_mul_of_nonneg_left bounded (kernel_pos _ _ _).le).trans
  apply (mul_le_mul decays (mul_le_mul_of_nonneg_left (absorb_square positive nonneg) small)
    (by positivity) (Real.exp_pos _).le).trans_eq
  rw [show loss - decay * time = loss + -(decay / 2 * time) + -(decay / 2 * time) by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg]
  field_simp

theorem recover_moment (nonneg : 0 ≤ stop) (positive : 0 < decay) (small : 0 ≤ scale)
    (regular : ContinuousOn rate (Icc 0 stop)) (forcing : ContinuousOn source (Icc 0 stop))
    (ode : ∀ time ∈ Icc 0 stop, HasDerivAt path (rate time * path time + source time) time)
    (decays : ∀ time ∈ Icc 0 stop, kernel rate 0 time ≤ Real.exp (loss - decay * time))
    (bounded : ∀ time ∈ Icc 0 stop, -source time ≤ scale * (1 + time) ^ 2) :
    path 0 ≤ kernel rate 0 stop * path stop + scale * momentCost decay loss := by
  have cont : ContinuousOn (fun time => -(kernel rate 0 time * source time)) (Icc 0 stop) :=
    ((kernel_continuous nonneg regular).mul forcing).neg
  have smooth : Continuous (fun time => Real.exp (-(decay / 2 * (time - 0)))) := by fun_prop
  let factor := scale * (Real.exp loss * (1 + 4 / decay) ^ 2)
  have pos : 0 ≤ factor := by unfold factor; positivity
  rw [recover nonneg regular forcing ode, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  apply add_le_add_right
  apply (intervalIntegral.integral_mono_on nonneg (cont.intervalIntegrable_of_Icc nonneg)
    ((smooth.intervalIntegrable 0 stop).const_mul factor)
    (fun _ mem => moment_major positive mem.1 small (decays _ mem) (bounded _ mem))).trans
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (exponential_integral (half_pos positive) 0 stop) pos).trans_eq (mul_assoc ..)

end LongestPeriod.Inward

module

public import Canard.FoldPulse

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

namespace PulseBounds

variable {rate drift : ℝ → ℝ} {base cap depth small large : ℝ}
  (bounds : PulseBounds rate drift base cap small large)
include bounds

theorem mass_upper (pos : 0 < base) :
    (∫ point in (0 : ℝ)..cap, pulse rate drift base point) ≤ 8 * Real.exp (4 * small) / small * √base := by
  let decay := small / 2 * √base
  have root := Real.sqrt_pos_of_pos pos
  have low := bounds.lower
  have positive : 0 < decay := mul_pos (half_pos low) root
  have length := pos.le.trans bounds.valid.2
  have cont : Continuous (fun point => 2 * base * Real.exp (4 * small) * Real.exp (-(decay * |point - base|))) := by
    fun_prop
  apply (intervalIntegral.integral_mono_on length (bounds.regular_pulse.intervalIntegrable_of_Icc length)
    (cont.intervalIntegrable _ _) (fun point mem => (bounds.pulse_size mem).2.trans ((mul_le_mul_of_nonneg_left
      (bounds.concentration mem) (show 0 ≤ 2 * base by positivity)).trans_eq (mul_assoc _ _ _).symm))).trans
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (integral_peak bounds.valid positive) (by positivity)).trans_eq
  unfold decay
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

theorem mass_lower (big : 1 ≤ base) :
    Real.exp (-(2 * large)) / 2 * √base ≤ ∫ point in (0 : ℝ)..cap, pulse rate drift base point := by
  let first := base - 1 / √base
  have pos := zero_lt_one.trans_le big
  have root := Real.sqrt_pos_of_pos pos
  have high := bounds.upper
  have before : 0 ≤ first := sub_nonneg.mpr ((div_le_one_of_le₀ (Real.one_le_sqrt.mpr big) root.le).trans big)
  have order : first ≤ base := sub_le_self _ (by positivity)
  have length := pos.le.trans bounds.valid.2
  apply le_trans _ (intervalIntegral.integral_mono_interval before order bounds.valid.2
    (ae_restrict_of_forall_mem measurableSet_Ioc fun point mem =>
      mul_nonneg (div_nonneg pos.le (bounds.pos (Ioc_subset_Icc_self mem)).le) (kernel_pos _ _ _).le)
    (bounds.regular_pulse.intervalIntegrable_of_Icc length))
  let level := base / 2 * Real.exp (-(2 * large))
  have core (point : ℝ) (mem : point ∈ Icc first base) : level ≤ pulse rate drift base point := by
    apply le_trans _ (bounds.pulse_lower big ⟨before.trans mem.1, mem.2⟩)
    apply mul_le_mul_of_nonneg_left _ (half_pos pos).le
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have short : base - point ≤ 1 / √base := by unfold first at mem; linarith [mem.1]
    apply (mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ 2 * large * √base)).trans_eq
    field_simp
  apply le_trans _ (intervalIntegral.integral_mono_on order (intervalIntegrable_const)
    ((bounds.regular_pulse.mono (Icc_subset_Icc before bounds.valid.2)).intervalIntegrable_of_Icc order) core)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  unfold first level
  rw [sub_sub_cancel]
  exact le_of_eq (by field_simp; rw [Real.sq_sqrt pos.le])

end PulseBounds
end LongestPeriod.Passage

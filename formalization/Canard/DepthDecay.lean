module

public import Canard.DepthPower
public import Canard.InwardKernel

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

structure ResponseProfile (rate : ℝ → ℝ) (base cap small large : ℝ) : Prop where
  valid : base ∈ Icc 0 cap
  lower : 0 < small
  upper : 0 < large
  regular : ContinuousOn rate (Icc 0 cap)
  left : ∀ depth ∈ Icc 0 base, rate depth ≤ 0
  right : ∀ depth ∈ Icc base cap, 0 ≤ rate depth
  steep : ∀ depth ∈ Icc 0 cap, 2 ≤ depth → gap depth ≤ |depth - base| → small * √depth ≤ |rate depth|
  bounded : ∀ depth ∈ Icc 0 cap, |rate depth| ≤ large * √(1 + depth)

def Outward (base start stop : ℝ) := (base ≤ start ∧ start ≤ stop) ∨ (stop ≤ start ∧ start ≤ base)

variable {rate : ℝ → ℝ} {base cap small large start stop depth : ℝ}

theorem outward_base (base stop : ℝ) : Outward base base stop :=
  (le_total base stop).imp (fun le => ⟨le_rfl, le⟩) (fun le => ⟨le, le_rfl⟩)

namespace ResponseProfile
variable (profile : ResponseProfile rate base cap small large)
include profile

theorem loss (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap)
    (le : start ≤ stop) (side : stop ≤ base ∨ base ≤ start) :
    small / 2 * (depthPower stop - depthPower start - 8) ≤ ∫ point in start..stop, |rate point| := by
  have pos := profile.lower
  by_cases room : 8 ≤ depthPower stop - depthPower start
  · obtain ⟨left, one, right, two, eq, good⟩ := depthPower_interior first.1 le profile.valid.1 side room
    have sub := Icc_subset_Icc (first.1.trans one.1) (two.2.trans last.2)
    have cont : Continuous (fun point : ℝ => small / 2 * (3 / 2 * √point)) := by fun_prop
    have integ := (profile.regular.abs.mono sub).intervalIntegrable_of_Icc (μ := volume) two.1
    have prim : ∀ point ∈ uIcc left right, HasDerivAt (fun arg => small / 2 * depthPower arg)
        (small / 2 * (3 / 2 * √point)) point := by
      rw [uIcc_of_le two.1]
      intro point mem
      exact (depthPower_deriv (show 0 < point by linarith [(good point mem).1])).const_mul _
    have bound := intervalIntegral.integral_mono_on two.1 (cont.intervalIntegrable _ _) integ (fun point mem => by
      obtain ⟨high, far⟩ := good point mem
      exact le_trans (by linarith only [mul_nonneg pos.le (Real.sqrt_nonneg point)])
        (profile.steep point (sub mem) high far))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim (cont.intervalIntegrable _ _), ← mul_sub, eq] at bound
    exact bound.trans (intervalIntegral.integral_mono_interval one.1 two.1 two.2
      (Eventually.of_forall fun _ => abs_nonneg _) ((profile.regular.abs.mono
      (Icc_subset_Icc first.1 last.2)).intervalIntegrable_of_Icc le))
  exact (mul_nonpos_of_nonneg_of_nonpos (half_pos pos).le (by linarith)).trans
    (intervalIntegral.integral_nonneg_of_forall le fun _ => abs_nonneg _)

theorem accumulates (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) (out : Outward base start stop) :
    small / 2 * (|depthPower stop - depthPower start| - 8) ≤ ∫ point in start..stop, rate point := by
  rcases out with ⟨after, le⟩ | ⟨le, before⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (depthPower_mono first.1 le))]
    apply (profile.loss first last le (Or.inr after)).trans_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le le]
    exact fun point mem => abs_of_nonneg (profile.right point ⟨after.trans mem.1, mem.2.trans last.2⟩)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (depthPower_mono last.1 le)), intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  apply (profile.loss last first le (Or.inl before)).trans_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le le]
  exact fun point mem => abs_of_nonpos (profile.left point ⟨last.1.trans mem.1, mem.2.trans before⟩)

theorem decay (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) (out : Outward base start stop) :
    kernel rate start stop ≤ Real.exp (4 * small) *
      Real.exp (-(small / 2 * |depthPower stop - depthPower start|)) := by
  rw [kernel, ← Real.exp_add, Real.exp_le_exp]
  linarith only [profile.accumulates first last out]

theorem concentration (mem : depth ∈ Icc 0 cap) : kernel rate base depth ≤
    Real.exp (4 * small) * Real.exp (-(small / 2 * √base * |depth - base|)) := by
  apply (profile.decay profile.valid mem (outward_base _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (depthPower_distance profile.valid.1 mem.1) (half_pos profile.lower).le

theorem retained (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) :
    Real.exp (-(large * √(1 + max start stop) * |stop - start|)) ≤ kernel rate start stop := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro point mem
  have inside := uIoc_subset_uIcc mem
  rw [uIcc] at inside
  have lower := (le_min first.1 last.1).trans inside.1
  have upper := inside.2.trans (max_le first.2 last.2)
  rw [Real.norm_eq_abs]
  exact (profile.bounded point ⟨lower, upper⟩).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_right inside.2 _)) profile.upper.le)

end ResponseProfile
end LongestPeriod.Passage

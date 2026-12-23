module

public import Canard.FrozenDerivative

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def exitDatum (fast slow : ℝ → ℝ) (fold delta bias cap label : ℝ) :=
  shot fast slow fold delta cap (label, bias) 0

def transmitted (fast slow : ℝ → ℝ) (fold delta bias cap label : ℝ) :=
  sensitivity fast slow fold delta bias cap label 0

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {error : Plane → ℝ}

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control units

theorem log_branch : ∀ᶠ data in escaping,
    ContDiffAt ℝ ∞ (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2 ∧
      ContDiffAt ℝ ∞ (atFixed laps route.eta (logTransmission fast slow fold) data) data.2 := by
  apply built.branch_smooth shape control units
  have enter := built.passage.entrance
  filter_upwards [built.near_strips shape control units, enter.solutions, enter.escape.interior] with data near arc valid
  exact arc.log_smooth shape control (near.mono fun _ strip => strip.box) valid

theorem log_derivative : BranchDerivative laps route.eta (logTransmission fast slow fold) := by
  obtain ⟨low, left⟩ := (logDrift_smooth control).control shape control route.eta
  obtain ⟨high, right⟩ := (gradient_smooth shape control).control shape control route.eta
  have size := add_nonneg left.nonneg (mul_nonneg built.passage.entrance.inside.1.le right.nonneg)
  refine built.freeze shape control units size ((built.log_branch shape control units).mono
    fun _ here => ⟨here.1.differentiableAt (by simp), here.2.differentiableAt (by simp)⟩) ?_
  intro delta bias target cap label strip second tiny valid
  have mem := Ioo_subset_Icc_self valid
  exact strip.log_change (shot_spec shape control strip.box mem) shape control valid second
    (shot_spec shape control second.box mem) tiny left right

theorem closed_log_limit : Tendsto (fun data : Plane =>
    deriv (onBranch laps route.eta (logTransmission fast slow fold) data.1) data.2 / √(2 * data.2)) escaping
      (𝓝 (-1)) := by
  have grows := Real.tendsto_sqrt_atTop.comp (built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have small := (built.log_derivative shape control units).flat.vanishes.div_atTop grows
  have fixed := built.passage.entrance.log_limit shape control units
  have combined := small.add fixed
  rw [zero_add] at combined
  exact combined.congr fun data => by simp only [Function.comp_apply, sub_div, atFixed, biasAt, sub_add_cancel]

theorem datum_branch : ∀ᶠ data in escaping,
    ContDiffAt ℝ ∞ (onBranch laps route.eta (exitDatum fast slow fold) data.1) data.2 ∧
      ContDiffAt ℝ ∞ (atFixed laps route.eta (exitDatum fast slow fold) data) data.2 := by
  apply built.branch_smooth shape control units
  have enter := built.passage.entrance
  filter_upwards [built.near_strips shape control units, enter.solutions, enter.escape.interior] with data near arc valid
  have result := arc.shot_smooth shape control (near.mono fun _ strip => strip.box) valid
    (left_mem_Icc.mpr near.self_of_nhds.box.nonneg)
  rw [neg_zero] at result
  exact result

theorem datum_derivative : BranchDerivative laps route.eta (exitDatum fast slow fold) := by
  have size := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (neg_nonneg.mpr shape.negative.le)
  refine built.freeze shape control units size ((built.datum_branch shape control units).mono
    fun _ here => ⟨here.1.differentiableAt (by simp), here.2.differentiableAt (by simp)⟩) ?_
  intro delta bias target cap label strip second tiny valid
  have mem := Ioo_subset_Icc_self valid
  have bound := strip.lateral_change (shot_spec shape control strip.box mem) second
    (shot_spec shape control second.box mem) shape control (right_mem_Icc.mpr (neg_nonpos.mpr strip.box.nonneg))
  rw [lateral, lateral, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos strip.pos] at bound
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos strip.pos 3), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one strip.pos.le tiny (by decide : 3 ≠ 0))
    (abs_nonneg _)).trans bound

omit units in
theorem transmitted_pos : ∀ᶠ data in escaping, 0 < onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 := by
  have lower := built.passage.entrance.terminal_lower shape control zero_lt_one
  exact lower.mono fun _ here => lt_of_lt_of_le (Real.exp_pos _) here

omit units in
theorem relative_flat (small : FlatError error) : FlatError (fun data =>
    error data / onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) := by
  obtain ⟨rate, pos, bound⟩ := small
  have lower := built.passage.entrance.terminal_lower shape control (half_pos pos)
  refine ⟨rate / 2, half_pos pos, ?_⟩
  filter_upwards [bound, lower, built.transmitted_pos shape control] with data high low good
  rw [abs_div, abs_of_pos good, div_le_iff₀ good]
  apply high.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

theorem datum_limit : Tendsto (fun data : Plane => deriv (onBranch laps route.eta (exitDatum fast slow fold)
    data.1) data.2 / onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) escaping (𝓝 (-1)) := by
  have small := (built.relative_flat shape control (built.datum_derivative shape control units).flat).vanishes
  rw [show (-1 : ℝ) = 0 - 1 by ring]
  refine (small.sub_const 1).congr' ?_
  filter_upwards [built.transmitted_pos shape control] with data pos
  have fixed : deriv (atFixed laps route.eta (exitDatum fast slow fold) data) data.2 =
      -onBranch laps route.eta (transmitted fast slow fold) data.1 data.2 := by
    rw [onBranch, transmitted, sensitivity, neg_neg]; rfl
  rw [fixed, sub_neg_eq_add, add_div, div_self pos.ne', add_sub_cancel_right]

theorem datum_decreasing : ∀ᶠ data in escaping,
    deriv (onBranch laps route.eta (exitDatum fast slow fold) data.1) data.2 < 0 := by
  filter_upwards [built.transmitted_pos shape control,
    (built.datum_limit shape control units).eventually_lt_const (by norm_num : (-1 : ℝ) < 0)] with data pos sign
  simpa only [zero_mul] using (div_lt_iff₀ pos).mp sign

end Assembled
end LongestPeriod.Passage

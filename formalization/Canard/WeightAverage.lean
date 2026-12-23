module

public import Canard.Localized

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def responseIntegral (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (weight : ℝ → ℝ) (start stop : ℝ) :=
  ∫ level in start..stop, weight level * sensitivity fast slow fold delta bias cap base level

variable {Index : Type*} {along : Filter Index} {fast slow weight : ℝ → ℝ} {fold height lower upper eta value : ℝ}
  {base cap : ℝ} {deltas biases caps bases : Index → ℝ} {paths weights : Index → ℝ → ℝ}

theorem pulse_substitution (fast slow weight : ℝ → ℝ) (fold delta bias cap : ℝ) (pos : 0 < base)
    (start stop : ℝ) :
    (∫ point in start..stop, weightedPulse fast slow fold delta bias cap base weight point) =
      responseIntegral fast slow fold delta bias cap base weight (start / √base - base) (stop / √base - base) / √base := by
  let integrand := fun level => weight level * sensitivity fast slow fold delta bias cap base level
  have eq (point : ℝ) : weightedPulse fast slow fold delta bias cap base weight point =
      integrand (point / √base - base) / base := by
    rw [weightedPulse, localPulse, localLevel, add_comm, ← sub_eq_add_neg, ← mul_div_assoc]
  have root := Real.sqrt_pos_of_pos pos
  simp_rw [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div_sub integrand root.ne', smul_eq_mul]
  change √base * _ / base = (∫ arg in _.._, integrand arg) / √base
  field_simp
  rw [Real.sq_sqrt pos.le]

theorem TestWeight.one (along : Filter Index) (bases caps : Index → ℝ) :
    TestWeight along bases caps (fun _ _ => 1) 1 :=
  ⟨Eventually.of_forall fun _ => continuousOn_const, ⟨1, zero_lt_one,
    Eventually.of_forall fun _ _ _ => abs_one.le⟩, fun _ _ _ _ _ => tendsto_const_nhds⟩

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
include entrance

theorem half_averages (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (test : TestWeight along bases caps weights value) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (weights idx) (-(caps idx)) (-(bases idx)) / √(bases idx)) along (𝓝 (value * √2)) ∧
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (weights idx) (-(bases idx)) 0 / √(bases idx)) along (𝓝 (value * √2)) := by
  have core := entrance.localized shape control units test
  constructor
  · refine core.past.congr' ?_
    filter_upwards [entrance.escape.interior] with idx valid
    have root := Real.sqrt_pos_of_pos valid.1
    rw [pulse_substitution _ _ _ _ _ _ _ valid.1, zero_div, zero_sub, leftWidth, neg_div,
      mul_div_cancel_right₀ _ root.ne', show -(caps idx - bases idx) - bases idx = -(caps idx) by ring]
  · refine core.future.congr' ?_
    filter_upwards [entrance.escape.interior] with idx valid
    have root := Real.sqrt_pos_of_pos valid.1
    rw [pulse_substitution _ _ _ _ _ _ _ valid.1, zero_div, zero_sub, depthPower,
      mul_div_cancel_right₀ _ root.ne', sub_self]

theorem average (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (test : TestWeight along bases caps weights value) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (weights idx) (-(caps idx)) 0 / (2 * √(2 * bases idx))) along (𝓝 value) := by
  obtain ⟨first, last⟩ := entrance.half_averages shape control units test
  have result := (first.add last).div_const (2 * √2)
  rw [show (value * √2 + value * √2) / (2 * √2) = value by field_simp; ring] at result
  apply result.congr'
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior, test.regular]
    with idx arc box valid reg
  have cont := reg.fun_mul (arc.sensitivity_continuous box shape control valid)
  have one := neg_le_neg valid.2.le
  have two := neg_nonpos.mpr valid.1.le
  have before := (cont.mono (Icc_subset_Icc_right two)).intervalIntegrable_of_Icc (μ := volume) one
  have after := (cont.mono (Icc_subset_Icc_left one)).intervalIntegrable_of_Icc (μ := volume) two
  rw [responseIntegral, responseIntegral, responseIntegral, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals before after, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem mass_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun idx => (∫ level in (-(caps idx))..0, sensitivity fast slow fold (deltas idx) (biases idx)
      (caps idx) (bases idx) level) / (2 * √(2 * bases idx))) along (𝓝 1) := by
  simpa only [responseIntegral, one_mul] using entrance.average shape control units (TestWeight.one along bases caps)

end Entrance
end LongestPeriod.Passage

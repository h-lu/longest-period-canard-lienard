module

public import Canard.StripAcceleration

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def responseChange (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ)
    (func : ℝ → ℝ → ℝ) (level : ℝ) :=
  func level (path level) * (startRate slow fold delta bias base -
    accumulatedBend fast slow fold delta bias cap base path level) -
    deriv (func level) (path level) * sensitivity fast slow fold delta bias cap base level

variable {fast slow path : ℝ → ℝ} {func : ℝ → ℝ → ℝ} {fold height lower upper delta bias cap base first last : ℝ}

namespace FoldBox
variable (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper)
include box shape control

theorem sensitivity_family : StripFamily cap (sensitivity fast slow fold delta bias cap)
    (fun label => stripAcceleration fast slow fold delta bias cap label (shot fast slow fold delta cap (label, bias))) := by
  have sol (label : ℝ) (valid : label ∈ Ioo 0 cap) := shot_spec shape control box (Ioo_subset_Icc_self valid)
  refine ⟨fun _ valid => (sol _ valid).sensitivity_continuous box shape control valid,
    fun _ valid => (sol _ valid).acceleration_regular box shape control valid,
    fun _ valid _ mem => (sol _ valid).sensitivity_diff box shape control valid mem, ?_⟩
  have reg := (box.slope_weight shape control).partial_reg
  obtain ⟨size, nonneg, bound⟩ := reg.bound
  obtain ⟨large, short⟩ := (reg.family box shape control).bound
  obtain ⟨peak, limit⟩ := box.sensitivity_bound shape control
  refine ⟨1 / (bias - slow fold) * Real.exp (size * cap) + peak * (size + large * cap), ?_⟩
  intro label valid level mem
  have arc := sol _ valid
  let curve := shot fast slow fold delta cap (label, bias)
  have start : -label ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos box arc.whereAt
  have rate (time : ℝ) (here : time ∈ Icc (-cap) 0) : ‖linearRate fast slow fold delta bias curve time‖ ≤ size :=
    bound _ (arc.in_graphBox here)
  have bend : ‖accumulatedBend fast slow fold delta bias cap label curve level‖ ≤ large * cap := by
    rw [Real.norm_eq_abs, accumulatedBend, responseIntegral]
    simpa only [sub_neg_eq_add, zero_add] using partial_size (size := large) (func := fun time =>
      slopeBend fast slow fold delta bias curve time * sensitivity fast slow fold delta bias cap label time)
      start mem (fun time here => by simpa only [norm_neg, slopeBend, curve] using short _ valid time here)
  have free : ‖sensitivity fast slow fold delta bias cap label level * (1 / label)‖ ≤
      1 / (bias - slow fold) * Real.exp (size * cap) := by
    rw [arc.sensitivity_formula box shape control valid mem, mul_right_comm, mul_comm (label / _),
      div_mul_div_cancel₀ valid.1.ne',
      Real.norm_eq_abs, abs_of_pos (mul_pos (div_pos zero_lt_one good) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) (by positivity)
    simpa only [sub_neg_eq_add, zero_add] using partial_size start mem rate
  rw [stripAcceleration, startRate, ← arc.initial_rate box shape control, add_sub_assoc, mul_add]
  exact (norm_add_le _ _).trans (add_le_add free (by
    rw [norm_mul]
    exact mul_le_mul (limit _ valid _ mem) ((norm_sub_le _ _).trans (add_le_add (rate _ start) bend))
      (norm_nonneg _) ((norm_nonneg _).trans (limit _ valid _ mem))))

theorem response_family (reg : StripWeight cap func) :
    StripFamily cap (fun label level => func level (shot fast slow fold delta cap (label, bias) level) *
      sensitivity fast slow fold delta bias cap label level)
    (fun label level => responseChange fast slow fold delta bias cap label
      (shot fast slow fold delta cap (label, bias)) func level * sensitivity fast slow fold delta bias cap label level) := by
  have left := reg.family box shape control
  have right := box.sensitivity_family shape control
  have eq (label level : ℝ) : responseChange fast slow fold delta bias cap label
      (shot fast slow fold delta cap (label, bias)) func level * sensitivity fast slow fold delta bias cap label level =
      -(deriv (func level) (shot fast slow fold delta cap (label, bias) level) *
        sensitivity fast slow fold delta bias cap label level) * sensitivity fast slow fold delta bias cap label level +
      func level (shot fast slow fold delta cap (label, bias) level) * stripAcceleration fast slow fold delta bias cap
        label (shot fast slow fold delta cap (label, bias)) level := by
    unfold responseChange stripAcceleration
    ring
  simp_rw [eq]
  refine ⟨fun _ valid => (left.regular _ valid).fun_mul (right.regular _ valid),
    fun _ valid => ((left.variation _ valid).fun_mul (right.regular _ valid)).fun_add
      ((left.regular _ valid).fun_mul (right.variation _ valid)),
    fun _ valid _ mem => (left.diff _ valid _ mem).fun_mul (right.diff _ valid _ mem), ?_⟩
  obtain ⟨size, nonneg, bound⟩ := reg.bound
  obtain ⟨peak, limit⟩ := box.sensitivity_bound shape control
  obtain ⟨small, one⟩ := left.bound
  obtain ⟨large, two⟩ := right.bound
  refine ⟨small * peak + size * large, ?_⟩
  intro label valid level mem
  have arc := shot_spec shape control box (Ioo_subset_Icc_self valid)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (one _ valid _ mem) (limit _ valid _ mem) (norm_nonneg _)
      ((norm_nonneg _).trans (one _ valid _ mem))
  · rw [norm_mul]
    exact mul_le_mul (bound _ (arc.in_graphBox mem)) (two _ valid _ mem) (norm_nonneg _) nonneg

end FoldBox

theorem Crossing.response_diff (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap) (reg : StripWeight cap func)
    (left : first ∈ Icc (-cap) 0) (right : last ∈ Icc (-cap) 0) :
    HasDerivAt (fun label => responseIntegral fast slow fold delta bias cap label
      (fun level => func level (shot fast slow fold delta cap (label, bias) level)) first last)
    (responseIntegral fast slow fold delta bias cap base
      (responseChange fast slow fold delta bias cap base path func) first last) base := by
  apply ((box.response_family shape control reg).fixed valid left right).congr_deriv
  have same := arc.shot_eq box shape control valid
  have start : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  apply intervalIntegral.integral_congr
  intro level mem
  have here := uIcc_subset_Icc left right mem
  simp only [responseChange, same here, accumulatedBend, responseIntegral]
  congr 4
  apply intervalIntegral.integral_congr
  intro time member
  simp only [slopeBend, same (uIcc_subset_Icc start here member)]

end LongestPeriod.Passage

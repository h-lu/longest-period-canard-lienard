module

public import Canard.CrossingRate
public import Canard.Gaussian

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

def pulse (rate drift : ℝ → ℝ) (base depth : ℝ) := base / drift depth * kernel rate base depth

structure PulseBounds (rate drift : ℝ → ℝ) (base cap small large : ℝ) : Prop
    extends ResponseProfile rate base cap small large where
  continuous : ContinuousOn drift (Icc 0 cap)
  limits : ∀ point ∈ Icc 0 cap, drift point ∈ Icc (1/2) (3/2)

variable {Index : Type*} {along : Filter Index} {fast slow rate drift : ℝ → ℝ}
  {fold height lower upper eta base cap depth small large : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem Entrance.pulse_bounds (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ small > 0, ∃ large > 0, ∀ᶠ idx in along, PulseBounds
      (responseRate fast slow fold (deltas idx) (biases idx) (paths idx))
      (driftAt slow fold (deltas idx) (biases idx) (paths idx)) (bases idx) (caps idx) small large := by
  obtain ⟨low, first, high, last, event⟩ := entrance.response_profile shape control
  refine ⟨low, first, high, last, ?_⟩
  filter_upwards [event, entrance.solutions, entrance.boxes] with idx profile arc box
  exact ⟨profile, arc.drift_continuous control, fun _ mem => arc.drift_bounds box mem⟩

theorem integral_peak (inside : base ∈ Icc 0 cap) (positive : 0 < small) :
    (∫ point in (0 : ℝ)..cap, Real.exp (-(small * |point - base|))) ≤ 2 * small⁻¹ := by
  have cont : Continuous (fun point => Real.exp (-(small * |point - base|))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 base)
    (cont.intervalIntegrable base cap), two_mul]
  apply add_le_add
  · have eq : (∫ point in (0 : ℝ)..base, Real.exp (-(small * |point - base|))) =
        ∫ point in (0 : ℝ)..base, Real.exp (-(small * (base - point - 0))) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le inside.1]
      intro point mem
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr mem.2), sub_zero]
    rw [eq, intervalIntegral.integral_comp_sub_left (fun arg => Real.exp (-(small * (arg - 0)))) base,
      sub_self, sub_zero]
    exact exponential_integral positive 0 base
  · apply le_trans _ (exponential_integral positive base cap)
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le inside.2]
    intro point mem
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr mem.1)]

namespace PulseBounds

variable (bounds : PulseBounds rate drift base cap small large)
include bounds

theorem pos (mem : depth ∈ Icc 0 cap) : 0 < drift depth := by linarith [(bounds.limits depth mem).1]

theorem regular_pulse : ContinuousOn (pulse rate drift base) (Icc 0 cap) := by
  have order := bounds.valid.1.trans bounds.valid.2
  have int := bounds.regular.intervalIntegrable_of_Icc (μ := volume) order
  have cont := intervalIntegral.continuousOn_primitive_interval' int
    (show base ∈ uIcc 0 cap by rw [uIcc_of_le order]; exact bounds.valid)
  rw [uIcc_of_le order] at cont
  exact (continuousOn_const.div₀ bounds.continuous fun _ mem => (bounds.pos mem).ne').mul
    (Real.continuous_exp.comp_continuousOn cont.neg)

theorem pulse_size (mem : depth ∈ Icc 0 cap) :
    pulse rate drift base depth ∈ Icc (base / 2 * kernel rate base depth) (2 * base * kernel rate base depth) := by
  have valid := bounds.valid.1
  obtain ⟨one, two⟩ := bounds.limits depth mem
  have good := bounds.pos mem
  have pos := (kernel_pos rate base depth).le
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ good).mpr (by nlinarith)) pos,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ good).mpr (by nlinarith)) pos⟩

theorem pulse_decay (mem : depth ∈ Icc 0 cap) :
    pulse rate drift base depth ≤ 2 * base * Real.exp (4 * small) *
      Real.exp (-(small / 2 * |depthPower depth - depthPower base|)) := by
  rw [mul_assoc (2 * base)]
  exact (bounds.pulse_size mem).2.trans (mul_le_mul_of_nonneg_left (bounds.decay bounds.valid mem (outward_base _ _))
    (mul_nonneg (by norm_num) bounds.valid.1))

theorem pulse_lower (big : 1 ≤ base) (mem : depth ∈ Icc 0 base) :
    base / 2 * Real.exp (-(2 * large * √base * (base - depth))) ≤ pulse rate drift base depth := by
  have here : depth ∈ Icc 0 cap := ⟨mem.1, mem.2.trans bounds.valid.2⟩
  apply le_trans _ (bounds.pulse_size here).1
  apply mul_le_mul_of_nonneg_left _ (half_pos (zero_lt_one.trans_le big)).le
  apply le_trans _ (bounds.retained bounds.valid here)
  rw [Real.exp_le_exp, neg_le_neg_iff, max_eq_left mem.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr mem.2)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr mem.2)
  have short : √(1 + base) ≤ 2 * √base := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt bounds.valid.1]; linarith⟩
  linarith only [mul_le_mul_of_nonneg_left short bounds.upper.le]

theorem terminal (big : 1 ≤ base) : pulse rate drift base 0 ∈
    Icc (base / 2 * Real.exp (-(2 * large * depthPower base)))
      (2 * base * Real.exp (4 * small) * Real.exp (-(small / 2 * depthPower base))) := by
  have valid := bounds.valid.1
  have one := bounds.pulse_lower big (left_mem_Icc.mpr valid)
  have two := bounds.pulse_decay (left_mem_Icc.mpr (valid.trans bounds.valid.2))
  rw [sub_zero, show 2 * large * √base * base = 2 * large * depthPower base by unfold depthPower; ring] at one
  rw [show depthPower 0 = 0 by simp [depthPower], zero_sub, abs_neg,
    abs_of_nonneg (show 0 ≤ depthPower base by unfold depthPower; positivity)] at two
  exact ⟨one, two⟩

end PulseBounds
end LongestPeriod.Passage

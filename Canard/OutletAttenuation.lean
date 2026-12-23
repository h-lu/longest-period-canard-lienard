module

public import Canard.OutletBudget

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet

def loss (span : ℝ) := √span / 32 * span

def attenuation (span cut delta : ℝ) := 4 * cut ^ 2 * (Real.exp (-(loss span / delta ^ 3)) / delta ^ 3)

variable {fast slow path : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level span : ℝ}
  {graph clock : Plane → ℝ}

theorem loss_pos (pos : 0 < span) : 0 < loss span := by unfold loss; positivity

theorem attenuation_zero (pos : 0 < span) (cut : ℝ) : Tendsto (attenuation span cut) (𝓝[>] 0) (𝓝 0) := by
  have small : Tendsto (fun delta : ℝ => delta ^ 3) (𝓝[>] 0) (𝓝[>] 0) := Branch.cube_pos_limit tendsto_id
  unfold attenuation
  simpa only [Function.comp_def, pow_one, mul_zero] using
    (((Central.exp_flat (loss_pos pos) 1).comp small).const_mul (4 * cut ^ 2))

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (pos : 0 < span) (fits : start + 2 * span ≤ height) (late : start + span ≤ exit)
  (thin : (size * delta) ^ 2 ≤ span) (short : 4 * size * delta * (2 * cut ^ 2) ≤ loss span)
include arc shape control pos fits late thin short

theorem damping_mass : loss span ≤ (∫ point in start..exit, damping fast slow bias path point) := by
  have first : start ≤ start + span := by linarith
  have cont := arc.continuous shape control
  have one : Icc start (start + span) ⊆ Icc start exit := Icc_subset_Icc_right late
  have two : Icc (start + span) exit ⊆ Icc start exit := Icc_subset_Icc_left first
  have former := (cont.mono one).intervalIntegrable_of_Icc (μ := volume) first
  have latter := (cont.mono two).intervalIntegrable_of_Icc (μ := volume) late
  have before := intervalIntegral.integral_mono_on first (intervalIntegrable_const (c := √span / 16)) former
    (fun point mem => by
      have deep : span ≤ height - point := by linarith [mem.2]
      exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt deep) (by norm_num : (0 : ℝ) ≤ 16)).trans
        (arc.strong (one mem) (thin.trans deep)))
  have after := intervalIntegral.integral_mono_on late (intervalIntegrable_const (c := -(4 * size * delta))) latter
    (fun _ mem => arc.weak (two mem))
  rw [intervalIntegral.integral_const, smul_eq_mul] at before after
  rw [← intervalIntegral.integral_add_adjacent_intervals former latter]
  have good : 0 < size := by linarith [arc.wide]
  have low := arc.positive
  have len : exit - (start + span) ≤ 2 * cut ^ 2 := by linarith [arc.low, arc.short, sq_nonneg cut]
  unfold loss at short ⊢
  linarith only [before, after, short, mul_le_mul_of_nonneg_left len (show 0 ≤ 4 * size * delta by positivity)]

theorem washed (move : Motion fast slow start (fold + cut) delta bias exit 1 0 path graph clock)
    (above : fast (fold + cut) < exit) : |horizontal graph 0 start| ≤ attenuation span cut delta := by
  have pulse := arc.exit_pulse shape control move
  have mem := left_mem_Icc.mpr arc.order.le
  have mass := arc.damping_mass shape control pos fits late thin short
  have power := pow_pos arc.positive 3
  have formula := arc.pulse_formula shape control pulse mem
  rw [intervalIntegral.integral_div, pulse.terminal, current, arc.hit] at formula
  have factor := arc.pulse_pos shape control pulse above mem
  have small := pow_le_pow_left₀ (mul_nonneg (by linarith [arc.wide] : 0 ≤ size) arc.positive.le) arc.small 2
  have drop := arc.bounds.fall (fold + cut) (by simpa [abs_of_pos arc.cut_pos] using arc.narrow)
  have last : exit - fast (fold + cut) ≤ 2 * cut ^ 2 := by linarith [arc.low]
  have estimate : Real.exp (loss span / delta ^ 3) * force slow (fold + cut) bias 0 path graph start ≤
      2 * cut ^ 2 / delta ^ 3 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right mass power.le)) factor.le).trans
      (formula.ge.trans (div_le_div_of_nonneg_right last power.le))
  have scaled : |horizontal graph 0 start| / 2 ≤ force slow (fold + cut) bias 0 path graph start := by
    nth_rw 1 [← abs_of_pos factor]
    rw [force, zero_mul, add_zero, abs_mul, abs_neg, abs_of_pos (arc.speed mem)]
    linarith only [mul_le_mul_of_nonneg_right (arc.drift mem).1 (abs_nonneg (horizontal graph 0 start))]
  have bound := (mul_le_mul_of_nonneg_left scaled (Real.exp_pos _).le).trans estimate
  rw [attenuation, Real.exp_neg]
  have nonzero := Real.exp_pos (loss span / delta ^ 3)
  field_simp at bound ⊢
  convert bound using 1
  ring

end Controlled
end LongestPeriod.Outlet

module

public import Canard.OutletResponse

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet
open Passage

def expense (size price : ℝ) := 8 * price * (4 * rootBound size + 4)

variable {fast slow path weight : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level : ℝ}
  {graph clock : Plane → ℝ}

theorem expense_pos (wide : 4 ≤ size) (pos : 0 < price) : 0 < expense size price := by
  have good : 0 < rootBound size := by linarith [rootBound_large wide]
  unfold expense; positivity

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (move : Motion fast slow start (fold + cut) delta bias exit 1 0 path graph clock)
  (above : fast (fold + cut) < exit)
include arc shape control move above

theorem signal (mem : level ∈ Icc start exit) :
    |priceRate slow bias 0 path graph level| ≤ 8 * price * force slow (fold + cut) bias 0 path graph level := by
  have active := arc.pulse_pos shape control (arc.exit_pulse shape control move) above mem
  have vel := arc.speed mem
  have slope := arc.bounds.slope _ ((arc.range mem).trans arc.narrow)
  have large := arc.bounds.positive
  have eq : priceRate slow bias 0 path graph level = -deriv slow (path level) *
      force slow (fold + cut) bias 0 path graph level / (bias - slow (path level)) ^ 3 := by
    unfold priceRate force
    field_simp
    ring
  rw [eq, abs_div, abs_mul, abs_neg, abs_of_pos active, abs_of_pos (pow_pos vel 3), div_le_iff₀ (pow_pos vel 3)]
  have step := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (arc.drift mem).1 3
  linarith only [mul_le_mul_of_nonneg_right slope active.le,
    mul_le_mul_of_nonneg_left step (mul_pos large active).le]

theorem cost_error : |deriv (fun param => -clock (param, start)) 0 - density slow bias (fold + cut)| ≤
    expense size price * cut := by
  rw [(arc.cost_diff shape control move).deriv, one_mul, add_sub_cancel_left]
  have pulse := arc.exit_pulse shape control move
  have bound := arc.pulse_mass shape control pulse
  have one := HasDerivAt.continuousOn pulse.equation
  have two := arc.price_cont shape control move
  have weighted := (continuousOn_const (c := 8 * price)).fun_mul one
  refine (intervalIntegral.abs_integral_le_integral_abs arc.order.le).trans (le_trans
    (intervalIntegral.integral_mono_on arc.order.le (two.abs.intervalIntegrable_of_Icc arc.order.le)
      (weighted.intervalIntegrable_of_Icc arc.order.le) (fun _ mem => arc.signal shape control move above mem)) ?_)
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left bound (mul_pos (by norm_num : (0 : ℝ) < 8) arc.bounds.positive).le).trans_eq
    (by unfold expense; ring)

theorem cost_positive (small : expense size price * cut ≤ 1/4) :
    1/4 ≤ deriv (fun param => -clock (param, start)) 0 := by
  have drift := arc.drift (right_mem_Icc.mpr arc.order.le)
  rw [arc.hit] at drift
  have lower : 1/2 ≤ density slow bias (fold + cut) := by
    rw [density, ← one_div, div_le_div_iff₀ (by norm_num) (by linarith [drift.1])]
    linarith [drift.2]
  linarith only [lower, (abs_le.mp ((arc.cost_error shape control move above).trans small)).1]

end Controlled
end LongestPeriod.Outlet

module

public import Canard.BiasBarrier

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Central

def barrierValue (fast slow : ℝ → ℝ) (eps sign : ℝ) (state : Plane) :=
  sign * (fast state.1 - state.2 - eps * principal fast slow state.1) - state.1 ^ 3

def barrierRate (fast slow : ℝ → ℝ) (eps bias sign : ℝ) (state : Plane) :=
  sign * (deriv fast state.1 * (state.2 - fast state.1) - eps * (bias - slow state.1) -
    eps * (deriv (principal fast slow) state.1 * (state.2 - fast state.1))) -
    3 * state.1 ^ 2 * (state.2 - fast state.1)

variable {fast slow : ℝ → ℝ} {fold height lower upper cap slope bound eps bias sign start stop time : ℝ}
  {path : ℝ → Plane} {state : Plane}

theorem barrier_diff (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (sol : Solves (field fast slow eps bias) path) (after : fold < abscissa path time) (sign : ℝ) :
    HasDerivAt (barrierValue fast slow eps sign ∘ path) (barrierRate fast slow eps bias sign (path time)) time := by
  have horiz := sol.horizontal time
  have curve := (shape.diff (abscissa path time)).hasDerivAt.comp time horiz
  have profile := ((principal_smooth shape control after).differentiableAt (by simp)).hasDerivAt.comp time horiz
  apply ((((curve.fun_sub (sol.vertical time)).fun_sub (profile.const_mul eps)).const_mul sign).fun_sub
    (horiz.pow 3)).congr_deriv
  norm_num [barrierRate, abscissa]

theorem contact_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (after : fold < state.1) (unit : |sign| = 1) (hit : barrierValue fast slow eps sign state = 0) (bias : ℝ) :
    barrierRate fast slow eps bias sign state =
      -(dslope (deriv fast) 0 state.1 - 3 * (sign * state.1)) * state.1 ^ 4 +
      eps * state.1 ^ 2 * correction (principal fast slow) state.1 +
      eps ^ 2 * (sign * (principal fast slow state.1 * deriv (principal fast slow) state.1)) - eps * (sign * bias) := by
  have sq : sign ^ 2 = 1 := by rw [← sq_abs, unit, one_pow]
  have along : state.2 - fast state.1 = -eps * principal fast slow state.1 - sign * state.1 ^ 3 := by
    unfold barrierValue at hit
    linear_combination -sign * hit + (fast state.1 - state.2 - eps * principal fast slow state.1) * sq
  unfold barrierRate correction
  rw [along, ← principal_identity shape control after, origin_chord shape]
  linear_combination (-(state.1 ^ 4) * dslope (deriv fast) 0 state.1 +
    eps * state.1 ^ 3 * deriv (principal fast slow) state.1) * sq

namespace Barrier
variable (barrier : Barrier fast slow cap slope bound)
include barrier

theorem contact (shape : H1 fast fold height) (control : H2 slow fold lower upper) (left : fold < -cap)
    (pos : 0 < eps) (unit : |sign| = 1) (large : ceiling slope bound * eps ≤ sign * bias)
    (inside : state.1 ∈ Icc (-cap) cap) (hit : barrierValue fast slow eps sign state = 0) :
    barrierRate fast slow eps bias sign state < 0 := by
  have estimate (value : ℝ) : sign * value ≤ |value| := by
    simpa only [abs_mul, unit, one_mul] using le_abs_self (sign * value)
  rw [contact_eq shape control (left.trans_le inside.1) unit hit]
  apply barrier_decay barrier.positive pos _ ((le_abs_self _).trans (barrier.drift _ inside))
    ((estimate _).trans (barrier.cost _ inside)) large
  exact (barrier.lower _ inside).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (estimate _) (by norm_num)) _)

theorem propagate (shape : H1 fast fold height) (control : H2 slow fold lower upper) (left : fold < -cap)
    (pos : 0 < eps) (sol : Solves (field fast slow eps bias) path) (unit : |sign| = 1)
    (large : ceiling slope bound * eps ≤ sign * bias) (order : start ≤ stop)
    (inside : MapsTo (abscissa path) (Icc start stop) (Icc (-cap) cap))
    (initial : barrierValue fast slow eps sign (path start) < 0) : barrierValue fast slow eps sign (path stop) < 0 := by
  have diff (time : ℝ) (mem : time ∈ Icc start stop) :=
    barrier_diff shape control sol (left.trans_le (inside mem).1) sign
  apply stays_negative order (HasDerivAt.continuousOn diff) initial
  intro time mem hit
  rw [(diff _ mem).deriv]
  exact barrier.contact shape control left pos unit large (inside mem) hit

end Barrier
end LongestPeriod.Competitor

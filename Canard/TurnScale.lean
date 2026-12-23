module

public import Canard.TurnFrame

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

def turnBias (laps : Plane → Lap) := difference (fun data => biasAt laps data.1)

def turnLoad (laps : Plane → Lap) (test : Probe) := test.2 ^ 2 + |turnBias laps test| / test.1.1 ^ 30

def budget (laps : Plane → Lap) (order : ℕ) (test : Probe) := turnLoad laps test * test.1.1 ^ order

def TinyTurn {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (order : ℕ) (value : Probe → ℝ) :=
  Tendsto (fun test => value test / budget laps order test) (atTurns route laps) (𝓝 0)

variable {fast slow : ℝ → ℝ} {fold height bound : ℝ} {route : Route fast slow fold height}
  {laps : Plane → Lap} {test : Probe} {order more : ℕ} {value other : Probe → ℝ}

theorem turn_short : ∀ᶠ test in atTurns route laps, test.1.1 ≤ 1 :=
  turn_center.eventually (universal_scale.small.eventually_le_const zero_lt_one)

theorem load_le (laps : Plane → Lap) (test : Probe) : test.2 ^ 2 ≤ turnLoad laps test :=
  le_add_of_nonneg_right (by positivity)

theorem load_nonneg (laps : Plane → Lap) (test : Probe) : 0 ≤ turnLoad laps test :=
  (sq_nonneg _).trans (load_le laps test)

theorem bias_le (laps : Plane → Lap) (pos : 0 < test.1.1) : |turnBias laps test| ≤ budget laps 30 test :=
  (div_le_iff₀ (pow_pos pos 30)).mp (le_add_of_nonneg_left (sq_nonneg _))

theorem budget_nonneg (laps : Plane → Lap) (order : ℕ) (pos : 0 < test.1.1) : 0 ≤ budget laps order test :=
  mul_nonneg (load_nonneg laps test) (pow_nonneg pos.le _)

theorem budget_pos (order : ℕ) : ∀ᶠ test in atTurns route laps, 0 < budget laps order test := by
  filter_upwards [turn_pos, step_ne] with test pos ne
  exact mul_pos ((sq_pos_of_ne_zero ne).trans_le (load_le laps test)) (pow_pos pos _)

theorem budget_mono (laps : Plane → Lap) (pos : 0 < test.1.1) (short : test.1.1 ≤ 1) (le : order ≤ more) :
    budget laps more test ≤ budget laps order test :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le short le) (load_nonneg laps test)

theorem budget_add (laps : Plane → Lap) (order more : ℕ) (test : Probe) :
    budget laps (order + more) test = budget laps order test * test.1.1 ^ more := by
  rw [budget, budget, pow_add, mul_assoc]

namespace TinyTurn

theorem of_second (small : Tendsto (fun test => value test / secondScale order test)
    (atTurns route laps) (𝓝 0)) : TinyTurn route laps order value := by
  have limit := small.abs
  rw [abs_zero] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [turn_pos, step_ne] with test pos ne
  rw [Real.norm_eq_abs, abs_div, abs_div]
  have actual : 0 < secondScale order test := mul_pos (sq_pos_of_ne_zero ne) (pow_pos pos _)
  have inc : secondScale order test ≤ budget laps order test :=
    mul_le_mul_of_nonneg_right (load_le laps test) (pow_nonneg pos.le _)
  rw [abs_of_pos actual, abs_of_pos (actual.trans_le inc)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) actual inc

theorem congr (small : TinyTurn route laps order value) (same : value =ᶠ[atTurns route laps] other) :
    TinyTurn route laps order other :=
  Tendsto.congr' (same.mono fun _ eq => congrArg (· / _) eq) small

theorem abs (small : TinyTurn route laps order value) : TinyTurn route laps order (fun test => |value test|) := by
  have limit := Tendsto.abs small
  rw [abs_zero] at limit
  apply limit.congr'
  filter_upwards [budget_pos order] with test pos
  rw [abs_div, abs_of_pos pos]

theorem dominated (small : TinyTurn route laps order value)
    (bound : ∀ᶠ test in atTurns route laps, |other test| ≤ value test) : TinyTurn route laps order other := by
  refine squeeze_zero_norm' ?_ small
  filter_upwards [budget_pos order, bound] with test pos here
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right here pos.le

theorem add (small : TinyTurn route laps order value) (also : TinyTurn route laps order other) :
    TinyTurn route laps order (fun test => value test + other test) := by
  simpa only [TinyTurn, add_div, add_zero] using (Tendsto.add small also)

theorem sub (small : TinyTurn route laps order value) (also : TinyTurn route laps order other) :
    TinyTurn route laps order (fun test => value test - other test) := by
  simpa only [TinyTurn, sub_div, sub_zero] using (Tendsto.sub small also)

theorem const_mul (small : TinyTurn route laps order value) (factor : ℝ) :
    TinyTurn route laps order (fun test => factor * value test) := by
  simpa only [TinyTurn, mul_div_assoc, mul_zero] using (Tendsto.const_mul factor small)

theorem div_pow (small : TinyTurn route laps (order + more) value) :
    TinyTurn route laps order (fun test => value test / test.1.1 ^ more) := by
  simpa only [TinyTurn, budget_add, div_div, mul_comm (_ ^ more)] using small

theorem div_delta (small : TinyTurn route laps (order + 1) value) :
    TinyTurn route laps order (fun test => value test / test.1.1) := by
  simpa only [pow_one] using div_pow (more := 1) small

theorem down (small : TinyTurn route laps more value) (le : order ≤ more) : TinyTurn route laps order value := by
  refine squeeze_zero_norm' ?_ small.abs
  filter_upwards [turn_pos, turn_short, budget_pos more] with test pos short good
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (budget_nonneg laps order pos)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) good (budget_mono laps pos short le)

theorem of_bound (lt : order < more) (estimate : ∀ᶠ test in atTurns route laps,
    |value test| ≤ bound * budget laps more test) : TinyTurn route laps order value := by
  have small := (turn_small (route := route) (laps := laps)).mono_right nhdsWithin_le_nhds
  have limit := small.const_mul bound
  rw [mul_zero] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [turn_pos, turn_short, budget_pos order, budget_pos more, estimate] with test pos short good high here
  have nonneg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans here) high
  rw [Real.norm_eq_abs, abs_div, abs_of_pos good, div_le_iff₀ good]
  apply here.trans
  rw [mul_assoc, mul_comm (Probe.width test), show Probe.width test = test.1.1 from rfl, ← pow_one test.1.1,
    ← budget_add]
  exact mul_le_mul_of_nonneg_left (budget_mono laps pos short lt) nonneg

theorem bias (lt : order < 30) : TinyTurn route laps order (turnBias laps) :=
  of_bound (bound := 1) lt (turn_pos.mono fun _ pos => by rw [one_mul]; exact bias_le laps pos)

end TinyTurn
end LongestPeriod.Passage

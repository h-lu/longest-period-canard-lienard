module

public import Canard.TurnExit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff sign : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ}

theorem signed_abs (order : ℕ) {test : Probe} (pos : 0 < test.1.1) :
    |signedStep order test| = stride order test := by rw [signedStep, abs_mul, abs_of_pos (pow_pos pos _)]; rfl

theorem stride_mono {test : Probe} {more : ℕ} (pos : 0 < test.1.1) (short : test.1.1 ≤ 1) (le : order ≤ more) :
    stride more test ≤ stride order test :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le short le) (abs_nonneg _)

theorem stride_add (order more : ℕ) (test : Probe) : stride (order + more) test = stride order test * test.1.1 ^ more := by
  rw [stride, stride, pow_add, mul_assoc]

theorem tiny_stride {value : Probe → ℝ} {more : ℕ} {bound : ℝ} (lt : order < more)
    (estimate : ∀ᶠ test in atTurns route laps, |value test| ≤ bound * stride more test) :
    Tendsto (fun test => value test / signedStep order test) (atTurns route laps) (𝓝 0) := by
  have limit := ((turn_small (route := route) (laps := laps)).mono_right nhdsWithin_le_nhds).const_mul bound
  rw [mul_zero] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [turn_pos, turn_short, stride_pos order, stride_pos more, estimate] with test pos short good high here
  have nonneg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans here) high
  rw [Real.norm_eq_abs, abs_div, signed_abs order pos, div_le_iff₀ good]
  apply here.trans
  rw [mul_assoc, mul_comm (Probe.width test), show Probe.width test = test.1.1 from rfl, ← pow_one test.1.1,
    ← stride_add]
  exact mul_le_mul_of_nonneg_left (stride_mono pos short lt) nonneg

theorem TinyTurn.lap_const (route : Route fast slow fold height) (laps : Plane → Lap) (order : ℕ) (value : ℝ → ℝ) :
    TinyTurn route laps order (alongLap (fun data => value data.1)) := by
  apply (TinyTurn.zero route laps order).congr
  exact Eventually.of_forall fun test => by simp only [alongLap, difference, secondStep]; ring

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built

theorem incoming_turn (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (unit : |sign| = 1) :
    TurnDrift route laps 3 (fun data => route.incoming data.1 (laps data)) sign 0 := by
  let frozen := atFixed laps route.eta (entryShot fast slow fold)
  let moved := fun data : Plane => onBranch laps route.eta (entryShot fast slow fold) data.1 data.2
  have ready := built.frozen_entry shape control
  have flat := turn_flat (route := route) (laps := laps) (values := frozen) (ready.mono fun _ here => here.1)
    (built.frozen_entry_flat shape control) sign 3
  have small := tiny_stride (route := route) (laps := laps) (order := 3) (more := 36) (bound := 1)
    (value := fun test => moved (shift sign test) - frozen test.1 (shift sign test).2) (by decide) (by
      filter_upwards [built.fold_side shape control units unit] with test side
      have bound := (side.close _ (left_mem_Icc.mpr (neg_nonpos.mpr side.central.box.nonneg))).2.2
      rw [Real.dist_eq, tolerance, mul_comm] at bound
      rw [one_mul]
      exact bound)
  have sum := Tendsto.add small flat
  rw [zero_add] at sum
  apply sum.congr'
  filter_upwards [turn_center.eventually ready, (turn_side sign).eventually ready] with test first last
  have one : frozen test.1 test.1.2 = route.incoming test.1.1 (laps test.1) := first.2.2
  have two : moved (shift sign test) = route.incoming (shift sign test).1 (laps (shift sign test)) := last.2.2
  rw [signedStep, ← add_div, sub_add_sub_cancel, one, two]
  rfl

include localData

theorem incoming_second : TinyTurn route laps 26 (alongLap (fun data => route.incoming data.1 (laps data))) :=
  (built.entry_turn localData).congr (alongLap_congr ((built.frozen_entry localData.shape localData.bias).mono
    fun _ good => good.2.2))

end Assembled
end LongestPeriod.Passage

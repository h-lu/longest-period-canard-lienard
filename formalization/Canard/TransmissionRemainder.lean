module

public import Canard.ActionRemainder
public import Canard.PeakBracket

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod.Passage
open Inward

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base eta size coeff : ℝ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem GaugeControl.log_remainder (test : GaugeControl fast slow fold eta delta bias cap base size path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (big : 1 ≤ base) (short : base < cap) :
    |Real.log (transmitted fast slow fold delta bias cap base) + action base - Real.log √base| ≤
      220 * size * delta * base ^ 2 + 72 * size * √eta + 190 := by
  have pos := zero_lt_one.trans_le big
  have zero : (0 : ℝ) ∈ Icc 0 cap := left_mem_Icc.mpr test.strip.box.nonneg
  have drift := test.arc.drift_pos test.strip.box zero
  have bounds := test.arc.drift_bounds test.strip.box zero
  have upper := (Real.log_le_self drift.le).trans bounds.2
  have lower := (Real.log_le_self (inv_nonneg.mpr drift.le)).trans
    ((inv_le_inv₀ drift (by norm_num : (0 : ℝ) < 1 / 2)).mpr bounds.1)
  rw [Real.log_inv] at lower
  norm_num at lower
  have eq := test.arc.sensitivity_eq test.strip.box shape control ⟨pos, short⟩ zero
  rw [neg_zero] at eq
  rw [transmitted, eq, pulse, Real.log_mul (div_pos pos drift).ne' (kernel_pos _ _ _).ne',
    Real.log_div pos.ne' drift.ne', kernel, Real.log_exp, intervalIntegral.integral_symm 0 base, neg_neg]
  have approx := test.response_remainder shape control big
  rw [Real.log_sqrt pos.le] at approx ⊢
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp approx, upper, lower])

theorem Scale.bounded_powers (scale : Scale along deltas bases)
    (close : ∀ᶠ idx in along, action (bases idx) ≤ 2 * logWidth (deltas idx)) (order : ℕ) :
    Tendsto (fun idx => deltas idx * bases idx ^ order) along (𝓝 0) := by
  have right : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨scale.small, scale.positive⟩
  have fine := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 order one_ne_zero).comp right.inv_tendsto_nhdsGT_zero
  have major : Tendsto (fun idx => deltas idx * (2 / kappa * logWidth (deltas idx)) ^ order) along (𝓝 0) := by
    have total := fine.const_mul ((2 / kappa) ^ order)
    rw [mul_zero] at total
    exact total.congr fun idx => by
      simp only [Function.comp_apply, Pi.inv_apply, logWidth, mul_pow, add_zero, one_mul, div_inv_eq_mul]; ring
  refine squeeze_zero_norm' ?_ major
  filter_upwards [scale.positive, scale.recedes.eventually_ge_atTop 1, right.eventually (logWidth_grows.eventually_gt_atTop 0),
    close] with idx pos big high upper
  have depth := zero_lt_one.trans_le big
  have lower : bases idx ≤ depthPower (bases idx) := le_mul_of_one_le_right depth.le (Real.one_le_sqrt.mpr big)
  have compare : bases idx ≤ 2 / kappa * logWidth (deltas idx) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' kappa_pos]
    exact (mul_le_mul_of_nonneg_left lower kappa_pos.le).trans upper
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ depth.le compare _) pos.le

theorem Scale.logarithmic_powers (scale : Scale along deltas bases)
    (close : Tendsto (fun idx => action (bases idx) / logWidth (deltas idx)) along (𝓝 1)) (order : ℕ) :
    Tendsto (fun idx => deltas idx * bases idx ^ order) along (𝓝 0) := by
  have right : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨scale.small, scale.positive⟩
  apply scale.bounded_powers _ order
  filter_upwards [right.eventually (logWidth_grows.eventually_gt_atTop 0),
    close.eventually_le_const (by norm_num : (1 : ℝ) < 2)] with idx high bound
  exact (div_le_iff₀ high).mp bound

theorem Assembled.bias_thin {family : Index → Lap} (built : Assembled along deltas bases route family) :
    ∀ᶠ idx in along, |(family idx).bias| ≤ deltas idx := by
  have small := (built.scale.small.pow 2).const_mul route.scale
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at small
  filter_upwards [built.runs, built.scale.positive, small.eventually_le_const zero_lt_one] with idx run pos near
  exact run.tiny.le.trans (by rw [pow_succ, ← mul_assoc]; exact mul_le_of_le_one_left pos.le near)

theorem Assembled.gauge {family : Index → Lap} (built : Assembled along deltas bases route family)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ size : ℝ, ∀ᶠ idx in along, GaugeControl fast slow fold route.eta (deltas idx) (family idx).bias
      (route.eta / deltas idx ^ 2) (bases idx) size (family idx).foldPath :=
  built.passage.entrance.gauge_control shape control units built.bias_thin

end LongestPeriod.Passage

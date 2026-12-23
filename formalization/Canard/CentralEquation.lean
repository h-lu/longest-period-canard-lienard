module

public import Canard.Gaussian
public import Canard.FoldTaylor

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Central
open Inward

def principal (fast slow : ℝ → ℝ) (pos : ℝ) := (clockRate fast slow pos)⁻¹

def vector (fast slow : ℝ → ℝ) (eps bias pos value : ℝ) :=
  (deriv fast pos + (bias - slow pos) / value) / eps

def Equation (fast slow : ℝ → ℝ) (eps bias : ℝ) (path : ℝ → ℝ) (domain : Set ℝ) :=
  ∀ pos ∈ domain, HasDerivAt path (vector fast slow eps bias pos (path pos)) pos

def residual (fast slow : ℝ → ℝ) (eps bias : ℝ) (approx : ℝ → ℝ) (pos : ℝ) :=
  deriv fast pos * approx pos + bias - slow pos - eps * approx pos * deriv approx pos

def wing (path : ℝ → ℝ) (side time : ℝ) := path (side * time)

def variation (slow : ℝ → ℝ) (eps bias side : ℝ) (actual approx : ℝ → ℝ) (time : ℝ) :=
  (side * slow (side * time) - side * bias) / (actual time * approx time * eps)

def drift (low high : ℝ) := low / (2 * high ^ 2)

def growth (low high : ℝ) := high / (2 * low ^ 2)

def lossRate (low scale : ℝ) := scale / low ^ 2

structure Band (slow : ℝ → ℝ) (cap low high : ℝ) : Prop where
  length : 0 < cap
  positive : 0 < low
  ordered : low ≤ high
  zero : slow 0 = 0
  smooth : Continuous slow
  slopes : MapsTo (dslope slow 0) (Icc (-cap) cap) (Icc low high)

variable {fast slow path actual approx : ℝ → ℝ} {fold height lower upper cap low high eps bias pos side : ℝ}
  {start stop scale time : ℝ} {domain : Set ℝ}

theorem principal_zero (fast slow : ℝ → ℝ) :
    principal fast slow 0 = deriv slow 0 / deriv (deriv fast) 0 := by
  simp [principal, clockRate, dslope_same]

theorem clock_positive (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < pos) :
    0 < clockRate fast slow pos := by
  apply div_pos _ (control.divided_pos pos)
  by_cases zero : pos = 0
  · rw [zero, dslope_same]; exact shape.convex
  rw [dslope_of_ne _ zero, slope_def_field, (shape.stationary 0).mpr (Or.inr rfl), sub_zero, sub_zero]
  rcases lt_or_gt_of_ne zero with left | right
  · exact div_pos_of_neg_of_neg (shape.mid_sign ⟨inside, left⟩) left
  · exact div_pos (shape.right_sign right) right

theorem principal_pos (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < pos) :
    0 < principal fast slow pos := inv_pos.mpr (clock_positive shape control inside)

theorem principal_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < pos) :
    ContDiffAt ℝ ∞ (principal fast slow) pos :=
  (smooth_clock shape control).contDiffAt.inv (clock_positive shape control inside).ne'

theorem principal_identity (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < pos) :
    deriv fast pos * principal fast slow pos = slow pos := by
  by_cases zero : pos = 0
  · rw [zero, (shape.stationary 0).mpr (Or.inr rfl), control.zero, zero_mul]
  have ne := mt (shape.stationary pos).mp (not_or.mpr ⟨inside.ne', zero⟩)
  simp only [principal, clockRate, dslope_of_ne _ zero, slope_def_field, (shape.stationary 0).mpr (Or.inr rfl),
    control.zero, sub_zero, div_div_div_cancel_right₀ zero, inv_div]
  exact mul_div_cancel₀ _ ne

theorem wing_mem (unit : |side| = 1) (member : time ∈ Icc 0 cap) : side * time ∈ Icc (-cap) cap := by
  rw [mem_Icc, ← abs_le, abs_mul, unit, one_mul, abs_of_nonneg member.1]
  exact member.2

theorem Equation.wing_diff (eq : Equation fast slow eps bias path domain) (inside : side * time ∈ domain) :
    HasDerivAt (wing path side) (side * vector fast slow eps bias (side * time) (wing path side time)) time := by
  apply ((eq _ inside).comp time ((hasDerivAt_id' time).const_mul side)).congr_deriv
  rw [mul_one, mul_comm]; rfl

theorem Band.signed (band : Band slow cap low high) (unit : |side| = 1) (inside : time ∈ Icc 0 cap) :
    side * slow (side * time) ∈ Icc (low * time) (high * time) := by
  have eq := chord_mul slow 0 (side * time)
  rw [band.zero, sub_zero, sub_zero] at eq
  have same : side * slow (side * time) = dslope slow 0 (side * time) * time := by
    have sq : side ^ 2 = 1 := by rw [← sq_abs, unit, one_pow]
    rw [← eq, show side * (side * time * dslope slow 0 (side * time)) =
      side ^ 2 * (dslope slow 0 (side * time) * time) by ring, sq, one_mul]
  have bounds := band.slopes (wing_mem unit inside)
  rw [same]
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 inside.1, mul_le_mul_of_nonneg_right bounds.2 inside.1⟩

theorem Band.variation_control (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps)
    (small : |bias| ≤ scale * eps) (left : 0 ≤ start) (order : start ≤ stop) (right : stop ≤ cap)
    (regular : ContinuousOn actual (Icc start stop)) (smooth : ContinuousOn approx (Icc start stop))
    (first : MapsTo actual (Icc start stop) (Icc low high)) (second : MapsTo approx (Icc start stop) (Icc low high)) :
    RateControl (variation slow eps bias side actual approx) eps start stop cap (drift low high)
      (growth low high) (lossRate low scale) := by
  have lowPos := band.positive
  have highPos := lowPos.trans_le band.ordered
  have nonneg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans small) positive
  have den (time : ℝ) (mem : time ∈ Icc start stop) :
      actual time * approx time * eps ∈ Icc (low ^ 2 * eps) (high ^ 2 * eps) := by
    have before := first mem
    have after := second mem
    rw [sq, sq]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul before.1 after.1 lowPos.le (lowPos.le.trans before.1)) positive.le,
      mul_le_mul_of_nonneg_right (mul_le_mul before.2 after.2 (lowPos.le.trans after.1) highPos.le) positive.le⟩
  have compare (time : ℝ) (mem : time ∈ Icc start stop) :
      2 * (drift low high / eps) * time - lossRate low scale ≤ variation slow eps bias side actual approx time ∧
      variation slow eps bias side actual approx time ≤ 2 * (growth low high / eps) * time + lossRate low scale := by
    have sign := band.signed unit (show time ∈ Icc 0 cap from ⟨left.trans mem.1, mem.2.trans right⟩)
    have bounds := den time mem
    have divisor := (show 0 < low ^ 2 * eps by positivity).trans_le bounds.1
    have loss : |side * bias / (actual time * approx time * eps)| ≤ lossRate low scale := by
      rw [abs_div, abs_of_pos divisor, abs_mul, unit, one_mul]
      exact (div_le_div₀ (by positivity : 0 ≤ scale * eps) small (by positivity : 0 < low ^ 2 * eps)
        bounds.1).trans_eq (by unfold lossRate; field_simp)
    have lowBound := div_le_div₀ ((mul_nonneg lowPos.le (left.trans mem.1)).trans sign.1) sign.1 divisor bounds.2
    have highBound := div_le_div₀ (mul_nonneg highPos.le (left.trans mem.1)) sign.2
      (show 0 < low ^ 2 * eps by positivity) bounds.1
    have firstEq : 2 * (drift low high / eps) * time = low * time / (high ^ 2 * eps) := by
      unfold drift; ring
    have secondEq : 2 * (growth low high / eps) * time = high * time / (low ^ 2 * eps) := by
      unfold growth; ring
    rw [variation, sub_div, firstEq, secondEq]
    exact ⟨sub_le_sub lowBound (abs_le.mp loss).2, by linarith [(abs_le.mp loss).1]⟩
  refine ⟨positive, left, order, right, by unfold drift; positivity, by unfold growth; positivity,
    by unfold lossRate; positivity, ?_, fun _ mem => (compare _ mem).1, fun _ mem => (compare _ mem).2⟩
  have cont := band.smooth
  unfold variation
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · exact fun _ mem => ((show 0 < low ^ 2 * eps by positivity).trans_le (den _ mem).1).ne'

end LongestPeriod.Central

module

public import Canard.CentralEquation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Central
open Inward

def outwardRate (fast slow : ℝ → ℝ) (eps bias side : ℝ) (time value : ℝ) :=
  side * vector fast slow eps bias (side * time) value

structure Graph (fast slow : ℝ → ℝ) (eps bias side start stop low high : ℝ) (path : ℝ → ℝ) : Prop where
  bounded : MapsTo path (Icc start stop) (Icc low high)
  equation : ∀ time ∈ Icc start stop, HasDerivAt path (outwardRate fast slow eps bias side time (path time)) time

structure Trial (fast slow : ℝ → ℝ) (eps bias side start stop low high : ℝ) (path remainder : ℝ → ℝ) : Prop where
  bounded : MapsTo path (Icc start stop) (Icc low high)
  continuous : ContinuousOn remainder (Icc start stop)
  equation : ∀ time ∈ Icc start stop, HasDerivAt path
    (outwardRate fast slow eps bias side time (path time) - side * remainder time / (path time * eps)) time

def signedGap (eps side : ℝ) (actual approx : ℝ → ℝ) (time : ℝ) := side * eps * (actual time - approx time)

def forcing (bias target : ℝ) (approx remainder : ℝ → ℝ) (time : ℝ) :=
  (bias - target + remainder time) / approx time

def attenuation (eps cap low high scale : ℝ) :=
  Real.exp (lossRate low scale * cap) * Real.exp (-(drift low high / eps * cap ^ 2))

def massFloor (cap low high scale : ℝ) := floorBound (growth low high) (lossRate low scale) cap

def massCeiling (cap low high scale : ℝ) := massBound (drift low high) (lossRate low scale) cap

variable {fast slow actual approx remainder : ℝ → ℝ} {eps bias target side start stop cap low high scale error : ℝ}

theorem Graph.trial (graph : Graph fast slow eps bias side start stop low high actual) :
    Trial fast slow eps bias side start stop low high actual (fun _ => 0) :=
  ⟨graph.bounded, continuousOn_const, fun time mem => by simpa using graph.equation time mem⟩

theorem Graph.continuous (graph : Graph fast slow eps bias side start stop low high actual) :
    ContinuousOn actual (Icc start stop) := HasDerivAt.continuousOn graph.equation

theorem Trial.regular (trial : Trial fast slow eps target side start stop low high approx remainder) :
    ContinuousOn approx (Icc start stop) := HasDerivAt.continuousOn trial.equation

theorem Trial.forcing_continuous (trial : Trial fast slow eps target side start stop low high approx remainder)
    (pos : 0 < low) (bias : ℝ) : ContinuousOn (forcing bias target approx remainder) (Icc start stop) :=
  (continuousOn_const.add trial.continuous).div trial.regular fun _ mem => (pos.trans_le (trial.bounded mem).1).ne'

theorem Graph.response (graph : Graph fast slow eps bias side start stop low high actual)
    (trial : Trial fast slow eps target side start stop low high approx remainder)
    (unit : |side| = 1) (pos : 0 < low) (positive : 0 < eps) :
    ∀ time ∈ Icc start stop, HasDerivAt (signedGap eps side actual approx)
      (variation slow eps bias side actual approx time * signedGap eps side actual approx time +
        forcing bias target approx remainder time) time := by
  intro time member
  have act := (pos.trans_le (graph.bounded member).1).ne'
  have test := (pos.trans_le (trial.bounded member).1).ne'
  apply (((graph.equation time member).fun_sub (trial.equation time member)).const_mul (side * eps)).congr_deriv
  simp only [outwardRate, vector, variation, forcing, signedGap]
  field_simp
  rcases eq_or_eq_neg_of_abs_eq unit with rfl | rfl <;> ring

theorem Graph.gaussian (graph : Graph fast slow eps bias side start stop low high actual)
    (trial : Trial fast slow eps target side start stop low high approx remainder)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (left : 0 ≤ start) (order : start ≤ stop) (right : stop ≤ cap)
    (bound : ∀ time ∈ Icc start stop, |bias - target + remainder time| ≤ eps * error) :
    |actual start - approx start| ≤ Real.exp (lossRate low scale * cap) *
      Real.exp (-(drift low high / eps * (stop ^ 2 - start ^ 2))) * |actual stop - approx stop| +
      massCeiling cap low high scale * (eps / (start + √eps)) * (error / low) := by
  have ctrl := band.variation_control unit positive small left order right graph.continuous trial.regular
    graph.bounded trial.bounded
  have estimate : ∀ time ∈ Icc start stop, |forcing bias target approx remainder time| ≤ eps * error / low := by
    intro time member
    have range := (trial.bounded member).1
    rw [forcing, abs_div, abs_of_pos (band.positive.trans_le range)]
    exact div_le_div₀ ((abs_nonneg _).trans (bound _ member)) (bound _ member) band.positive range
  have result := ctrl.gaussian (trial.forcing_continuous band.positive bias) estimate
    (graph.response trial unit band.positive positive)
  simp only [signedGap, abs_mul, unit, one_mul, abs_of_pos positive] at result
  apply le_of_mul_le_mul_left _ positive
  unfold massCeiling
  convert result using 1
  ring

theorem Graph.origin (graph : Graph fast slow eps bias side 0 cap low high actual)
    (trial : Trial fast slow eps target side 0 cap low high approx remainder)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (long : √eps ≤ cap) (bound : ∀ time ∈ Icc 0 cap, |remainder time| ≤ error)
    {sign : ℝ} (direction : |sign| = 1) (margin : error ≤ sign * (bias - target)) :
    sign * signedGap eps side actual approx 0 ≤ attenuation eps cap low high scale * eps * |actual cap - approx cap| -
      massFloor cap low high scale * √eps * ((sign * (bias - target) - error) / high) := by
  let rate := variation slow eps bias side actual approx
  let input := forcing bias target approx remainder
  let level := (sign * (bias - target) - error) / high
  have pos := band.positive
  have highPos := pos.trans_le band.ordered
  have nonneg := div_nonneg (sub_nonneg.mpr margin) highPos.le
  have ctrl := band.variation_control unit positive small le_rfl band.length.le le_rfl graph.continuous
    trial.regular graph.bounded trial.bounded
  have cont := trial.forcing_continuous band.positive bias
  have kernelCont := kernel_continuous band.length.le ctrl.regular
  have same := recover band.length.le ctrl.regular cont (graph.response trial unit band.positive positive)
  have big (time : ℝ) (member : time ∈ Icc 0 cap) : level ≤ sign * input time := by
    have abs : |sign * remainder time| ≤ error := by rw [abs_mul, direction, one_mul]; exact bound _ member
    have lower : sign * (bias - target) - error ≤ sign * (bias - target + remainder time) := by
      linarith [(abs_le.mp abs).1]
    have good := trial.bounded member
    unfold input forcing
    rw [← mul_div_assoc]
    exact div_le_div₀ ((sub_nonneg.mpr margin).trans lower) lower (pos.trans_le good.1) good.2
  have lowIntegral := intervalIntegral.integral_mono_on band.length.le
    ((kernelCont.mul (continuousOn_const (c := level))).intervalIntegrable_of_Icc (μ := volume) band.length.le)
    ((continuousOn_const (c := sign) |>.mul (kernelCont.mul cont)).intervalIntegrable_of_Icc band.length.le)
    (fun time mem => (mul_le_mul_of_nonneg_left (big time mem) (kernel_pos rate 0 time).le).trans_eq
      (mul_left_comm _ _ _))
  simp only [Pi.mul_apply] at lowIntegral
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at lowIntegral
  have weighted := (mul_le_mul_of_nonneg_right (ctrl.mass_lower long) nonneg).trans lowIntegral
  have decay : kernel rate 0 cap ≤ attenuation eps cap low high scale := by
    simpa [attenuation, rate] using ctrl.peak (right_mem_Icc.mpr band.length.le)
  have tail : sign * (kernel rate 0 cap * signedGap eps side actual approx cap) ≤
      attenuation eps cap low high scale * eps * |actual cap - approx cap| := by
    apply (le_abs_self _).trans
    simp only [signedGap, abs_mul, direction, unit, abs_of_pos (kernel_pos _ _ _), abs_of_pos positive, one_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right decay positive.le) (abs_nonneg _)
  rw [same, mul_sub]
  exact sub_le_sub tail weighted

end LongestPeriod.Central

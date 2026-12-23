module

public import Canard.TailScale

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage.Tail
open Driven

abbrev Coeff := ℝ × ℝ × ℝ

def weighted (mark shrink factor first second : ℝ) : Coeff :=
  (2 * (1 - shrink) * first / mark, 2 * (1 - shrink) * second / mark, factor ^ 3 * first / mark ^ 2)

def coefficients (fast slow : ℝ → ℝ) (fold radius mark delta time : ℝ) : Coeff :=
  let factor := scale radius mark delta time
  let shift := delta * abscissa radius mark delta time
  weighted mark (ratio radius mark delta) factor (factor * (phi fast fold shift)⁻¹)
    (factor * (-slow (fold + shift) / phi fast fold shift))

def limiting (mark time : ℝ) : Coeff :=
  (4 * (1 - time) / mark, 4 * (1 - time) / mark, 2 * (1 - time) ^ 4 / mark ^ 2)

variable {fast slow : ℝ → ℝ} {fold height lower upper radius mark delta bias : ℝ}

theorem limit_value (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (radius mark time : ℝ) : coefficients fast slow fold radius mark 0 time = limiting mark time := by
  simp only [coefficients, ratio, scale, zero_mul, zero_div, Real.sqrt_zero, sub_zero, mul_one,
    shape.phi_zero units, add_zero, units.2, weighted, limiting]
  ext <;> ring

theorem positive_phi (width : 0 < delta) (box : ExitBox fast slow fold delta bias (radius / delta)) :
    ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift := by
  intro shift mem
  have real := box.curve (shift / delta) (by
    rw [abs_of_nonneg (div_nonneg mem.1 width.le)]
    exact div_le_div_of_nonneg_right mem.2 width.le)
  rw [mul_div_cancel₀ _ width.ne'] at real
  exact (by norm_num : (0 : ℝ) < 2/5).trans_le real.1

structure Encoding (fast slow : ℝ → ℝ) (fold radius mark : ℝ) (drive : ℝ → Signal Coeff) : Prop where
  continuous : Continuous drive
  zero : ∀ time : Window, drive 0 time = limiting mark time
  value : ∀ delta, 0 < delta → delta * mark < radius → ∀ time : Window,
    drive delta time = coefficients fast slow fold radius mark delta time

theorem encode (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : 0 < radius) (high : 0 < mark)
    (regular : ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift) :
    ∃ drive, Encoding fast slow fold radius mark drive := by
  let factor := fun point : ℝ × Window => scale radius mark point.1 point.2
  let sample := fun point : ℝ × Window =>
    (projIcc 0 radius positive.le (point.1 * abscissa radius mark point.1 point.2) : ℝ)
  have cont : Continuous factor := by unfold factor scale ratio; fun_prop
  have valid (point) : sample point ∈ Icc 0 radius := (projIcc _ _ positive.le _).property
  have off (point) (nonzero : factor point ≠ 0) : ContinuousAt sample point :=
    continuous_projIcc.subtype_val.continuousAt.comp (f := fun arg : ℝ × Window =>
      arg.1 * abscissa radius mark arg.1 arg.2)
      (continuousAt_fst.mul (continuousAt_const.div (cont.continuousAt.pow 2) (pow_ne_zero 2 nonzero)))
  have first := weighted_continuous cont isCompact_Icc valid
    (weight := fun shift => (phi fast fold shift)⁻¹)
    (shape.phi_smooth.continuous.continuousOn.inv₀ (fun _ mem => (regular _ mem).ne')) off
  have slowCont : Continuous fun shift => -slow (fold + shift) :=
    (control.smooth.continuous.comp (continuous_const.add continuous_id)).neg
  have second := weighted_continuous cont isCompact_Icc valid
    (weight := fun shift => -slow (fold + shift) / phi fast fold shift)
    (slowCont.continuousOn.div shape.phi_smooth.continuous.continuousOn (fun _ mem => (regular _ mem).ne')) off
  let entries := fun point : ℝ × Window => weighted mark (ratio radius mark point.1) (factor point)
    (factor point * (phi fast fold (sample point))⁻¹)
    (factor point * (-slow (fold + sample point) / phi fast fold (sample point)))
  have combined : Continuous entries := by
    have front : Continuous fun point : ℝ × Window => 2 * (1 - ratio radius mark point.1) := by
      unfold ratio; fun_prop
    exact ((front.mul first).div_const mark).prodMk (((front.mul second).div_const mark).prodMk
      (((cont.pow 3).mul first).div_const (mark ^ 2)))
  let drive := (⟨entries, combined⟩ : C(ℝ × Window, Coeff)).curry
  have agrees (delta : ℝ) (time : Window)
      (inside : delta * abscissa radius mark delta time ∈ Icc 0 radius) :
      drive delta time = coefficients fast slow fold radius mark delta time := by
    change entries (delta, time) = _
    have same : sample (delta, time) = delta * abscissa radius mark delta time := by
      simp [sample, projIcc_of_mem positive.le inside]
    unfold entries
    rw [same]
    rfl
  refine ⟨drive, drive.continuous, fun time => (agrees 0 time (by simp [positive.le])).trans
    (limit_value shape units radius mark time), ?_⟩
  intro width pos narrow time
  apply agrees
  obtain ⟨left, right⟩ := range positive high pos (ratio_range positive high pos narrow) time.2
  exact ⟨mul_nonneg pos.le (high.le.trans left),
    (mul_le_mul_of_nonneg_left right pos.le).trans_eq (mul_div_cancel₀ _ pos.ne')⟩

end LongestPeriod.Passage.Tail

module

public import Canard.EarlyExit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

def Sample.scaled (sample : Sample) (fold height time : ℝ) :=
  (sample.leftGraph (height + sample.delta ^ 2 * time) - fold) / sample.delta

namespace Valid
variable {fast slow : ℝ → ℝ} {fold height lower upper level time : ℝ} {sample : Sample}
  (valid : Valid fast slow lower upper sample)
include valid

theorem left_inner (inside : level ∈ Ioo sample.bottom sample.top) :
    sample.leftTime level ∈ Ioo 0 sample.peak := by
  obtain ⟨mem, hit⟩ := valid.left_reading (Ioo_subset_Icc_self inside)
  have rising := valid.turns.rises
  exact ⟨(rising.lt_iff_lt (left_mem_Icc.mpr valid.turns.inside.1.le) mem).mp (inside.1.trans_eq hit.symm),
    (rising.lt_iff_lt mem (right_mem_Icc.mpr valid.turns.inside.1.le)).mp (hit.trans_lt inside.2)⟩

theorem left_speed (control : H2 slow fold lower upper) (inside : level ∈ Ioo sample.bottom sample.top) :
    0 < sample.bias - slow (sample.leftGraph level) :=
  sub_pos.mpr ((control.sign valid.member valid.turns.root _).1 (valid.turns.left _ (valid.left_inner inside)))

theorem left_derivative (control : H2 slow fold lower upper) (inside : level ∈ Ioo sample.bottom sample.top) :
    HasDerivAt sample.leftGraph (approachRate fast slow sample.eps sample.bias sample.leftGraph level) level := by
  have vertical : Continuous (altitude sample.path) := valid.turns.sol.continuous.snd
  have cont : ContinuousOn sample.leftTime (Icc sample.bottom sample.top) := continuous_branch isCompact_Icc
    vertical valid.turns.rises.injOn (fun _ mem => (valid.left_reading mem).1) (fun _ mem => (valid.left_reading mem).2)
  have near := Icc_mem_nhds inside.1 inside.2
  have reg : HasDerivAt (altitude sample.path) (sample.eps * (sample.bias - slow (sample.leftGraph level)))
      (sample.leftTime level) := valid.turns.sol.vertical _
  have diff := HasDerivAt.of_local_left_inverse (cont.continuousAt near) reg
    (mul_pos valid.turns.positive (valid.left_speed control inside)).ne'
    (Eventually.mono near fun _ mem => (valid.left_reading mem).2)
  have horiz : HasDerivAt (abscissa sample.path) (altitude sample.path (sample.leftTime level) -
      fast (sample.leftGraph level)) (sample.leftTime level) := valid.turns.sol.horizontal _
  apply (horiz.comp level diff).congr_deriv
  rw [(valid.left_reading (Ioo_subset_Icc_self inside)).2, approachRate, div_eq_mul_inv]

theorem scaled_derivative (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (inside : height + sample.delta ^ 2 * time ∈ Ioo sample.bottom sample.top) :
    HasDerivAt (sample.scaled fold height)
      (slope fast slow fold (inner sample.delta sample.bias) time (sample.scaled fold height time)) time := by
  have diff := (valid.left_derivative control inside).comp time
    (((hasDerivAt_id' time).const_mul (sample.delta ^ 2)).const_add height)
  apply ((diff.sub_const fold).div_const sample.delta).congr_deriv
  have pos := valid.delta_pos
  rw [slope_scale shape pos, Sample.scaled]
  dsimp only
  rw [mul_div_cancel₀ _ pos.ne', add_sub_cancel,
    approachRate, ← valid.delta_cube, graphSlope, density]
  dsimp only
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

end Valid
end LongestPeriod.Competitor

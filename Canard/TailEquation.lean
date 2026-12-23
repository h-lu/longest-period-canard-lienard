module

public import Canard.Retimed

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage.Tail
open Driven

theorem cancellation {mark factor shrink curvature drift bias level timeCost : ℝ}
    (high : 0 < mark) (pos : 0 < factor) (bend : 0 < curvature) (up : 0 < bias - drift)
    (after : 0 < level) :
    let values := weighted mark shrink factor (factor * curvature⁻¹) (factor * (-drift / curvature))
    let output := field (bias, values, level, timeCost)
    let numerator := level + (mark / factor ^ 2) ^ 2 * curvature
    numerator / (bias - drift) * output.1 = 2 * mark * (1 - shrink) / factor ^ 3 ∧
      (bias - drift)⁻¹ * output.1 = output.2 := by
  intro values output numerator
  have above : 0 < numerator := by unfold numerator; positivity
  have factorization : 1 + values.2.2 * level = factor ^ 4 / (mark ^ 2 * curvature) * numerator := by
    unfold values weighted numerator
    dsimp only
    field_simp
    ring
  have first : values.2.1 + bias * values.1 = (bias - drift) * values.1 := by
    unfold values weighted
    dsimp only
    field_simp
    ring
  change numerator / (bias - drift) * ((values.2.1 + bias * values.1) / (1 + values.2.2 * level)) = _ ∧
    (bias - drift)⁻¹ * ((values.2.1 + bias * values.1) / (1 + values.2.2 * level)) = values.1 / (1 + values.2.2 * level)
  rw [first, factorization]
  constructor
  · change numerator / (bias - drift) * ((bias - drift) * (2 * (1 - shrink) * (factor * curvature⁻¹) / mark) /
      (factor ^ 4 / (mark ^ 2 * curvature) * numerator)) = _
    field_simp
  · rw [← mul_div_assoc, inv_mul_cancel_left₀ up.ne']

variable {fast slow : ℝ → ℝ} {fold radius mark delta bias time : ℝ}
  {drive : ℝ → Signal Coeff} {start : Plane} {path : ℝ → Plane}

structure ScaleData (fast slow : ℝ → ℝ) (fold radius mark delta bias : ℝ) : Prop where
  positive : 0 < radius
  high : 0 < mark
  width : 0 < delta
  below : delta * mark < radius
  box : ExitBox fast slow fold delta bias (radius / delta)

namespace ScaleData

variable (data : ScaleData fast slow fold radius mark delta bias)
include data

theorem small : ratio radius mark delta ∈ Ioo 0 1 := ratio_range data.positive data.high data.width data.below

theorem bounded (mem : time ∈ Window) : |abscissa radius mark delta time| ≤ radius / delta := by
  obtain ⟨lo, hi⟩ := range data.positive data.high data.width data.small mem
  rwa [abs_of_pos (data.high.trans_le lo)]

theorem identity (mem : time ∈ Window) (point : Plane) (after : 0 < point.1) :
    let coord := abscissa radius mark delta time
    let output := field (bias, coefficients fast slow fold radius mark delta time, point)
    0 < output.1 ∧ slope fast slow fold (inner delta bias) point.1 coord * output.1 = velocity radius mark delta time ∧
      (speed slow fold (inner delta bias) coord)⁻¹ * output.1 = output.2 := by
  intro coord output
  have speedPos := (by norm_num : (0 : ℝ) < 1/2).trans_le (data.box.drift _ (data.bounded mem)).1
  have bend := (by norm_num : (0 : ℝ) < 2/5).trans_le (data.box.curve _ (data.bounded mem)).1
  have identities := cancellation (shrink := ratio radius mark delta) (timeCost := point.2)
    (bias := bias) (drift := slow (fold + delta * coord)) data.high (scale_pos data.small mem) bend speedPos after
  have eq : slope fast slow fold (inner delta bias) point.1 coord * output.1 = velocity radius mark delta time := by
    unfold slope numerator inner
    rw [one_mul, zero_add]
    exact identities.1
  refine ⟨?_, eq, identities.2⟩
  have gt : 0 < slope fast slow fold (inner delta bias) point.1 coord := by
    refine div_pos ?_ speedPos
    change 0 < 0 + 1 * point.1 + coord ^ 2 * phi fast fold (delta * coord)
    exact add_pos_of_pos_of_nonneg (by simpa using after) (mul_nonneg (sq_nonneg _) bend.le)
  exact pos_of_mul_pos_right (eq.trans_gt (velocity_pos data.high data.small mem)) gt.le

theorem lift (encoding : Encoding fast slow fold radius mark drive)
    (curve : Curve field tube (bias, drive delta, start) path) :
    Retimed fast slow fold delta bias (radius / delta) (abscissa radius mark delta)
      (fun arg => (path arg).1) (fun arg => (path arg).2) := by
  let point := fun time => (bias, drive delta (clamp time), path time)
  let output := fun time => field (point time)
  have left (arg : ℝ) (inside : arg ∈ Window) : HasDerivAt (fun time => (path time).1) (output arg).1 arg :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt arg (curve.diff _ inside)
  have right (arg : ℝ) (inside : arg ∈ Window) : HasDerivAt (fun time => (path time).2) (output arg).2 arg :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt arg (curve.diff _ inside)
  have cont : ContinuousOn output Window := field_smooth.continuousOn.comp
    (f := point) (continuousOn_const.prodMk (((drive delta).continuous.comp clamp_cont).continuousOn.prodMk
      (HasDerivAt.continuousOn curve.diff))) (fun _ mem => curve.inside _ mem)
  have value (arg : ℝ) (inside : arg ∈ Window) : output arg =
      field (bias, coefficients fast slow fold radius mark delta arg, path arg) := by
    unfold output point
    rw [encoding.value delta data.width data.below, clamp_mem inside]
  have identities := fun arg (mem : arg ∈ Window) => data.identity mem (path arg) (curve.inside arg mem).1
  refine ⟨(curve.inside 0 (left_mem_Icc.mpr zero_le_one)).1.le,
    cont.fst.congr (fun _ mem => (left _ mem).deriv), ?_, fun _ mem => (left _ mem).differentiableAt,
    ?_, ?_, fun _ mem => data.bounded mem, ?_, at_one data.positive data.high data.width⟩
  · intro arg mem
    rw [(left _ mem).deriv, value arg mem]
    exact (identities arg mem).1
  · intro arg mem
    rw [(left _ mem).deriv, value arg mem, (identities arg mem).2.1]
    exact abscissa_diff data.small mem
  · intro arg mem
    rw [(left _ mem).deriv, value arg mem, (identities arg mem).2.2, ← value arg mem]
    exact right arg mem
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) (HasDerivAt.continuousOn fun _ mem => abscissa_diff data.small mem)
    intro arg mem
    rw [(abscissa_diff data.small (interior_subset mem)).deriv]
    exact velocity_pos data.high data.small (interior_subset mem)

end ScaleData
end LongestPeriod.Passage.Tail

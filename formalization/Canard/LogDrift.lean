module

public import Canard.PulseMass
public import Canard.ImplicitSection

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage
open Inward

def logChange (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  delta * deriv slow (fold + delta * path (-depth)) * slope fast slow fold (inner delta bias) (-depth) (path (-depth)) /
    driftAt slow fold delta bias path depth

def linearRate (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  deriv (slope fast slow fold (inner delta bias) level) (path level)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias base cap start stop depth level coord : ℝ}

theorem numerator_partial (shape : H1 fast fold height) (delta bias level coord : ℝ) :
    HasDerivAt (numerator fast fold (inner delta bias) level)
      (coord * bend fast fold (fold + delta * coord)) coord := by
  by_cases zero : delta = 0
  · subst delta
    have diff := (((hasDerivAt_id' coord).pow 2).mul_const (phi fast fold 0)).const_add level
    rw [show numerator fast fold (inner 0 bias) level = fun arg => level + arg ^ 2 * phi fast fold 0 by
      funext arg; simp [numerator, inner]]
    simp only [zero_mul, add_zero, bend, dslope_same]
    refine diff.congr_deriv ?_
    simp only [phi, add_zero, dslope_same, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    linarith only [congrArg (fun num => coord * num) (chord_center shape.smooth fold)]
  have formula : numerator fast fold (inner delta bias) level = fun value =>
      level + (height - fast (fold + delta * value)) / delta ^ 2 := by
    funext value
    simp only [numerator, inner, zero_add, one_mul, shape.fold_expand, sub_sub_cancel, mul_pow]
    field_simp
  rw [formula]
  have diff := (shape.diff (fold + delta * coord)).hasDerivAt.comp coord
    (((hasDerivAt_id' coord).const_mul delta).const_add fold)
  apply (((diff.const_sub height).div_const (delta ^ 2)).const_add level).congr_deriv
  have chord := chord_mul (deriv fast) fold (fold + delta * coord)
  rw [add_sub_cancel_left, (shape.stationary fold).mpr (Or.inl rfl), sub_zero] at chord
  unfold bend
  rw [← chord]
  field_simp

theorem speed_partial (control : H2 slow fold lower upper) (delta bias coord : ℝ) :
    HasDerivAt (speed slow fold (inner delta bias)) (-(deriv slow (fold + delta * coord) * delta)) coord := by
  have diff := ((contDiff_infty_iff_deriv.mp control.smooth).1 (fold + delta * coord)).hasDerivAt.comp coord
    (((hasDerivAt_id' coord).const_mul delta).const_add fold)
  exact (diff.const_sub bias).congr_deriv (by ring)

theorem linearRate_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (good : 0 < driftAt slow fold delta bias path depth) :
    linearRate fast slow fold delta bias path (-depth) = responseRate fast slow fold delta bias path depth +
      logChange fast slow fold delta bias path depth := by
  have diff := (numerator_partial shape delta bias (-depth) (path (-depth))).fun_div
    (speed_partial control delta bias (path (-depth))) good.ne'
  unfold linearRate slope
  rw [diff.deriv]
  unfold responseRate logChange slope driftAt
  unfold driftAt at good
  field_simp
  ring

theorem trace_rhs (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (good : 0 < speed slow fold (inner delta bias) coord) (level : ℝ) :
    I41.trace2 (fderiv ℝ (fun point => rhs fast slow fold (inner delta bias, point)) (level, coord)) =
      deriv (slope fast slow fold (inner delta bias) level) coord := by
  have smooth := (rhs_smooth shape control).contDiffAt ((domain_open control).mem_nhds
    (show (inner delta bias, level, coord) ∈ domain slow fold from good))
  have pair : ContDiffAt ℝ ∞ (fun point => rhs fast slow fold (inner delta bias, point)) (level, coord) :=
    smooth.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have diff := (pair.differentiableAt (by simp)).hasFDerivAt
  have first := diff.fst.comp_hasDerivAt level ((hasDerivAt_id' level).prodMk (hasDerivAt_const level coord))
  have zero := first.unique (hasDerivAt_const level (1 : ℝ))
  have last := diff.snd.comp_hasDerivAt coord ((hasDerivAt_const coord level).prodMk (hasDerivAt_id' coord))
  exact (congrArg (fun num => num + _) zero).trans ((zero_add _).trans last.deriv.symm)

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
include arc box

theorem drift_log (control : H2 slow fold lower upper) (mem : depth ∈ Icc 0 cap) :
    HasDerivAt (fun point => Real.log (driftAt slow fold delta bias path point))
      (logChange fast slow fold delta bias path depth) depth := by
  have step := (arc.equation (-depth) ⟨neg_le_neg mem.2, neg_nonpos.mpr mem.1⟩).comp depth
    (hasDerivAt_id' depth).neg
  have diff := (speed_partial control delta bias (path (-depth))).comp depth step
  exact (diff.log (arc.drift_pos box mem).ne').congr_deriv (by
    simp only [Function.comp_apply, driftAt, logChange]; ring)

theorem change_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (logChange fast slow fold delta bias path) (Icc 0 cap) := by
  have speedCont := arc.drift_continuous control
  have pos (point) (mem : point ∈ Icc 0 cap) := (arc.drift_pos box mem).ne'
  have diff := control.smooth.continuous_deriv (by simp)
  have regular := shape.phi_smooth.continuous
  have cont := arc.depth_continuous
  refine ContinuousOn.div₀ (ContinuousOn.mul ?_ (ContinuousOn.div₀ ?_ speedCont pos)) speedCont pos
  · exact continuousOn_const.mul (diff.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul cont)))
  · exact (continuousOn_const.add (continuousOn_const.mul continuous_neg.continuousOn)).add
      ((cont.pow 2).mul (regular.comp_continuousOn (continuousOn_const.mul cont)))

theorem exponential_split (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) :
    Real.exp (∫ level in (-start)..(-stop), linearRate fast slow fold delta bias path level) =
      kernel (responseRate fast slow fold delta bias path) start stop *
        (driftAt slow fold delta bias path start / driftAt slow fold delta bias path stop) := by
  have sub := uIcc_subset_Icc last first
  have reg := ((arc.response_continuous box shape control).mono sub).intervalIntegrable (μ := volume)
  have other := ((arc.change_continuous box shape control).mono sub).intervalIntegrable (μ := volume)
  have same := intervalIntegral.integral_congr (a := stop) (b := start) (μ := volume)
    (f := fun point => linearRate fast slow fold delta bias path (-point))
    (g := fun point => responseRate fast slow fold delta bias path point + logChange fast slow fold delta bias path point)
    (fun _ mem => linearRate_eq shape control (arc.drift_pos box (sub mem)))
  rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_add reg other,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ mem => arc.drift_log box control (sub mem)) other,
    intervalIntegral.integral_symm start stop] at same
  rw [same, Real.exp_add, Real.exp_sub, Real.exp_log (arc.drift_pos box first), Real.exp_log (arc.drift_pos box last)]
  rfl

end Crossing
end LongestPeriod.Passage

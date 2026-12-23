module

public import Canard.DensityJet

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def chordFirst (func : ℝ → ℝ) (base pos : ℝ) := deriv (fun arg => dslope func arg pos) base

variable {func low high flux : ℝ → ℝ} {family : ℝ → ℝ → ℝ} {delta time rate speed change : ℝ}

theorem chord_family (smooth : ContDiff ℝ ∞ (fun point : Plane => family point.1 point.2)) :
    ContDiff ℝ ∞ (fun point : Sample => dslope (family point.1.1) point.1.2 point.2) := by
  have reg : ContDiff ℝ ∞ (fun point : Plane => deriv (family point.1) point.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := family) smooth.contDiffAt
  let param := fun data : Sample × ℝ => (data.1.1.1, data.1.1.2 + data.2 * (data.1.2 - data.1.1.2))
  have lift := reg.comp (show ContDiff ℝ ∞ param by unfold param; fun_prop)
  have fixed (bias : ℝ) : ContDiff ℝ ∞ (family bias) := smooth.comp (f := fun arg => (bias, arg)) (by fun_prop)
  simp_rw [dslope_integral (fixed _)]
  exact lift.parametric_intervalIntegral

theorem chord_first_family (smooth : ContDiff ℝ ∞ (fun point : Plane => family point.1 point.2)) :
    ContDiff ℝ ∞ (fun point : Sample => chordFirst (family point.1.1) point.1.2 point.2) := by
  let swap := fun point : Sample => ((point.1.1, point.2), point.1.2)
  have joint := (chord_family smooth).comp (show ContDiff ℝ ∞ swap by unfold swap; fun_prop)
  have reg : ContDiff ℝ ∞ (fun point : Sample => chordFirst (family point.1.1) point.2 point.1.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := fun pair : Plane => fun arg =>
      dslope (family pair.1) arg pair.2) joint.contDiffAt
  exact reg.comp (show ContDiff ℝ ∞ swap by unfold swap; fun_prop)

theorem moving_chord (smooth : ContDiff ℝ ∞ func) (first : HasDerivAt low rate time)
    (second : HasDerivAt high speed time) :
    HasDerivAt (fun arg => dslope func (low arg) (high arg))
      (rate * chordFirst func (low time) (high time) + speed * deriv (dslope func (low time)) (high time)) time := by
  let joint := fun pair : Plane => dslope func pair.1 pair.2
  let linear := fderiv ℝ joint (low time, high time)
  have reg : HasFDerivAt joint linear (low time, high time) :=
    ((smooth_chord smooth).differentiable (by simp) _).hasFDerivAt
  have one : HasDerivAt (fun arg => dslope func arg (high time)) (linear (1, 0)) (low time) :=
    reg.comp_hasDerivAt (l := joint) (low time) ((hasDerivAt_id' (low time)).prodMk (hasDerivAt_const _ (high time)))
  have two : HasDerivAt (dslope func (low time)) (linear (0, 1)) (high time) :=
    reg.comp_hasDerivAt (l := joint) (high time) ((hasDerivAt_const _ (low time)).prodMk (hasDerivAt_id' (high time)))
  refine (reg.comp_hasDerivAt (l := joint) time (first.prodMk second)).congr_deriv ?_
  rw [chordFirst, one.deriv, two.deriv, show (rate, speed) = rate • ((1, 0) : Plane) + speed • ((0, 1) : Plane) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem chord_transport (smooth : ContDiff ℝ ∞ func) (first : HasDerivAt low (-(delta ^ 2)) time)
    (second : HasDerivAt high speed time) (flow : HasDerivAt flux rate time)
    (start : delta * rate = change) (along : delta * flux time * speed = (high time - low time) * change) :
    HasDerivAt (fun arg => delta * flux arg * dslope func (low arg) (high arg))
      (change * deriv func (high time) - delta ^ 3 * flux time * chordFirst func (low time) (high time)) time := by
  refine ((flow.const_mul delta).fun_mul (moving_chord smooth first second)).congr_deriv ?_
  rw [start, chord_deriv smooth (low time), mul_add (delta * flux time), ← mul_assoc (delta * flux time) speed, along]
  ring

end LongestPeriod.Passage

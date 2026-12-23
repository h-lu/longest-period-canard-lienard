module

public import Canard.Times
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

variable {func fast slow : ℝ → ℝ} {fold height lower upper : ℝ}

theorem dslope_integral (smooth : ContDiff ℝ ∞ func) (base pos : ℝ) :
    dslope func base pos = ∫ time in (0 : ℝ)..1, deriv func (base + time * (pos - base)) := by
  by_cases same : pos = base
  · simp [same, dslope_same, intervalIntegral.integral_const]
  obtain ⟨diff, reg⟩ := contDiff_infty_iff_deriv.mp smooth
  have step : ∀ time ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun part => func (base + part * (pos - base)))
      (deriv func (base + time * (pos - base)) * (pos - base)) time := by
    intro time _
    have arg := (((hasDerivAt_id' time).mul_const (pos - base)).const_add base)
    rw [one_mul] at arg
    exact (diff _).hasDerivAt.comp time arg
  have cont : Continuous (fun time => deriv func (base + time * (pos - base)) * (pos - base)) := by
    have := reg.continuous
    fun_prop
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt step (cont.intervalIntegrable _ _)
  rw [dslope_of_ne _ same, slope_def_field, div_eq_iff (sub_ne_zero.mpr same)]
  simpa [intervalIntegral.integral_mul_const] using result.symm

theorem smooth_chord (smooth : ContDiff ℝ ∞ func) :
    ContDiff ℝ ∞ (fun pair : ℝ × ℝ => dslope func pair.1 pair.2) := by
  have reg := (contDiff_infty_iff_deriv.mp smooth).2
  have family : ContDiff ℝ ∞ (fun data : (ℝ × ℝ) × ℝ =>
      deriv func (data.1.1 + data.2 * (data.1.2 - data.1.1))) := by fun_prop
  simp_rw [dslope_integral smooth]
  exact family.parametric_intervalIntegral

theorem smooth_dslope (smooth : ContDiff ℝ ∞ func) (base : ℝ) :
    ContDiff ℝ ∞ (dslope func base) :=
  (smooth_chord smooth).comp (f := fun pos => (base, pos)) (by fun_prop)

theorem chord_mul (func : ℝ → ℝ) (base pos : ℝ) :
    (pos - base) * dslope func base pos = func pos - func base := sub_smul_dslope func base pos

theorem smooth_clock (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContDiff ℝ ∞ (clockRate fast slow) :=
  (smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 0).fun_div (smooth_dslope control.smooth 0)
    fun pos => (control.divided_pos pos).ne'

theorem chord_deriv (smooth : ContDiff ℝ ∞ func) (base : ℝ) :
    deriv func = fun pos => dslope func base pos + (pos - base) * deriv (dslope func base) pos := by
  have reg := (contDiff_infty_iff_deriv.mp (smooth_dslope smooth base)).1
  funext pos
  have step := ((hasDerivAt_id' pos).sub_const base).fun_mul (reg pos).hasDerivAt
  simp only [chord_mul, one_mul] at step
  exact (((contDiff_infty_iff_deriv.mp smooth).1 pos).hasDerivAt.sub_const (func base)).unique step

theorem chord_center (smooth : ContDiff ℝ ∞ func) (base : ℝ) :
    2 * deriv (dslope func base) base = deriv (deriv func) base := by
  obtain ⟨diff, reg⟩ := contDiff_infty_iff_deriv.mp (smooth_dslope smooth base)
  have step := (diff base).hasDerivAt.fun_add (((hasDerivAt_id' base).sub_const base).fun_mul
    ((contDiff_infty_iff_deriv.mp reg).1 base).hasDerivAt)
  rw [chord_deriv smooth base, step.deriv]
  ring

theorem chord_second (smooth : ContDiff ℝ ∞ func) (base : ℝ) :
    3 * deriv (deriv (dslope func base)) base = deriv (deriv (deriv func)) base := by
  obtain ⟨diff, reg⟩ := contDiff_infty_iff_deriv.mp (smooth_dslope smooth base)
  obtain ⟨next, more⟩ := contDiff_infty_iff_deriv.mp reg
  have second : deriv (deriv func) = fun pos => 2 * deriv (dslope func base) pos +
      (pos - base) * deriv (deriv (dslope func base)) pos := by
    funext pos
    have step := (diff pos).hasDerivAt.fun_add (((hasDerivAt_id' pos).sub_const base).fun_mul
      (next pos).hasDerivAt)
    rw [chord_deriv smooth base, step.deriv]
    ring
  have step := ((next base).hasDerivAt.const_mul 2).fun_add (((hasDerivAt_id' base).sub_const base).fun_mul
    ((contDiff_infty_iff_deriv.mp more).1 base).hasDerivAt)
  rw [second, step.deriv]
  ring

def phi (fast : ℝ → ℝ) (fold offset : ℝ) := -dslope (dslope fast fold) fold (fold + offset)

theorem H1.phi_smooth (shape : H1 fast fold height) : ContDiff ℝ ∞ (phi fast fold) := by
  have smooth := smooth_dslope (smooth_dslope shape.smooth fold) fold
  unfold phi
  fun_prop

theorem H1.phi_zero (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    phi fast fold 0 = 1 / 2 := by
  simp only [phi, add_zero, dslope_same]
  linarith [chord_center shape.smooth fold, units.1]

theorem H1.phi_deriv (shape : H1 fast fold height) :
    deriv (phi fast fold) 0 = -deriv (deriv (deriv fast)) fold / 6 := by
  have smooth := smooth_dslope shape.smooth fold
  have diff := (contDiff_infty_iff_deriv.mp (smooth_dslope smooth fold)).1
  have step := ((diff _).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add fold)).neg
  change deriv (-(dslope (dslope fast fold) fold ∘ fun pos => fold + pos)) 0 = _
  rw [step.deriv, add_zero]
  linarith [chord_second shape.smooth fold, chord_center smooth fold]

theorem H1.fold_expand (shape : H1 fast fold height) (offset : ℝ) :
    fast (fold + offset) = height - offset ^ 2 * phi fast fold offset := by
  have inner := chord_mul fast fold (fold + offset)
  have outer := chord_mul (dslope fast fold) fold (fold + offset)
  rw [add_sub_cancel_left, shape.top] at inner
  rw [add_sub_cancel_left, dslope_same, (shape.stationary fold).mpr (Or.inl rfl), sub_zero] at outer
  rw [← outer] at inner
  unfold phi
  linarith

theorem H1.phi_formula (shape : H1 fast fold height) {offset : ℝ} (nonzero : offset ≠ 0) :
    phi fast fold offset = (height - fast (fold + offset)) / offset ^ 2 := by
  rw [shape.fold_expand, eq_div_iff (pow_ne_zero 2 nonzero)]
  ring

end LongestPeriod

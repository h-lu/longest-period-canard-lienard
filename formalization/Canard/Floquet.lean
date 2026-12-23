module

public import Canard.ReturnMap

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

def IsMultiplier (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration value : ℝ) :=
  ∃ point ∈ trace, ∃ clock target, ReturnMap fast slow eps bias point duration clock target ∧
    HasDerivAt (fun level => target (bias, level)) value point.2

def multiplier (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) :=
  Classical.epsilon (IsMultiplier fast slow eps bias trace duration)

def Hyperbolic (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) :=
  multiplier fast slow eps bias trace duration ≠ 1

def Attracting (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) :=
  multiplier fast slow eps bias trace duration ∈ Ioo 0 1

def Repelling (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) :=
  1 < multiplier fast slow eps bias trace duration

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration value : ℝ} {trace : Set Plane}
  {point : Plane} {clock target : Plane → ℝ}

theorem Cycle.return_map (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : point ∈ trace) (transverse : crossingSpeed fast point ≠ 0) :
    ∃ clock target, ReturnMap fast slow eps bias point duration clock target ∧
      HasDerivAt (fun level => target (bias, level))
        (Real.exp (-periodIntegral (field fast slow eps bias) trace duration (deriv fast))) point.2 := by
  obtain ⟨path, sol, covers, rfl, least⟩ := cycle.through member
  have pos := least.1.1
  have top := lt_add_one duration
  have inside : duration ∈ Ioo (-1 : ℝ) (duration + 1) := ⟨by linarith, top⟩
  have base : path duration = path 0 := by simpa only [zero_add] using least.1.2 0
  obtain ⟨evolve, flow⟩ := flow_patch shape control (show (-1 : ℝ) < 0 by norm_num) (pos.trans top)
    (path := path) (eps := eps) (bias := bias) (fun time _ => sol time)
  obtain ⟨clock, target, pass⟩ := flow.transit sol inside (by rw [base]; exact transverse)
  have identity := pass.speed_identity flow shape control sol inside
  rw [base] at pass identity
  refine ⟨clock, target, pass.return_map flow shape control sol least top transverse, ?_⟩
  · have smooth : ContDiff ℝ 1 (field fast slow eps bias) :=
      (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
    rw [cycle.integral_eq smooth _ sol covers]
    have diff : DifferentiableAt ℝ (fun level => target (bias, level)) (path 0).2 :=
      (pass.smooth.self_of_nhds.2.differentiableAt (by simp)).comp _ (f := fun level => (bias, level)) (by fun_prop)
    apply diff.hasDerivAt.congr_deriv
    rw [mul_comm] at identity
    exact mul_right_cancel₀ transverse identity

theorem Cycle.return_derivative (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : point ∈ trace) (given : ReturnMap fast slow eps bias point duration clock target) :
    HasDerivAt (fun level => target (bias, level))
      (Real.exp (-periodIntegral (field fast slow eps bias) trace duration (deriv fast))) point.2 := by
  obtain ⟨_, _, actual, diff⟩ := cycle.return_map shape control member given.transverse
  have approach : Tendsto (fun level => (bias, level)) (𝓝 point.2) (𝓝 (bias, point.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact diff.congr_of_eventuallyEq ((approach.eventually (given.unique actual shape control)).mono fun _ eq => eq.2)

theorem Cycle.multiplier_spec (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    IsMultiplier fast slow eps bias trace duration (multiplier fast slow eps bias trace duration) := by
  obtain ⟨point, member, transverse⟩ := cycle.transverse
  obtain ⟨clock, target, actual, diff⟩ := cycle.return_map shape control member transverse
  exact Classical.epsilon_spec ⟨_, point, member, clock, target, actual, diff⟩

theorem Cycle.floquet (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    multiplier fast slow eps bias trace duration =
      Real.exp (-periodIntegral (field fast slow eps bias) trace duration (deriv fast)) := by
  obtain ⟨_, member, _, _, actual, diff⟩ := cycle.multiplier_spec shape control
  exact diff.unique (cycle.return_derivative shape control member actual)

theorem Cycle.attracting_iff (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Attracting fast slow eps bias trace duration ↔ 0 < periodIntegral (field fast slow eps bias) trace duration
      (deriv fast) := by
  rw [Attracting, cycle.floquet shape control, mem_Ioo, and_iff_right (Real.exp_pos _),
    Real.exp_lt_one_iff, neg_lt_zero]

theorem Cycle.repelling_iff (cycle : Cycle (field fast slow eps bias) trace duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Repelling fast slow eps bias trace duration ↔ periodIntegral (field fast slow eps bias) trace duration
      (deriv fast) < 0 := by
  rw [Repelling, cycle.floquet shape control, Real.one_lt_exp_iff, neg_pos]

theorem Attracting.hyperbolic (stable : Attracting fast slow eps bias trace duration) :
    Hyperbolic fast slow eps bias trace duration := stable.2.ne

theorem Repelling.hyperbolic (unstable : Repelling fast slow eps bias trace duration) :
    Hyperbolic fast slow eps bias trace duration := unstable.ne'

end LongestPeriod

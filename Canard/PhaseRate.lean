module

public import Canard.CenterSpeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace LongestPeriod.Competitor

def radial (eps offset speed : ℝ) := speed ^ 2 + eps * offset ^ 2

def torque (eps chord slope offset speed : ℝ) :=
  speed ^ 2 + eps * chord * offset ^ 2 + slope * offset * speed

def phase (fast : ℝ → ℝ) (eps center : ℝ) (path : ℝ → Plane) (time : ℝ) :=
  arctan (√eps * displacement center path time / velocity fast path time)

variable {fast slow : ℝ → ℝ} {eps center bias duration peak west east fold height lower upper time : ℝ}
  {offset speed chord slope : ℝ} {path : ℝ → Plane}

theorem radial_pos (positive : 0 < eps) (regular : speed ≠ 0) (offset : ℝ) : 0 < radial eps offset speed := by
  unfold radial; positivity

theorem phase_bound (fast : ℝ → ℝ) (eps center : ℝ) (path : ℝ → Plane) (time : ℝ) :
    phase fast eps center path time ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

theorem phase_identity (positive : 0 < eps) (regular : speed ≠ 0) (offset chord slope : ℝ) :
    1 / (1 + (√eps * offset / speed) ^ 2) *
      ((√eps * speed * speed - √eps * offset * (-(eps * offset * chord) - slope * speed)) / speed ^ 2) =
    √eps * torque eps chord slope offset speed / radial eps offset speed := by
  have high := radial_pos positive regular offset
  unfold radial at high
  unfold radial torque
  rw [div_pow, mul_pow, sq_sqrt positive.le, ← div_self (pow_ne_zero 2 regular), ← add_div]
  field_simp
  ring

theorem phase_diff (shape : H1 fast fold height) (positive : 0 < eps) (root : slow center = bias)
    (sol : Solves (field fast slow eps bias) path) (regular : velocity fast path time ≠ 0) :
    HasDerivAt (phase fast eps center path)
      (√eps * torque eps (dslope slow center (abscissa path time)) (deriv fast (abscissa path time))
        (displacement center path time) (velocity fast path time) /
        radial eps (displacement center path time) (velocity fast path time)) time := by
  have first : HasDerivAt (displacement center path) (velocity fast path time) time :=
    (sol.horizontal time).sub_const center
  have rate := velocity_diff shape sol time
  have eq : eps * (bias - slow (abscissa path time)) =
      -(eps * displacement center path time * dslope slow center (abscissa path time)) := by
    rw [mul_assoc, displacement, chord_mul, root]; ring
  rw [eq] at rate
  exact ((hasDerivAt_arctan _).comp time ((first.const_mul (√eps)).div rate regular)).congr_deriv
    (phase_identity positive regular _ _ _)

theorem phase_rate (shape : H1 fast fold height) (positive : 0 < eps) (root : slow center = bias)
    (sol : Solves (field fast slow eps bias) path) (regular : velocity fast path time ≠ 0) :
    √eps * deriv (phase fast eps center path) time =
    eps * torque eps (dslope slow center (abscissa path time)) (deriv fast (abscissa path time))
      (displacement center path time) (velocity fast path time) /
      radial eps (displacement center path time) (velocity fast path time) := by
  rw [(phase_diff shape positive root sol regular).deriv, ← mul_div_assoc, ← mul_assoc, mul_self_sqrt positive.le]

end LongestPeriod.Competitor

module

public import Canard.FoldJet
public import Canard.BiasStrip

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

structure DensityJet (fast slow : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ)
    (core tail safe : ℝ → ℝ) : Prop where
  center : ContDiff ℝ ∞ core
  regular : ContDiff ℝ ∞ tail
  smooth : ContDiff ℝ ∞ safe
  reciprocal : ∀ arg ∈ foldBand, safe arg = arg⁻¹
  start : core 0 = 1
  value : tail fold = coeff / 2 ^ order
  split : ∀ pos, phi fast fold (pos - fold) ∈ foldBand → -slow pos ∈ foldBand →
    density slow 0 pos = core (height - fast pos) + (pos - fold) ^ (2 * order + 1) * tail pos

def evenDensity (core safe : ℝ → ℝ) (bias drop : ℝ) := core drop * safe (1 + bias * core drop)

def oddRatio (fast slow core tail safe : ℝ → ℝ) (height bias pos : ℝ) :=
  tail pos * (-slow pos) * safe (bias - slow pos) * safe (1 + bias * core (height - fast pos))

def oddProfile (fast slow core tail safe : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (bias pos : ℝ) :=
  ((2 * order + 1 : ℕ) : ℝ) * oddRatio fast slow core tail safe height bias pos +
    (pos - fold) * deriv (oddRatio fast slow core tail safe height bias) pos

variable {fast slow core tail safe : ℝ → ℝ} {fold height lower upper coeff bias pos : ℝ} {order : ℕ}

theorem density_jet (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ core tail safe, DensityJet fast slow fold height order coeff core tail safe := by
  obtain ⟨core, tail, smooth, regular, initial, value, split⟩ := inputs.jet
  obtain ⟨safe, cont, good⟩ := smooth_reciprocal
  exact ⟨core, tail, safe, smooth, regular, cont, good, initial, value, split⟩

theorem foldBand_pos {arg : ℝ} (mem : arg ∈ foldBand) : 0 < arg :=
  (by norm_num : (0 : ℝ) < 1 / 4).trans mem.1

theorem shift_ratio {value model error : ℝ} (good : value ≠ 0) (positive : bias + value ≠ 0)
    (valid : 1 + bias * model ≠ 0) (split : value⁻¹ = model + error) :
    (bias + value)⁻¹ = model * (1 + bias * model)⁻¹ + error * value * (bias + value)⁻¹ * (1 + bias * model)⁻¹ := by
  have one := congrArg (value * ·) split
  rw [mul_inv_cancel₀ good] at one
  field_simp
  linarith only [one]

namespace DensityJet
variable (jet : DensityJet fast slow fold height order coeff core tail safe) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper)
include jet

theorem even_smooth : ContDiff ℝ ∞ (fun point : Plane => evenDensity core safe point.1 point.2) := by
  have := jet.center
  have := jet.smooth
  unfold evenDensity
  fun_prop

theorem fixed_even (bias : ℝ) : ContDiff ℝ ∞ (evenDensity core safe bias) :=
  jet.even_smooth.comp (f := fun drop => (bias, drop)) (by fun_prop)

theorem at_zero (units : Normalized fast slow fold) :
    oddProfile fast slow core tail safe fold height order 0 fold = ((2 * order + 1 : ℕ) : ℝ) * (coeff / 2 ^ order) := by
  have one := jet.reciprocal 1 (by norm_num [foldBand])
  simp only [oddProfile, oddRatio, sub_self, zero_mul, add_zero, zero_sub, units.2, one, inv_one, mul_one, jet.value]

theorem shifted (curve : phi fast fold (pos - fold) ∈ foldBand) (base : -slow pos ∈ foldBand)
    (guarded : bias - slow pos ∈ foldBand) (near : 1 + bias * core (height - fast pos) ∈ foldBand) :
    density slow bias pos = evenDensity core safe bias (height - fast pos) +
      (pos - fold) ^ (2 * order + 1) * oddRatio fast slow core tail safe height bias pos := by
  have original := jet.split _ curve base
  rw [density, zero_sub] at original
  have regular : bias + -slow pos ≠ 0 := (foldBand_pos guarded).ne'
  have step := shift_ratio (foldBand_pos base).ne' regular (foldBand_pos near).ne' original
  rw [← sub_eq_add_neg] at step
  rw [density, evenDensity, oddRatio, jet.reciprocal _ near, jet.reciprocal _ guarded]
  exact step.trans (by ring)

include shape control

theorem ratio_smooth : ContDiff ℝ ∞ (fun point : Plane => oddRatio fast slow core tail safe height point.1 point.2) := by
  have := shape.smooth
  have := control.smooth
  have := jet.center
  have := jet.regular
  have := jet.smooth
  unfold oddRatio
  fun_prop

theorem profile_smooth : ContDiff ℝ ∞ (fun point : Plane =>
    oddProfile fast slow core tail safe fold height order point.1 point.2) := by
  have smooth := jet.ratio_smooth shape control
  have reg : ContDiff ℝ ∞ (fun point : Plane => deriv (oddRatio fast slow core tail safe height point.1) point.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => partial_smooth (func := oddRatio fast slow core tail safe height) smooth.contDiffAt
  exact (contDiff_const.mul smooth).add ((contDiff_snd.sub contDiff_const).mul reg)

theorem price_split (curve : phi fast fold (pos - fold) ∈ foldBand) (base : -slow pos ∈ foldBand)
    (guarded : bias - slow pos ∈ foldBand) (near : 1 + bias * core (height - fast pos) ∈ foldBand) :
    deriv (density slow bias) pos = -deriv fast pos * deriv (evenDensity core safe bias) (height - fast pos) +
      (pos - fold) ^ (2 * order) * oddProfile fast slow core tail safe fold height order bias pos := by
  have first := (shape.phi_smooth.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    (x := pos) |>.eventually (foldBand_open.eventually_mem curve)
  have second := control.smooth.continuous.neg.continuousAt.eventually (foldBand_open.eventually_mem base)
  have third := (continuous_const.sub control.smooth.continuous).continuousAt.eventually
    (foldBand_open.eventually_mem guarded)
  have final := (continuous_const.add (continuous_const.mul
    (jet.center.continuous.comp (continuous_const.sub shape.smooth.continuous)))).continuousAt.eventually
      (foldBand_open.eventually_mem near)
  have same : density slow bias =ᶠ[𝓝 pos] fun arg => evenDensity core safe bias (height - fast arg) +
      (arg - fold) ^ (2 * order + 1) * oddRatio fast slow core tail safe height bias arg := by
    filter_upwards [first, second, third, final] with arg coord zero ok here
    exact jet.shifted coord zero ok here
  have reg : ContDiff ℝ ∞ (oddRatio fast slow core tail safe height bias) :=
    (jet.ratio_smooth shape control).comp (f := fun arg => (bias, arg)) (by fun_prop)
  have initial := ((contDiff_infty_iff_deriv.mp (jet.fixed_even bias)).1 _).hasDerivAt.comp pos
    ((shape.diff pos).hasDerivAt.const_sub height)
  have weight := (((hasDerivAt_id' pos).sub_const fold).fun_pow (2 * order + 1)).fun_mul
    ((contDiff_infty_iff_deriv.mp reg).1 pos).hasDerivAt
  rw [same.deriv_eq]
  refine (initial.fun_add weight).deriv.trans ?_
  rw [oddProfile, pow_succ _ (2 * order), Nat.add_sub_cancel]
  ring

end DensityJet
end LongestPeriod.Passage

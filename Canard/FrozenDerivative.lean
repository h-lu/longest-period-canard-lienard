module

public import Canard.TransmissionShift

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev Observable := ℝ → ℝ → ℝ → ℝ → ℝ

def onBranch (laps : Plane → Lap) (eta : ℝ) (func : Observable) (delta label : ℝ) :=
  func delta (biasAt laps delta label) (eta / delta ^ 2) label

def atFixed (laps : Plane → Lap) (eta : ℝ) (func : Observable) (data : Plane) :=
  func data.1 (biasAt laps data.1 data.2) (eta / data.1 ^ 2)

def FlatError (error : Plane → ℝ) : Prop :=
  ∃ rate > 0, ∀ᶠ data in escaping, |error data| ≤ Real.exp (-(rate / data.1 ^ 3))

structure BranchDerivative (laps : Plane → Lap) (eta : ℝ) (func : Observable) : Prop where
  moving : ∀ᶠ data in escaping, DifferentiableAt ℝ (onBranch laps eta func data.1) data.2
  fixed : ∀ᶠ data in escaping, DifferentiableAt ℝ (atFixed laps eta func data) data.2
  flat : FlatError (fun data => deriv (onBranch laps eta func data.1) data.2 - deriv (atFixed laps eta func data) data.2)

variable {fast slow : ℝ → ℝ} {fold height lower upper base size eta : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {func : Observable} {error : Plane → ℝ}

theorem FlatError.scaled (small : FlatError error) (order : ℕ) :
    Tendsto (fun data => error data / (data.1 ^ 3) ^ order) escaping (𝓝 0) := by
  obtain ⟨rate, pos, bound⟩ := small
  refine squeeze_zero_norm' ?_ ((Central.exp_flat pos order).comp universal_scale.cube)
  filter_upwards [bound, universal_scale.positive] with data estimate positive
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (pow_pos positive 3) order)]
  exact div_le_div_of_nonneg_right estimate (pow_pos (pow_pos positive 3) order).le

theorem FlatError.vanishes (small : FlatError error) : Tendsto error escaping (𝓝 0) := by
  simpa using small.scaled 0

theorem derivative_gap {first last : ℝ → ℝ} (one : DifferentiableAt ℝ first base)
    (two : DifferentiableAt ℝ last base) (start : first base = last base)
    (near : ∀ᶠ label in 𝓝 base, |first label - last label| ≤ size * |label - base|) :
    |deriv first base - deriv last base| ≤ size := by
  have diff := one.hasDerivAt.fun_sub two.hasDerivAt
  apply le_of_tendsto diff.tendsto_slope.abs
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with label estimate other
  rw [_root_.slope_def_field, start, sub_self, sub_zero, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr other))]
  exact estimate

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built shape control units

theorem freeze (nonneg : 0 ≤ size)
    (reg : ∀ᶠ data in escaping, DifferentiableAt ℝ (onBranch laps route.eta func data.1) data.2 ∧
      DifferentiableAt ℝ (atFixed laps route.eta func data) data.2)
    (shift : ∀ {delta bias target cap label : ℝ}, StripData fast slow fold route.eta delta bias cap →
      StripData fast slow fold route.eta delta target cap → delta ≤ 1 → label ∈ Ioo 0 cap →
      |func delta bias cap label - func delta target cap label| ≤ size / delta ^ 3 * |bias - target|) :
    BranchDerivative laps route.eta func := by
  obtain ⟨rate, pos, change⟩ := built.flat_change shape control units
  have half := half_pos pos
  have absorb := exp_absorb half size
  rw [show 2 * (rate / 2) = rate by ring] at absorb
  refine ⟨reg.mono fun _ here => here.1, reg.mono fun _ here => here.2, rate / 2, half, ?_⟩
  have enter := built.passage.entrance
  filter_upwards [reg, change, built.scale.cube.eventually absorb, built.scale.small.eventually_le_const zero_lt_one,
    escape_near enter.strips, escape_near enter.escape.interior] with data diff nearby short tiny strips interior
  refine derivative_gap diff.1 diff.2 rfl ?_
  have pos := strips.self_of_nhds.pos
  filter_upwards [nearby, strips, interior] with label bound strip valid
  apply (shift strip strips.self_of_nhds tiny valid).trans
  apply (mul_le_mul_of_nonneg_left bound (div_nonneg nonneg (pow_pos pos 3).le)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right short (abs_nonneg _)

theorem branch_smooth
    (joint : ∀ᶠ data in escaping, ContDiffAt ℝ ∞
      (fun pair : Plane => func data.1 pair.2 (route.eta / data.1 ^ 2) pair.1)
      (data.2, biasAt laps data.1 data.2)) :
    ∀ᶠ data in escaping, ContDiffAt ℝ ∞ (onBranch laps route.eta func data.1) data.2 ∧
      ContDiffAt ℝ ∞ (atFixed laps route.eta func data) data.2 := by
  filter_upwards [joint, built.projection shape control units] with data smooth projection
  exact ⟨smooth.comp _ (f := fun label => (label, biasAt laps data.1 label))
    (contDiffAt_id.prodMk projection.derivative.1), smooth.comp _ (f := fun label => (label, biasAt laps data.1 data.2))
      (contDiffAt_id.prodMk contDiffAt_const)⟩

end Assembled
end LongestPeriod.Passage

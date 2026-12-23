module

public import Canard.MomentTail

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def momentWeight (base : ℝ) (path weight : ℝ → ℝ) (order : ℕ) (level : ℝ) :=
  (path level / √base) ^ (2 * order) * weight level

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta value : ℝ} {deltas biases caps bases : Index → ℝ}
  {paths weights family : Index → ℝ → ℝ}

theorem moment_substitution (fast slow path weight : ℝ → ℝ) (fold delta bias cap : ℝ) (pos : 0 < base) (order : ℕ) :
    (∫ point in (-(leftWidth base cap))..depthPower base,
      localPath base path point ^ (2 * order) * weightedPulse fast slow fold delta bias cap base weight point) /
      (2 * √2) = responseIntegral fast slow fold delta bias cap base (momentWeight base path weight order)
        (-cap) 0 / (2 * √(2 * base)) := by
  have root := Real.sqrt_pos_of_pos pos
  have eq (point : ℝ) : localPath base path point ^ (2 * order) *
      weightedPulse fast slow fold delta bias cap base weight point =
      weightedPulse fast slow fold delta bias cap base (momentWeight base path weight order) point :=
    (mul_assoc _ _ _).symm
  simp_rw [eq]
  rw [pulse_substitution _ _ _ _ _ _ _ pos, leftWidth, neg_div, mul_div_cancel_right₀ _ root.ne',
    show -(cap - base) - base = -cap by ring, depthPower, mul_div_cancel_right₀ _ root.ne', sub_self,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_div]
  ring

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include entrance shape control units

theorem window_moment (order : ℕ) (core : Localized along bases caps family value) :
    Tendsto (fun idx => (∫ point in (-(leftWidth (bases idx) (caps idx)))..depthPower (bases idx),
      localPath (bases idx) (paths idx) point ^ (2 * order) * family idx point) / (2 * √2)) along
      (𝓝 (2 ^ order * value / ((2 * order + 1 : ℕ) : ℝ))) := by
  obtain ⟨size, nonneg, decay, positive, tail⟩ := entrance.moment_tail order core
  have regular : ∀ᶠ idx in along, ContinuousOn (fun point => localPath (bases idx) (paths idx) point ^ (2 * order) *
      family idx point) (pulseWindow (bases idx) (caps idx)) := by
    filter_upwards [entrance.solutions, entrance.escape.interior, core.regular] with idx arc valid reg
    have coord := ((HasDerivAt.continuousOn arc.equation).comp
      (show ContinuousOn (localLevel (bases idx)) _ by unfold localLevel; fun_prop) (pulse_maps valid.1)).div_const
      (√(bases idx))
    exact (coord.pow _).fun_mul reg
  have uniform (radius : ℝ) (pos : 0 < radius) : TendstoUniformlyOn
      (fun idx point => localPath (bases idx) (paths idx) point ^ (2 * order) * family idx point)
      (Equator.bellMoment order value) along (Icc (-radius) radius) := by
    apply uniform_of_selection isCompact_Icc (Equator.moment_continuous order value).continuousOn
    intro sub finer _ points active point _ tends
    have part := entrance.mono finer
    have narrowed : TendstoUniformlyOn family (fun point => value * Equator.bell point) sub (Icc (-radius) radius) :=
      fun region mem => (core.uniform radius pos region mem).filter_mono finer
    have pulse := narrowed.tendsto_comp
      (continuous_const.mul Equator.bell_continuous).continuousWithinAt
      (tendsto_nhdsWithin_iff.mpr ⟨tends, active⟩)
    exact ((part.moving_path shape control units tends).pow (2 * order)).mul pulse
  have result := (window_integral core.left core.right positive nonneg (Equator.moment_continuous order value)
    regular tail uniform (Equator.moment_left order value) (Equator.moment_right order value)).div_const (2 * √2)
  rw [pow_succ _ (2 * order), pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at result
  convert result using 2
  field_simp
  ring

theorem moment_average (order : ℕ) (test : TestWeight along bases caps weights value) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (momentWeight (bases idx) (paths idx) (weights idx) order) (-(caps idx)) 0 / (2 * √(2 * bases idx)))
      along (𝓝 (2 ^ order * value / ((2 * order + 1 : ℕ) : ℝ))) := by
  refine (entrance.window_moment shape control units order (entrance.localized shape control units test)).congr' ?_
  filter_upwards [entrance.escape.interior] with idx valid
  exact moment_substitution fast slow _ _ _ _ _ _ valid.1 order

end Entrance
end LongestPeriod.Passage

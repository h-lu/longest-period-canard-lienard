module

public import Canard.RowError

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ}
  {fold height lower upper eta delta bias cap base label level : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Entrance.position_lip (enter : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ idx in along, ∀ label ∈ Ioo 1 (caps idx), ∀ level ∈ Icc (-(caps idx)) 0,
      dist (positionAt fast slow fold (deltas idx) (caps idx) (label, biases idx) level)
        (positionAt fast slow fold (deltas idx) (caps idx) (bases idx, biases idx) level) ≤
      |label - bases idx| / deltas idx ^ 2 := by
  have pos := Real.sqrt_pos_of_pos enter.inside.1
  obtain ⟨low, first, high, last, bounds⟩ := bend_bounds shape
    (show 5 * √eta ∈ Ioo 0 (-fold) from ⟨by positivity, by linarith [enter.narrow]⟩)
  let factor := 2 * Real.exp (4 * (low / 32))
  have small := enter.escape.small.mul_const (factor * eta)
  rw [zero_mul] at small
  have tiny : Tendsto (fun idx => deltas idx ^ 2) along (𝓝 0) := by simpa using enter.escape.small.pow 2
  filter_upwards [enter.boxes, enter.depth, tiny.eventually_le_const enter.inside.1, enter.escape.interior,
    enter.escape.recedes.eventually_gt_atTop 1, small.eventually_le_const zero_lt_one, enter.escape.positive]
    with idx box depth short valid big modest positive
  have narrow : |deltas idx| * wall (caps idx) ≤ 5 * √eta := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_abs, wall_sq box.nonneg, mul_pow, Real.sq_sqrt enter.inside.1.le]
    linarith [enter.inside.1]
  intro label here level mem
  let reading := fun point => shot fast slow fold (deltas idx) (caps idx) (point, biases idx) level
  have regular (point : ℝ) (inside : point ∈ Ioo 1 (caps idx)) : DifferentiableAt ℝ reading point ∧
      ‖deriv reading point‖ ≤ factor * caps idx := by
    have fits : point ∈ Ioo 0 (caps idx) := ⟨zero_lt_one.trans inside.1, inside.2⟩
    have arc := shot_spec shape control box (Ioo_subset_Icc_self fits)
    have diff := arc.shot_diff box shape control fits (depth_mem_of_level mem)
    rw [neg_neg] at diff
    have estimate := arc.estimates box shape control inside.1.le inside.2
      ⟨arc.response_profile box shape control first last bounds narrow, arc.drift_continuous control,
        fun _ loc => arc.drift_bounds box loc⟩
    have bound := (estimate.uniform_peak fits.1 (by positivity) _ mem).2
    rw [abs_div, abs_of_pos fits.1, div_le_iff₀ fits.1, sensitivity, abs_neg] at bound
    exact ⟨diff.differentiableAt, (Real.norm_eq_abs _).trans_le (bound.trans (mul_le_mul_of_nonneg_left
      inside.2.le (by positivity)))⟩
  have bound := (convex_Ioo (1 : ℝ) (caps idx)).norm_image_sub_le_of_norm_deriv_le
    (fun _ member => (regular _ member).1) (fun _ member => (regular _ member).2)
    (show bases idx ∈ Ioo 1 (caps idx) from ⟨big, valid.2⟩) here
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at bound
  rw [Real.dist_eq, positionAt, positionAt, lateral, lateral, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos positive, le_div_iff₀ (pow_pos positive 2)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound positive.le) (sq_nonneg _)).trans ?_
  rw [← depth] at modest
  exact (le_of_eq (by ring : deltas idx * (factor * caps idx * |label - bases idx|) * deltas idx ^ 2 =
    deltas idx * (factor * (deltas idx ^ 2 * caps idx)) * |label - bases idx|)).trans
    (mul_le_of_le_one_left (abs_nonneg _) modest)

namespace BentProbe

def markAt (laps : Plane → Lap) (data : Plane) : Plane := (data.2, (laps data).bias)

def radius (test : Probe) := 2 * |test.2| / test.1.1 ^ 2

def tolerance (test : Probe) := test.1.1 ^ 36 * |test.2|

theorem step_ne {alongPlane : Filter Plane} : ∀ᶠ test in bending alongPlane, test.2 ≠ 0 :=
  step.eventually (eventually_mem_nhdsWithin (s := {0}ᶜ))

theorem rad_small {alongPlane : Filter Plane} : Tendsto radius (bending alongPlane) (𝓝 0) := by
  apply (limit_iff (targets := fun _ => 0) ?_).mpr tendsto_const_nhds
  refine Eventually.of_forall fun data => ?_
  have near := (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simpa only [abs_zero, mul_zero, zero_div, id_eq, radius] using (near.abs.const_mul 2).div_const (data.1 ^ 2)

theorem label_bound {sign : ℝ} (unit : |sign| = 1) :
    ∀ᶠ test in atTurns route laps, |(shift sign test).2 - test.1.2| ≤ |test.2| := by
  have event := (step (along := stationaryFilter route laps)).mono_right nhdsWithin_le_nhds
  filter_upwards [turn_center.eventually (universal_scale.recedes.eventually_ge_atTop 2),
    event.abs.eventually_le_const (show |(0 : ℝ)| < 1 by norm_num)] with test big small
  have root : 2 ≤ √(2 * test.1.2) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  simp only [shift, bent, add_sub_cancel_left, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_iff₀ (by linarith)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_pow, abs_mul, unit, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [abs_nonneg test.2, small, root]

end BentProbe
end LongestPeriod.Passage

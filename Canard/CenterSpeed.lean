module

public import Canard.SpeedTransfer

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure SpeedWindow (size high edge slope limit anchor ratio width inner : ℝ) : Prop where
  positive : 0 < ratio
  reach : Reach high limit ratio (slope / 4) width
  margin : width * size ≤ anchor - edge
  back : Reach high limit ratio (slope * width / 2) inner

variable {fast slow : ℝ → ℝ} {fold height lower upper edge size slope limit eps bias center low high ratio width
  inner duration peak west east error time : ℝ} {path : ℝ → Plane}

theorem speed_window (stiff : Stiffness fast edge size slope limit) (gap : edge < equilibrium slow lower)
    (big : 0 < high) (positive : 0 < ratio) : ∃ width inner,
    SpeedWindow size high edge slope limit (equilibrium slow lower) ratio width inner := by
  obtain ⟨cap, reach⟩ := reach_exists big stiff.upper positive (div_pos stiff.lower (by norm_num : (0 : ℝ) < 4))
  let width := min cap ((equilibrium slow lower - edge) / size)
  have wide : 0 < width := lt_min reach.wide (div_pos (sub_pos.mpr gap) stiff.positive)
  obtain ⟨inner, back⟩ := reach_exists big stiff.upper positive
    (div_pos (mul_pos stiff.lower wide) (by norm_num : (0 : ℝ) < 2))
  exact ⟨width, inner, positive, reach.shrink wide (min_le_left _ _) big stiff.upper positive,
    (le_div_iff₀ stiff.positive).mp (min_le_right _ _), back⟩

namespace Turns
variable (turns : Turns fast slow eps bias center duration peak west east path)
include turns

theorem move_out (here : time ∈ Icc 0 west) : Moving fast path 0 time :=
  moving_of_anti (left_mem_Icc.mpr turns.outward.inside.1.le) here turns.departing
    fun _ mem => turns.outward.before _ (Ioo_subset_Ico_self mem)

theorem move_in (here : time ∈ Icc east duration) : Moving fast path duration time :=
  moving_of_anti (right_mem_Icc.mpr turns.inward.inside.2.le) here turns.returning
    fun _ mem => turns.final_leg (Ioo_subset_Ioc_self mem)

theorem move_upper (here : time ∈ Icc west east) : Moving fast path peak time :=
  moving_of_mono ⟨turns.outward.inside.2.le, turns.inward.inside.1.le⟩ here turns.advancing
    fun _ mem => turns.eastward mem

theorem under_top {pos : ℝ} (inside : pos ∈ Icc (abscissa path west) (abscissa path east)) : fast pos ≤ altitude path peak := by
  rcases inside.1.eq_or_lt with same | before
  · exact same ▸ turns.west_level.symm.trans_le (turns.levels _).2
  rcases inside.2.eq_or_lt with same | after
  · exact same.symm ▸ turns.east_level.symm.trans_le (turns.levels _).2
  obtain ⟨point, _, _, above⟩ := turns.upper_pass ⟨before, after⟩
  exact above.le.trans (turns.levels point).2

variable (cage : Cage fast slow eps bias center size low high path)
  (shape : H1 fast fold height) (stiff : Stiffness fast edge size slope limit)
  (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
  (window : SpeedWindow size high edge slope limit (equilibrium slow lower) ratio width inner)
  (negative : altitude path 0 < 0)
include cage stiff control member window

theorem in_stiffness : center ∈ Icc edge size := by
  have bound := (control.center_range member turns.root).1
  have extra := mul_pos window.reach.wide stiff.positive
  have small := (abs_le.mp (cage.stay 0).1).2
  exact ⟨by linarith [window.margin], turns.base.symm.trans_le small⟩

include shape negative

theorem lower_speed : 2 * (slope / 4 * center ^ 2) ≤ |velocity fast path 0| := by
  have restore := stiff.quadratic shape (turns.in_stiffness cage stiff control member window)
  change _ ≤ |altitude path 0 - fast (abscissa path 0)|
  rw [turns.base]
  linarith [neg_le_abs (altitude path 0 - fast center)]

variable (scale : eps ≤ ratio * center ^ 2)
include scale

theorem lower_travel (here : time ∈ Icc 0 west ∪ Icc east duration)
    (near : |abscissa path time - center| ≤ width * |center|) :
    slope / 4 * center ^ 2 ≤ |velocity fast path time| := by
  have speed := turns.lower_speed cage shape stiff control member window negative
  rcases here with first | last
  · exact cage.transfer shape stiff turns.root turns.sol window.positive scale window.reach (turns.move_out first)
      turns.base speed near
  exact cage.transfer shape stiff turns.root turns.sol window.positive scale window.reach (turns.move_in last)
    turns.finish (by simpa only [velocity, turns.closed] using speed) near

theorem spans : (1 + width) * center ∈ Icc (abscissa path west) (abscissa path east) := by
  have positive := mul_pos (div_pos stiff.lower (by norm_num : (0 : ℝ) < 4))
    (pos_of_mul_pos_right (turns.positive.trans_le scale) window.positive.le)
  have apart (point : ℝ) (mem : point ∈ Icc 0 west ∪ Icc east duration) (hit : velocity fast path point = 0) :
      width * |center| < |abscissa path point - center| := by
    by_contra! small
    have le := turns.lower_travel cage shape stiff control member window negative scale mem small
    rw [hit, abs_zero] at le
    exact positive.not_ge le
  have first := apart west (Or.inl (right_mem_Icc.mpr turns.outward.inside.1.le)) turns.outward.hit
  have last := apart east (Or.inr (left_mem_Icc.mpr turns.inward.inside.2.le)) (neg_eq_zero.mp turns.inward.hit)
  rw [abs_of_neg (sub_neg.mpr turns.first)] at first
  rw [abs_of_pos (sub_pos.mpr turns.last)] at last
  have near := abs_le.mp (show |width * center| ≤ width * |center| by rw [abs_mul, abs_of_pos window.reach.wide])
  constructor <;> linarith [near.1, near.2]

theorem upper_speed : 2 * (slope * width / 2 * center ^ 2) ≤ |velocity fast path peak| := by
  have valid := turns.in_stiffness cage stiff control member window
  have inside := turns.spans cage shape stiff control member window negative scale
  have small : |center| ≤ size := turns.base ▸ (cage.stay 0).1
  have low := (mul_le_mul_of_nonneg_left (abs_le.mp small).1 window.reach.wide.le)
  have endPoint : (1 + width) * center ∈ Icc edge size :=
    ⟨by linarith [window.margin, (control.center_range member turns.root).1],
      inside.2.trans (abs_le.mp (cage.stay east).1).2⟩
  have gain := stiff.growth shape window.reach.wide.le valid endPoint
  change _ ≤ |altitude path peak - fast (abscissa path peak)|
  rw [turns.crown]
  linarith [turns.under_top inside, le_abs_self (altitude path peak - fast center)]

theorem central_speed (here : time ∈ Icc 0 duration)
    (near : |abscissa path time - center| ≤ min width inner * |center|) :
    min (slope / 4) (slope * width / 2) * center ^ 2 ≤ |velocity fast path time| := by
  have forward (mem : time ∈ Icc 0 west ∪ Icc east duration) :=
    (mul_le_mul_of_nonneg_right (min_le_left (slope / 4) (slope * width / 2)) (sq_nonneg center)).trans
      (turns.lower_travel cage shape stiff control member window negative scale mem
        (near.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))))
  rcases le_total time west with first | after
  · exact forward (Or.inl ⟨here.1, first⟩)
  rcases le_total east time with last | before
  · exact forward (Or.inr ⟨last, here.2⟩)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg center)).trans
    (cage.transfer shape stiff turns.root turns.sol window.positive scale window.back (turns.move_upper ⟨after, before⟩)
      turns.crown (turns.upper_speed cage shape stiff control member window negative scale)
      (near.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))))

end Turns
end LongestPeriod.Competitor

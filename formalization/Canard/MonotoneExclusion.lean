module

public import Canard.Confinement

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {eps bias center fold height lower upper duration peak west east pos : ℝ}
  {path : ℝ → Plane}

theorem H1.after_fold (shape : H1 fast fold height) (after : fold ≤ pos) : 0 ≤ fast pos := by
  rw [← shape.bottom]
  rcases le_total pos 0 with left | right
  · exact shape.mid_anti.antitoneOn ⟨after, left⟩ (right_mem_Icc.mpr shape.negative.le) left
  exact shape.right_mono.monotoneOn le_rfl right right

theorem H1.before_origin (shape : H1 fast fold height) (before : pos ≤ 0) : fast pos ≤ height := by
  rw [← shape.top]
  rcases le_total pos fold with left | right
  · exact shape.left_mono.monotoneOn left le_rfl left
  exact shape.mid_anti.antitoneOn (left_mem_Icc.mpr shape.negative.le) ⟨right, before⟩ right

namespace Competitor.Turns

variable (turns : Turns fast slow eps bias center duration peak west east path)
  (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
include turns control member

theorem no_monotone {domain : Set ℝ} (all : ∀ time, abscissa path time ∈ domain)
    (mono : StrictMonoOn fast domain) : False := by
  let value := energy slow eps bias center (fast center) ∘ path
  let rate := fun time => eps * (bias - slow (abscissa path time)) * (fast (abscissa path time) - fast center)
  have cont : ∀ time, HasDerivAt (-value) (-rate time) time := fun time =>
    (energy_diff control.smooth.continuous turns.sol center (fast center) time).neg
  have periodic : Function.Periodic (-value) duration := fun time => by
    simp only [value, Function.comp_apply, Pi.neg_apply, turns.least.1.2 time]
  have central : center ∈ domain := turns.base ▸ all 0
  have nonneg : ∀ time, 0 ≤ -rate time := by
    intro time
    apply neg_nonneg.mpr
    unfold rate
    rcases lt_trichotomy (abscissa path time) center with left | same | right
    · exact (mul_neg_of_pos_of_neg (mul_pos turns.positive (sub_pos.mpr ((control.sign member turns.root _).1 left)))
        (sub_neg.mpr (mono (all _) central left))).le
    · simp [same]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg turns.positive
      (sub_neg.mpr ((control.sign member turns.root _).2 right))) (sub_pos.mpr (mono central (all _) right))).le
  have zero := periodic_derivative_zero turns.least.1.1 periodic cont nonneg west
  exact (mul_neg_of_pos_of_neg (mul_pos turns.positive (sub_pos.mpr ((control.sign member turns.root _).1 turns.first)))
    (sub_neg.mpr (mono (all _) central turns.first))).ne (neg_eq_zero.mp zero)

theorem no_antitone {domain : Set ℝ} (all : ∀ time, abscissa path time ∈ domain)
    (anti : StrictAntiOn fast domain) : False := by
  let value := energy slow eps bias center (fast center) ∘ path
  let rate := fun time => eps * (bias - slow (abscissa path time)) * (fast (abscissa path time) - fast center)
  have periodic : Function.Periodic value duration := fun time => by
    simp only [value, Function.comp_apply, turns.least.1.2 time]
  have central : center ∈ domain := turns.base ▸ all 0
  have nonneg : ∀ time, 0 ≤ rate time := by
    intro time
    unfold rate
    rcases lt_trichotomy (abscissa path time) center with left | same | right
    · exact (mul_pos (mul_pos turns.positive (sub_pos.mpr ((control.sign member turns.root _).1 left)))
        (sub_pos.mpr (anti (all _) central left))).le
    · simp [same]
    exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg turns.positive
      (sub_neg.mpr ((control.sign member turns.root _).2 right))) (sub_neg.mpr (anti central (all _) right))).le
  have zero := periodic_derivative_zero turns.least.1.1 periodic
    (energy_diff control.smooth.continuous turns.sol center (fast center)) nonneg west
  exact (mul_pos (mul_pos turns.positive (sub_pos.mpr ((control.sign member turns.root _).1 turns.first)))
    (sub_pos.mpr (anti (all _) central turns.first))).ne' zero

theorem negative_west (shape : H1 fast fold height) : abscissa path west < 0 := by
  by_contra! nonneg
  exact turns.no_monotone control member (fun time => nonneg.trans (turns.positions time).1) shape.right_mono

theorem reaches_fold (shape : H1 fast fold height) (nonpos : abscissa path east ≤ 0) :
    abscissa path west < fold ∧ height < altitude path peak := by
  have after := (control.center_properties member turns.root).1
  have below : abscissa path west < fold := by
    by_contra! bad
    exact turns.no_antitone control member (domain := Icc fold 0) (fun time => ⟨bad.trans (turns.positions time).1,
      (turns.positions time).2.trans nonpos⟩) shape.mid_anti
  obtain ⟨point, _, _, high⟩ := turns.upper_pass ⟨below, after.trans turns.last⟩
  exact ⟨below, shape.top.symm.trans_lt (high.trans_le (turns.levels point).2)⟩

theorem negative_bottom (shape : H1 fast fold height) (positive : 0 < abscissa path east) : altitude path 0 < 0 := by
  obtain ⟨point, _, _, low⟩ := turns.lower_pass ⟨turns.negative_west control member shape, positive⟩
  exact (turns.levels point).1.trans_lt (low.trans_eq shape.bottom)

end Competitor.Turns
end LongestPeriod

module

public import Canard.PassageScale
public import Canard.ScalarBox

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Passage

def wall (depth : ℝ) : ℝ := 3 * √(1 + depth)

structure FoldBox (fast slow : ℝ → ℝ) (fold delta bias cap : ℝ) : Prop where
  nonneg : 0 ≤ cap
  curve : ∀ coord, |coord| ≤ wall cap → phi fast fold (delta * coord) ∈ Icc (2/5) (3/5)
  drift : ∀ coord, |coord| ≤ wall cap → speed slow fold (inner delta bias) coord ∈ Icc (1/2) (3/2)

variable {fast slow : ℝ → ℝ} {fold height lower upper delta bias cap depth side radius : ℝ}

theorem wall_nonneg (depth : ℝ) : 0 ≤ wall depth := by unfold wall; positivity

theorem wall_mono : Monotone wall := by
  intro first second le
  unfold wall
  gcongr

theorem wall_sq (nonneg : 0 ≤ depth) : wall depth ^ 2 = 9 * (1 + depth) := by
  rw [wall, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + depth)]
  ring

theorem fold_neighborhood (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ radius > 0, ∀ offset, |offset| < radius →
      phi fast fold offset ∈ Icc (2/5) (3/5) ∧ -slow (fold + offset) ∈ Icc (3/4) (5/4) := by
  have first := shape.phi_smooth.continuous.tendsto 0
  rw [shape.phi_zero units] at first
  have second : Tendsto (fun offset => -slow (fold + offset)) (𝓝 0) (𝓝 1) := by
    have cont : Continuous (fun offset => -slow (fold + offset)) := by
      have := control.smooth.continuous
      fun_prop
    simpa [units.2] using cont.tendsto (0 : ℝ)
  have near : ∀ᶠ offset in 𝓝 (0 : ℝ),
      phi fast fold offset ∈ Icc (2/5) (3/5) ∧ -slow (fold + offset) ∈ Icc (3/4) (5/4) :=
    (first.eventually (Icc_mem_nhds (by norm_num) (by norm_num))).and
      (second.eventually (Icc_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨size, pos, works⟩ := Metric.eventually_nhds_iff.mp near
  exact ⟨size, pos, fun _ small => works (by simpa [Real.dist_eq] using small)⟩

theorem fold_boxes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∀ delta bias cap : ℝ, 0 ≤ cap → delta ^ 2 * (1 + cap) ≤ margin → |bias| ≤ 1 / 4 →
      FoldBox fast slow fold delta bias cap := by
  obtain ⟨size, pos, works⟩ := fold_neighborhood shape control units
  refine ⟨size ^ 2 / 16, by positivity, ?_⟩
  intro width parameter bound nonneg small tiny
  have localBound (coord : ℝ) (inside : |coord| ≤ wall bound) : |width * coord| < size := by
    have sq : coord ^ 2 ≤ wall bound ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg coord) inside 2
    rw [wall_sq nonneg] at sq
    have less : (width * coord) ^ 2 < size ^ 2 := by
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg width), small, sq_pos_of_pos pos]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' less pos.le)
  refine ⟨nonneg, fun coord inside => (works _ (localBound coord inside)).1, ?_⟩
  intro coord inside
  obtain ⟨lo, hi⟩ := (works _ (localBound coord inside)).2
  obtain ⟨smallLo, smallHi⟩ := abs_le.mp tiny
  simp only [speed, inner, mem_Icc]
  constructor <;> linarith

theorem fold_boxes_scaled (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∀ eta ∈ Ioc 0 margin, ∀ delta bias : ℝ, 0 < delta → delta ^ 2 ≤ eta → |bias| ≤ 1 / 4 →
      FoldBox fast slow fold delta bias (eta / delta ^ 2) := by
  obtain ⟨margin, positive, bound⟩ := fold_boxes shape control units
  refine ⟨margin / 2, half_pos positive, ?_⟩
  intro eta hEta width parameter pos small tiny
  refine bound _ _ _ (div_nonneg hEta.1.le (sq_nonneg _)) ?_ tiny
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 pos.ne')]
  linarith [hEta.2]

theorem FoldBox.reverse (box : FoldBox fast slow fold delta bias cap) :
    FoldBox fast slow fold (-delta) bias cap := by
  refine ⟨box.nonneg, ?_, ?_⟩
  · intro coord inside
    simpa using box.curve (-coord) (by simpa using inside)
  · intro coord inside
    simpa [speed, inner] using box.drift (-coord) (by simpa using inside)

def wingRate (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (depth coord : ℝ) :=
  (depth - coord ^ 2 * phi fast fold (delta * coord)) / speed slow fold (inner delta bias) coord

theorem FoldBox.speed_pos (box : FoldBox fast slow fold delta bias cap)
    {coord : ℝ} (inside : |coord| ≤ wall cap) : 0 < speed slow fold (inner delta bias) coord :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (box.drift coord inside).1

theorem FoldBox.at_zero (box : FoldBox fast slow fold delta bias cap) (nonneg : 0 ≤ depth) :
    0 ≤ wingRate fast slow fold delta bias depth 0 := by
  simp only [wingRate, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
  exact div_nonneg nonneg (box.speed_pos (by rw [abs_zero]; exact wall_nonneg _)).le

theorem FoldBox.at_wall (box : FoldBox fast slow fold delta bias cap) (inside : depth ∈ Icc 0 cap) :
    wingRate fast slow fold delta bias depth (wall depth) ≤ -3/2 := by
  have bound : |wall depth| ≤ wall cap := by rw [abs_of_nonneg (wall_nonneg _)]; exact wall_mono inside.2
  rw [wingRate, div_le_iff₀ (box.speed_pos bound)]
  have lo := mul_le_mul_of_nonneg_left (box.curve _ bound).1 (sq_nonneg (wall depth))
  rw [wall_sq inside.1] at lo ⊢
  linarith [(box.drift _ bound).2, inside.1]

theorem FoldBox.regular (box : FoldBox fast slow fold delta bias cap)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {start stop : ℝ} (base side : ℝ) :
    BoxRegular (fun time => wingRate fast slow fold delta bias (base + side * time))
      start stop 0 (wall cap) := by
  have first := shape.phi_smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have second := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  unfold BoxRegular Function.uncurry wingRate
  refine ContDiffOn.fun_div (by fun_prop) ?_ ?_
  · unfold speed inner
    fun_prop
  · intro pair inside
    exact (box.speed_pos (by rw [abs_of_nonneg inside.2.1]; exact inside.2.2)).ne'

end LongestPeriod.Passage

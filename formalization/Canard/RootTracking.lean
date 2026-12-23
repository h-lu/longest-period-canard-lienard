module

public import Canard.RootChord

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {fold height eta delta bias cap base side depth coord scale size : ℝ}

theorem track_product {pos rate drift slope : ℝ} (large : 0 < scale)
    (eq : (pos - coord) * (pos + coord) * slope = -2 * rate * drift)
    (good : 1 ≤ scale * slope) (slow : drift ∈ Icc (1/2 : ℝ) (3/2)) :
    |pos - coord| * |pos + coord| ≤ 3 * scale * |rate| := by
  have bound : |drift| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [slow.1], slow.2⟩
  rw [← abs_mul]
  apply (le_mul_of_one_le_right (abs_nonneg _) (good.trans (le_abs_self _))).trans
  rw [abs_mul scale, abs_of_pos large, mul_left_comm, ← abs_mul, eq, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ |(-2 : ℝ)| * |rate|))
    large.le).trans_eq (by norm_num; ring)

theorem track_shift {pos rate drift slope : ℝ} (large : 0 < scale) (posWidth : 0 < delta)
    (positive : 0 < depth) (high : 0 < size) (low : √depth ≤ |pos + rim side depth|)
    (eq : (pos - coord) * (pos + coord) * slope = -2 * rate * drift)
    (prod : |pos - coord| * |pos + coord| ≤ 3 * scale * |rate|)
    (gap : |pos - coord| * √depth ≤ 3 * scale * |rate|)
    (shift : |coord - rim side depth| ≤ 4 * scale * delta * depth)
    (near : |slope - 1| ≤ 6 * scale * delta * √depth) (small : |drift - 1| ≤ size * delta * √depth) :
    |pos - coord - -2 * rate / (pos + rim side depth)| ≤ (30 * scale ^ 2 + 2 * size) * delta * |rate| := by
  have root := Real.sqrt_pos_of_pos positive
  have ne := abs_pos.mp (root.trans_le low)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr ne)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ne]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [show (pos - coord) * (pos + rim side depth) - -2 * rate =
    -((pos - coord) * (pos + coord) * (slope - 1)) - (pos - coord) * (coord - rim side depth) -
      2 * rate * (drift - 1) by linear_combination eq]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_neg, abs_mul, abs_mul, abs_mul (pos - coord), abs_mul (2 * rate), abs_mul 2,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have first := mul_le_mul prod near (abs_nonneg _) (by positivity)
  have second := mul_le_mul_of_nonneg_left shift (abs_nonneg (pos - coord))
  rw [show |pos - coord| * (4 * scale * delta * depth) =
    |pos - coord| * √depth * (4 * scale * delta * √depth) by
      linear_combination -4 * |pos - coord| * scale * delta * Real.sq_sqrt positive.le] at second
  have last := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2 * |rate|)
  exact (add_le_add (add_le_add first (second.trans (mul_le_mul_of_nonneg_right gap (by positivity)))) last).trans_eq
    (by ring)

theorem GaugeControl.track (test : GaugeControl fast slow fold eta delta bias cap base size path)
    (shape : H1 fast fold height) (profile : RootControl fast fold scale) (small : 6 * √eta ≤ -fold)
    (mem : depth ∈ Icc 1 cap) (here : SameWing side (trail path) depth)
    (root : RootAt fast fold delta side depth coord) :
    |trail path depth - coord| * √depth ≤ 3 * scale * |pace fast slow fold delta bias path depth| ∧
    |trail path depth - coord - swing side (trail path) (pace fast slow fold delta bias path) depth| ≤
      (30 * scale ^ 2 + 2 * size) * delta * |pace fast slow fold delta bias path depth| := by
  have pos := test.strip.pos
  have large := profile.positive
  have inside : depth ∈ Icc 0 cap := ⟨root.positive, mem.2⟩
  have sign := same_sign here root
  obtain ⟨point, between, eq⟩ := balance_chord shape delta sign
  have pt : |point| ≤ wall depth := abs_le.mpr (uIcc_subset_Icc (abs_le.mp (test.arc.above _ inside))
    (abs_le.mp root.inside) between)
  have fits {arg : ℝ} (bound : |arg| ≤ wall depth) : |delta * arg| ≤ delta * wall cap := by
    rw [abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (bound.trans (wall_mono mem.2)) pos.le
  have good := profile.lower _ ((fits pt).trans (test.strip.short_wall (mem.1.trans mem.2) small))
  have near := profile.slope _ ((fits pt).trans test.strip.narrow)
  rw [abs_mul, abs_of_pos pos] at near
  have equal : (trail path depth - coord) * (trail path depth + coord) * bend fast fold (fold + delta * point) =
      -2 * pace fast slow fold delta bias path depth * driftAt slow fold delta bias path depth := by
    rw [eq, root.equal, pace, lag]
    have := test.arc.drift_pos test.strip.box inside
    field_simp
    ring
  have prod := track_product large equal good (test.arc.drift_bounds test.strip.box inside)
  have low : √depth ≤ |trail path depth + coord| := by
    rw [show |trail path depth + coord| = |trail path depth| + |coord| by rw [abs_add_eq_add_abs_iff]; exact sign]
    exact root.bounds.1.trans (le_add_of_nonneg_left (abs_nonneg _))
  have gap := (mul_le_mul_of_nonneg_left low (abs_nonneg (trail path depth - coord))).trans prod
  refine ⟨gap, track_shift large pos (zero_lt_one.trans_le mem.1) test.size_pos (here.lower root.positive)
    equal prod gap (root.approx profile pos ((fits root.inside).trans test.strip.narrow)) (near.trans ?_)
    (test.uniform _ inside depth mem.1 le_rfl).2.2⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pt.trans (wall_ratio mem.1)) pos.le)
    large.le).trans_eq (by ring)

end LongestPeriod.Passage

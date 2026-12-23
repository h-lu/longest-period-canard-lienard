module

public import Canard.OutletWindow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Outlet
open Passage Competitor

structure Controlled (fast slow : ℝ → ℝ) (fold height start cut size delta bias exit radius price : ℝ)
    (path : ℝ → ℝ) : Prop extends Stroke fast slow fold height start cut size delta bias exit path where
  bounds : Bounds fast slow fold height radius price
  narrow : cut ≤ radius
  close : |bias| ≤ radius

variable {fast slow path : ℝ → ℝ} {fold height start radius price cut size delta bias exit level depth : ℝ}

theorem root_gap (pos : 0 < delta) (large : 4 ≤ size) (deep : (size * delta) ^ 2 ≤ depth) :
    4 * delta ≤ √depth ∧ √depth / 4 ≤ depth / 2 * (depth / (8 * delta ^ 3)) := by
  have nonneg := (sq_nonneg _).trans deep
  have big := (mul_le_mul_of_nonneg_right large pos.le).trans (Real.le_sqrt_of_sq_le deep)
  refine ⟨big, ?_⟩
  have power := pow_le_pow_left₀ (by positivity) big 3
  have small : 4 * delta ^ 3 ≤ (√depth) ^ 3 := by nlinarith [pow_pos pos 3]
  have sq := Real.sq_sqrt nonneg
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg depth),
    show (√depth) ^ 4 = depth ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq]]

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
include arc

theorem drift (mem : level ∈ Icc start exit) : bias - slow (path level) ∈ Icc (1/2 : ℝ) 2 :=
  arc.bounds.drift _ arc.close _ ((arc.range mem).trans arc.narrow)

theorem speed (mem : level ∈ Icc start exit) : 0 < bias - slow (path level) :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (arc.drift mem).1

theorem distance (mem : level ∈ Icc start exit) (far : (size * delta) ^ 2 ≤ height - level) :
    √(height - level) / 4 ≤ path level - fold := by
  have pos := arc.positive
  have big := arc.wide
  have drop : 0 < height - level := (pow_pos (mul_pos (by linarith : 0 < size) pos) 2).trans_le far
  let stop := min exit (level + (height - level) / 2)
  let pace := (height - level) / (8 * delta ^ 3)
  let test := fun time => path time - fold - √(height - level) / 4 + (time - level) * pace
  have order : level ≤ stop := le_min mem.2 (by linarith)
  have inside := Icc_subset_Icc mem.1 (show stop ≤ exit from min_le_left ..)
  have right (time : ℝ) (here : time ∈ Icc level stop) : fold ≤ path time :=
    arc.right time (inside here) (by linarith [here.2.trans (min_le_right exit (level + (height - level) / 2))])
  have diff (time : ℝ) (here : time ∈ Icc level stop) : HasDerivAt test
      (approachRate fast slow (delta ^ 3) bias path time + 1 * pace) time :=
    (((arc.equation _ (inside here)).sub_const fold).sub_const _).add
      (((hasDerivAt_id' time).sub_const level).mul_const pace)
  by_contra! close
  have initial : test level < 0 := by simp only [test, sub_self, zero_mul, add_zero]; linarith
  have low : test stop < 0 := by
    apply stays_negative order (HasDerivAt.continuousOn diff) initial
    intro time here contact
    have early := here.2.trans (min_le_right exit (level + (height - level) / 2))
    have offset : path time - fold ≤ √(height - level) / 4 := by
      unfold test at contact
      linarith only [contact, mul_nonneg (sub_nonneg.mpr here.1) (show 0 ≤ pace by unfold pace; positivity)]
    have gap := arc.bounds.fall _ ((arc.range (inside here)).trans arc.narrow)
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr (right _ here)) offset 2
    rw [div_pow, Real.sq_sqrt drop.le] at sq
    rw [(diff _ here).deriv, one_mul, ← lt_neg_iff_add_neg]
    have speed := arc.speed (inside here)
    unfold approachRate pace
    field_simp
    linarith only [early, gap, sq, drop, mul_le_mul_of_nonneg_left (arc.drift (inside here)).2 drop.le]
  have ends := right stop (right_mem_Icc.mpr order)
  unfold test at low
  rcases min_choice exit (level + (height - level) / 2) with eq | eq
  · change stop = exit at eq
    rw [eq, arc.hit] at low
    linarith only [low, arc.root_bound mem, arc.cut_pos, mul_nonneg (sub_nonneg.mpr mem.2)
      (show 0 ≤ pace by unfold pace; positivity)]
  change stop = level + (height - level) / 2 at eq
  rw [show stop - level = (height - level) / 2 by linarith] at low
  unfold pace at low
  linarith only [low, ends, (root_gap pos big far).2]

theorem weak (mem : level ∈ Icc start exit) :
    -(4 * size * delta) ≤ damping fast slow bias path level := by
  obtain ⟨coeff, range, factor⟩ := arc.bounds.factor _ ((arc.range mem).trans arc.narrow)
  rw [damping, factor, le_div_iff₀ (arc.speed mem)]
  have large : 0 ≤ size * delta := mul_nonneg (by linarith [arc.wide]) arc.positive.le
  linarith only [mul_le_mul_of_nonneg_left (arc.inside _ mem).1 (by linarith [range.1] : 0 ≤ coeff),
    mul_le_mul_of_nonneg_right range.2 large, mul_le_mul_of_nonneg_left (arc.drift mem).1 large]

theorem strong (mem : level ∈ Icc start exit) (far : (size * delta) ^ 2 ≤ height - level) :
    √(height - level) / 16 ≤ damping fast slow bias path level := by
  obtain ⟨coeff, range, factor⟩ := arc.bounds.factor _ ((arc.range mem).trans arc.narrow)
  rw [damping, factor, le_div_iff₀ (arc.speed mem)]
  have pos := Real.sqrt_nonneg (height - level)
  linarith only [mul_le_mul_of_nonneg_left (arc.distance mem far) (by linarith [range.1] : 0 ≤ coeff),
    mul_le_mul_of_nonneg_right range.1 pos, mul_le_mul_of_nonneg_left (arc.drift mem).2 pos]

end Controlled
end LongestPeriod.Outlet

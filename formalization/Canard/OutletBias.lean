module

public import Canard.OutletSignal

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Outlet

def surge (size cut delta exit level : ℝ) :=
  3 * cut * Real.exp ((8 * size + 2) * (exit - level) / delta ^ 2)

def cap (size cut : ℝ) := 3 * cut * Real.exp ((8 * size + 2) * (2 * size ^ 2))

variable {fast slow path weight : ℝ → ℝ} {fold height lower upper start radius price cut size delta bias exit level
  sign point : ℝ} {graph clock : Plane → ℝ}

theorem surge_diff (pos : 0 < delta) (size cut exit level : ℝ) : HasDerivAt (surge size cut delta exit)
    (-((8 * size + 2) / delta ^ 2) * surge size cut delta exit level) level := by
  apply (((((hasDerivAt_id' level).const_sub exit).const_mul (8 * size + 2)).div_const (delta ^ 2)).exp.const_mul
    (3 * cut)).congr_deriv
  unfold surge
  field_simp

theorem cap_large (wide : 4 ≤ size) (pos : 0 < cut) : 2 * cut < cap size cut := by
  have large : 1 ≤ Real.exp ((8 * size + 2) * (2 * size ^ 2)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (by positivity))
  unfold cap; linarith [mul_le_mul_of_nonneg_left large pos.le]

theorem surge_upper (wide : 4 ≤ size) (good : 0 < cut) (pos : 0 < delta) (late : pin height size delta ≤ level)
    (low : exit ≤ height + (size * delta) ^ 2) : surge size cut delta exit level ≤ cap size cut := by
  unfold surge cap
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold pin at late
  linarith only [mul_le_mul_of_nonneg_left (show exit - level ≤ 2 * (size * delta) ^ 2 by linarith)
    (by linarith : 0 ≤ 8 * size + 2)]

theorem surge_strict {rate offset : ℝ} (wide : 4 ≤ size) (good : 0 < cut) (pos : 0 < delta)
    (before : level ≤ exit) (weak : -(4 * size * delta) ≤ rate) (bound : |offset| ≤ 2 * cut) :
    -((8 * size + 2) / delta ^ 2) * surge size cut delta exit level <
      rate / delta ^ 3 * (surge size cut delta exit level - offset) := by
  have large : 1 ≤ Real.exp ((8 * size + 2) * (exit - level) / delta ^ 2) :=
    Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr before)) (sq_nonneg _))
  have enough : 2 * cut < surge size cut delta exit level := by
    unfold surge; linarith [mul_le_mul_of_nonneg_left large good.le]
  have positive : 0 < surge size cut delta exit level := by linarith
  have sizePos : 0 < size := by linarith
  have small := abs_le.mp (bound.trans enough.le)
  have factor := mul_le_mul_of_nonneg_right weak (sub_nonneg.mpr small.2)
  field_simp
  linarith only [factor, mul_pos positive pos, mul_le_mul_of_nonneg_left small.1 (mul_pos sizePos pos).le]

structure Forced (rate path : ℝ → ℝ) (port start delta exit : ℝ) (weight : ℝ → ℝ) : Prop where
  terminal : weight exit = 0
  equation : ∀ level ∈ Icc start exit, HasDerivAt weight
    (rate level / delta ^ 3 * (weight level - (port - path level))) level

namespace Controlled
variable (arc : Controlled fast slow fold height start cut size delta bias exit radius price path)
  (data : Forced (damping fast slow bias path) path (fold + cut) start delta exit weight)
  (unit : |sign| = 1)
include arc data unit

theorem forced_top (mem : level ∈ Icc start exit) : sign * weight level < surge size cut delta exit level := by
  have pos := arc.positive
  have good := arc.cut_pos
  have sub : Icc level exit ⊆ Icc start exit := Icc_subset_Icc_left mem.1
  have diff := fun point (here : point ∈ Icc level exit) =>
    ((data.equation _ (sub here)).const_mul sign).sub (surge_diff pos size cut exit point)
  apply sub_neg.mp
  apply backward_strict (val := fun time => sign * weight time - surge size cut delta exit time)
    mem.2 (HasDerivAt.continuousOn diff) (by rw [data.terminal, mul_zero, zero_sub]; unfold surge; exact neg_neg_of_pos (by positivity))
  intro point here contact
  have bound : |sign * (fold + cut - path point)| ≤ 2 * cut := by
    rw [abs_mul, unit, one_mul, abs_le]
    constructor <;> linarith [abs_le.mp (arc.range (sub here)), good]
  have step := surge_strict arc.wide good pos here.2 (arc.weak (sub here)) bound
  rw [← sub_eq_zero.mp contact] at step
  refine ⟨_, diff _ here, sub_pos.mpr ?_⟩
  rw [← sub_eq_zero.mp contact]
  linarith only [step]

theorem forced_bound (mem : level ∈ Icc start exit) : sign * weight level ≤ cap size cut := by
  let last := min (pin height size delta) exit
  have good := arc.cut_pos
  have large := cap_large arc.wide good
  have via (point : ℝ) (here : point ∈ Icc start exit) (late : pin height size delta ≤ point) :
      sign * weight point ≤ cap size cut := (arc.forced_top data unit here).le.trans
    (surge_upper arc.wide good arc.positive late arc.low)
  rcases le_total (pin height size delta) level with late | early
  · exact via _ mem late
  have order : level ≤ last := le_min early mem.2
  have final : last ≤ exit := min_le_right ..
  have terminal : sign * weight last ≤ cap size cut := by
    rcases min_choice (pin height size delta) exit with same | same
    · exact via last ⟨mem.1.trans order, final⟩ same.ge
    change last = exit at same
    rw [same, data.terminal, mul_zero]; linarith
  have sub := Icc_subset_Icc mem.1 final
  refine backwards_barrier (path := fun point => sign * weight point) order
    (fun _ here => (data.equation _ (sub here)).const_mul sign) terminal ?_ _ (left_mem_Icc.mpr order)
  intro point here above
  have far := here.2.trans (show last ≤ pin height size delta from min_le_left ..)
  unfold pin at far
  have deep : (size * delta) ^ 2 ≤ height - point := by linarith
  have root := (root_gap arc.positive arc.wide deep).1
  have active : 0 < damping fast slow bias path point := by linarith [arc.strong (sub here) deep, arc.positive]
  have bound : sign * (fold + cut - path point) ≤ 2 * cut := by
    apply (le_abs_self _).trans
    rw [abs_mul, unit, one_mul, abs_le]
    constructor <;> linarith [abs_le.mp (arc.range (sub here)), good]
  have rate := div_pos active (pow_pos arc.positive 3)
  linarith only [mul_pos rate (sub_pos.mpr (bound.trans_lt (large.trans above)))]

end Controlled
end LongestPeriod.Outlet

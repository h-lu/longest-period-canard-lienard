module

public import Canard.HeightReading

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor.Valid

variable {fast slow : ℝ → ℝ} {fold height lower upper size low high level : ℝ} {sample : Sample}
  (valid : Valid fast slow lower upper sample) (shape : H1 fast fold height)
  (cage : Cage fast slow sample.eps sample.bias sample.center size low high sample.path)
  (estimates : Estimates fast fold height sample.center sample.peak sample.west sample.east
    (overshoot size high sample.eps) sample.path)
include valid shape cage estimates

theorem middle_selected (inside : level ∈ Ico sample.bottom (altitude sample.path sample.west))
    (positive : overshoot size high sample.eps < level)
    (early : level + overshoot size high sample.eps < fast sample.minimum) :
    sample.leftGraph level ∈ Icc fold 0 ∧ fast (sample.leftGraph level) ∈ Icc level (level + overshoot size high sample.eps) := by
  obtain ⟨here, hit⟩ := valid.low_left inside
  have above : level < fast (sample.leftGraph level) := hit.symm.trans_lt (sub_neg.mp (valid.turns.outward.before _ here))
  have nonpos : sample.leftGraph level ≤ 0 := by
    by_contra! after
    have bound : sample.leftGraph level ≤ sample.center :=
      (valid.turns.departing.antitoneOn (left_mem_Icc.mpr valid.turns.outward.inside.1.le)
        (Ico_subset_Icc_self here) here.1).trans_eq valid.turns.base
    have le := shape.right_mono.monotoneOn after.le (le_max_right sample.center 0) (bound.trans (le_max_left _ _))
    exact (above.trans_le le).not_ge (estimates.centerBound.trans positive).le
  have small := valid.turns.head_floor cage shape (Ico_subset_Icc_self here) nonpos
  rw [hit] at small
  have le : fast (sample.leftGraph level) ≤ level + overshoot size high sample.eps :=
    (min_le_iff.mp small).resolve_left early.not_ge
  refine ⟨⟨?_, nonpos⟩, above.le, le⟩
  by_contra! before
  have order : sample.minimum ≤ sample.leftGraph level := (valid.turns.positions _).1
  exact early.not_ge ((shape.left_mono.monotoneOn (order.trans before.le) before.le order).trans le)

theorem right_selected (inside : level ∈ Ico sample.bottom (altitude sample.path sample.east)) (positive : 0 < level) :
    0 ≤ sample.rightGraph level ∧ fast (sample.rightGraph level) ∈ Icc level (level + overshoot size high sample.eps) := by
  obtain ⟨here, hit⟩ := valid.low_right inside
  have high : level < fast (sample.rightGraph level) := hit.symm.trans_lt (sub_neg.mp (valid.turns.final_leg here))
  have nonneg : 0 ≤ sample.rightGraph level := by
    by_contra! before
    have cont : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
    obtain ⟨point, mid, zero⟩ := intermediate_value_Icc' here.1.le cont.continuousOn ⟨before.le, estimates.right.le⟩
    have after := mid.1.lt_of_ne fun eq => estimates.right.ne ((congrArg (abscissa sample.path) eq).trans zero).symm
    have negative : altitude sample.path point < fast (abscissa sample.path point) :=
      sub_neg.mp (valid.turns.final_leg ⟨after, mid.2.trans here.2⟩)
    rw [zero, shape.bottom] at negative
    have earlier := valid.turns.inward.inside.1.trans after
    have le := valid.turns.falls.antitoneOn ⟨earlier.le, mid.2.trans here.2⟩ ⟨earlier.le.trans mid.2, here.2⟩ mid.2
    exact positive.not_ge (hit.symm.trans_le (le.trans negative.le))
  have bound := valid.turns.tail_floor cage shape (Ioc_subset_Icc_self here) nonneg
  rw [hit] at bound
  exact ⟨nonneg, high.le, bound⟩

omit estimates in
theorem left_selected (inside : level ∈ Ioc (altitude sample.path sample.west) sample.top)
    (less : level < height) (before : sample.minimum < fold) :
    sample.leftGraph level ≤ fold ∧ fast (sample.leftGraph level) ∈ Icc (level - overshoot size high sample.eps) level := by
  obtain ⟨here, hit⟩ := valid.high_left inside
  have low : fast (sample.leftGraph level) < level := (sub_pos.mp (valid.turns.outward.after _ here)).trans_eq hit
  have early : sample.leftGraph level ≤ fold := by
    by_contra! after
    have cont : Continuous (abscissa sample.path) := valid.turns.sol.continuous.fst
    obtain ⟨point, mid, found⟩ := intermediate_value_Icc here.1.le cont.continuousOn ⟨before.le, after.le⟩
    have later := mid.1.lt_of_ne fun eq => before.ne ((congrArg (abscissa sample.path) eq).trans found)
    have above : fast (abscissa sample.path point) < altitude sample.path point :=
      sub_pos.mp (valid.turns.outward.after _ ⟨later, mid.2.trans here.2⟩)
    rw [found, shape.top] at above
    have order := valid.turns.outward.inside.1.trans later
    have le := valid.turns.rises.monotoneOn ⟨order.le, mid.2.trans here.2⟩ ⟨order.le.trans mid.2, here.2⟩ mid.2
    exact less.not_ge (above.le.trans (le.trans_eq hit))
  have bound := valid.turns.west_ceiling cage shape (Ioc_subset_Icc_self here) early
  rw [hit] at bound
  exact ⟨early, sub_le_iff_le_add.mpr bound, low.le⟩

end LongestPeriod.Competitor.Valid

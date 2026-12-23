module

public import Canard.LogDrift

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

def trail (path : ℝ → ℝ) (depth : ℝ) := path (-depth)

def lag (fast : ℝ → ℝ) (fold delta : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  depth - balance fast fold delta (trail path depth)

def pace (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  lag fast fold delta path depth / driftAt slow fold delta bias path depth

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth start stop : ℝ}

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include arc

theorem trail_diff (mem : depth ∈ Icc 0 cap) :
    HasDerivAt (trail path) (pace fast slow fold delta bias path depth) depth := by
  have step := (arc.equation (-depth) ⟨neg_le_neg mem.2, neg_nonpos.mpr mem.1⟩).comp depth
    (hasDerivAt_id' depth).neg
  apply step.congr_deriv
  simp only [pace, lag, balance, driftAt, slope, numerator, inner, trail, zero_add, one_mul]
  ring

include shape

theorem lag_diff (mem : depth ∈ Icc 0 cap) :
    HasDerivAt (lag fast fold delta path)
      (-responseRate fast slow fold delta bias path depth * lag fast fold delta path depth + 1) depth := by
  have slopeEq := numerator_partial shape delta bias 0 (trail path depth)
  rw [show numerator fast fold (inner delta bias) 0 = balance fast fold delta by
    funext pos; simp [numerator, inner, balance]] at slopeEq
  have change := slopeEq.comp depth (arc.trail_diff mem)
  apply ((hasDerivAt_id' depth).sub change).congr_deriv
  unfold responseRate pace trail
  ring

include box control

theorem pace_continuous : ContinuousOn (pace fast slow fold delta bias path) (Icc 0 cap) :=
  (HasDerivAt.continuousOn fun _ mem => arc.lag_diff shape mem).div₀ (arc.drift_continuous control)
    fun _ mem => (arc.drift_pos box mem).ne'

theorem lag_transport (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) (order : start ≤ stop) :
    ∃ factor > 0, lag fast fold delta path start ≤ factor * lag fast fold delta path stop := by
  let rate := fun point => -responseRate fast slow fold delta bias path point
  have sub : Icc start stop ⊆ Icc 0 cap := Icc_subset_Icc first.1 last.2
  have eq := recover (path := lag fast fold delta path) (rate := rate) (source := fun _ => 1) order
    ((arc.response_continuous box shape control).neg.mono sub) continuousOn_const
    (fun _ mem => arc.lag_diff shape (sub mem))
  refine ⟨_, kernel_pos rate start stop, eq.trans_le (sub_le_self _ ?_)⟩
  exact intervalIntegral.integral_nonneg order fun point _ => mul_nonneg (kernel_pos _ _ _).le zero_le_one

theorem pace_sign (first : start ∈ Icc 0 cap) (last : stop ∈ Icc 0 cap) (order : start ≤ stop) :
    (0 ≤ pace fast slow fold delta bias path start → 0 ≤ pace fast slow fold delta bias path stop) ∧
    (pace fast slow fold delta bias path stop ≤ 0 → pace fast slow fold delta bias path start ≤ 0) := by
  obtain ⟨factor, pos, bound⟩ := arc.lag_transport box shape control first last order
  unfold pace
  rw [le_div_iff₀ (arc.drift_pos box first), le_div_iff₀ (arc.drift_pos box last),
    div_le_iff₀ (arc.drift_pos box last), div_le_iff₀ (arc.drift_pos box first), zero_mul, zero_mul]
  exact ⟨fun before => nonneg_of_mul_nonneg_right (before.trans bound) pos,
    fun after => bound.trans (mul_nonpos_of_nonneg_of_nonpos pos.le after)⟩

end Crossing
end LongestPeriod.Passage

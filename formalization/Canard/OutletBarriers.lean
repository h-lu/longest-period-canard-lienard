module

public import Canard.OutletDistance

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Outlet

def pin (height size delta : ℝ) := height - (size * delta) ^ 2

def topBound (size : ℝ) := Real.exp ((4 * size + 2) * (2 * size ^ 2))

def rootBound (size : ℝ) := size * topBound size + 64

def topFence (size delta exit level : ℝ) := Real.exp ((4 * size + 2) * (exit - level) / delta ^ 2) / delta

def rootFence (height size level : ℝ) := rootBound size / √(height - level)

variable {val fence : ℝ → ℝ} {start stop level size height delta exit rate : ℝ}

theorem backward_strict (order : start ≤ stop) (cont : ContinuousOn val (Icc start stop))
    (last : val stop < 0) (up : ∀ point ∈ Icc start stop, val point = 0 →
      ∃ slope, HasDerivAt val slope point ∧ 0 < slope) : val start < 0 := by
  have sub : MapsTo Neg.neg (Icc (-stop) (-start)) (Icc start stop) := fun point mem =>
    ⟨by linarith [mem.2], by linarith [mem.1]⟩
  suffices (val ∘ Neg.neg) (-start) < 0 by simpa using this
  apply Competitor.stays_negative (neg_le_neg order) (cont.comp continuous_neg.continuousOn sub) (by simpa using last)
  intro point here hit
  obtain ⟨slope, diff, pos⟩ := up _ (sub here) hit
  rw [(diff.comp point (hasDerivAt_id point).neg).deriv]
  simpa using pos

theorem topBound_pos (size : ℝ) : 0 < topBound size := Real.exp_pos _

theorem rootBound_large (wide : 4 ≤ size) : 64 < rootBound size := by
  have pos : 0 < size := by linarith
  exact lt_add_of_pos_left _ (mul_pos pos (topBound_pos size))

theorem top_diff (pos : 0 < delta) (size exit level : ℝ) : HasDerivAt (topFence size delta exit)
    (-((4 * size + 2) / delta ^ 2) * topFence size delta exit level) level := by
  apply (((((hasDerivAt_id' level).const_sub exit).const_mul (4 * size + 2)).div_const (delta ^ 2)).exp.div_const
    delta).congr_deriv
  unfold topFence
  field_simp

theorem top_upper (wide : 4 ≤ size) (pos : 0 < delta) (late : pin height size delta ≤ level)
    (low : exit ≤ height + (size * delta) ^ 2) : topFence size delta exit level ≤ topBound size / delta := by
  unfold topBound topFence
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold pin at late
  linarith only [mul_le_mul_of_nonneg_left (show exit - level ≤ 2 * (size * delta) ^ 2 by linarith)
    (by linarith : 0 ≤ 4 * size + 2)]

theorem top_strict (wide : 4 ≤ size) (pos : 0 < delta) (before : level ≤ exit)
    (weak : -(4 * size * delta) ≤ rate) :
    -((4 * size + 2) / delta ^ 2) * topFence size delta exit level <
      (rate * topFence size delta exit level - 1) / delta ^ 3 := by
  have ge : 1 ≤ Real.exp ((4 * size + 2) * (exit - level) / delta ^ 2) :=
    Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr before)) (sq_nonneg _))
  unfold topFence
  field_simp
  linarith only [mul_le_mul_of_nonneg_right weak (show 0 ≤ Real.exp ((4 * size + 2) * (exit - level) / delta ^ 2)
    from (Real.exp_pos _).le), mul_le_mul_of_nonneg_left ge pos.le, pos]

theorem root_diff (below : level < height) (size : ℝ) : HasDerivAt (rootFence height size)
    (rootBound size / (2 * (√(height - level)) ^ 3)) level := by
  have pos := sub_pos.mpr below
  have large := Real.sqrt_pos_of_pos pos
  apply ((hasDerivAt_const level (rootBound size)).div (((hasDerivAt_id' level).const_sub height).sqrt pos.ne')
    large.ne').congr_deriv
  field_simp
  ring

theorem root_strict (wide : 4 ≤ size) (pos : 0 < delta) (far : (size * delta) ^ 2 ≤ height - level)
    (strong : √(height - level) / 16 ≤ rate) :
    rootBound size / (2 * (√(height - level)) ^ 3) <
      (rate * rootFence height size level - 1) / delta ^ 3 := by
  have root := (root_gap pos wide far).1
  have good : 0 < √(height - level) := by linarith
  have large := rootBound_large wide
  have bigger : 0 < rootBound size := by linarith
  have estimate : rootBound size / 16 ≤ rate * rootFence height size level := by
    unfold rootFence
    field_simp
    linarith
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (sub_le_sub_right estimate 1) (by positivity))
  have power := pow_le_pow_left₀ (by positivity) root 3
  field_simp
  linarith only [mul_le_mul_of_nonneg_right power bigger.le,
    mul_lt_mul_of_pos_right large (pow_pos good 3), pow_pos good 3]

end LongestPeriod.Outlet

module

public import Canard.DecayEstimate
public import Canard.FoldTaylor

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Branch

def refSlope (curve speed : ℝ → ℝ) (bias pos : ℝ) := (speed pos - bias) / deriv curve pos

def feedback (curve speed : ℝ → ℝ) (bias pos : ℝ) := deriv curve pos / (speed pos - bias)

def velocity (curve speed : ℝ → ℝ) (eps bias entry clock pos : ℝ) :=
  (entry - clock - curve pos) / (eps * (speed pos - bias))

structure Strip (curve speed : ℝ → ℝ) (lo hi : ℝ) : Prop where
  order : lo < hi
  smooth : ContDiff ℝ ∞ curve
  regular : ContDiff ℝ ∞ speed
  rises : ∀ pos ∈ Icc lo hi, 0 < deriv curve pos
  forward : ∀ pos ∈ Icc lo hi, 0 < speed pos

structure Box (curve speed : ℝ → ℝ) (lo hi small large : ℝ) : Prop extends Strip curve speed lo hi where
  positive : 0 < small
  ordered : small ≤ large
  slopes : ∀ pos ∈ Icc lo hi, deriv curve pos ∈ Icc small large
  rates : ∀ bias, |bias| ≤ small → ∀ pos ∈ Icc lo hi, speed pos - bias ∈ Icc small large
  bend : ∀ bias, |bias| ≤ small → ∀ pos ∈ Icc lo hi, |deriv (refSlope curve speed bias) pos| ≤ large
  changes : ∀ pos ∈ Icc lo hi, |deriv speed pos| ≤ large

variable {curve speed fast slow : ℝ → ℝ} {fold height lower upper lo hi small large pos eps bias entry length : ℝ}

theorem Strip.diff (strip : Strip curve speed lo hi) : Differentiable ℝ curve :=
  (contDiff_infty_iff_deriv.mp strip.smooth).1

theorem Strip.mono (strip : Strip curve speed lo hi) : StrictMonoOn curve (Icc lo hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) strip.smooth.continuous.continuousOn
    (fun _ mem => strip.rises _ (interior_subset mem))

theorem Strip.ref_diff (strip : Strip curve speed lo hi) (inside : pos ∈ Icc lo hi) (bias : ℝ) :
    HasDerivAt (refSlope curve speed bias)
      ((deriv speed pos * deriv curve pos - (speed pos - bias) * deriv (deriv curve) pos) /
        deriv curve pos ^ 2) pos :=
  (((contDiff_infty_iff_deriv.mp strip.regular).1 pos).hasDerivAt.sub_const bias).fun_div
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp strip.smooth).2).1 pos).hasDerivAt
    (strip.rises pos inside).ne'

theorem Strip.box (strip : Strip curve speed lo hi) : ∃ small large : ℝ, Box curve speed lo hi small large := by
  have curveDiff := (contDiff_infty_iff_deriv.mp strip.smooth).2
  have first := curveDiff.continuous
  have second := (contDiff_infty_iff_deriv.mp curveDiff).2.continuous
  have rate := strip.regular.continuous
  have change := (contDiff_infty_iff_deriv.mp strip.regular).2.continuous
  obtain ⟨bottom, inside, lowest⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr strip.order.le)
    ((first.inf rate).continuousOn)
  let small := min (deriv curve bottom) (speed bottom) / 2
  have pos : 0 < small := half_pos (lt_min (strip.rises _ inside) (strip.forward _ inside))
  have both (coord : ℝ) (mem : coord ∈ Icc lo hi) : 2 * small ≤ deriv curve coord ∧ 2 * small ≤ speed coord := by
    rw [← le_min_iff, show 2 * small = min (deriv curve bottom) (speed bottom) by unfold small; ring]
    exact lowest mem
  let window := (Icc (-small) small) ×ˢ (Icc lo hi)
  have regular : ContinuousOn (fun data : ℝ × ℝ => deriv (refSlope curve speed data.1) data.2) window := by
    let expr := fun data : ℝ × ℝ => (deriv speed data.2 * deriv curve data.2 -
      (speed data.2 - data.1) * deriv (deriv curve) data.2) / deriv curve data.2 ^ 2
    have cont : ContinuousOn expr window := by
      unfold expr
      refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) ?_
      exact fun _ mem => pow_ne_zero _ (strip.rises _ mem.2).ne'
    exact cont.congr (fun _ mem => (strip.ref_diff mem.2 _).deriv)
  have upper := ((first.sup rate).sup change.abs).continuousOn (s := Icc lo hi)
  obtain ⟨bound, bounds⟩ := isCompact_Icc.bddAbove_image upper
  obtain ⟨bend, bends⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image regular.abs
  have sizes (coord : ℝ) (mem : coord ∈ Icc lo hi) :
      (deriv curve coord ≤ bound ∧ speed coord ≤ bound) ∧ |deriv speed coord| ≤ bound :=
    (and_congr_left' max_le_iff).mp (max_le_iff.mp (bounds (mem_image_of_mem _ mem)))
  let large := max (bound + small) bend
  have margin : bound + small ≤ large := le_max_left ..
  refine ⟨small, large, strip, pos, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [(both _ inside).1, (sizes _ inside).1.1]
  · intro coord mem
    exact ⟨by linarith [(both _ mem).1], by linarith [(sizes _ mem).1.1]⟩
  · intro bias tiny coord mem
    exact ⟨by linarith [(both _ mem).2, (abs_le.mp tiny).2], by linarith [(sizes _ mem).1.2, (abs_le.mp tiny).1]⟩
  · intro bias tiny coord mem
    exact le_trans (bends (mem_image_of_mem _ (show (bias, coord) ∈ window from ⟨abs_le.mp tiny, mem⟩)))
      (le_max_right ..)
  · intro coord mem
    linarith [(sizes _ mem).2]

def decay (small large : ℝ) := small / large

theorem Box.large_pos (box : Box curve speed lo hi small large) : 0 < large := box.positive.trans_le box.ordered

theorem Box.decay_pos (box : Box curve speed lo hi small large) : 0 < decay small large :=
  div_pos box.positive box.large_pos

theorem Box.speed_pos (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (inside : pos ∈ Icc lo hi) : 0 < speed pos - bias := box.positive.trans_le (box.rates _ tiny _ inside).1

theorem Box.feedback_lower (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (inside : pos ∈ Icc lo hi) : decay small large ≤ feedback curve speed bias pos :=
  div_le_div₀ (box.rises _ inside).le (box.slopes _ inside).1 (box.speed_pos tiny inside) (box.rates _ tiny _ inside).2

theorem Box.ref_lower (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (inside : pos ∈ Icc lo hi) : decay small large ≤ refSlope curve speed bias pos :=
  div_le_div₀ (box.speed_pos tiny inside).le (box.rates _ tiny _ inside).1 (box.rises _ inside) (box.slopes _ inside).2

theorem Box.velocity_regular (box : Box curve speed lo hi small large) (positive : 0 < eps)
    (tiny : |bias| ≤ small) (entry length : ℝ) : BoxRegular (velocity curve speed eps bias entry) 0 length lo hi := by
  have first := box.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have second := box.regular.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  unfold BoxRegular Function.uncurry velocity
  exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) (fun _ mem => (mul_pos positive (box.speed_pos tiny mem.2)).ne')

theorem right_strip (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < lo) (order : lo < hi) : Strip fast slow lo hi :=
  ⟨order, shape.smooth, control.smooth, fun _ mem => shape.right_sign (pos.trans_le mem.1),
    fun _ mem => (control.sign control.zero_in control.zero _).2 (pos.trans_le mem.1)⟩

theorem middle_strip (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < lo) (order : lo < hi) (short : hi < -fold) :
    Strip (fun coord => fast (-coord)) (fun coord => -slow (-coord)) lo hi := by
  have first := shape.smooth
  have second := control.smooth
  refine ⟨order, by fun_prop, by fun_prop, ?_, ?_⟩
  · intro coord mem
    have neg := shape.mid_sign (show -coord ∈ Ioo fold 0 from
      ⟨by linarith [mem.2], neg_lt_zero.mpr (pos.trans_le mem.1)⟩)
    have diff := ((shape.diff (-coord)).hasDerivAt.comp coord (hasDerivAt_id' coord).neg).deriv
    change 0 < deriv (fast ∘ Neg.neg) coord
    rw [diff]
    simpa using neg
  · intro coord mem
    exact neg_pos.mpr ((control.sign control.zero_in control.zero _).1 (neg_lt_zero.mpr (pos.trans_le mem.1)))

end LongestPeriod.Branch

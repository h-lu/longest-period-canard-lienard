module

public import Canard.OuterClosure

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Jump

def velocity (fast slow : ℝ → ℝ) (bias pos level : ℝ) := (bias - slow pos) / (level - fast pos)

def band (height margin : ℝ) := Icc (height - margin) (height + margin)

structure Channel (fast slow : ℝ → ℝ) (height start stop : ℝ) where
  margin : ℝ
  size : ℝ
  order : start < stop
  positive : 0 < margin
  high : margin < height
  large : 0 < size
  gap : ∀ pos ∈ Icc start stop, fast pos < height - margin
  regular : ∀ eps bias : ℝ, BoxRegular (fun pos level => eps * velocity fast slow bias pos level)
    start stop (height - margin) (height + margin)
  bounded : ∀ bias, |bias| ≤ 1 → ∀ pos ∈ Icc start stop, ∀ level ∈ band height margin,
    |velocity fast slow bias pos level| ≤ size
  lipschitz : ∀ bias target, |bias| ≤ 1 → |target| ≤ 1 → ∀ pos ∈ Icc start stop,
    ∀ first ∈ band height margin, ∀ last ∈ band height margin,
    |velocity fast slow bias pos first - velocity fast slow target pos last| ≤ size * (|bias - target| + |first - last|)

variable {fast slow path other : ℝ → ℝ} {fold height lower upper start stop eps bias target entry initial : ℝ}
  {channel : Channel fast slow height start stop}

theorem channel_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (left : start ∈ Ioo fold 0) (right : stop ∈ Ioo 0 (right fast height)) :
    Nonempty (Channel fast slow height start stop) := by
  have order := left.2.trans right.1
  have below (pos : ℝ) (mem : pos ∈ Icc start stop) : fast pos < height := by
    rcases le_total pos 0 with neg | pos'
    · have before := left.1.trans_le mem.1
      exact (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) ⟨before.le, neg⟩ before).trans_eq shape.top
    · exact (shape.right_mono pos' shape.right_pos.le (mem.2.trans_lt right.2)).trans_eq
        (shape.right_spec (right_mem_Icc.mpr shape.positive.le)).2
  obtain ⟨peak, member, largest⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order.le)
    shape.smooth.continuous.continuousOn
  let margin := min height (height - fast peak) / 2
  have positive : 0 < margin := half_pos (lt_min shape.positive (sub_pos.mpr (below peak member)))
  have strict := half_lt_self (lt_min shape.positive (sub_pos.mpr (below peak member)))
  have high : margin < height := strict.trans_le (min_le_left ..)
  have gap (pos : ℝ) (mem : pos ∈ Icc start stop) : fast pos < height - margin := by
    have small : margin < height - fast peak := strict.trans_le (min_le_right ..)
    linarith [show fast pos ≤ fast peak from largest mem]
  have one := shape.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have two := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  let domain := Icc (-1 : ℝ) 1 ×ˢ (Icc start stop ×ˢ band height margin)
  let expr := fun data : ℝ × ℝ × ℝ => velocity fast slow data.1 data.2.1 data.2.2
  have smooth : ContDiffOn ℝ 1 expr domain := by
    unfold expr velocity
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop)
      (fun _ mem => sub_ne_zero.mpr ((gap _ mem.2.1).trans_le mem.2.2.1).ne')
  have compact : IsCompact domain := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨bound, bounds⟩ := compact.bddAbove_image smooth.continuousOn.abs
  obtain ⟨lip, lipschitz⟩ := smooth.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))) compact
  let size := max 1 (max bound (lip : ℝ))
  refine ⟨margin, size, order, positive, high, lt_of_lt_of_le zero_lt_one (le_max_left ..), gap, ?_, ?_, ?_⟩
  · intro eps bias
    unfold BoxRegular Function.uncurry velocity
    exact contDiffOn_const.mul (ContDiffOn.fun_div (by fun_prop) (by fun_prop)
      (fun _ mem => sub_ne_zero.mpr ((gap _ mem.1).trans_le mem.2.1).ne'))
  · intro bias tiny pos mem level inside
    exact (bounds (mem_image_of_mem _ (show (bias, pos, level) ∈ domain from ⟨abs_le.mp tiny, mem, inside⟩))).trans
      ((le_max_left ..).trans (le_max_right ..))
  · intro bias target tiny near pos mem first here last there
    have result := lipschitz.dist_le_mul (bias, pos, first) ⟨abs_le.mp tiny, mem, here⟩
      (target, pos, last) ⟨abs_le.mp near, mem, there⟩
    simp only [expr, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (first - last))] at result
    exact result.trans (mul_le_mul ((le_max_right ..).trans (le_max_right ..))
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      (le_max_of_le_left (abs_nonneg _)) (by unfold size; positivity))

def Channel.cost (channel : Channel fast slow height start stop) := channel.size * (stop - start)

structure Channel.Run (channel : Channel fast slow height start stop) (eps bias entry : ℝ) (path : ℝ → ℝ) : Prop where
  begins : path start = entry
  bounded : MapsTo path (Icc start stop) (band height channel.margin)
  equation : ∀ pos ∈ Icc start stop, HasDerivAt path (eps * velocity fast slow bias pos (path pos)) pos

theorem variation {rate : ℝ → ℝ} {size : ℝ} (order : start ≤ stop) (pos : 0 ≤ size)
    (diff : ∀ coord ∈ Icc start stop, HasDerivAt path (rate coord) coord)
    (bound : ∀ coord ∈ Icc start stop, |rate coord| ≤ size) :
    ∀ coord ∈ Icc start stop, |path coord - path start| ≤ size * (stop - start) := by
  intro coord mem
  have estimate := (convex_Icc start stop).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := path) (C := size)
    (fun _ inside => (diff _ inside).differentiableAt)
    (fun _ inside => by rw [(diff _ inside).deriv, Real.norm_eq_abs]; exact bound _ inside)
    (left_mem_Icc.mpr order) mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr mem.1)] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_left (sub_le_sub mem.2 le_rfl) pos)

theorem Channel.cost_pos (channel : Channel fast slow height start stop) : 0 < channel.cost :=
  mul_pos channel.large (sub_pos.mpr channel.order)

theorem Channel.run (channel : Channel fast slow height start stop) (pos : 0 < eps) (tiny : |bias| ≤ 1)
    (short : eps * channel.cost ≤ channel.margin / 2) (close : |entry - height| ≤ channel.margin / 2) :
    ∃ path, channel.Run eps bias entry path := by
  have wide := channel.positive
  have bounds : height - channel.margin ≤ height + channel.margin := by linarith
  obtain ⟨path, first, diff, _⟩ := (channel.regular eps bias).clipped_solution channel.order.le bounds entry
  have estimate := variation channel.order.le (mul_pos pos channel.large).le diff (fun coord mem => by
    rw [abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (channel.bounded _ tiny _ mem _ (projIcc _ _ bounds (path coord)).property) pos.le)
  have valid : MapsTo path (Icc start stop) (band height channel.margin) := by
    intro coord mem
    have lean := estimate coord mem
    rw [first, mul_assoc] at lean
    have good := (abs_sub_le _ entry height).trans (add_le_add (lean.trans short) close)
    exact ⟨by linarith [(abs_le.mp good).1], by linarith [(abs_le.mp good).2]⟩
  refine ⟨path, first, valid, fun coord mem => (diff coord mem).congr_deriv ?_⟩
  simp [projIcc_of_mem bounds (valid mem)]

theorem Channel.Run.estimate (run : channel.Run eps bias entry path) (pos : 0 < eps) (tiny : |bias| ≤ 1) :
    ∀ coord ∈ Icc start stop, |path coord - entry| ≤ eps * channel.cost := by
  have bound := variation channel.order.le (mul_pos pos channel.large).le run.equation (fun coord mem => by
    rw [abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (channel.bounded _ tiny _ mem _ (run.bounded mem)) pos.le)
  simpa only [run.begins, mul_assoc, cost] using bound

end LongestPeriod.Jump

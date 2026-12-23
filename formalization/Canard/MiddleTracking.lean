module

public import Canard.NegativeHausdorff

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage

def balance (fast : ℝ → ℝ) (fold width coord : ℝ) := coord ^ 2 * phi fast fold (width * coord)

variable {fast slow path : ℝ → ℝ} {fold height delta bias cap base center width span step : ℝ}

theorem balance_identity (shape : H1 fast fold height) (width coord : ℝ) :
    width ^ 2 * balance fast fold width coord = height - fast (fold + width * coord) := by
  rw [shape.fold_expand, balance]
  ring

theorem balance_monotone (shape : H1 fast fold height) (positive : 0 < width) (small : 6 * width ≤ -fold) :
    MonotoneOn (balance fast fold width) (Icc 0 6) := by
  have inside (coord : ℝ) (member : coord ∈ Icc 0 6) : fold + width * coord ∈ Icc fold 0 :=
    ⟨le_add_of_nonneg_right (mul_nonneg positive.le member.1), by nlinarith [member.2]⟩
  intro first before second after order
  apply le_of_mul_le_mul_left _ (pow_pos positive 2)
  rw [balance_identity shape, balance_identity shape]
  exact sub_le_sub_left (shape.mid_anti.antitoneOn (inside _ before) (inside _ after)
    (add_le_add_right (mul_le_mul_of_nonneg_left order positive.le) _)) _

theorem balance_estimate {flow : ℝ → ℝ → ℝ} {rate : ℝ}
    (positive : 0 < step) (enough : 12 < step * span) (length : 0 ≤ span)
    (increases : MonotoneOn (balance fast fold width) (Icc 0 6))
    (eq : ∀ time ∈ Icc 0 span, HasDerivAt path (flow time (path time)) time)
    (bounded : ∀ time ∈ Icc 0 span, path time ∈ Icc 0 6)
    (small : ∀ time ∈ Icc 0 span, |rate * time| ≤ 2 * step)
    (scaled : ∀ time ∈ Icc 0 span, ∃ speed ∈ Icc (1/2 : ℝ) (3/2),
      flow time (path time) * speed = -1 + rate * time + balance fast fold width (path time)) :
    |balance fast fold width (path 0) - 1| < 4 * step := by
  have zero := bounded _ (left_mem_Icc.mpr length)
  have last := bounded _ (right_mem_Icc.mpr length)
  apply abs_lt.mpr
  constructor
  · by_contra! low
    have bad : -path 0 < -path 0 := by
      refine fence_above (path := fun time => -path time) (rate := fun time => -flow time (path time))
        positive (by linarith [zero.2]) length (fun time member => (eq time member).neg) ?_ (by linarith [last.1])
      intro time member order
      have smaller := increases (bounded time member) zero (neg_le_neg_iff.mp order)
      obtain ⟨speed, limits, scaledEq⟩ := scaled time member
      by_contra! fail
      have product := mul_le_mul_of_nonneg_right (show -step ≤ flow time (path time) by linarith)
        (show 0 ≤ speed by linarith [limits.1])
      nlinarith [limits.2, (abs_le.mp (small time member)).2]
    exact lt_irrefl _ bad
  · by_contra! high
    have bad : path 0 < path 0 := by
      refine fence_above positive (by linarith [zero.1]) length eq ?_ last.2
      intro time member order
      have larger := increases zero (bounded time member) order
      obtain ⟨speed, limits, scaledEq⟩ := scaled time member
      by_contra! fail
      have product := mul_le_mul_of_nonneg_right fail (show 0 ≤ speed by linarith [limits.1])
      nlinarith [limits.2, (abs_le.mp (small time member)).1]
    exact lt_irrefl _ bad

theorem forward_depth (large : 1 ≤ center) (past : 2 * base ≤ center) (within : center ≤ cap)
    (short : 4 * span ≤ center) {time : ℝ} (member : time ∈ Icc 0 span) :
    -localLevel center time ∈ Icc 0 cap ∧ base < -localLevel center time ∧ -localLevel center time ≤ center := by
  have root := Real.one_le_sqrt.mpr large
  have before : time / √center ≤ time := div_le_self member.1 root
  have nonneg := div_nonneg member.1 (Real.sqrt_nonneg center)
  unfold localLevel
  exact ⟨⟨by linarith [member.2], by linarith⟩, by linarith [member.2], by linarith⟩

theorem Crossing.forward_bounds (solution : Crossing fast slow fold delta bias cap base path)
    (large : 1 ≤ center) (past : 2 * base ≤ center) (within : center ≤ cap)
    (short : 4 * span ≤ center) {time : ℝ} (member : time ∈ Icc 0 span) :
    localPath center path time ∈ Icc 0 6 := by
  obtain ⟨inside, beyond, next⟩ := forward_depth large past within short member
  have pos := solution.positive _ inside beyond
  have bound := (solution.above _ inside).trans (wall_mono next)
  rw [neg_neg] at pos bound
  rw [abs_of_pos pos] at bound
  have root := Real.sqrt_pos_of_pos (zero_lt_one.trans_le large)
  exact ⟨(div_pos pos root).le, (div_le_iff₀ root).mpr (bound.trans (wall_ratio large))⟩

theorem Crossing.balance_bound (solution : Crossing fast slow fold delta bias cap base path)
    (shape : H1 fast fold height) (box : FoldBox fast slow fold delta bias cap) (widthPos : 0 < delta)
    (small : 6 * (delta * √center) ≤ -fold) (large : 1 ≤ center) (past : 2 * base ≤ center) (within : center ≤ cap)
    (short : 4 * span ≤ center) (positive : 0 < step) (enough : 12 < step * span) (length : 0 ≤ span)
    (slowRate : tau center * span ≤ 2 * step) :
    |balance fast fold (delta * √center) (path (-center) / √center) - 1| < 4 * step := by
  have pos := zero_lt_one.trans_le large
  have root := Real.sqrt_pos_of_pos pos
  have depth := fun time member => (forward_depth large past within short (time := time) member).1
  have inside : MapsTo (localLevel center) (Icc 0 span) (Icc (-cap) 0) := by
    intro time member
    have mem := depth time member
    exact ⟨by linarith [mem.2], by linarith [mem.1]⟩
  have eq := scaled_equation solution.equation pos inside
  have estimate := balance_estimate (rate := tau center) positive enough length
    (balance_monotone shape (mul_pos widthPos root) small) eq
    (fun _ mem => solution.forward_bounds large past within short mem)
  have tiny (time : ℝ) (mem : time ∈ Icc 0 span) : |tau center * time| ≤ 2 * step := by
    have nonneg : 0 ≤ tau center := by unfold tau; positivity
    rw [abs_of_nonneg (mul_nonneg nonneg mem.1)]
    exact (mul_le_mul_of_nonneg_left mem.2 nonneg).trans slowRate
  have scaled (time : ℝ) (mem : time ∈ Icc 0 span) :
      speed slow fold (moving (delta * √center) bias (tau center)) (localPath center path time) ∈ Icc (1/2) (3/2) := by
    have range := solution.above _ (depth time mem)
    rw [neg_neg] at range
    have drift := box.drift _ (range.trans (wall_mono (depth time mem).2))
    simpa [speed, inner, moving, localPath, show delta * √center * (path (localLevel center time) / √center) =
      delta * path (localLevel center time) by field_simp] using drift
  have bound := estimate tiny (fun time mem => ⟨_, scaled time mem, div_mul_cancel₀ _
    ((show (0 : ℝ) < 1/2 by norm_num).trans_le (scaled time mem).1).ne'⟩)
  simpa [localPath, localLevel] using bound

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases centers : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem middle_balance (shape : H1 fast fold height)
    (positive : ∀ᶠ idx in along, 0 < deltas idx) (large : Tendsto centers along atTop)
    (past : ∀ᶠ idx in along, 2 * bases idx ≤ centers idx) (within : ∀ᶠ idx in along, centers idx ≤ caps idx)
    (small : ∀ᶠ idx in along, 6 * (deltas idx * √(centers idx)) ≤ -fold)
    (boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx))
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) (paths idx)) :
    Tendsto (fun idx => balance fast fold (deltas idx * √(centers idx)) (paths idx (-centers idx) / √(centers idx)))
      along (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro tolerance pos
  let step := tolerance / 4
  let span := 13 / step
  have growth : 0 < step := by unfold step; positivity
  have length : 0 < span := by unfold span; positivity
  have enough : 12 < step * span := by unfold span; rw [mul_div_cancel₀ _ growth.ne']; norm_num
  have rate : Tendsto (fun idx => tau (centers idx)) along (𝓝 0) :=
    (large.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp large)).const_div_atTop 1
  have product := rate.mul_const span
  rw [zero_mul] at product
  filter_upwards [positive, large.eventually_ge_atTop 1, large.eventually_ge_atTop (4 * span), past, within, small,
    boxes, solutions, product.eventually_lt_const (by positivity : 0 < 2 * step)]
    with idx width deep short beyond member tiny box solution bound
  rw [Real.dist_eq]
  exact (solution.balance_bound shape box width tiny deep beyond member short growth enough length.le bound.le).trans_eq
    (by unfold step; ring)

end LongestPeriod.Passage

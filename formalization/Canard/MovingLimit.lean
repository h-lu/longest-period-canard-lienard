module

public import Canard.InteriorLimit
public import Canard.PassageClock

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage

def localLevel (base clock : ℝ) := -base + clock / √base

def localPath (base : ℝ) (path : ℝ → ℝ) (clock : ℝ) := path (localLevel base clock) / √base

def tau (base : ℝ) := 1 / (base * √base)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base start stop : ℝ}

theorem moving_energy (delta bias : ℝ) (positive : 0 < base) :
    epsilon (moving (delta * √base) bias (tau base)) = delta ^ 3 := by
  have root := Real.sqrt_pos_of_pos positive
  simp only [epsilon, moving, tau, mul_pow, pow_succ (√base) 2, Real.sq_sqrt positive.le]
  field_simp

theorem moving_position (fold height delta bias clock : ℝ) (path : ℝ → ℝ) (positive : 0 < base) :
    position fold height (moving (delta * √base) bias (tau base)) clock (localPath base path clock) =
      position fold height (inner delta bias) (localLevel base clock) (path (localLevel base clock)) := by
  have root := Real.sqrt_pos_of_pos positive
  simp only [position, moving, inner, localPath, mul_pow, Real.sq_sqrt positive.le, tau]
  congr 1
  · field_simp
  · unfold localLevel
    field_simp
    ring

theorem scaled_equation (eq : EquationOn fast slow fold (inner delta bias) path (Icc (-cap) 0))
    (positive : 0 < base) {window : Set ℝ} (inside : MapsTo (localLevel base) window (Icc (-cap) 0)) :
    EquationOn fast slow fold (moving (delta * √base) bias (tau base)) (localPath base path) window := by
  intro clock member
  have root := Real.sqrt_pos_of_pos positive
  have diff : HasDerivAt (localLevel base) (1 / √base) clock :=
    ((hasDerivAt_id' clock).div_const _).const_add _
  apply (((eq _ (inside member)).comp clock diff).div_const (√base)).congr_deriv
  rw [show ∀ value : ℝ, value * (1 / √base) / √base = value / base from fun value => by
    rw [← mul_div_assoc, div_div, ← sq, Real.sq_sqrt positive.le, mul_one]]
  simp only [slope, numerator, speed, inner, moving, localPath, one_mul, zero_add,
    show delta * √base * (path (localLevel base clock) / √base) = delta * path (localLevel base clock)
      by field_simp]
  rw [div_pow, Real.sq_sqrt positive.le]
  unfold tau localLevel
  field_simp

theorem recent_levels (large : 1 ≤ base) (room : 2 * base ≤ cap)
    (left : -start ≤ base) (right : stop ≤ base) :
    MapsTo (localLevel base) (Icc start stop) (Icc (-cap) 0) := by
  intro clock member
  have root := Real.one_le_sqrt.mpr large
  have rootPos : 0 < √base := by linarith
  have size : base ≤ base * √base := le_mul_of_one_le_right (by linarith) root
  have low : -base ≤ clock / √base := (le_div_iff₀ rootPos).mpr (by linarith [member.1])
  have high : clock / √base ≤ base := (div_le_iff₀ rootPos).mpr (by linarith [member.2])
  unfold localLevel
  exact ⟨by linarith, by linarith⟩

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

structure Escape (along : Filter Index) (deltas biases caps bases : Index → ℝ) : Prop where
  positive : ∀ᶠ idx in along, 0 < deltas idx
  biasSmall : Tendsto biases along (𝓝 0)
  recedes : Tendsto bases along atTop
  shallow : Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0)
  room : ∀ᶠ idx in along, 2 * bases idx ≤ caps idx

theorem Escape.widthSmall (escape : Escape along deltas biases caps bases) :
    Tendsto (fun idx => deltas idx * √(bases idx)) along (𝓝 0) := by
  have limit := escape.shallow.sqrt
  rw [Real.sqrt_zero] at limit
  apply limit.congr'
  filter_upwards [escape.positive] with idx pos
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le]

theorem Escape.small (escape : Escape along deltas biases caps bases) : Tendsto deltas along (𝓝 0) := by
  refine (escape.widthSmall.div_atTop (Real.tendsto_sqrt_atTop.comp escape.recedes)).congr' ?_
  filter_upwards [escape.recedes.eventually_gt_atTop 0] with idx pos
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos pos).ne'

theorem Escape.rateSmall (escape : Escape along deltas biases caps bases) :
    Tendsto (fun idx => tau (bases idx)) along (𝓝 0) :=
  (escape.recedes.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp escape.recedes)).const_div_atTop 1

theorem Escape.windows (escape : Escape along deltas biases caps bases) (start stop : ℝ) :
    ∀ᶠ idx in along, MapsTo (localLevel (bases idx)) (Icc start stop) (Icc (-(caps idx)) 0) := by
  filter_upwards [escape.room, escape.recedes.eventually_ge_atTop 1, escape.recedes.eventually_ge_atTop (-start),
    escape.recedes.eventually_ge_atTop stop] with idx room large left right
  exact recent_levels large room left right

theorem Escape.moving_convergence (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) (before : start < 0) (after : 0 < stop) :
    TendstoUniformlyOn (fun idx => localPath (bases idx) (paths idx)) Equator.crossing along (Ioo start stop) := by
  refine moving_limit shape control units before after escape.widthSmall escape.biasSmall escape.rateSmall ?_ ?_
  · filter_upwards [solutions] with idx sol
    simp [localPath, localLevel, sol.initial]
  · filter_upwards [solutions, escape.recedes.eventually_gt_atTop 0, escape.windows start stop]
      with idx sol positive inside
    exact scaled_equation sol.equation positive (inside.mono_left Ioo_subset_Icc_self)

theorem Escape.moving_at (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) (clock : ℝ) :
    Tendsto (fun idx => localPath (bases idx) (paths idx) clock) along (𝓝 (Equator.crossing clock)) := by
  have inside : clock ∈ Ioo (-(|clock| + 1)) (|clock| + 1) :=
    ⟨by linarith [neg_le_abs clock], by linarith [le_abs_self clock]⟩
  exact (escape.moving_convergence shape control units solutions (by linarith [abs_nonneg clock])
    (by linarith [abs_nonneg clock])).tendsto_at inside

end LongestPeriod.Passage

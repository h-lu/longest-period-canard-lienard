module

public import Canard.DepthDecay
public import Canard.Entrance

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def bend (fast : ℝ → ℝ) (fold pos : ℝ) := -dslope (deriv fast) fold pos

def driftAt (slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  speed slow fold (inner delta bias) (path (-depth))

def responseRate (fast slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  path (-depth) * (bend fast fold (fold + delta * path (-depth)) / driftAt slow fold delta bias path depth)

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper eta radius delta bias cap base depth pos small large : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem bend_continuous (shape : H1 fast fold height) : Continuous (bend fast fold) :=
  (smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 fold).continuous.neg

theorem bend_pos (shape : H1 fast fold height) (below : pos < 0) : 0 < bend fast fold pos := by
  unfold bend
  apply neg_pos.mpr
  rcases lt_trichotomy pos fold with early | rfl | late
  · rw [dslope_of_ne _ early.ne, slope_def_field, (shape.stationary fold).mpr (Or.inl rfl), sub_zero]
    exact div_neg_of_pos_of_neg (shape.left_sign early) (sub_neg.mpr early)
  · rw [dslope_same]; exact shape.concave
  · rw [dslope_of_ne _ late.ne', slope_def_field, (shape.stationary fold).mpr (Or.inl rfl), sub_zero]
    exact div_neg_of_neg_of_pos (shape.mid_sign ⟨late, below⟩) (sub_pos.mpr late)

theorem bend_bounds (shape : H1 fast fold height) (size : radius ∈ Ioo 0 (-fold)) :
    ∃ small > 0, ∃ large > 0, ∀ pos ∈ Icc (fold - radius) (fold + radius), bend fast fold pos ∈ Icc small large := by
  have nonempty := nonempty_Icc.mpr (show fold - radius ≤ fold + radius by linarith [size.1])
  obtain ⟨one, first, low⟩ := isCompact_Icc.exists_isMinOn nonempty (bend_continuous shape).continuousOn
  obtain ⟨two, last, high⟩ := isCompact_Icc.exists_isMaxOn nonempty (bend_continuous shape).continuousOn
  exact ⟨_, bend_pos shape (by linarith [first.2, size.2] : one < 0),
    _, bend_pos shape (by linarith [last.2, size.2] : two < 0), fun _ mem => ⟨low mem, high mem⟩⟩

namespace Crossing

variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
include arc

theorem depth_continuous : ContinuousOn (fun point => path (-point)) (Icc 0 cap) :=
  (HasDerivAt.continuousOn arc.equation).comp continuous_neg.continuousOn
    fun _ mem => ⟨neg_le_neg mem.2, neg_nonpos.mpr mem.1⟩

theorem drift_continuous (control : H2 slow fold lower upper) :
    ContinuousOn (driftAt slow fold delta bias path) (Icc 0 cap) :=
  continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
    (continuousOn_const.add (continuousOn_const.mul arc.depth_continuous)))

include box

theorem drift_bounds (mem : depth ∈ Icc 0 cap) : driftAt slow fold delta bias path depth ∈ Icc (1/2) (3/2) :=
  box.drift _ ((arc.above depth mem).trans (wall_mono mem.2))

theorem drift_pos (mem : depth ∈ Icc 0 cap) : 0 < driftAt slow fold delta bias path depth :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (arc.drift_bounds box mem).1

theorem response_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (responseRate fast slow fold delta bias path) (Icc 0 cap) :=
  arc.depth_continuous.mul (((bend_continuous shape).comp_continuousOn
    (continuousOn_const.add (continuousOn_const.mul arc.depth_continuous))).div₀
    (arc.drift_continuous control) (fun _ mem => (arc.drift_pos box mem).ne'))

theorem response_profile (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (low : 0 < small) (high : 0 < large)
    (bounds : ∀ pos ∈ Icc (fold - radius) (fold + radius), bend fast fold pos ∈ Icc small large)
    (short : |delta| * wall cap ≤ radius) :
    ResponseProfile (responseRate fast slow fold delta bias path) base cap (small / 32) (6 * large) := by
  let ratio := fun point => bend fast fold (fold + delta * path (-point)) / driftAt slow fold delta bias path point
  have bounded (point : ℝ) (mem : point ∈ Icc 0 cap) : ratio point ∈ Icc (small / 2) (2 * large) := by
    have near : |delta * path (-point)| ≤ radius := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ((arc.above point mem).trans (wall_mono mem.2)) (abs_nonneg _)).trans short
    obtain ⟨left, right⟩ := abs_le.mp near
    have here := bounds (fold + delta * path (-point)) ⟨by linarith, by linarith⟩
    have pos := arc.drift_pos box mem
    have drift := arc.drift_bounds box mem
    exact ⟨(le_div_iff₀ pos).mpr (by nlinarith only [here.1, low, drift.2]),
      (div_le_iff₀ pos).mpr (by nlinarith only [here.2, high, drift.1])⟩
  have nonneg (point : ℝ) (mem : point ∈ Icc 0 cap) := (half_pos low).le.trans (bounded point mem).1
  refine ⟨arc.whereAt, by positivity, by positivity, arc.response_continuous box shape control, ?_, ?_, ?_, ?_⟩
  · intro point mem
    exact mul_nonpos_of_nonpos_of_nonneg (arc.nonpositive point mem) (nonneg point ⟨mem.1, mem.2.trans arc.whereAt.2⟩)
  · intro point mem
    have valid : point ∈ Icc 0 cap := ⟨arc.whereAt.1.trans mem.1, mem.2⟩
    rcases mem.1.eq_or_lt with eq | gt
    · simp only [responseRate, ← eq, arc.initial, zero_mul, le_refl]
    exact mul_nonneg (arc.positive point valid gt).le (nonneg point valid)
  · intro point mem big away
    change _ ≤ |path (-point) * ratio point|
    rw [abs_mul, abs_of_nonneg (nonneg point mem)]
    apply le_trans _ (mul_le_mul (arc.below point mem big away) (bounded point mem).1 (half_pos low).le (abs_nonneg _))
    exact le_of_eq (by ring)
  · intro point mem
    change |path (-point) * ratio point| ≤ _
    rw [abs_mul, abs_of_nonneg (nonneg point mem)]
    apply (mul_le_mul (arc.above point mem) (bounded point mem).2 (nonneg point mem) (wall_nonneg _)).trans_eq
    unfold wall
    ring

end Crossing

theorem Entrance.response_profile (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ small > 0, ∃ large > 0, ∀ᶠ idx in along, ResponseProfile
      (responseRate fast slow fold (deltas idx) (biases idx) (paths idx)) (bases idx) (caps idx) small large := by
  have pos := Real.sqrt_pos_of_pos entrance.inside.1
  obtain ⟨small, low, large, high, bounds⟩ := bend_bounds shape
    (show 5 * √eta ∈ Ioo 0 (-fold) from ⟨by positivity, by linarith [entrance.narrow]⟩)
  refine ⟨small / 32, by positivity, 6 * large, by positivity, ?_⟩
  have tiny : Tendsto (fun idx => deltas idx ^ 2) along (𝓝 0) := by simpa using entrance.escape.small.pow 2
  filter_upwards [entrance.solutions, entrance.boxes, entrance.depth, tiny.eventually_le_const entrance.inside.1]
    with idx arc box depth short
  apply arc.response_profile box shape control low high bounds
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, wall_sq box.nonneg, mul_pow, Real.sq_sqrt entrance.inside.1.le]
  linarith [entrance.inside.1]

end LongestPeriod.Passage

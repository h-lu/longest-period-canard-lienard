module

public import Canard.WingLoss

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod

variable {fast slow path : ℝ → ℝ} {fold height lower upper eta delta bias cap base depth coeff bound limit : ℝ}
  {order : ℕ} {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}

theorem FiniteOrder.bounded (finite : FiniteOrder fast slow fold height order coeff) :
    ∃ bound ≥ 0, ∃ limit > 0, ∀ drop ∈ Ioo 0 limit, |divided fast slow fold height drop| ≤ bound * drop ^ order := by
  obtain ⟨size, positive, near⟩ := isBigO_iff'.mp finite.2
  obtain ⟨limit, pos, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  refine ⟨size + |coeff|, by positivity, min limit 1, lt_min pos zero_lt_one, ?_⟩
  intro drop mem
  have below := lt_min_iff.mp mem.2
  have good := mem.1
  have approx : ‖divided fast slow fold height drop - coeff * drop ^ order‖ ≤ size * ‖drop ^ (order + 1)‖ :=
    small ⟨mem.1, below.1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos good (order + 1)), pow_succ] at approx
  rw [← sub_zero (divided ..), add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (approx.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) below.2.le) positive.le
  rw [sub_zero, abs_mul, abs_of_pos (by positivity : 0 < drop ^ order)]

namespace Passage
variable {route : Route fast slow fold height} {family : Index → Lap}

theorem StripData.gap_width (strip : StripData fast slow fold eta delta bias cap)
    (shape : H1 fast fold height) (small : eta < height) (mem : depth ∈ Icc 0 cap) :
    weightedGap fast slow (fun _ => 1) fold (height - delta ^ 2 * depth) =
      divided fast slow fold height (delta ^ 2 * depth) * (delta * wingWidth fast fold height delta depth) := by
  have size := (mul_le_mul_of_nonneg_left mem.2 (sq_nonneg delta)).trans_lt (strip.depth.trans_lt small)
  have width := strip.pos
  have diff : delta * wingWidth fast fold height delta depth = middle fast fold (height - delta ^ 2 * depth) -
      left fast fold (height - delta ^ 2 * depth) := by
    norm_num [wingWidth, turnRoot, wingBranch]
    field_simp
    ring
  rw [diff, divided]
  norm_num only [weightedGap, wingPrice, weighted, wingBranch, one_mul, ite_true, neg_eq_self, one_ne_zero, ite_false]
  rcases mem.1.eq_or_lt with zero | pos
  · rw [← zero, mul_zero, sub_zero, ← shape.top, shape.mid_inverse (left_mem_Icc.mpr shape.negative.le),
      shape.left_inverse le_rfl, sub_self, sub_self, mul_zero]
  have inside := shape.interior (show height - delta ^ 2 * depth ∈ Ioo 0 height from
    ⟨sub_pos.mpr size, sub_lt_self _ (by positivity)⟩)
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (inside.1.trans inside.2.1.1).ne')).symm

theorem StripData.order_loss (strip : StripData fast slow fold eta delta bias cap)
    (shape : H1 fast fold height) (small : eta < height) (inside : base ∈ Icc 0 cap)
    (nonneg : 0 ≤ bound) (short : delta ^ 2 * base < limit)
    (uniform : ∀ drop ∈ Ioo 0 limit, |divided fast slow fold height drop| ≤ bound * drop ^ order) :
    |loss fast slow fold height (height - delta ^ 2 * base)| ≤
      4 * bound * ((delta ^ 2 * base) ^ order * depthPower base) * delta ^ 3 := by
  have pos := strip.pos
  have large := inside.1
  have estimate (depth : ℝ) (mem : depth ∈ Icc 0 base) :
      |weightedGap fast slow (fun _ => 1) fold (height - delta ^ 2 * depth)| ≤
        bound * (delta ^ 2 * base) ^ order * (delta * (4 * √base)) := by
    have sub := Icc_subset_Icc_right inside.2 mem
    rw [strip.gap_width shape small sub, abs_mul, abs_mul, abs_of_pos pos]
    have high := mul_le_mul_of_nonneg_left mem.2 (sq_nonneg delta)
    rcases mem.1.eq_or_lt with zero | positive
    · rw [← zero, mul_zero, divided, sub_zero, ← shape.top, shape.mid_inverse (left_mem_Icc.mpr shape.negative.le),
        shape.left_inverse le_rfl, sub_self, zero_div, abs_zero, zero_mul]
      positivity
    have boundAt := uniform _ ⟨by positivity, high.trans_lt short⟩
    exact mul_le_mul (boundAt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) high order) nonneg))
      (mul_le_mul_of_nonneg_left ((strip.wing_width shape sub).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mem.2) (by norm_num))) pos.le) (by positivity) (by positivity)
  rw [← loss_one, weightedLoss, depth_substitution, abs_mul, abs_of_pos (pow_pos pos 2)]
  have result := abs_uniform_integral (func := fun depth => weightedGap fast slow (fun _ => 1) fold
    (height - delta ^ 2 * depth)) large estimate
  exact (mul_le_mul_of_nonneg_left result (sq_nonneg delta)).trans_eq (by unfold depthPower; ring)

theorem Assembled.finite_loss (built : Assembled along deltas bases route family)
    (shape : H1 fast fold height) (finite : FiniteOrder fast slow fold height order coeff)
    (depths : Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0)) :
    (fun idx => loss fast slow fold height (height - deltas idx ^ 2 * bases idx)) =o[along]
      (fun idx => deltas idx ^ 3) := by
  obtain ⟨bound, nonneg, limit, pos, uniform⟩ := finite.bounded
  have small := depths.const_mul (4 * bound)
  rw [mul_zero] at small
  refine isLittleO_iff.mpr ?_
  intro tolerance positive
  have entry := built.passage.entrance
  filter_upwards [entry.strips, entry.solutions, built.scale.shallow.eventually_lt_const pos,
    small.eventually_le_const positive] with idx strip arc short ready
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos strip.pos 3)]
  exact (strip.order_loss shape entry.inside.2 arc.whereAt nonneg short uniform).trans
    (mul_le_mul_of_nonneg_right ready (pow_pos strip.pos 3).le)

end Passage
end LongestPeriod

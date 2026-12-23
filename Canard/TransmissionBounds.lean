module

public import Canard.VariationBounds
public import Canard.FlatProjection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper eta rate : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem depthPower_scale {delta : ℝ} (pos : 0 < delta) (point : ℝ) :
    depthPower (delta ^ 2 * point) = delta ^ 3 * depthPower point := by
  unfold depthPower
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le]
  ring

theorem exp_absorb (pos : 0 < rate) (size : ℝ) : ∀ᶠ eps : ℝ in 𝓝[>] 0,
    size / eps * Real.exp (-(2 * rate / eps)) ≤ Real.exp (-(rate / eps)) := by
  have zero := (Central.exp_flat pos 1).const_mul size
  rw [mul_zero] at zero
  filter_upwards [zero.eventually_le_const zero_lt_one] with eps bound
  rw [pow_one] at bound
  apply le_trans _ ((mul_le_mul_of_nonneg_right bound (Real.exp_pos (-(rate / eps))).le).trans_eq (one_mul _))
  rw [show -(2 * rate / eps) = -(rate / eps) + -(rate / eps) by ring, Real.exp_add]
  exact le_of_eq (by ring)

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
include entrance

theorem initial_flat (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ rate > 0, ∀ᶠ idx in along, 0 < sensitivity fast slow fold (deltas idx) (biases idx)
      (caps idx) (bases idx) (-(caps idx)) ∧ sensitivity fast slow fold (deltas idx) (biases idx)
      (caps idx) (bases idx) (-(caps idx)) ≤ Real.exp (-(rate / deltas idx ^ 3)) := by
  obtain ⟨small, low, large, high, event⟩ := entrance.variation shape control
  let decay := small * depthPower eta / 8
  have own := entrance.inside.1
  have pos : 0 < decay := by unfold decay depthPower; positivity
  let size := 2 * eta * Real.exp (4 * small)
  have scale : Scale along deltas bases := ⟨entrance.escape.positive, entrance.escape.recedes, entrance.escape.shallow⟩
  refine ⟨decay, pos, ?_⟩
  filter_upwards [event, entrance.depth, entrance.escape.room, scale.positive, scale.small.eventually_le_const zero_lt_one,
    scale.cube.eventually (exp_absorb pos size)] with idx bounds depth room positive short tiny
  have valid := bounds.arc.whereAt
  have capPos := valid.1.trans valid.2
  obtain ⟨good, peak⟩ := bounds.peak _ (right_mem_Icc.mpr capPos)
  refine ⟨good, peak.trans (le_trans ?_ tiny)⟩
  have arg : depthPower (caps idx) ≤ 2 * |depthPower (caps idx) - depthPower (bases idx)| := by
    have power := depthPower_lower valid.1 valid.2
    have ne := mul_le_mul_of_nonneg_right room (Real.sqrt_nonneg (caps idx))
    have le := le_abs_self (depthPower (caps idx) - depthPower (bases idx))
    unfold depthPower at power le ⊢
    linarith only [power, ne, le]
  have fine : 2 * decay / deltas idx ^ 3 = small / 4 * depthPower (caps idx) := by
    unfold decay
    rw [← depth, depthPower_scale positive]
    field_simp
    ring
  have baseBound : bases idx * deltas idx ^ 3 ≤ eta := by
    have rem := mul_le_mul_of_nonneg_left short (sq_nonneg (deltas idx))
    linarith only [depth, mul_le_mul_of_nonneg_left valid.2 (sq_nonneg (deltas idx)),
      mul_le_mul_of_nonneg_left rem valid.1]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by unfold size; positivity)
  · rw [le_div_iff₀ (pow_pos positive 3)]
    unfold size
    linarith only [mul_le_mul_of_nonneg_right baseBound (Real.exp_pos (4 * small)).le]
  · rw [Real.exp_le_exp, neg_le_neg_iff, fine]
    linarith only [mul_le_mul_of_nonneg_left arg low.le]

theorem terminal_lower (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < rate) :
    ∀ᶠ idx in along, Real.exp (-(rate / deltas idx ^ 3)) ≤
      sensitivity fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) 0 := by
  obtain ⟨small, low, large, high, event⟩ := entrance.variation shape control
  have depth := (depthPower_cont.continuousAt.tendsto.comp entrance.escape.shallow).const_mul (2 * large)
  simp only [Function.comp_def, show depthPower 0 = 0 by simp [depthPower], mul_zero] at depth
  filter_upwards [event, depth.eventually_le_const pos, entrance.escape.positive,
    entrance.escape.recedes.eventually_ge_atTop 2] with idx bounds short positive big
  apply le_trans _ bounds.terminal.1
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (show 1 ≤ bases idx / 2 by linarith))
  rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (pow_pos positive 3)]
  rw [depthPower_scale positive] at short
  linarith only [short]

end Entrance
end LongestPeriod.Passage

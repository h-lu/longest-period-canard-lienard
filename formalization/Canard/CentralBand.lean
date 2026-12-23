module

public import Canard.CentralMatch

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Central

structure Corridor (fast slow : ℝ → ℝ) (cap low high room : ℝ) : Prop extends Band slow cap low high where
  margin : 0 < room
  interior : MapsTo (principal fast slow) (Icc (-cap) cap) (Icc (low + room) (high - room))

variable {fast slow : ℝ → ℝ} {fold height lower upper cap low high scale room eps : ℝ}

theorem corridor_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (length : 0 < cap) (inside : fold < -cap) :
    ∃ low high room : ℝ, Corridor fast slow cap low high room := by
  let bottom := fun pos => min (principal fast slow pos) (dslope slow 0 pos)
  let top := fun pos => max (principal fast slow pos) (dslope slow 0 pos)
  have regular : ContinuousOn (principal fast slow) (Icc (-cap) cap) := fun _ mem =>
    (principal_smooth shape control (inside.trans_le mem.1)).continuousAt.continuousWithinAt
  have chord := (smooth_dslope control.smooth 0).continuous.continuousOn (s := Icc (-cap) cap)
  have ordered : -cap ≤ cap := by linarith
  obtain ⟨lo, member, minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ordered) (regular.inf chord)
  obtain ⟨hi, _, maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered) (regular.sup chord)
  have positive : 0 < bottom lo := lt_min (principal_pos shape control (inside.trans_le member.1))
    (control.divided_pos _)
  have bounds (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) :
      bottom lo ≤ min (principal fast slow pos) (dslope slow 0 pos) ∧
      max (principal fast slow pos) (dslope slow 0 pos) ≤ top hi := ⟨minimum mem, maximum mem⟩
  have both := bounds lo member
  refine ⟨bottom lo / 2, top hi + bottom lo / 2, bottom lo / 2,
    ⟨length, by positivity, ?_, control.zero, control.smooth.continuous, ?_⟩, by positivity, ?_⟩
  · linarith [(le_min_iff.mp both.1).1, (max_le_iff.mp both.2).1]
  · intro pos mem
    have here := bounds pos mem
    exact ⟨by linarith [(le_min_iff.mp here.1).2], by linarith [(max_le_iff.mp here.2).2]⟩
  · intro pos mem
    have here := bounds pos mem
    exact ⟨by linarith [(le_min_iff.mp here.1).1], by linarith [(max_le_iff.mp here.2).1]⟩

theorem Corridor.contains (corridor : Corridor fast slow cap low high room) {pos value : ℝ}
    (mem : pos ∈ Icc (-cap) cap) (close : |value - principal fast slow pos| < room) :
    value ∈ Ioo low high := by
  have good := corridor.interior mem
  exact ⟨by linarith [good.1, (abs_lt.mp close).1], by linarith [good.2, (abs_lt.mp close).2]⟩

theorem Band.drift_pos (band : Band slow cap low high) : 0 < drift low high := by
  have highPos := band.positive.trans_le band.ordered
  exact div_pos band.positive (by positivity)

theorem Band.ceiling_pos (band : Band slow cap low high) (scale : ℝ) : 0 < massCeiling cap low high scale :=
  div_pos (Real.exp_pos _) band.drift_pos

theorem exp_flat {decay : ℝ} (positive : 0 < decay) (order : ℕ) :
    Tendsto (fun eps : ℝ => Real.exp (-(decay / eps)) / eps ^ order) (𝓝[>] 0) (𝓝 0) := by
  have inverse := (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  have result := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero order).comp
    (inverse.const_mul_atTop positive)).div_const (decay ^ order)
  rw [zero_div] at result
  refine result.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps mem
  have pos : 0 < eps := mem
  simp only [Function.comp_apply, Pi.inv_apply, id_eq, ← div_eq_mul_inv, div_pow]
  field_simp

theorem Band.cost_flat (band : Band slow cap low high) (scale : ℝ) (order : ℕ) :
    Tendsto (fun eps : ℝ => cost eps cap low high scale / eps ^ order) (𝓝[>] 0) (𝓝 0) := by
  have flat := exp_flat (mul_pos band.drift_pos (pow_pos band.length 2)) order
  have small := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (Real.continuous_sqrt.tendsto (0 : ℝ))
  have result := ((flat.mul small).const_mul (Real.exp (lossRate low scale * cap) * high)).div_const
    (massFloor cap low high scale)
  simp only [zero_mul, mul_zero, zero_div] at result
  refine result.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps mem
  have pos : 0 < eps := mem
  have big := band.positive.trans_le band.ordered
  have nonzero : 0 < massFloor cap low high scale := Real.exp_pos _
  rw [cost, attenuation, weight, show drift low high / eps * cap ^ 2 = drift low high * cap ^ 2 / eps by ring]
  field_simp
  rw [Real.sq_sqrt pos.le]

theorem Band.cost_small (band : Band slow cap low high) (scale factor : ℝ) (order : ℕ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, cost eps cap low high scale * factor < eps ^ order := by
  have limit := (band.cost_flat scale order).mul_const factor
  rw [zero_mul] at limit
  filter_upwards [self_mem_nhdsWithin, limit.eventually (gt_mem_nhds zero_lt_one)] with eps mem small
  have pos : 0 < eps := mem
  rw [div_mul_eq_mul_div, div_lt_one (pow_pos pos order)] at small
  exact small

theorem Band.long (band : Band slow cap low high) : ∀ᶠ eps : ℝ in 𝓝[>] 0, √eps ≤ cap := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos band.length 2))] with eps small
  exact (Real.sqrt_le_left band.length.le).mpr (le_of_lt small)

end LongestPeriod.Central

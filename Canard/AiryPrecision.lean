module

public import Canard.AiryDefect
public import Canard.CriticalAction

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage
open Airy Inward

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {family : Index → Lap}

theorem log_cut : ∀ᶠ delta in 𝓝[>] 0, action (bracket 1 delta) = logWidth delta := by
  filter_upwards [logWidth_grows.eventually_gt_atTop 0] with delta pos
  rw [bracket, one_mul, action_fromAction pos]

theorem Scale.cutoff (scale : Scale along deltas bases) :
    ∀ᶠ idx in along, ∃ stop ∈ Icc 1 (bases idx), deltas idx * stop ^ 2 ≤ 1 ∧ |trail airyX stop| ≤ 3 * √stop ∧
      Real.exp (-action stop) ≤ deltas idx + Real.exp (-action (bases idx)) := by
  have right : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨scale.small, scale.positive⟩
  have mark := bracket_scale zero_lt_one
  have close : Tendsto (fun delta => action (bracket 1 delta) / logWidth (id delta)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [log_cut, logWidth_grows.eventually_gt_atTop 0] with delta eq pos
    rw [eq, id_eq, div_self pos.ne']
  have small := (mark.logarithmic_powers close 2).comp right
  have far := mark.recedes.comp right
  filter_upwards [scale.positive, right.eventually log_cut, small.eventually_le_const zero_lt_one,
    far.eventually_ge_atTop 1, scale.recedes.eventually_ge_atTop 1, far.eventually airy_trail_size,
    scale.recedes.eventually airy_trail_size] with idx pos eq short large big left last
  change deltas idx * bracket 1 (deltas idx) ^ 2 ≤ 1 at short
  rcases le_total (bases idx) (bracket 1 (deltas idx)) with before | after
  · exact ⟨bases idx, right_mem_Icc.mpr big, (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans big) before 2) pos.le).trans short, last, le_add_of_nonneg_left pos.le⟩
  refine ⟨bracket 1 (deltas idx), ⟨large, after⟩, short, left, ?_⟩
  rw [eq, logWidth, Real.log_inv, neg_neg, Real.exp_log pos]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem Assembled.airy_precision (built : Assembled along deltas bases route family) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    (fun idx => (family idx).foldPath 0 - airyX 0) =O[along]
      (fun idx => deltas idx + Real.exp (-action (bases idx))) := by
  obtain ⟨size, good⟩ := built.gauge shape control units
  obtain ⟨decay, pos, uniform⟩ := uniform_negative
  let loss := trailLoss size route.eta
  let early := 98 * size * momentCost (2 * decay) 0
  let late := 98 * size * momentCost kappa loss
  let edge := 9 * Real.exp loss
  refine IsBigO.of_bound (early + late + edge) ?_
  filter_upwards [good, built.scale.cutoff, built.scale.positive] with idx test cut positive
  obtain ⟨stop, inside, short, airy, below⟩ := cut
  have first := test.below_airy shape control pos uniform
  have last := test.above_airy shape control inside.1 inside.2 short airy
  have large := test.size_pos
  have one : 0 ≤ early := mul_nonneg (by positivity) (moment_cost_nonneg (by positivity) _)
  have two : 0 ≤ late := mul_nonneg (by positivity) (moment_cost_nonneg kappa_pos _)
  have three : 0 ≤ edge := by unfold edge; positivity
  have initial : airyX 0 - (family idx).foldPath 0 ≤ early * deltas idx := first.trans_eq (by unfold early; ring)
  have final : (family idx).foldPath 0 - airyX 0 ≤ edge * Real.exp (-action stop) + late * deltas idx :=
    last.trans_eq (by unfold edge late loss; ring)
  let total := deltas idx + Real.exp (-action (bases idx))
  have cheap : deltas idx ≤ total := le_add_of_nonneg_right (Real.exp_pos _).le
  have nonneg := positive.le.trans cheap
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg nonneg, abs_sub_le_iff]
  constructor
  · apply final.trans
    rw [add_mul, add_mul, add_comm (edge * _)]
    exact add_le_add (le_add_of_nonneg_left (mul_nonneg one nonneg) |>.trans' (mul_le_mul_of_nonneg_left cheap two))
      (mul_le_mul_of_nonneg_left below three)
  exact (initial.trans (mul_le_mul_of_nonneg_left cheap one)).trans (mul_le_mul_of_nonneg_right (by linarith) nonneg)

theorem Assembled.critical_datum (built : Atlas route laps) (scale : Scale along deltas bases)
    (localData : LocalData fast slow fold height lower upper 0 coeff)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => (laps (deltas idx, bases idx)).foldPath 0 - airyX 0) =O[along] deltas := by
  obtain ⟨constant, cost⟩ := (built.critical_action scale localData critical).bound
  have decay : (fun idx => Real.exp (-action (bases idx))) =O[along] deltas := by
    refine IsBigO.of_bound (Real.exp constant) ?_
    filter_upwards [scale.positive, cost] with idx pos bound
    rw [Real.norm_eq_abs, norm_one, mul_one, logWidth, Real.log_inv] at bound
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_of_pos pos]
    apply le_trans _ (le_of_eq (congrArg (Real.exp constant * ·) (Real.exp_log pos)))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [abs_le.mp bound]
  exact ((built.reindex scale).airy_precision localData.shape localData.bias localData.units).trans
    ((isBigO_refl deltas along).add decay)

end LongestPeriod.Passage

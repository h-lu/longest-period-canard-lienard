module

public import Canard.Crossing
public import Canard.DecayEstimate

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod

namespace Airy

theorem negative_on_left {level : ℝ} (below : level ≤ 0) : airyX level < 0 := by
  have nonneg : 0 ≤ argument level := div_nonneg (neg_nonneg.mpr below) scale_pos.le
  exact mul_neg_of_pos_of_neg (pow_pos scale_pos 2)
    (div_neg_of_neg_of_pos (canonical.decreasing _ nonneg) (canonical.positive _ nonneg))

theorem uniform_negative : ∃ decay > 0, ∀ level ≤ 0, airyX level ≤ -(2 * decay) := by
  obtain ⟨cut, far⟩ := eventually_atBot.mp
    (attracting_branch.2.2.1.negative.and (eventually_le_atBot (0 : ℝ)))
  have cont : ContinuousOn airyX (Icc cut 0) := fun time member =>
    (attracting_branch.2.1 _ (member.2.trans_lt attracting_branch.1)).continuousAt.continuousWithinAt
  obtain ⟨point, inside, largest⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (far cut le_rfl).2) cont
  have neg := negative_on_left inside.2
  refine ⟨min 1 (-airyX point) / 2, half_pos (lt_min one_pos (neg_pos.mpr neg)), ?_⟩
  intro level below
  rcases le_total level cut with small | late
  · linarith [(far level small).1, min_le_left (1 : ℝ) (-airyX point)]
  · have le : airyX level ≤ airyX point := largest ⟨late, below⟩
    linarith [min_le_right (1 : ℝ) (-airyX point)]

theorem size_far : ∀ᶠ depth : ℝ in atTop, |airyX (-depth)| ≤ 3 * depth := by
  have track := attracting_branch.2.2.1
  have gt : -3 < -√2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have bound := (track.comp tendsto_neg_atTop_atBot).eventually_const_lt gt
  filter_upwards [bound, eventually_gt_atTop (1 : ℝ)] with depth ratio large
  have positive := zero_lt_one.trans large
  simp only [Function.comp_apply, neg_neg] at ratio
  rw [lt_div_iff₀ (Real.sqrt_pos_of_pos positive)] at ratio
  have small : √depth ≤ depth := Real.sqrt_le_iff.mpr ⟨positive.le, by nlinarith⟩
  rw [abs_of_neg (negative_on_left (neg_nonpos.mpr positive.le))]
  linarith

end Airy

namespace Passage
open Airy

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth decay error : ℝ}

def residual (fast slow : ℝ → ℝ) (fold delta bias level coord : ℝ) :=
  slope fast slow fold (inner delta bias) level coord - (level + coord ^ 2 / 2)

theorem residual_small (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (depth : ℝ) (positive : 0 < error) :
    ∀ᶠ data : ℝ × ℝ in 𝓝 (0, 0), ∀ level ∈ Icc (-depth) 0, ∀ coord ∈ Icc (-(wall depth)) (wall depth),
      |residual fast slow fold data.1 data.2 level coord| ≤ error := by
  let value := fun input : Plane × Plane =>
    residual fast slow fold input.1.1 input.1.2 input.2.1 input.2.2
  let good := {input | |value input| ≤ error}
  let window := Icc (-depth) 0 ×ˢ Icc (-(wall depth)) (wall depth)
  have near : {(0, 0)} ×ˢ window ⊆ interior good := by
    rintro ⟨pair, level, coord⟩ ⟨first, _⟩
    change pair = (0, 0) at first
    subst pair
    have cont : ContinuousAt value ((0, 0), level, coord) := by
      have curve := shape.phi_smooth.continuous
      have drift := control.smooth.continuous
      have denom : speed slow fold (inner 0 0) coord ≠ 0 := by rw [inner, zero_speed units]; norm_num
      unfold value residual slope
      refine ContinuousAt.sub (ContinuousAt.div ?_ ?_ denom) (by fun_prop)
      · unfold numerator inner; fun_prop
      · unfold speed inner; fun_prop
    have zero : value ((0, 0), level, coord) = 0 := by
      simp [value, residual, inner, zero_width shape units]
    exact mem_interior_iff_mem_nhds.mpr (cont.abs (Iic_mem_nhds (by simpa [zero] using positive)))
  obtain ⟨params, _, opened, _, included, covers, bound⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_Icc.prod isCompact_Icc) isOpen_interior near
  filter_upwards [opened.mem_nhds (included (mem_singleton _))] with data inside
  intro level levelIn coord coordIn
  exact interior_subset (bound (a := (data, level, coord)) ⟨inside, covers ⟨levelIn, coordIn⟩⟩)

theorem Crossing.estimate (crossing : Crossing fast slow fold delta bias cap base path)
    (nonneg : 0 ≤ depth) (before : depth ≤ base) (positive : 0 < decay)
    (uniform : ∀ level ≤ 0, airyX level ≤ -(2 * decay))
    (small : ∀ level ∈ Icc (-depth) 0, ∀ coord ∈ Icc (-(wall depth)) (wall depth),
      |residual fast slow fold delta bias level coord| ≤ error) :
    ∀ level ∈ Icc (-depth) 0, |path level - airyX level| ≤
      envelope decay (wall depth + |airyX (-depth)|) error (-depth) level := by
  let rate := fun level => (path level + airyX level) / 2
  let source := fun level => residual fast slow fold delta bias level (path level)
  have order := neg_nonpos.mpr nonneg
  have capacity := before.trans crossing.whereAt.2
  have sub : Icc (-depth) 0 ⊆ Icc (-cap) 0 := Icc_subset_Icc (neg_le_neg capacity) le_rfl
  have left := fun level member => crossing.equation level (sub member)
  have right (level : ℝ) (member : level ∈ Icc (-depth) 0) :=
    attracting_branch.2.1 level (member.2.trans_lt attracting_branch.1)
  have cont : ContinuousOn rate (Icc (-depth) 0) :=
    ((HasDerivAt.continuousOn left).add (HasDerivAt.continuousOn right)).div_const 2
  have initial := (abs_sub (path (-depth)) (airyX (-depth))).trans
    (add_le_add (crossing.above _ ⟨nonneg, capacity⟩) le_rfl)
  refine linear_decay (path := fun level => path level - airyX level) (source := source) order positive initial
    cont ?_ ?_ ?_
  · intro level member
    apply ((left level member).fun_sub (right level member)).congr_deriv
    unfold rate source residual
    ring
  · intro level member
    have le := crossing.nonpositive (-level) ⟨neg_nonneg.mpr member.2, (neg_le.mp member.1).trans before⟩
    rw [neg_neg] at le
    unfold rate
    linarith [uniform _ member.2]
  · intro level member
    have depthLe := neg_le.mp member.1
    have bound := (crossing.above (-level) ⟨neg_nonneg.mpr member.2, depthLe.trans capacity⟩).trans
      (wall_mono depthLe)
    rw [neg_neg] at bound
    exact small _ member _ (abs_le.mp bound)

theorem wall_far : ∀ᶠ depth : ℝ in atTop, wall depth + |airyX (-depth)| ≤ 9 * depth := by
  filter_upwards [size_far, eventually_ge_atTop (1 : ℝ)] with depth bound large
  have root : √(1 + depth) ≤ 2 * depth := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  unfold wall
  linarith

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem crossing_tracks (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (small : Tendsto deltas along (𝓝 0))
    (biasSmall : Tendsto biases along (𝓝 0)) (escape : Tendsto bases along atTop)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) (cut : ℝ) :
    TendstoUniformlyOn paths airyX along (Icc (-cut) 0) := by
  obtain ⟨decay, positive, uniform⟩ := uniform_negative
  refine tendstoUniformlyOn_iff.mpr fun tolerance tiny => ?_
  have decayFar := (decay_linear (half_pos positive) 9).eventually_lt_const (half_pos tiny)
  obtain ⟨depth, large, beyond, expSmall, enough⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop (2 * cut)).and (decayFar.and wall_far))).exists
  have errorSmall := residual_small shape control units depth (mul_pos (half_pos tiny) positive)
  filter_upwards [solutions, escape.eventually (eventually_ge_atTop depth),
    (small.prodMk_nhds biasSmall).eventually errorSmall] with idx solution before close
  intro level member
  have inside : level ∈ Icc (-depth) 0 := ⟨by linarith [member.1], member.2⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (solution.estimate large before positive uniform close level inside).trans_lt ?_
  unfold envelope
  rw [mul_div_cancel_right₀ _ positive.ne']
  have expLe : Real.exp (-(decay * (level - -depth))) ≤ Real.exp (-(decay / 2 * depth)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [member.1]
  have factorPos : 0 ≤ 9 * depth := by positivity
  have strict := (mul_le_mul enough expLe (Real.exp_pos _).le factorPos).trans_lt expSmall
  linarith

theorem crossing_initial_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (small : Tendsto deltas along (𝓝 0))
    (biasSmall : Tendsto biases along (𝓝 0)) (escape : Tendsto bases along atTop)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    Tendsto (fun idx => paths idx 0) along (𝓝 (airyX 0)) :=
  (crossing_tracks shape control units small biasSmall escape solutions 0).tendsto_at (by simp)

end Passage
end LongestPeriod

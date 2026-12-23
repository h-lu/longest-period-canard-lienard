module

public import Canard.EntranceLimit
public import Canard.PositiveHausdorff

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace LongestPeriod.Passage
open Blowup

def joined (past future : ℝ → ℝ) (level : ℝ) := if level ≤ 0 then past level else future level

variable {fast slow path past future : ℝ → ℝ} {fold height lower upper eta radius : ℝ}
  {delta bias cap base bound stop level : ℝ}

theorem join_left (below : level ≤ 0) : joined past future level = past level := ite_eq_left below

theorem join_right (same : future 0 = past 0) (above : 0 ≤ level) : joined past future level = future level := by
  rcases above.eq_or_lt with rfl | strict
  · exact (join_left le_rfl).trans same.symm
  · exact ite_eq_right strict.not_ge

theorem joined_equation (crossing : Crossing fast slow fold delta bias cap base past)
    (exit : Departure fast slow fold delta bias bound (past 0) stop future) :
    EquationOn fast slow fold (inner delta bias) (joined past future) (Icc (-cap) stop) := by
  intro time member
  let rate := slope fast slow fold (inner delta bias) time (joined past future time)
  have left (before : time ≤ 0) : HasDerivWithinAt (joined past future) rate (Iic 0) time := by
    have diff : HasDerivAt past rate time := by
      unfold rate
      rw [join_left before]
      exact crossing.equation _ ⟨member.1, before⟩
    exact diff.hasDerivWithinAt.congr (fun _ mem => join_left mem) (join_left before)
  have right (after : 0 ≤ time) : HasDerivWithinAt (joined past future) rate (Ici 0) time := by
    have diff : HasDerivAt future rate time := by
      unfold rate
      rw [join_right exit.first after]
      exact exit.equation _ ⟨after, member.2⟩
    exact diff.hasDerivWithinAt.congr (fun _ mem => join_right exit.first mem) (join_right exit.first after)
  rcases lt_trichotomy time 0 with early | rfl | late
  · exact (left early.le).hasDerivAt (Iic_mem_nhds early)
  · exact ((right le_rfl).union (left le_rfl)).hasDerivAt (by simp [Ici_union_Iic])
  · exact (right late.le).hasDerivAt (Ici_mem_nhds late)

theorem join_segments (crossing : Crossing fast slow fold delta bias cap base past)
    (exit : Departure fast slow fold delta bias bound (past 0) stop future) :
    Crossing fast slow fold delta bias cap base (joined past future) ∧
    Departure fast slow fold delta bias bound (joined past future 0) stop (joined past future) := by
  have diff := joined_equation crossing exit
  have before := neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2)
  constructor
  · refine ⟨crossing.whereAt, (join_left (neg_nonpos.mpr crossing.whereAt.1)).trans crossing.initial,
      fun _ mem => diff _ (Icc_subset_Icc_right exit.pos.le mem), ?_, ?_, ?_, ?_, ?_⟩
    · intro depth mem; rw [join_left (neg_nonpos.mpr mem.1)]; exact crossing.above _ mem
    · intro depth mem; rw [join_left (neg_nonpos.mpr mem.1)]; exact crossing.below _ mem
    · intro depth mem; rw [join_left (neg_nonpos.mpr mem.1)]; exact crossing.positive _ mem
    · intro depth mem; rw [join_left (neg_nonpos.mpr mem.1)]; exact crossing.negative _ mem
    · intro depth mem; rw [join_left (neg_nonpos.mpr mem.1)]; exact crossing.nonpositive _ mem
  · exact ⟨by rw [join_left le_rfl]; exact exit.start, exit.pos, rfl, (join_right exit.first exit.pos.le).trans exit.last,
      exit.rising.congr (fun _ mem => (join_right exit.first mem.1).symm),
      fun _ mem => diff _ (Icc_subset_Icc_left before mem)⟩

theorem combined_equation (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path) :
    EquationOn fast slow fold (inner delta bias) path (Icc (-cap) stop) := by
  intro time member
  rcases le_total time 0 with before | after
  · exact crossing.equation _ ⟨member.1, before⟩
  · exact exit.equation _ ⟨after, member.2⟩

theorem combined_least (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path) (positive : 0 < delta) (height : ℝ) :
    IsLeast (Prod.fst '' arc fold height delta bias path (Icc (-cap) stop)) (fold + delta * leastCoord cap path) := by
  have least := crossing.least_position positive height
  have before := neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2)
  refine ⟨image_mono (image_mono (Icc_subset_Icc_right exit.pos.le)) least.1, ?_⟩
  rintro _ ⟨_, ⟨time, member, rfl⟩, rfl⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ positive.le
  rcases le_total time 0 with early | late
  · exact crossing.least.2 (mem_image_of_mem _ ⟨member.1, early⟩)
  · exact (crossing.least.2 (mem_image_of_mem _ (right_mem_Icc.mpr before))).trans
      (exit.rising.monotoneOn (left_mem_Icc.mpr exit.pos.le) ⟨late, member.2⟩ late)

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases bounds stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

structure ThroughFold (along : Filter Index) (fast slow : ℝ → ℝ) (fold height eta radius : ℝ)
    (deltas biases caps bases bounds stops : Index → ℝ) (paths : Index → ℝ → ℝ) : Prop where
  entrance : Entrance along fast slow fold height eta deltas biases caps bases paths
  departure : ExitFamily along fast slow fold deltas biases bounds (fun idx => paths idx 0) stops paths
  fixed : ∀ᶠ idx in along, deltas idx * bounds idx = radius

theorem through_fold (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∃ size > 0, ∀ eta ∈ Ioc 0 margin, ∀ radius ∈ Ioc 0 size, ∀ (deltas biases bases : Index → ℝ),
      (∀ᶠ idx in along, 0 < deltas idx) → Tendsto biases along (𝓝 0) → Tendsto bases along atTop →
      Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0) →
      ∃ stops paths, ThroughFold along fast slow fold height eta radius deltas biases
        (fun idx => eta / deltas idx ^ 2) bases (fun idx => radius / deltas idx) stops paths := by
  obtain ⟨margin, pos, enters⟩ := entrances (along := along) shape control units
  obtain ⟨size, width, exits⟩ := departures (along := along) shape control units
  refine ⟨margin, pos, size, width, ?_⟩
  intro eta inside radius small deltas biases bases positive biasSmall recedes shallow
  obtain ⟨pasts, entrance⟩ := enters eta inside deltas biases bases positive biasSmall recedes shallow
  have tiny := entrance.escape.small
  have initial := crossing_initial_limit shape control units tiny biasSmall recedes entrance.solutions
  have right : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨tiny, positive⟩
  have far : Tendsto (fun idx => radius / deltas idx) along atTop := by
    simp only [div_eq_mul_inv]
    exact right.inv_tendsto_nhdsGT_zero.const_mul_atTop small.1
  have fixed : ∀ᶠ idx in along, deltas idx * (radius / deltas idx) = radius :=
    positive.mono fun _ width => mul_div_cancel₀ _ width.ne'
  obtain ⟨stops, futures, exit⟩ := exits deltas biases (fun idx => radius / deltas idx) (fun idx => pasts idx 0)
    _ positive tiny biasSmall far (fixed.mono fun _ eq => eq.trans_le small.2) initial
  have both := (entrance.solutions.and exit.solutions).mono fun _ pair => join_segments pair.1 pair.2
  exact ⟨stops, fun idx => joined (pasts idx) (futures idx),
    ⟨entrance.inside, entrance.narrow, entrance.depth, entrance.escape, entrance.boxes, both.mono fun _ pair => pair.1⟩,
    ⟨positive, tiny, biasSmall, far, exit.boxes, both.mono fun _ pair => pair.2⟩, fixed⟩

theorem ThroughFold.initial_limit
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto (fun idx => paths idx 0) along (𝓝 (Airy.airyX 0)) :=
  crossing_initial_limit shape control units passage.departure.small passage.departure.biasSmall
    passage.entrance.escape.recedes passage.entrance.solutions

theorem ThroughFold.stop_limit
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto stops along (𝓝 Airy.airyPole) :=
  passage.departure.stop_limit shape control units airy_pole (passage.initial_limit shape control units)

theorem ThroughFold.excursion
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    (∀ᶠ idx in along, IsLeast (Prod.fst '' arc fold height (deltas idx) (biases idx) (paths idx)
      (Icc (-caps idx) (stops idx))) (fold + deltas idx * leastCoord (caps idx) (paths idx))) ∧
      (fun idx => fold - (fold + deltas idx * leastCoord (caps idx) (paths idx))) ~[along]
        (fun idx => √(2 * (deltas idx ^ 2 * bases idx))) := by
  refine ⟨?_, passage.entrance.escape.excursion shape control units passage.entrance.boxes passage.entrance.solutions⟩
  filter_upwards [passage.entrance.solutions, passage.departure.solutions, passage.departure.positive]
    with idx crossing exit width
  exact combined_least crossing exit width height

end LongestPeriod.Passage

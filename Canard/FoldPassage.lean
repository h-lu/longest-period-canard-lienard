module

public import Canard.PhysicalTime

@[expose] public section
noncomputable section
open Filter Set Topology Metric Asymptotics
namespace LongestPeriod.Passage

variable {fast slow path other : ℝ → ℝ} {fold height lower upper eta radius : ℝ}
  {delta bias base cap bound stop alternative : ℝ}

theorem segment_unique (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (out : ExitBox fast slow fold delta bias bound)
    (inside : base ∈ Ioo 0 cap) (positive : 0 < alternative)
    (eq : EquationOn fast slow fold (inner delta bias) other (Icc (-cap) alternative)) (initial : other (-base) = 0)
    (regular : ∀ time ∈ Ico 0 alternative, |other time| < bound) (last : other alternative = bound) :
    stop = alternative ∧ EqOn path other (Icc (-cap) stop) := by
  have early := crossing.unique shape control box inside
    (other := other) (fun _ mem => eq _ (Icc_subset_Icc_right positive.le mem)) initial
  have before := neg_nonpos.mpr (inside.1.le.trans inside.2.le)
  have same := early (right_mem_Icc.mpr before)
  have common : EqOn path other (Icc 0 (min stop alternative)) := by
    have first := Icc_subset_Icc_right (b := (0 : ℝ)) (min_le_left stop alternative)
    have second := Icc_subset_Icc_right (b := (0 : ℝ)) (min_le_right stop alternative)
    refine out.agree shape control (le_min exit.pos.le positive.le)
      (fun _ mem => exit.equation _ (first mem)) (fun _ mem => eq _ (Icc_subset_Icc_left before (second mem)))
      (fun _ mem => exit.bounded (first mem)) ?_ same
    intro time mem
    rcases (second mem).2.eq_or_lt with rfl | lt
    · rw [last, abs_of_nonneg ((abs_nonneg _).trans exit.start.le)]
    · exact (regular _ ⟨mem.1, lt⟩).le
  have endEq : stop = alternative := by
    rcases lt_trichotomy stop alternative with short | same | long
    · have hit := common (show stop ∈ Icc 0 (min stop alternative) from ⟨exit.pos.le, le_min le_rfl short.le⟩)
      exact ((abs_lt.mp (regular stop ⟨exit.pos.le, short⟩)).2.ne (hit.symm.trans exit.last)).elim
    · exact same
    · have hit := common (show alternative ∈ Icc 0 (min stop alternative) from ⟨positive.le, le_min long.le le_rfl⟩)
      have lt := exit.rising ⟨positive.le, long.le⟩ (right_mem_Icc.mpr exit.pos.le) long
      exact (lt.ne (hit.trans (last.trans exit.last.symm))).elim
  rw [← endEq, min_self] at common
  refine ⟨endEq, ?_⟩
  intro time member
  rcases le_total time 0 with left | right
  · exact early ⟨member.1, left⟩
  · exact common ⟨right, member.2⟩

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases bounds stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem ThroughFold.physical
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ idx in along, let delta := deltas idx; let path := paths idx; let stop := stops idx
      let trace := arc fold height delta (biases idx) path (Icc (-caps idx) stop)
      TraceSegment (field fast slow (delta ^ 3) (biases idx)) trace
        (fold + delta * path (-caps idx), height - eta) (fold + radius, height + delta ^ 2 * stop)
        (delta⁻¹ * elapsed slow fold delta (biases idx) path (-caps idx) stop) ∧
      (fold, height - delta ^ 2 * bases idx) ∈ trace ∧
      ∀ (other : ℝ → ℝ) (alternative : ℝ), 0 < alternative →
        EquationOn fast slow fold (inner delta (biases idx)) other (Icc (-caps idx) alternative) →
        other (-bases idx) = 0 → (∀ time ∈ Ico 0 alternative, |other time| < bounds idx) →
        other alternative = bounds idx → stop = alternative ∧ EqOn path other (Icc (-caps idx) stop) := by
  filter_upwards [passage.entrance.solutions, passage.departure.solutions, passage.entrance.boxes,
    passage.departure.boxes, passage.departure.positive, passage.entrance.depth, passage.fixed,
    passage.entrance.escape.recedes.eventually_gt_atTop 0, passage.entrance.escape.room]
    with idx crossing exit box out positive depth fixed recedes room
  have inside : bases idx ∈ Ioo 0 (caps idx) := ⟨recedes, by linarith⟩
  refine ⟨?_, ?_, fun _ _ => segment_unique crossing exit shape control box out inside⟩
  · simpa only [endpoint, mul_neg, depth, ← sub_eq_add_neg, exit.last, fixed] using
      physical_segment crossing exit shape control positive box out
  · refine ⟨-bases idx, ⟨neg_le_neg inside.2.le, (neg_nonpos.mpr recedes.le).trans exit.pos.le⟩, ?_⟩
    simp [position, inner, crossing.initial, sub_eq_add_neg]

theorem fold_passage (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∃ size > 0, ∀ eta ∈ Ioc 0 margin, ∀ radius ∈ Ioc 0 size, ∀ (deltas biases bases : Index → ℝ),
      (∀ᶠ idx in along, 0 < deltas idx) → Tendsto biases along (𝓝 0) → Tendsto bases along atTop →
      Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0) →
      let caps := fun idx => eta / deltas idx ^ 2
      ∃ (stops : Index → ℝ) (paths : Index → ℝ → ℝ),
        let traces := fun idx => arc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) (stops idx))
        let minima := fun idx => fold + deltas idx * leastCoord (caps idx) (paths idx)
        ThroughFold along fast slow fold height eta radius deltas biases caps bases
          (fun idx => radius / deltas idx) stops paths ∧
        (∀ᶠ idx in along, TraceSegment (field fast slow (deltas idx ^ 3) (biases idx)) (traces idx)
          (fold + deltas idx * paths idx (-caps idx), height - eta) (fold + radius, height + deltas idx ^ 2 * stops idx)
          ((deltas idx)⁻¹ * elapsed slow fold (deltas idx) (biases idx) (paths idx) (-caps idx) (stops idx)) ∧
          (fold, height - deltas idx ^ 2 * bases idx) ∈ traces idx ∧ IsLeast (Prod.fst '' traces idx) (minima idx)) ∧
        Tendsto (fun idx => paths idx 0) along (𝓝 (Airy.airyX 0)) ∧ Tendsto stops along (𝓝 Airy.airyPole) ∧
        (fun idx => fold - minima idx) ~[along] (fun idx => √(2 * (deltas idx ^ 2 * bases idx))) ∧
        Tendsto (fun idx => hausdorffDist (Blowup.liftSet fold height (deltas idx ^ 3) (traces idx))
          (foldLimit fast fold height eta radius)) along (𝓝 0) := by
  obtain ⟨margin, pos, size, width, works⟩ := through_fold (along := along) shape control units
  refine ⟨margin, pos, size, width, ?_⟩
  intro eta inside radius small deltas biases bases positive tiny recedes shallow caps
  obtain ⟨stops, paths, passage⟩ := works eta inside radius small deltas biases bases positive tiny recedes shallow
  have minimum := passage.excursion shape control units
  refine ⟨stops, paths, passage, ?_, passage.initial_limit shape control units,
    passage.stop_limit shape control units, minimum.2, passage.hausdorff shape control units⟩
  filter_upwards [passage.physical shape control, minimum.1] with idx actual least
  exact ⟨actual.1, actual.2.1, least⟩

end LongestPeriod.Passage

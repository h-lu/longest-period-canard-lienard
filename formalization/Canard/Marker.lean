module

public import Canard.Assembly

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper delta base : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {lap : Lap} {laps : Index → Lap}

theorem Route.left_bound (route : Route fast slow fold height) (shape : H1 fast fold height) :
    route.sections.middlePart.hi < -fold := by
  by_contra! after
  have before := route.sections.middlePart.window.inside.1
  have middle := route.sections.short shape
  have positive := route.sections.middlePart.box.rises (-fold) ⟨by linarith, after⟩
  change 0 < deriv (fast ∘ Neg.neg) (-fold) at positive
  rw [((shape.diff (- -fold)).hasDerivAt.comp (-fold) (hasDerivAt_id' (-fold)).neg).deriv, neg_neg,
    (shape.stationary _).mpr (Or.inl rfl)] at positive
  simp at positive

theorem Route.Run.outside (run : route.Run delta lap) (shape : H1 fast fold height)
    {state : Plane} (mem : state ∈ route.orbit delta lap) :
    fold < state.1 ∨ state ∈ piece fold height route.eta delta lap.bias lap.stop lap.foldPath := by
  rcases mem with central | ((left | (inside | jump)) | right)
  · obtain ⟨pos, fits, rfl⟩ := central
    exact Or.inl ((route.sections.short shape).trans_le fits.1)
  · obtain ⟨point, active, rfl⟩ := left
    have range := run.circuit.legs.first.range _ active
    exact Or.inl (by change fold < -point.1; linarith [route.left_bound shape, range.2])
  · exact Or.inr inside
  · obtain ⟨pos, fits, rfl⟩ := jump
    exact Or.inl (route.departure.1.trans_le fits.1)
  · exact Or.inl ((shape.negative.trans route.sections.positive).trans_le (run.circuit.legs.last.range _ right).1)

theorem Route.piece_subset (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :
    piece fold height route.eta delta lap.bias lap.stop lap.foldPath ⊆ route.orbit delta lap :=
  fun _ inside => Or.inr (Or.inl (Or.inr (Or.inl inside)))

def Marked (fold height delta base : ℝ) (trace : Set Plane) :=
  (fold, height - delta ^ 2 * base) ∈ trace ∧
    ∀ level < height, (fold, level) ∈ trace → level = height - delta ^ 2 * base

theorem Route.Run.marked (run : route.Run delta lap) (shape : H1 fast fold height) (positive : 0 < delta)
    (crossing : Crossing fast slow fold delta lap.bias (route.eta / delta ^ 2) base lap.foldPath)
    (late : 0 < lap.stop) : Marked fold height delta base (route.orbit delta lap) := by
  constructor
  · apply route.piece_subset
    refine ⟨-base, ⟨neg_le_neg crossing.whereAt.2, (neg_nonpos.mpr crossing.whereAt.1).trans late.le⟩, ?_⟩
    simp [position, inner, crossing.initial, sub_eq_add_neg]
  intro level below mem
  obtain ⟨time, fits, eq⟩ := (run.outside shape mem).resolve_left (lt_irrefl fold)
  simp only [position, inner, zero_add, one_mul, Prod.mk.injEq, add_eq_left, mul_eq_zero, positive.ne', false_or] at eq
  have earlier : time < 0 := by
    by_contra! nonneg
    linarith [eq.2, mul_nonneg (sq_nonneg delta) nonneg]
  have inside : -time ∈ Icc 0 (route.eta / delta ^ 2) := ⟨neg_nonneg.mpr earlier.le, neg_le.mp fits.1⟩
  have whereAt : -time = base := by
    rcases lt_trichotomy (-time) base with before | same | after
    · have neg := crossing.negative _ inside before (neg_pos.mpr earlier)
      rw [neg_neg, eq.1] at neg
      exact (lt_irrefl _ neg).elim
    · exact same
    · have pos := crossing.positive _ inside after
      rw [neg_neg, eq.1] at pos
      exact (lt_irrefl _ pos).elim
  rw [← whereAt, mul_neg, sub_neg_eq_add]
  exact eq.2.symm

theorem Assembled.scale (built : Assembled along deltas bases route laps) : Scale along deltas bases :=
  ⟨built.passage.departure.positive, built.passage.entrance.escape.recedes, built.passage.entrance.escape.shallow⟩

theorem Assembled.actual (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ idx in along, let lap := laps idx; let delta := deltas idx
      lap.bias ∈ Ioo lower upper ∧ Cycle (field fast slow (delta ^ 3) lap.bias) (route.orbit delta lap) (route.period delta lap) ∧
      Marked fold height delta (bases idx) (route.orbit delta lap) ∧
      IsLeast (Prod.fst '' route.orbit delta lap) (route.leftmost delta lap) := by
  have bias := built.passage.departure.biasSmall.eventually (Ioo_mem_nhds control.lowerNeg control.upperPos)
  filter_upwards [built.runs, built.scale.positive, built.passage.entrance.solutions, built.passage.departure.solutions,
    bias, (built.passage.excursion shape control units).1] with idx run pos crossing exit inside least
  have mark := run.marked shape pos crossing exit.pos
  refine ⟨inside, run.cycle, mark, image_mono (route.piece_subset _ _) least.1, ?_⟩
  rintro _ ⟨state, mem, rfl⟩
  have low : route.leftmost (deltas idx) (laps idx) ≤ fold := by
    have inner := (run.outside shape mark.1).resolve_left (lt_irrefl fold)
    exact least.2 (mem_image_of_mem Prod.fst inner)
  rcases run.outside shape mem with other | upperPart
  · exact low.trans other.le
  · exact least.2 (mem_image_of_mem _ upperPart)

theorem Assembled.excursion (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    (fun idx => fold - route.leftmost (deltas idx) (laps idx)) ~[along]
      (fun idx => √(2 * (deltas idx ^ 2 * bases idx))) := (built.passage.excursion shape control units).2

theorem Assembled.expansion (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ terms, Central.Series fast slow route.cut terms ∧ ∀ order : ℕ,
      (fun idx => (laps idx).bias - Central.partialBias terms order (deltas idx ^ 3)) =O[along]
        (fun idx => (deltas idx ^ 3) ^ (order + 1)) := by
  obtain ⟨terms, series⟩ := Central.series_exists shape control route.sections.positive (route.sections.short shape)
  exact ⟨terms, series, series.expansion route.corridor (scale := route.scale) built.scale.cube
    (built.runs.mono fun _ run => run.tiny.le) (built.runs.mono fun _ run => run.matches)⟩

theorem Assembled.vdp {route : Route cubic id (-1) (1/6)} (built : Assembled along deltas bases route laps) :
    (fun idx => (laps idx).bias - (-(deltas idx ^ 3) - 12 * (deltas idx ^ 3) ^ 2)) =O[along]
      (fun idx => (deltas idx ^ 3) ^ 3) := by
  obtain ⟨terms, series, small⟩ := built.expansion cubic_shape vdp_bias
  simpa only [series.vdp_second route.sections.positive] using small 2

end LongestPeriod.Passage

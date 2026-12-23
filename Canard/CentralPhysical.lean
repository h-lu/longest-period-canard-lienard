module

public import Canard.CentralClosing
public import Canard.Periodize

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Central

structure Segment (fast slow : ℝ → ℝ) (eps bias cap low high : ℝ) (path : ℝ → ℝ) : Prop where
  bounded : MapsTo path (Icc (-cap) cap) (Icc low high)
  equation : Equation fast slow eps bias path (Icc (-cap) cap)

def point (fast : ℝ → ℝ) (eps pos value : ℝ) : Plane := (pos, fast pos - eps * value)

def trace (fast : ℝ → ℝ) (eps cap : ℝ) (path : ℝ → ℝ) :=
  (fun pos => point fast eps pos (path pos)) '' Icc (-cap) cap

def time (eps cap : ℝ) (path : ℝ → ℝ) := ∫ pos in (-cap)..cap, (eps * path pos)⁻¹

def slowIntegral (weight : ℝ → ℝ) (cap : ℝ) (path : ℝ → ℝ) := ∫ pos in (-cap)..cap, weight pos / path pos

def avoidsLowerRay (arc : Set Plane) := ∀ state ∈ arc, state.1 = 0 → 0 ≤ state.2

variable {fast slow path left right : ℝ → ℝ} {fold height cap low high eps bias scale side first last : ℝ}

theorem Segment.wing_graph (segment : Segment fast slow eps bias cap low high path) (unit : |side| = 1) :
    Graph fast slow eps bias side 0 cap low high (wing path side) :=
  ⟨fun _ mem => segment.bounded (wing_mem unit mem), fun _ mem => segment.equation.wing_diff (wing_mem unit mem)⟩

theorem Pair.segment (pair : Pair fast slow eps bias cap low high left right) (eq : left 0 = right 0) :
    Segment fast slow eps bias cap low high (splice (fun pos => left (-pos)) right 0) := by
  have join : (fun pos => left (-pos)) 0 = right 0 := by simpa using eq
  have within (pos : ℝ) (member : pos ∈ Icc (-cap) 0) : -pos ∈ Icc 0 cap := by
    exact ⟨neg_nonneg.mpr member.2, neg_le.mp member.1⟩
  constructor
  · intro pos mem
    rcases le_total pos 0 with neg | posi
    · rw [splice_early _ _ neg]
      exact pair.minus.bounded (within pos ⟨mem.1, neg⟩)
    rw [splice_late join posi]
    exact pair.plus.bounded ⟨posi, mem.2⟩
  · refine splice_deriv (rate := vector fast slow eps bias) join ?_ ?_
    · intro pos mem
      apply ((pair.minus.equation _ (within _ mem)).comp pos (hasDerivAt_id' pos).neg).congr_deriv
      simp [outwardRate]
    · intro pos mem
      simpa [outwardRate] using pair.plus.equation pos mem

theorem matched_iff (length : 0 < cap) : MatchedAt fast slow eps bias cap low high first last ↔
    ∃ path, Segment fast slow eps bias cap low high path ∧ path (-cap) = first ∧ path cap = last := by
  constructor
  · rintro ⟨left, right, pair, eq, rfl, rfl⟩
    refine ⟨_, pair.segment eq, ?_, ?_⟩
    · rw [splice_early _ _ (neg_nonpos.mpr length.le), neg_neg]
    · exact splice_late (by simpa using eq) length.le
  · rintro ⟨path, segment, rfl, rfl⟩
    exact ⟨_, _, ⟨segment.wing_graph (by norm_num), segment.wing_graph abs_one⟩,
      by simp [wing], by simp [wing], by simp [wing]⟩

theorem Segment.unique {other : ℝ → ℝ} (segment : Segment fast slow eps bias cap low high path)
    (second : Segment fast slow eps bias cap low high other) (band : Band slow cap low high)
    (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (one : path (-cap) = other (-cap)) (two : path cap = other cap) : EqOn path other (Icc (-cap) cap) := by
  have compare (side : ℝ) (unit : |side| = 1) (last : path (side * cap) = other (side * cap)) :=
    (segment.wing_graph unit).unique (second.wing_graph unit) band unit positive small last
  intro pos mem
  rcases le_total pos 0 with before | after
  · simpa [wing] using compare (-1) (by norm_num) (by simpa using one)
      (show -pos ∈ Icc 0 cap from ⟨neg_nonneg.mpr before, neg_le.mp mem.1⟩)
  · simpa [wing] using compare 1 abs_one (by simpa using two) (show pos ∈ Icc 0 cap from ⟨after, mem.2⟩)

theorem Segment.continuous (segment : Segment fast slow eps bias cap low high path) :
    ContinuousOn path (Icc (-cap) cap) := HasDerivAt.continuousOn segment.equation

theorem Segment.physical (segment : Segment fast slow eps bias cap low high path)
    (shape : H1 fast fold height) (band : Band slow cap low high) (positive : 0 < eps) :
    TraceSegment (field fast slow eps bias) (trace fast eps cap path)
      (point fast eps cap (path cap)) (point fast eps (-cap) (path (-cap))) (time eps cap path) := by
  have pathPos (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) : 0 < path pos := band.positive.trans_le (segment.bounded mem).1
  apply TraceSegment.reverse
  refine time_change (curve := fun pos => point fast eps pos (path pos))
    (rate := fun pos => (eps * path pos)⁻¹) (by linarith [band.length])
    ((continuousOn_const.mul segment.continuous).inv₀ (fun pos mem => (mul_pos positive (pathPos pos mem)).ne'))
    (fun pos mem => inv_pos.mpr (mul_pos positive (pathPos pos mem))) ?_
  intro coord inside
  have ppos := pathPos coord inside
  have deriv := ((shape.diff coord).hasDerivAt).fun_sub ((segment.equation coord inside).const_mul eps)
  apply ((hasDerivAt_id' coord).prodMk deriv).congr_deriv
  ext <;> simp only [point, field, vector, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
    smul_eq_mul] <;> field_simp <;> ring

theorem time_eq (eps cap : ℝ) (path : ℝ → ℝ) : time eps cap path = eps⁻¹ * slowIntegral (fun _ => 1) cap path := by
  simp only [time, slowIntegral, one_div, mul_inv, intervalIntegral.integral_const_mul]

theorem Segment.cycle (segment : Segment fast slow eps bias cap low high path)
    (shape : H1 fast fold height) (band : Band slow cap low high) (positive : 0 < eps)
    {arc : Set Plane} {elapsed : ℝ} (outside : TraceSegment (field fast slow eps bias) arc
      (point fast eps (-cap) (path (-cap))) (point fast eps cap (path cap)) elapsed) (avoid : avoidsLowerRay arc) :
    Cycle (field fast slow eps bias) (trace fast eps cap path ∪ arc) (time eps cap path + elapsed) := by
  have zero : (0 : ℝ) ∈ Icc (-cap) cap := ⟨neg_nonpos.mpr band.length.le, band.length.le⟩
  apply (segment.physical shape band positive).cycle outside (point := point fast eps 0 (path 0))
  · rintro _ ⟨pos, mem, rfl⟩
    have decreasing := mul_pos positive (band.positive.trans_le (segment.bounded mem).1)
    simp only [field, point]
    linarith
  · exact ⟨0, zero, rfl⟩
  · intro member
    have nonneg := avoid _ member rfl
    have decreasing := mul_pos positive (band.positive.trans_le (segment.bounded zero).1)
    simp only [point, shape.bottom] at nonneg
    linarith

end LongestPeriod.Central

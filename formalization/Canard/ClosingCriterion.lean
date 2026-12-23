module

public import Canard.CentralTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Central

structure ReturnFamily (fast slow : ℝ → ℝ) (cap scale radius eps : ℝ)
    (first last : ℝ → ℝ) (arcs : ℝ → Set Plane) (elapsed : ℝ → ℝ) : Prop where
  beginData : EndData fast slow cap scale radius eps (-1) first
  endData : EndData fast slow cap scale radius eps 1 last
  outside : ∀ bias ∈ window scale eps, TraceSegment (field fast slow eps bias) (arcs bias)
    (point fast eps (-cap) (first bias)) (point fast eps cap (last bias)) (elapsed bias)
  avoid : ∀ bias ∈ window scale eps, avoidsLowerRay (arcs bias)

structure Closed (fast slow : ℝ → ℝ) (cap low high eps bias first last : ℝ) (arc : Set Plane)
    (elapsed : ℝ) (path : ℝ → ℝ) : Prop where
  segment : Segment fast slow eps bias cap low high path
  firstAt : path (-cap) = first
  lastAt : path cap = last
  cycle : Cycle (field fast slow eps bias) (trace fast eps cap path ∪ arc) (time eps cap path + elapsed)

def Closes (fast slow : ℝ → ℝ) (cap low high scale radius eps : ℝ) :=
  ∀ first last arcs elapsed, ReturnFamily fast slow cap scale radius eps first last arcs elapsed →
    ∃ bias, |bias| < scale * eps ∧ ∃ path,
      Closed fast slow cap low high eps bias (first bias) (last bias) (arcs bias) (elapsed bias) path

variable {fast slow path first last elapsed : ℝ → ℝ} {arcs : ℝ → Set Plane}
  {fold height lower upper cap low high room scale radius eps bias target : ℝ}

theorem Matchable.closes (matchable : Matchable fast slow cap low high scale radius eps)
    (shape : H1 fast fold height) (band : Band slow cap low high) (positive : 0 < eps) :
    Closes fast slow cap low high scale radius eps := by
  intro first last arcs elapsed data
  obtain ⟨bias, small, matched⟩ := matchable _ _ data.beginData data.endData
  obtain ⟨path, segment, one, two⟩ := (matched_iff band.length).mp matched
  have inside : bias ∈ window scale eps := abs_le.mp small.le
  refine ⟨bias, small, path, segment, one, two, segment.cycle shape band positive ?_ (data.avoid _ inside)⟩
  rw [one, two]
  exact data.outside _ inside

theorem Closes.unique (closes : Closes fast slow cap low high scale radius eps)
    (band : Band slow cap low high) (positive : 0 < eps) (long : √eps ≤ cap)
    (data : ReturnFamily fast slow cap scale radius eps first last arcs elapsed)
    {bound : ℝ} (one : Varies first scale eps bound) (two : Varies last scale eps bound)
    (flat : cost eps cap low high scale * bound < 1) :
    ∃ bias, |bias| < scale * eps ∧ ∃ path,
      Closed fast slow cap low high eps bias (first bias) (last bias) (arcs bias) (elapsed bias) path ∧
      ∀ target, |target| ≤ scale * eps → ∀ other,
        Segment fast slow eps target cap low high other → other (-cap) = first target → other cap = last target →
        target = bias ∧ EqOn other path (Icc (-cap) cap) := by
  obtain ⟨bias, small, path, closed⟩ := closes _ _ _ _ data
  have matched : MatchedAt fast slow eps bias cap low high (first bias) (last bias) :=
    (matched_iff band.length).mpr ⟨path, closed.segment, closed.firstAt, closed.lastAt⟩
  refine ⟨bias, small, path, closed, ?_⟩
  intro target near other segment beginEq endEq
  have second : MatchedAt fast slow eps target cap low high (first target) (last target) :=
    (matched_iff band.length).mpr ⟨other, segment, beginEq, endEq⟩
  have eq := second.unique matched band positive near small.le long one two flat
  subst target
  exact ⟨rfl, segment.unique closed.segment band positive near (beginEq.trans closed.firstAt.symm)
    (endEq.trans closed.lastAt.symm)⟩

theorem closing_criterion (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (length : 0 < cap) (inside : fold < -cap) :
    ∃ low high room threshold : ℝ, Corridor fast slow cap low high room ∧ 0 < threshold ∧
      ∀ scale ≥ threshold, ∃ radius : ℝ, 0 < radius ∧
        ∀ᶠ eps : ℝ in 𝓝[>] 0, Closes fast slow cap low high scale radius eps := by
  obtain ⟨low, high, room, corridor⟩ := corridor_exists shape control length inside
  obtain ⟨threshold, pos, works⟩ := corridor.matchable shape control inside
  refine ⟨low, high, room, threshold, corridor, pos, ?_⟩
  intro scale large
  obtain ⟨radius, good, uniform⟩ := works scale large
  refine ⟨radius, good, ?_⟩
  filter_upwards [self_mem_nhdsWithin, uniform] with eps positive matchable
  exact matchable.closes shape corridor.toBand positive

theorem closing_expansion (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (length : 0 < cap) (inside : fold < -cap) :
    ∃ terms, Series fast slow cap terms ∧ ∃ low high room threshold : ℝ,
      Corridor fast slow cap low high room ∧ 0 < threshold ∧ ∀ scale ≥ threshold, ∃ radius : ℝ, 0 < radius ∧
      ∀ order : ℕ, ∃ size error : ℝ, 0 < size ∧ 0 < error ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ first last arcs elapsed, ReturnFamily fast slow cap scale radius eps first last arcs elapsed →
      ∃ bias, |bias| < scale * eps ∧ |bias - partialBias terms order eps| ≤ size * eps ^ (order + 1) ∧
        ∃ path, Closed fast slow cap low high eps bias (first bias) (last bias) (arcs bias) (elapsed bias) path ∧
          |time eps cap path - (∫ pos in (-cap)..cap, clockRate fast slow pos) / eps| ≤ error := by
  obtain ⟨terms, series⟩ := series_exists shape control length inside
  obtain ⟨low, high, room, threshold, corridor, pos, uniform⟩ := closing_criterion shape control length inside
  refine ⟨terms, series, low, high, room, threshold, corridor, pos, ?_⟩
  intro scale large
  obtain ⟨radius, good, works⟩ := uniform scale large
  obtain ⟨error, errorPos, elapsedBound⟩ := corridor.physical_time shape control inside scale
  refine ⟨radius, good, ?_⟩
  intro order
  obtain ⟨size, sizePos, biasBound⟩ := series.matched_bias corridor scale order
  refine ⟨size, error, sizePos, errorPos, ?_⟩
  filter_upwards [works, elapsedBound, biasBound] with eps close timeAccurate biasAccurate
  intro first last arcs elapsed data
  obtain ⟨bias, small, path, closed⟩ := close _ _ _ _ data
  have matched : MatchedAt fast slow eps bias cap low high (first bias) (last bias) :=
    (matched_iff length).mpr ⟨path, closed.segment, closed.firstAt, closed.lastAt⟩
  exact ⟨bias, small, biasAccurate bias small.le matched.matches, path, closed,
    timeAccurate bias small.le path closed.segment⟩

end LongestPeriod.Central

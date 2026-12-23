module

public import Canard.Station

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

theorem Central.avoidsLowerRay.union {former latter : Set Plane} (left : avoidsLowerRay former)
    (right : avoidsLowerRay latter) : avoidsLowerRay (former ∪ latter) := by
  rintro state (first | last)
  · exact left state first
  · exact right state last

namespace Branch

structure Sections (fast slow : ℝ → ℝ) (fold height cut level port : ℝ) where
  middlePart : Station (mirror fast) (reverseSpeed slow) cut (-middle fast fold level) level
  rightPart : Station fast slow cut (right fast height) height
  high : level ∈ Ioo 0 height
  positive : 0 < cut
  beyond : port ∈ Ioo cut (right fast height)

variable {fast slow starts entries times path before after : ℝ → ℝ} {arcs : ℝ → Set Plane}
  {fold height lower upper cut level port scale radius eps low high bias entry start stop finish duration : ℝ}
  {bridge : Set Plane} {sections : Sections fast slow fold height cut level port}

theorem sections_exist (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (high : level ∈ Ioo 0 height) (inside : port ∈ Ioo 0 (right fast height)) :
    ∃ cut, Nonempty (Sections fast slow fold height cut level port) := by
  obtain ⟨cut, positive, short⟩ := exists_between (lt_min inside.1 (neg_pos.mpr (shape.interior high).2.1.2))
  obtain ⟨one, two⟩ := lt_min_iff.mp short
  obtain ⟨toward⟩ := middle_station shape control high positive two
  obtain ⟨away⟩ := right_station shape control positive (one.trans inside.2)
  exact ⟨cut, ⟨toward, away, high, positive, one, inside.2⟩⟩

theorem Sections.short (sections : Sections fast slow fold height cut level port) (shape : H1 fast fold height) :
    fold < -cut := by
  have mid := sections.middlePart.inner.1
  linarith [(shape.interior sections.high).2.1.1]

structure Bridge (fast slow : ℝ → ℝ) (level port eps bias start entry : ℝ) (bridge : Set Plane)
    (duration : ℝ) : Prop where
  segment : TraceSegment (field fast slow eps bias) bridge (start, level) (port, entry) duration
  avoid : Central.avoidsLowerRay bridge

structure Sections.Input (sections : Sections fast slow fold height cut level port) (scale eps : ℝ)
    (starts entries : ℝ → ℝ) (arcs : ℝ → Set Plane) (times : ℝ → ℝ) : Prop where
  startCont : ContinuousOn starts (Central.window scale eps)
  entryCont : ContinuousOn entries (Central.window scale eps)
  first : ∀ bias ∈ Central.window scale eps, sections.middlePart.Accepts level (-starts bias)
  last : ∀ bias ∈ Central.window scale eps, sections.rightPart.Accepts (entries bias) port
  top : ∀ bias ∈ Central.window scale eps,
    Bridge fast slow level port eps bias (starts bias) (entries bias) (arcs bias) (times bias)

def outerArc (level entry stop finish : ℝ) (before after : ℝ → ℝ) (bridge : Set Plane) :=
  reflect '' arc level stop before ∪ bridge ∪ arc entry finish after

def outerTime (slow : ℝ → ℝ) (eps bias stop finish : ℝ) (before after : ℝ → ℝ) (duration : ℝ) :=
  time (reverseSpeed slow) eps (-bias) stop before + duration + time slow eps bias finish after

structure Sections.Legs (sections : Sections fast slow fold height cut level port)
    (eps bias start entry stop finish : ℝ) (before after : ℝ → ℝ) : Prop where
  first : sections.middlePart.Run eps (-bias) level (-start) before stop
  last : sections.rightPart.Run eps bias entry port after finish

theorem Sections.Legs.outside
    (legs : sections.Legs eps bias start entry stop finish before after)
    (top : Bridge fast slow level port eps bias start entry bridge duration) (pos : 0 < eps)
    (one : |bias| ≤ sections.middlePart.small) (two : |bias| ≤ sections.rightPart.small) :
    TraceSegment (field fast slow eps bias) (outerArc level entry stop finish before after bridge)
      (Central.point fast eps (-cut) (datum (mirror fast) eps level cut stop))
      (Central.point fast eps cut (datum fast eps entry cut finish))
      (outerTime slow eps bias stop finish before after duration) := by
  have left := legs.first.backward sections.middlePart.box pos one sections.middlePart.window.long
  rw [neg_neg] at left
  exact (left.append top.segment).append (legs.last.physical sections.rightPart.box pos two sections.rightPart.window.long)

theorem Sections.Legs.avoid
    (legs : sections.Legs eps bias start entry stop finish before after)
    (top : Bridge fast slow level port eps bias start entry bridge duration) :
    Central.avoidsLowerRay (outerArc level entry stop finish before after bridge) :=
  ((legs.first.avoid_reflected sections.positive).union top.avoid).union (legs.last.avoid sections.positive)

theorem Sections.return_family (sections : Sections fast slow fold height cut level port)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (scale : ℝ) (good : 0 < radius) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ starts entries arcs times, sections.Input scale eps starts entries arcs times →
      ∃ (before after : ℝ → ℝ → ℝ) (stops finishes : ℝ → ℝ),
        (∀ bias ∈ Central.window scale eps, sections.Legs eps bias (starts bias) (entries bias)
          (stops bias) (finishes bias) (before bias) (after bias)) ∧
        Central.ReturnFamily fast slow cut scale radius eps
          (fun bias => datum (mirror fast) eps level cut (stops bias))
          (fun bias => datum fast eps (entries bias) cut (finishes bias))
          (fun bias => outerArc level (entries bias) (stops bias) (finishes bias) (before bias) (after bias) (arcs bias))
          (fun bias => outerTime slow eps bias (stops bias) (finishes bias) (before bias) (after bias) (times bias)) := by
  have beginEq := middle_principal shape control sections.positive (sections.short shape)
  have endEq := right_principal shape control sections.positive
  filter_upwards [self_mem_nhdsWithin, sections.middlePart.transfer (by simp) beginEq scale good,
    sections.rightPart.transfer (by simp) endEq scale good] with eps pos middleData rightData
  intro starts entries arcs times data
  obtain ⟨before, stops, first, left⟩ := middleData.2 (fun _ => level) (fun bias => -starts bias)
    continuousOn_const data.startCont.neg data.first
  obtain ⟨after, finishes, last, right⟩ := rightData.2 entries (fun _ => port)
    data.entryCont continuousOn_const data.last
  have valid (bias : ℝ) (mem : bias ∈ Central.window scale eps) :
      sections.Legs eps bias (starts bias) (entries bias) (stops bias) (finishes bias) (before bias) (after bias) :=
    ⟨by simpa using left _ mem, by simpa using right _ mem⟩
  refine ⟨before, after, stops, finishes, valid, first, last, ?_, fun _ mem => (valid _ mem).avoid (data.top _ mem)⟩
  intro bias mem
  have bound : |bias| ≤ scale * eps := abs_le.mpr mem
  exact (valid _ mem).outside (data.top _ mem) pos (bound.trans middleData.1) (bound.trans rightData.1)

structure Sections.Circuit (sections : Sections fast slow fold height cut level port)
    (low high eps bias start entry stop finish : ℝ) (path before after : ℝ → ℝ) (bridge : Set Plane)
    (duration : ℝ) : Prop where
  top : Bridge fast slow level port eps bias start entry bridge duration
  legs : sections.Legs eps bias start entry stop finish before after
  closed : Central.Closed fast slow cut low high eps bias (datum (mirror fast) eps level cut stop)
    (datum fast eps entry cut finish) (outerArc level entry stop finish before after bridge)
    (outerTime slow eps bias stop finish before after duration) path

theorem Sections.close (sections : Sections fast slow fold height cut level port)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ low high room threshold : ℝ, Central.Corridor fast slow cut low high room ∧ 0 < threshold ∧
      ∀ scale ≥ threshold, ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ starts entries arcs times,
      sections.Input scale eps starts entries arcs times →
      ∃ bias, |bias| < scale * eps ∧ ∃ stop finish path before after,
        sections.Circuit low high eps bias (starts bias) (entries bias) stop finish path before after
          (arcs bias) (times bias) := by
  obtain ⟨low, high, room, threshold, corridor, positive, result⟩ :=
    Central.closing_criterion shape control sections.positive (sections.short shape)
  refine ⟨low, high, room, threshold, corridor, positive, ?_⟩
  intro scale large
  obtain ⟨radius, good, works⟩ := result scale large
  filter_upwards [works, sections.return_family shape control scale good] with eps close build
  intro starts entries arcs times data
  obtain ⟨before, after, stops, finishes, legs, family⟩ := build _ _ _ _ data
  obtain ⟨bias, small, path, closed⟩ := close _ _ _ _ family
  have mem : bias ∈ Central.window scale eps := abs_le.mp small.le
  exact ⟨bias, small, stops bias, finishes bias, path, before bias, after bias,
    data.top bias mem, legs bias mem, closed⟩

end Branch
end LongestPeriod

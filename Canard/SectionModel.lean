module

public import Canard.Floquet

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod

def closedTrip (rhs : Plane → Plane) (point : Plane) (length : ℝ) : Prop :=
  0 < length ∧ ∃ path, Follows rhs path (Icc 0 length) ∧ path 0 = point ∧ path length = point

def displacement (target : Plane → ℝ) (data : Plane) := target data - data.2

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration start stop : ℝ} {trace : Set Plane}
  {point : Plane} {clock target : Plane → ℝ} {path : ℝ → Plane} {evolve : Evolution}

theorem VerticalTransit.characterize
    (pass : VerticalTransit evolve bias duration (path 0) (path 0) clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (positive : 0 < duration) (short : duration < stop) :
    ∀ᶠ pair in 𝓝 ((bias, (path 0).2), duration), let data := pair.1
      closedTrip (field fast slow eps data.1) ((path 0).1, data.2) pair.2 ↔
        target data = data.2 ∧ clock data = pair.2 := by
  filter_upwards [pass.unique, continuousAt_fst flow.near_launch, continuousAt_fst pass.arrives,
    continuousAt_snd (Ioo_mem_nhds positive short)] with pair unique sol arrives inside
  intro data
  have segment : Follows (field fast slow eps data.1) (evolve (launch (path 0).1 data)) (Icc 0 pair.2) :=
    fun _ mem => sol.2 _ ⟨flow.before.trans_le mem.1, mem.2.trans_lt inside.2⟩
  constructor
  · rintro ⟨pos, other, run, initial, final⟩
    have smooth : ContDiff ℝ 1 (field fast slow eps data.1) :=
      (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
    have endEq := (segment.shared run smooth (sol.1.trans initial.symm) (right_mem_Icc.mpr pos.le) le_rfl).trans final
    have horizontal := congrArg Prod.fst endEq
    have hit : clock data = pair.2 := unique.mp horizontal
    change evolve (launch (path 0).1 data) (clock data) = ((path 0).1, target data) at arrives
    rw [hit] at arrives
    have value := congrArg Prod.snd (arrives.symm.trans endEq)
    exact ⟨value, hit⟩
  · rintro ⟨closed, hit⟩
    refine ⟨inside.1, _, segment, sol.1, ?_⟩
    rw [← hit, arrives, closed]

theorem Hyperbolic.section (stable : Hyperbolic fast slow eps bias trace duration)
    (cycle : Cycle (field fast slow eps bias) trace duration) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : point ∈ trace)
    (model : ReturnMap fast slow eps bias point duration clock target) :
    ∃ level, ImplicitSection (displacement target) bias point.2 level := by
  have derivative := cycle.return_derivative shape control inside model
  rw [← cycle.floquet shape control] at derivative
  exact implicit_section (equation := displacement target)
    (model.smooth.mono fun _ both => both.2.sub contDiffAt_snd)
    (derivative.sub (hasDerivAt_id' point.2)) (sub_ne_zero.mpr stable)

theorem ReturnMap.cycles (model : ReturnMap fast slow eps bias point duration clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (base : path 0 = point)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (short : duration < stop) :
    ∀ᶠ data in 𝓝 (bias, point.2), target data = data.2 →
      let full := evolve (launch point.1 data)
      Follows (field fast slow eps data.1) full (Icc 0 (clock data)) ∧ full 0 = (point.1, data.2) ∧
      full (clock data) = full 0 ∧ Cycle (field fast slow eps data.1) (full '' Icc 0 (clock data)) (clock data) := by
  subst point
  obtain ⟨window, near, valid⟩ := model.first
  have before : ∀ᶠ data in 𝓝 (bias, (path 0).2), clock data < stop :=
    model.smooth.self_of_nhds.1.continuousAt (Iio_mem_nhds (model.hit.symm ▸ short))
  filter_upwards [valid, flow.near_launch, continuousAt_snd near, before] with data first actual inside ends
  intro closes full
  obtain ⟨other, run⟩ := first
  rw [closes] at run
  have smooth : ContDiff ℝ 1 (field fast slow eps data.1) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  have sol : Follows (field fast slow eps data.1) full (Icc 0 (clock data)) :=
    fun _ mem => actual.2 _ ⟨flow.before.trans_le mem.1, mem.2.trans_lt ends⟩
  have same : EqOn full other (Icc 0 (clock data)) := fun _ mem => sol.shared run.sol smooth
    (actual.1.trans run.begins.symm) mem mem.2
  refine ⟨sol, actual.1, ?_, ?_⟩
  · exact (same (right_mem_Icc.mpr run.positive.le)).trans (run.ends.trans actual.1.symm)
  · rw [same.image_eq]
    exact run.cycle inside

end LongestPeriod

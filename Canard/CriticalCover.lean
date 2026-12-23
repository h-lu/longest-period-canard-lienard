module

public import Canard.MarkedCoordinates

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open Competitor

def CriticalCover {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (threshold depth radius : ℝ) :=
  ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
    separation fast fold height bias orbit < radius →
    (Rising fast slow eps bias orbit duration ∧ ¬ Critical fast slow eps bias orbit duration) ∨
      ∃ label ∈ labelSet threshold depth (cubeRoot eps), Represents route laps (cubeRoot eps) label bias orbit duration

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff threshold depth size cost radius : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Recognizes.cover (recog : Recognizes route laps lower upper)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (threshold : ℝ) (deep : 0 < depth) : ∃ radius > 0, CriticalCover route laps threshold depth radius := by
  obtain ⟨boundary, positive, covers⟩ := recog.covers shape control threshold deep
  obtain ⟨inner, first, inside⟩ := covers.fixed shape control
  obtain ⟨outer, second, outside⟩ := shallow_regular shape control units positive
  have small := lt_min (lt_min first second) (lt_min (neg_pos.mpr control.lowerNeg) control.upperPos)
  refine ⟨_, small, ?_⟩
  filter_upwards [inside, outside] with eps marked shallow
  intro bias orbit duration cycle close
  obtain ⟨near, within⟩ := lt_min_iff.mp close
  obtain ⟨left, right⟩ := lt_min_iff.mp ((le_max_left _ _).trans_lt within)
  have member : bias ∈ Icc lower upper := ⟨by linarith [neg_le_abs bias], (le_abs_self bias).trans right.le⟩
  obtain ⟨one, two⟩ := lt_min_iff.mp near
  by_cases crossed : Deep fold height boundary eps orbit
  · obtain ⟨label, high, hit⟩ := crossed
    exact Or.inr ⟨label, marked bias member orbit duration cycle one label high hit⟩
  exact Or.inl (shallow bias member orbit duration cycle two crossed)

theorem CriticalCover.classifies (cover : CriticalCover route laps threshold depth radius)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (high : 0 < threshold)
    (works : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ label ∈ labelSet threshold depth (cubeRoot eps),
      Projected route laps lower upper (cubeRoot eps) eps label) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
      separation fast fold height bias orbit < radius →
      (∃ curve, SectionChart fast slow eps bias orbit duration curve) ∧
      (Critical fast slow eps bias orbit duration →
        Hyperbolic fast slow eps bias orbit duration ∧
        ∃ label ∈ labelSet threshold depth (cubeRoot eps),
          deriv (route.periodAt laps (cubeRoot eps)) label = 0 ∧
          Represents route laps (cubeRoot eps) label bias orbit duration) := by
  filter_upwards [cover, works, self_mem_nhdsWithin] with eps covered ready positive
  intro bias orbit duration cycle near
  rcases covered _ _ _ cycle near with ⟨⟨curve, chart, _⟩, notCritical⟩ | ⟨label, mem, rfl, rfl, rfl⟩
  · exact ⟨⟨curve, chart⟩, fun critical => (notCritical critical).elim⟩
  have projection := ready label mem
  have chart := projection.section_chart shape control positive (Real.rpow_pos_of_pos positive _) (high.trans mem.1)
  exact ⟨⟨_, chart⟩, fun critical => ⟨projection.hyperbolic, label, mem,
    (chart.critical_iff shape control).mp critical, rfl, rfl, rfl⟩⟩

theorem CriticalWindow.classifies (window : CriticalWindow route laps lower upper order threshold depth size cost)
    (cover : CriticalCover route laps threshold depth radius) (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
      separation fast fold height bias orbit < radius →
      (∃ curve, SectionChart fast slow eps bias orbit duration curve) ∧
      (Critical fast slow eps bias orbit duration → Hyperbolic fast slow eps bias orbit duration ∧
        |duration - periodModel fast slow fold height (cubeRoot eps)| ≤ cost ∧
        ∃ label ∈ labelSet threshold depth (cubeRoot eps),
          deriv (route.periodAt laps (cubeRoot eps)) label = 0 ∧
          Represents route laps (cubeRoot eps) label bias orbit duration) := by
  have cases := cover.classifies inputs.shape inputs.bias window.high
    (window.works.mono fun _ all label mem => (all label mem).1)
  filter_upwards [cases, window.works] with eps all bounds
  intro bias orbit duration cycle near
  obtain ⟨chart, detail⟩ := all _ _ _ cycle near
  refine ⟨chart, fun critical => ?_⟩
  obtain ⟨hyperbolic, label, mem, zero, same⟩ := detail critical
  refine ⟨hyperbolic, ?_, label, mem, zero, same⟩
  rw [← same.2.2]
  exact (bounds label mem).2.2.2 zero

end LongestPeriod.Passage

module

public import Canard.CriticalCover

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Passage
open Competitor Blowup

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff threshold depth size cost radius : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace CriticalWindow
variable (window : CriticalWindow route laps lower upper order threshold depth size cost)
  (atlas : Atlas route laps) (inputs : LocalData fast slow fold height lower upper order coeff)
include window atlas inputs

theorem critical_exists (positive : 0 < radius) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ bias orbit duration, Critical fast slow eps bias orbit duration ∧
      separation fast fold height bias orbit < radius := by
  obtain ⟨labels, longest⟩ := window.choose_maximum
  have family := window.family (eps := id) (labels := labels) tendsto_id (longest.mono fun _ best => best.1)
    (longest.mono fun _ best => best.local_max.deriv_eq_zero) atlas inputs
  filter_upwards [window.works, longest, family.separation_limit.eventually_lt_const positive, self_mem_nhdsWithin]
    with eps ready best close pos
  have projection := (ready _ best.1).1
  have stationary := projection.stationary_iff inputs.shape inputs.bias pos (Real.rpow_pos_of_pos pos _)
    (window.high.trans best.1.1)
  exact ⟨_, _, _, stationary.mpr best.local_max.deriv_eq_zero, close⟩

theorem all_limits {Index : Type*} {along : Filter Index} {eps times targets : Index → ℝ} {orbits : Index → Set Plane}
    (cover : CriticalCover route laps threshold depth radius) (small : Tendsto eps along (𝓝[>] 0))
    (points : ∀ᶠ idx in along, Critical fast slow (eps idx) (targets idx) (orbits idx) (times idx) ∧
      separation fast fold height (targets idx) (orbits idx) < radius) :
    Tendsto (fun idx => separation fast fold height (targets idx) (orbits idx)) along (𝓝 0) ∧
    Tendsto (fun idx => hausdorffDist (liftSet fold height (eps idx) (orbits idx)) (liftedLimit fast fold height))
      along (𝓝 0) := by
  have labeled : ∀ᶠ idx in along, ∃ label ∈ labelSet threshold depth (cubeRoot (eps idx)),
      deriv (route.periodAt laps (cubeRoot (eps idx))) label = 0 ∧
      Represents route laps (cubeRoot (eps idx)) label (targets idx) (orbits idx) (times idx) := by
    filter_upwards [points, small.eventually (window.classifies cover inputs)] with idx point ready
    obtain ⟨curve, arc, _⟩ := point.1
    exact ((ready _ _ _ arc.cycle point.2).2 point.1).2.2
  obtain ⟨marks, actual⟩ := eventually_select labeled
  have family := window.family small (actual.mono fun _ data => data.1) (actual.mono fun _ data => data.2.1) atlas inputs
  have planar : Tendsto (fun idx => hausdorffDist (orbits idx) (gamma fast fold height)) along (𝓝 0) := by
    apply family.planar.congr'
    filter_upwards [actual] with idx data
    rw [data.2.2.2.1]
  have bias : Tendsto targets along (𝓝 0) := family.bias.congr' (actual.mono fun _ data => data.2.2.1)
  refine ⟨?_, family.lifted.congr' ?_⟩
  · simpa only [separation, abs_zero, max_self] using bias.abs.max planar
  filter_upwards [actual] with idx data
  rw [data.2.2.2.1]

theorem uniform_limits (cover : CriticalCover route laps threshold depth radius) {tol : ℝ} (positive : 0 < tol) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration, Critical fast slow eps bias orbit duration →
      separation fast fold height bias orbit < radius →
      separation fast fold height bias orbit < tol ∧
      hausdorffDist (liftSet fold height eps orbit) (liftedLimit fast fold height) < tol := by
  let Points := {data : ℝ × ℝ × Set Plane × ℝ // Critical fast slow data.1 data.2.1 data.2.2.1 data.2.2.2 ∧
    separation fast fold height data.2.1 data.2.2.1 < radius}
  let param := fun point : Points => point.val.1
  have small : Tendsto param (comap param (𝓝[>] 0)) (𝓝[>] 0) := tendsto_comap
  obtain ⟨near, lifted⟩ := window.all_limits atlas inputs cover (targets := fun point : Points => point.val.2.1)
    (orbits := fun point => point.val.2.2.1) (times := fun point => point.val.2.2.2) small (.of_forall Subtype.property)
  have result := eventually_comap.mp ((near.eventually_lt_const positive).and (lifted.eventually_lt_const positive))
  filter_upwards [result] with eps ready
  intro bias orbit duration critical close
  exact ready ⟨(eps, bias, orbit, duration), critical, close⟩ rfl

end CriticalWindow

theorem theorem_three (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ radius > 0, ∃ cost > 0,
      (∀ᶠ eps in 𝓝[>] (0 : ℝ),
        (∃ bias orbit duration, Critical fast slow eps bias orbit duration ∧ separation fast fold height bias orbit < radius) ∧
        ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
          separation fast fold height bias orbit < radius →
          (∃ curve, SectionChart fast slow eps bias orbit duration curve) ∧
          (Critical fast slow eps bias orbit duration → Hyperbolic fast slow eps bias orbit duration ∧
            |duration - periodModel fast slow fold height (cubeRoot eps)| ≤ cost)) ∧
      ∀ tol > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration, Critical fast slow eps bias orbit duration →
        separation fast fold height bias orbit < radius →
        separation fast fold height bias orbit < tol ∧
        hausdorffDist (liftSet fold height eps orbit) (liftedLimit fast fold height) < tol := by
  obtain ⟨route, laps, recog⟩ := recognizes inputs.shape inputs.bias inputs.units
  obtain ⟨threshold, depth, size, cost, window⟩ := recog.atlas.critical_window inputs
  obtain ⟨radius, positive, cover⟩ := recog.cover inputs.shape inputs.bias inputs.units threshold window.deep
  refine ⟨radius, positive, cost, window.bounded, ?_, fun _ pos => window.uniform_limits recog.atlas inputs cover pos⟩
  filter_upwards [window.critical_exists recog.atlas inputs positive, window.classifies cover inputs] with eps existsPt ready
  refine ⟨existsPt, ?_⟩
  intro bias orbit duration cycle close
  obtain ⟨chart, classify⟩ := ready _ _ _ cycle close
  exact ⟨chart, fun critical => ⟨(classify critical).1, (classify critical).2.1⟩⟩

end LongestPeriod.Passage

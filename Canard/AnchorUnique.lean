module

public import Canard.AnchorResponse
public import Canard.Neutral

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

theorem Cycle.common {rhs : Plane → Plane} {trace other : Set Plane} {duration length : ℝ} {point : Plane}
    (first : Cycle rhs trace duration) (last : Cycle rhs other length) (smooth : ContDiff ℝ 1 rhs)
    (one : point ∈ trace) (two : point ∈ other) : trace = other ∧ duration = length := by
  obtain ⟨path, sol, rfl, start, least⟩ := first.through one
  obtain ⟨next, second, rfl, begin, minimal⟩ := last.through two
  obtain ⟨size, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((sol.compact least.1).union (second.compact minimal.1)) smooth.locallyLipschitz.locallyLipschitzOn
  have same : path = next := ODE_solution_unique_univ (v := fun _ => rhs) (s := fun _ => range path ∪ range next)
    (t₀ := 0) (K := size) (fun _ => lip) (fun time => ⟨sol time, Or.inl (mem_range_self _)⟩)
    (fun time => ⟨second time, Or.inr (mem_range_self _)⟩) (start.trans begin.symm)
  subst next
  exact ⟨rfl, least.unique minimal⟩

namespace Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper delta rate cut : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {lap other : Lap} {laps : Index → Lap}

theorem Route.Anchor.point (anchor : route.Anchor delta cut lap) (pos : 0 < delta) :
    (fold, cut) ∈ route.orbit delta lap := by
  apply route.piece_subset
  have active := anchor.approach.atCut
  have square := pow_pos pos 2
  have early : (height - cut) / delta ^ 2 ≤ route.eta / delta ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [active.1]) square.le
  have late : 0 ≤ lap.stop := by
    have high := anchor.forward.after
    unfold Route.outgoing exitAt at high
    exact (pos_of_mul_pos_right (show 0 < delta ^ 2 * lap.stop by linarith) square.le).le
  have good := (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr active.2) square.le)).trans late
  refine ⟨-((height - cut) / delta ^ 2), ⟨neg_le_neg early, good⟩, Prod.ext anchor.forward.initial ?_⟩
  simp only [position, inner, one_mul, zero_add, mul_neg, mul_div_cancel₀ _ square.ne']
  ring

theorem Route.Anchor.same_cycle (first : route.Anchor delta cut lap) (last : route.Anchor delta cut other)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (eq : lap.bias = other.bias) :
    route.orbit delta lap = route.orbit delta other ∧ route.period delta lap = route.period delta other := by
  have second := last.run.cycle
  rw [← eq] at second
  exact first.run.cycle.common second ((smooth_field shape.smooth control.smooth _ _).of_le (by simp))
    (first.point pos) (last.point pos)

def Route.Sole (route : Route fast slow fold height) (delta cut : ℝ) (lap : Lap) : Prop :=
  route.Anchor delta cut lap ∧ ∀ other, route.Anchor delta cut other → lap.bias = other.bias ∧
    route.orbit delta lap = route.orbit delta other ∧ route.period delta lap = route.period delta other

theorem Assembled.unique (built : Assembled along deltas bases route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ idx in along, route.Sole (deltas idx) (height - deltas idx ^ 2 * bases idx) (laps idx) := by
  obtain ⟨box⟩ := height_control shape control route.departure
  obtain ⟨rate, positive, limit⟩ := route.attenuated
  have small := (built.scale.cube.mono_right nhdsWithin_le_nhds).const_mul route.scale
  rw [mul_zero] at small
  filter_upwards [built.controlled shape control units box positive limit, built.scale.positive,
    small.eventually_le_const box.wide] with idx first pos near
  refine ⟨first.toAnchor, fun second last => ?_⟩
  have eq := first.unique last shape control positive rfl near
  exact ⟨eq, first.toAnchor.same_cycle last shape control pos eq⟩

end Passage
end LongestPeriod

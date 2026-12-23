module

public import Canard.ShallowRegular

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper delta eps label bias duration : ℝ} {orbit : Set Plane}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def labelCurve (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) : Variation :=
  ⟨fold, label, fun param => (biasAt laps delta param, height - delta ^ 2 * param),
    route.periodAt laps delta, route.traceAt laps delta⟩

theorem marked_of_hit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < eps) (pos : 0 < delta) (after : 0 < label) (member : bias ∈ Icc lower upper)
    (cycle : Cycle (field fast slow eps bias) orbit duration) (hit : mark fold height delta label ∈ orbit) :
    MarkedCycle fast slow fold height delta eps label bias duration orbit := by
  obtain ⟨path, peak, west, east, rfl, turns⟩ := Competitor.turns_exist shape control positive member
    (control.equilibrium_at member) cycle
  have low := (sub_lt_self height (mul_pos (pow_pos pos 2) after)).trans_eq shape.top.symm
  exact ⟨cycle, hit, fun _ below point => turns.lower_unique (below.trans_eq shape.top.symm) point low hit⟩

namespace Projected
variable (projection : Projected route laps lower upper delta eps label) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (positive : 0 < eps) (pos : 0 < delta) (after : 0 < label)
include projection shape control positive pos after

theorem section_chart : SectionChart fast slow eps (biasAt laps delta label) (route.traceAt laps delta label)
    (route.periodAt laps delta label) (labelCurve route laps delta label) := by
  let read := fun data : Plane => (height - data.2) / delta ^ 2
  have same : read (biasAt laps delta label, height - delta ^ 2 * label) = label := by
    unfold read
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ (pow_pos pos 2).ne']
  refine ⟨⟨rfl, rfl, rfl, mark_transverse shape pos after, ?_, ?_⟩, read, same, ?_⟩
  · have diff := (projection.derivative.1.differentiableAt (by simp)).hasDerivAt
    have heightDiff := ((hasDerivAt_id' label).const_mul (delta ^ 2)).const_sub height
    change deriv (fun param => (biasAt laps delta param, height - delta ^ 2 * param)) label ≠ 0
    rw [(diff.prodMk heightDiff).deriv]
    exact fun eq => projection.derivative.2.1 (congrArg Prod.fst eq)
  · filter_upwards [projection.chart.regular] with param run
    exact ⟨run.2.1.prodMk (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)), run.2.2.2,
      run.1.1, run.1.2.1⟩
  have continuous : Continuous read := by unfold read; fun_prop
  have near := continuous.tendsto (biasAt laps delta label, height - delta ^ 2 * label)
  rw [same] at near
  change ∀ᶠ data in 𝓝 (biasAt laps delta label, height - delta ^ 2 * label), _
  filter_upwards [near.eventually_const_lt after,
    continuousAt_fst (Ioo_mem_nhds projection.inside.1 projection.inside.2),
    (near.prodMk_nhds continuousAt_fst).eventually projection.chart.unique] with data high mem unique
  refine ⟨by unfold read; fun_prop, ?_⟩
  intro trace period actual point
  have back : height - delta ^ 2 * read data = data.2 := by
    unfold read; rw [mul_div_cancel₀ _ (pow_pos pos 2).ne', sub_sub_cancel]
  have hit : mark fold height delta (read data) ∈ trace := by rw [mark, back]; exact point
  obtain ⟨one, two, three⟩ := unique _ _ (marked_of_hit shape control positive pos high (Ioo_subset_Icc_self mem) actual hit)
  exact ⟨Prod.ext one back, three, two⟩

theorem stationary_iff : Critical fast slow eps (biasAt laps delta label) (route.traceAt laps delta label)
    (route.periodAt laps delta label) ↔ deriv (route.periodAt laps delta) label = 0 :=
  (projection.section_chart shape control positive pos after).critical_iff shape control

theorem multiplicity_iff (order : ℕ) : Multiplicity fast slow eps (biasAt laps delta label)
    (route.traceAt laps delta label) (route.periodAt laps delta label) order ↔
    CriticalOrder (route.periodAt laps delta) label order :=
  (projection.section_chart shape control positive pos after).multiplicity_iff shape control order

end Projected
end LongestPeriod.Passage

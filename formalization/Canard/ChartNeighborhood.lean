module

public import Canard.PairContinuity

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {orbit : Set Plane}
  {curve : Variation} {point : Plane} {pair : PairSpace}

theorem compactTrace_coe (trace : NonemptyCompacts Plane) : compactTrace trace = trace :=
  NonemptyCompacts.ext (compactTrace_eq trace.isCompact trace.nonempty)

theorem RegularAt.pair_eq (arc : RegularAt fast slow eps pair.1 pair.2 duration curve) : curve.pair curve.base = pair := by
  rw [arc.pair_base, compactTrace_coe]

theorem Cycle.vertical_return (cycle : Cycle (field fast slow eps bias) orbit duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (hit : point ∈ orbit)
    (transverse : crossingSpeed fast point ≠ 0) :
    ∃ level : ℝ × Plane → ℝ, Tendsto level (𝓝 (bias, point)) (𝓝 point.2) ∧
      ∀ᶠ data in 𝓝 (bias, point), ∀ trace time, Cycle (field fast slow eps data.1) trace time → data.2 ∈ trace →
        (point.1, level data) ∈ trace := by
  obtain ⟨path, sol, _, initial, _⟩ := cycle.through hit
  subst point
  let seed := (bias, path 0)
  obtain ⟨evolve, flow⟩ := flow_patch shape control (neg_lt_zero.mpr one_pos) one_pos
    (path := path) (eps := eps) (bias := bias) (fun _ _ => sol _)
  let read := fun pair : (ℝ × Plane) × ℝ => (evolve pair.1 pair.2).1
  have zero : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨neg_lt_zero.mpr one_pos, one_pos⟩
  have smooth : ∀ᶠ pair in 𝓝 (seed, (0 : ℝ)), ContDiffAt ℝ ∞ read pair := by
    filter_upwards [continuousAt_fst flow.smooth, continuousAt_snd (Ioo_mem_nhds zero.1 zero.2)] with pair reg mem
    exact ((reg pair.2 mem).comp pair (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)).fst
  have diff : HasDerivAt (fun time => read (seed, time)) (crossingSpeed fast (path 0)) 0 := by
    apply (sol.horizontal 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds zero.1 zero.2] with time mem
    exact congrArg Prod.fst (flow.center mem)
  obtain ⟨clock, pass⟩ := implicit_section smooth diff transverse
  have small : Tendsto clock (𝓝 seed) (𝓝 0) := pass.center ▸ pass.smooth.self_of_nhds.continuousAt.tendsto
  have near := small.prodMk_nhds tendsto_id
  have value := ((flow.smooth.self_of_nhds 0 zero).continuousAt.tendsto.comp near).snd_nhds
  rw [flow.center zero] at value
  refine ⟨fun data => (evolve data (clock data)).2, value, ?_⟩
  filter_upwards [flow.paths, pass.satisfies, small.eventually (Ioo_mem_nhds zero.1 zero.2)] with data follows eq inside
  intro trace time actual mem
  obtain ⟨other, solves, rfl, origin, _⟩ := actual.through mem
  have same := follows.agree shape control zero solves origin inside
  have first : (evolve data (clock data)).1 = (path 0).1 := eq.trans (congrArg Prod.fst (flow.center zero))
  exact ⟨clock data, same.symm.trans (Prod.ext first rfl)⟩

theorem SectionChart.saturates (chart : SectionChart fast slow eps pair.1 pair.2 duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) {property : PairSpace → ℝ → Prop}
    (onCurve : ∀ᶠ param in 𝓝 curve.base, property (curve.pair param) (curve.periods param)) :
    ∀ᶠ other in 𝓝 pair, ∀ time, Cycle (field fast slow eps other.1) other.2 time → property other time := by
  obtain ⟨level, near, sends⟩ := chart.toRegularAt.cycle.vertical_return shape control chart.toRegularAt.hit chart.transverse
  obtain ⟨read, base, recovers⟩ := chart.recovers
  have focus := recovers.self_of_nhds.1.continuousAt.tendsto
  rw [base] at focus
  have approach : Tendsto (fun data => (data.1, level data)) (𝓝 (pair.1, curve.point)) (𝓝 (curve.data curve.base)) := by
    have same : (pair.1, curve.point.2) = curve.data curve.base := Prod.ext chart.start.symm rfl
    exact same ▸ continuousAt_fst.tendsto.prodMk_nhds near
  have good := sends.and (approach.eventually (recovers.and (focus.eventually onCurve)))
  obtain ⟨biases, close, points, around, both⟩ := mem_nhds_prod_iff.mp good
  obtain ⟨region, sub, opened, contains⟩ := mem_nhds_iff.mp around
  have intersects := NonemptyCompacts.isOpen_inter_nonempty_of_isOpen opened
  have hit : ((pair.2 : Set Plane) ∩ region).Nonempty := ⟨_, chart.toRegularAt.hit, contains⟩
  filter_upwards [continuousAt_fst close, continuousAt_snd (intersects.mem_nhds hit)] with other member meet
  intro time actual
  obtain ⟨start, lies, here⟩ := meet
  obtain ⟨arrives, ⟨_, unique⟩, applies⟩ := both (show (other.1, start) ∈ biases ×ˢ points from ⟨member, sub here⟩)
  obtain ⟨same, trace, period⟩ := unique _ _ actual (arrives _ _ actual lies)
  rw [Variation.pair, same, trace, period, compactTrace_coe] at applies
  exact applies

end LongestPeriod

module

public import Canard.TraceLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
namespace LongestPeriod

def Variation.pair (curve : Variation) (param : ℝ) : PairSpace :=
  ((curve.data param).1, compactTrace (curve.traces param))

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration start stop : ℝ} {orbit : Set Plane}
  {curve : Variation} {path : ℝ → Plane} {evolve : Evolution} {data : ℝ × Plane}

theorem Evolves.agree (follows : Evolves fast slow eps start stop evolve data)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (zero : (0 : ℝ) ∈ Ioo start stop) (sol : Solves (field fast slow eps data.1) path) (initial : path 0 = data.2) :
    EqOn (evolve data) path (Ioo start stop) := by
  have smooth := (smooth_field shape.smooth control.smooth eps data.1).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  exact Follows.agree isOpen_Ioo isPreconnected_Ioo follows.2 (second := path) (fun _ _ => sol _)
    (fun _ _ => smooth.contDiffAt) zero (follows.1.trans initial.symm)

theorem FlowPatch.limit {Index : Type*} {along : Filter Index} {paths : Index → ℝ → Plane}
    {seeds : Index → ℝ × Plane} (flow : FlowPatch fast slow eps bias start stop path evolve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (near : Tendsto seeds along (𝓝 (bias, path 0)))
    (runs : ∀ᶠ idx in along, Solves (field fast slow eps (seeds idx).1) (paths idx) ∧ paths idx 0 = (seeds idx).2)
    {time : ℝ} (inside : time ∈ Ioo start stop) :
    Tendsto (fun pair : Index × ℝ => paths pair.1 pair.2) (along ×ˢ 𝓝 time) (𝓝 (path time)) := by
  have close := (tendsto_snd (f := along) (g := 𝓝 time)).prodMk_nhds (near.comp tendsto_fst)
  have limit := ((flow.smooth.self_of_nhds time inside).continuousAt.tendsto.comp close)
  rw [flow.center inside] at limit
  apply limit.congr'
  filter_upwards [((near.eventually flow.paths).and runs).prod_mk (Ioo_mem_nhds inside.1 inside.2)]
    with pair answers
  exact answers.1.1.agree shape control ⟨flow.before, flow.after⟩ answers.1.2.1 answers.1.2.2 answers.2

theorem RegularAt.pair_base (arc : RegularAt fast slow eps bias orbit duration curve) :
    curve.pair curve.base = (bias, compactTrace orbit) := by rw [Variation.pair, arc.trace, arc.start]

theorem RegularAt.pair_continuous (arc : RegularAt fast slow eps bias orbit duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) : ContinuousAt curve.pair curve.base := by
  obtain ⟨path, sol, image, initial, least⟩ := arc.cycle.through arc.hit
  have biasLimit := arc.nearby.self_of_nhds.1.continuousAt.fst.tendsto
  rw [arc.start] at biasLimit
  have levelLimit := arc.nearby.self_of_nhds.1.continuousAt.snd.tendsto
  let seed := fun param => ((curve.data param).1, curve.pos, (curve.data param).2)
  have near : Tendsto seed (𝓝 curve.base) (𝓝 (bias, path 0)) := by
    rw [initial]
    exact biasLimit.prodMk_nhds (tendsto_const_nhds.prodMk_nhds levelLimit)
  obtain ⟨paths, runs⟩ := Passage.eventually_select (arc.nearby.mono fun _ good => good.2.2.1.through good.2.2.2)
  have positive : 0 < duration + 2 := by linarith [least.1.1]
  obtain ⟨evolve, flow⟩ := flow_patch shape control (neg_lt_zero.mpr one_pos) positive
    (path := path) (eps := eps) (bias := bias) (fun _ _ => sol _)
  have limit := arc.nearby.self_of_nhds.2.1.continuousAt.tendsto
  rw [arc.period] at limit
  have full : ∀ᶠ param in 𝓝 curve.base, ∃ time ∈ periods (paths param), time ≤ duration + 1 := by
    filter_upwards [runs, limit.eventually_lt_const (lt_add_one _)] with param good short
    exact ⟨_, good.2.2.2.1, short.le⟩
  have trace := trace_limit sol.continuous least.1 (lt_add_one _).le full (fun time mem =>
    flow.limit shape control near (runs.mono fun _ good => ⟨good.1, good.2.2.1⟩)
      ⟨(neg_lt_zero.mpr one_pos).trans_le mem.1, mem.2.trans_lt (by linarith)⟩)
  rw [ContinuousAt, arc.pair_base]
  refine biasLimit.prodMk_nhds (tendsto_iff_dist_tendsto_zero.mpr (trace.congr' ?_))
  filter_upwards [runs, arc.nearby] with param good actual
  rw [good.2.1, image, TopologicalSpace.NonemptyCompacts.dist_eq, actual.2.2.1.trace_eq, arc.cycle.trace_eq]

end LongestPeriod

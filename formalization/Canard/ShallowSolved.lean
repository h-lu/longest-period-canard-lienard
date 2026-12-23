module

public import Canard.OutletCycles

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height}

theorem Passage.Route.gain_small (route : Route fast slow fold height) (degree : ℕ) :
    Tendsto (fun eps => route.gain eps / eps ^ degree) (𝓝[>] 0) (𝓝 0) := by
  have limit := (route.corridor.toBand.cost_flat route.scale (degree + 1)).mul_const route.factor
  rw [zero_mul] at limit
  exact limit.congr fun eps => by rw [Route.gain, pow_succ, mul_comm (eps ^ degree), ← div_div]; ring

namespace Competitor

def outlet (route : Route fast slow fold height) (sample : Sample) := sample.leave (fold + route.radius)

structure Charted (route : Route fast slow fold height) (lower upper size price : ℝ) (sample : Sample)
    (info : Outlet.ChartData) : Prop where
  valid : Valid fast slow lower upper sample
  measured : Measured fast slow fold height (height - route.eta) route.radius size price sample info.arc
  solved : Outlet.Solved route sample.delta (outlet route sample) sample.bias info
  orbit : info.orbit route sample.delta (outlet route sample) = sample.trace
  period : info.duration route sample.delta (outlet route sample) = sample.duration

theorem charted {sample : Sample} {arc : Outlet.Map}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : Valid fast slow lower upper sample)
    (access : Outlet.Access route sample.delta (sample.leftGraph (height - route.eta)) (outlet route sample) sample.bias)
    (prepared : Outlet.Available route sample.delta) (ready : route.Ready (sample.delta ^ 3))
    (measured : Measured fast slow fold height (height - route.eta) route.radius size price sample arc)
    (cheap : Outlet.attenuation (span height (height - route.eta)) route.radius sample.delta ≤ 1)
    (flat : route.gain (sample.delta ^ 3) * (1 + Outlet.motionBudget size route.radius) ≤ 1/2) :
    ∃ info, Charted route lower upper size price sample info := by
  obtain ⟨parts, runs⟩ := access.family measured.chart prepared
  have cycle : Cycle (field fast slow (sample.delta ^ 3) sample.bias) sample.trace sample.duration := by
    rw [valid.delta_cube]; exact valid.turns.cycle
  have point : (fold + route.radius, outlet route sample) ∈ sample.trace :=
    ⟨sample.cutTime (fold + route.radius), Prod.ext measured.stroke.hit rfl⟩
  obtain ⟨zero, orbit, period⟩ := runs.self_of_nhds.identifies shape control valid.delta_pos ready valid.member cycle point
  have reg := Outlet.regular shape control ready measured.chart runs
  obtain ⟨solve, closed⟩ := Outlet.implicit_bias valid.delta_pos ready reg zero measured.chart.smooth.self_of_nhds.1
    (measured.budget.entry.trans cheap) measured.budget.drift flat
  refine ⟨⟨arc, parts, solve⟩, valid, measured, closed, ?_, ?_⟩
  · change Outlet.trace route sample.delta arc (Outlet.track solve (outlet route sample))
      (parts (Outlet.track solve (outlet route sample))) = _
    rw [outlet, closed.base]
    exact orbit.symm
  change Outlet.durationAt route sample.delta arc (Outlet.track solve (outlet route sample))
    (parts (Outlet.track solve (outlet route sample))) = _
  rw [outlet, closed.base]
  exact period.symm

theorem shallow_access (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (captured : Captures fast slow fold height lower upper route.scale) (boundary : ℝ) :
    ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      Outlet.Access route sample.delta (sample.leftGraph (height - route.eta)) (outlet route sample) sample.bias := by
  have limits := shallow_cluster shape control boundary
  have tiny : Tendsto (fun sample => sample.eps * route.channel.cost) (shallow fast slow fold height lower upper boundary)
      (𝓝 0) := by simpa using (limits.small.mono_right nhdsWithin_le_nhds).mul_const route.channel.cost
  have leave : Tendsto (fun sample => |outlet route sample - height|) (shallow fast slow fold height lower upper boundary)
      (𝓝 0) := by simpa [outlet] using ((limits.leave_limit route.departure).sub_const height).abs
  have drift := limits.bias_limit.abs
  rw [control.zero, abs_zero] at drift
  have fit := (tiny.add leave).eventually_lt_const
    (show (0 : ℝ) + 0 < route.sections.rightPart.radius by simpa using route.sections.rightPart.window.positive)
  have start := route.sections.middlePart.inner
  filter_upwards [limits.valid, captured limits, drift.eventually_lt_const one_pos,
    leave.eventually_lt_const (half_pos route.channel.positive), fit,
    (limits.entry_limit route.sections.high).neg.eventually (Ioo_mem_nhds start.1 start.2)]
    with sample valid small bound close enough near
  exact ⟨by rwa [valid.delta_cube], bound, close, by rwa [valid.delta_cube], near⟩

structure Catalog (route : Route fast slow fold height) (lower upper boundary size price : ℝ)
    (charts : Sample → Outlet.ChartData) : Prop where
  shape : H1 fast fold height
  control : H2 slow fold lower upper
  covers : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
    Charted route lower upper size price sample (charts sample)

theorem catalog (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : 0 < boundary) :
    ∃ route : Route fast slow fold height, ∃ size price charts, Catalog route lower upper boundary size price charts := by
  obtain ⟨size, price, choices⟩ := shallow_chart shape control units positive
  obtain ⟨radius, depart, measure⟩ := choices.exists
  have below := (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) (Ioo_subset_Icc_self depart) depart.1).trans_eq shape.top
  obtain ⟨eta, deep, narrow⟩ := exists_between (lt_min shape.positive (sub_pos.mpr below))
  have inside : height - eta ∈ Ioo 0 height := ⟨sub_pos.mpr (lt_min_iff.mp narrow).1, sub_lt_self _ deep⟩
  have high : fast (fold + radius) < height - eta := by linarith [(lt_min_iff.mp narrow).2]
  obtain ⟨port, first, last⟩ := exists_between shape.right_pos
  obtain ⟨channel⟩ := Jump.channel_exists shape control depart ⟨first, last⟩
  obtain ⟨cut, ⟨sections⟩⟩ := Branch.sections_exist shape control inside ⟨first, last⟩
  obtain ⟨low, top, room, corridor⟩ := Central.corridor_exists shape control sections.positive (sections.short shape)
  obtain ⟨scale, posScale, captured⟩ := captures shape control
  let route : Route fast slow fold height :=
    ⟨eta, radius, cut, port, low, top, room, scale, posScale, depart, high, sections, channel, corridor⟩
  have limits := shallow_cluster shape control boundary
  have cheap := (Outlet.attenuation_zero (show 0 < span height (height - eta) by unfold span; linarith) radius).comp
    limits.delta
  have flat := (route.gain_small 0).mul_const (1 + Outlet.motionBudget size radius)
  simp only [pow_zero, div_one, zero_mul] at flat
  have covered : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      ∃ info, Charted route lower upper size price sample info := by
    filter_upwards [limits.valid, shallow_access (route := route) shape control captured boundary,
      limits.delta.eventually (Outlet.available shape control route), limits.small.eventually route.ready,
      measure _ inside high, cheap.eventually_le_const zero_lt_one,
      limits.small.eventually (flat.eventually_le_const (by norm_num : (0 : ℝ) < 1/2))]
      with sample valid access prepared ready available bound small
    obtain ⟨arc, measured⟩ := available
    exact charted shape control valid access prepared (by rwa [valid.delta_cube]) measured bound (by rwa [valid.delta_cube])
  obtain ⟨charts, near⟩ := eventually_select covered
  exact ⟨route, size, price, charts, shape, control, near⟩

end Competitor
end LongestPeriod

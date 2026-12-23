module

public import Canard.PeriodCoordinates

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Competitor
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height} {sample : Sample} {info : Outlet.ChartData}

def exitCurve (route : Route fast slow fold height) (sample : Sample) (info : Outlet.ChartData) : Variation :=
  ⟨fold + route.radius, outlet route sample, fun level => (info.solve level, level),
    info.duration route sample.delta, info.orbit route sample.delta⟩

theorem Charted.chart (record : Charted route lower upper size price sample info)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : sample.bias ∈ Ioo lower upper) :
    SectionChart fast slow sample.eps sample.bias sample.trace sample.duration (exitCurve route sample info) := by
  have closed := record.solved
  have initial := closed.sectionEq.center
  rw [← record.valid.delta_cube]
  refine ⟨⟨initial, record.orbit, record.period, ?_, ?_, ?_⟩, ?_⟩
  · have high : fast (fold + route.radius) < outlet route sample :=
      route.above.trans (record.measured.stroke.early.trans (record.valid.cut_levels record.measured.stroke).1)
    exact (sub_pos.mpr high).ne'
  · have diff := (closed.sectionEq.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    change deriv (fun level => (info.solve level, level)) (outlet route sample) ≠ 0
    rw [(diff.prodMk (hasDerivAt_id' _)).deriv]
    exact fun eq => one_ne_zero (congrArg Prod.snd eq)
  · filter_upwards [Outlet.Solved.cycles closed shape control] with level good
    exact ⟨good.1.prodMk contDiffAt_id, good.2⟩
  refine ⟨Prod.snd, rfl, ?_⟩
  change ∀ᶠ data in 𝓝 (info.solve (outlet route sample), outlet route sample), _
  rw [initial]
  have swap : Tendsto (fun data : Plane => (data.2, data.1)) (𝓝 (sample.bias, outlet route sample))
      (𝓝 (outlet route sample, sample.bias)) := continuousAt_snd.prodMk_nhds continuousAt_fst
  filter_upwards [swap.eventually (Outlet.Solved.complete closed shape control),
    continuousAt_fst (Ioo_mem_nhds inside.1 inside.2)] with data complete member
  refine ⟨contDiffAt_snd, ?_⟩
  intro orbit duration cycle hit
  obtain ⟨same, trace, period⟩ := (complete (Ioo_subset_Icc_self member) orbit duration).mp ⟨cycle, hit⟩
  exact ⟨Prod.ext same rfl, trace.symm, period.symm⟩

def Rising (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) :=
  ∃ curve, SectionChart fast slow eps bias orbit duration curve ∧ 0 < deriv curve.periods curve.base

theorem shallow_regular (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : 0 < boundary) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ orbit duration,
      Cycle (field fast slow eps bias) orbit duration → separation fast fold height bias orbit < radius →
      ¬ Deep fold height boundary eps orbit →
        Rising fast slow eps bias orbit duration ∧ ¬ Critical fast slow eps bias orbit duration := by
  obtain ⟨route, size, price, charts, family⟩ := catalog shape control units positive
  have limit := family.limits.bias_limit
  rw [control.zero] at limit
  apply fixed_neighborhood (property := fun eps bias orbit duration => ¬ Deep fold height boundary eps orbit →
    Rising fast slow eps bias orbit duration ∧ ¬ Critical fast slow eps bias orbit duration) shape control
  have main : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      Rising fast slow sample.eps sample.bias sample.trace sample.duration ∧
        ¬ Critical fast slow sample.eps sample.bias sample.trace sample.duration := by
    filter_upwards [family.covers, family.increasing, limit.eventually (Ioo_mem_nhds control.lowerNeg control.upperPos)]
      with sample record positive inside
    have chart := record.chart shape control inside
    exact ⟨⟨_, chart, positive⟩, fun critical => positive.ne' ((chart.critical_iff shape control).mp critical)⟩
  exact eventually_inf_principal.mp main

end LongestPeriod.Competitor

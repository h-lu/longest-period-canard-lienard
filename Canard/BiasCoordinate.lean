module

public import Canard.CriticalOrder

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow biases durations levels lengths : ℝ → ℝ} {traces : ℝ → Set Plane} {paths : ℝ → ℝ → Plane}
  {fold height lower upper delta eps base start stop : ℝ} {route : Route fast slow fold height} {laps : Plane → Lap}

theorem LabelChart.reparametrize (chart : LabelChart fast slow fold height delta eps base biases durations traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (after : 0 < base)
    (branch : BiasContinuation fast slow eps (biases base) (traces base) (durations base)
      (mark fold height delta base) levels lengths paths) : PeriodChange lengths biases durations base := by
  have actual := chart.regular.self_of_nhds
  have near := (tendsto_id.prodMk_nhds actual.2.1.continuousAt.tendsto).eventually
    (marked_branch branch actual.1 shape control pos after)
  refine ⟨branch.family.mono fun _ good => good.2.1, chart.regular.mono fun _ good => good.2.1, actual.2.2.1, ?_⟩
  filter_upwards [near, chart.regular] with label identify good
  exact (identify _ _ good.1).2.1.symm

theorem Projected.coordinate (projection : Projected route laps lower upper delta eps base)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (after : 0 < base) :
    ∃ levels lengths paths, BiasContinuation fast slow eps (biasAt laps delta base) (route.traceAt laps delta base)
      (route.periodAt laps delta base) (mark fold height delta base) levels lengths paths ∧
      PeriodChange lengths (biasAt laps delta) (route.periodAt laps delta) base := by
  have actual := projection.chart.regular.self_of_nhds.1
  obtain ⟨levels, lengths, paths, branch⟩ := projection.hyperbolic.continuation actual.1 shape control actual.2.1
    (mark_transverse shape pos after)
  exact ⟨levels, lengths, paths, branch, projection.chart.reparametrize shape control pos after branch⟩

theorem projected_injective (all : ∀ label ∈ Ioo start stop, Projected route laps lower upper delta eps label) :
    InjOn (biasAt laps delta) (Ioo start stop) := by
  have ordered {left right : ℝ} (one : left ∈ Ioo start stop) (two : right ∈ Ioo start stop)
      (before : left < right) : biasAt laps delta left ≠ biasAt laps delta right := by
    intro same
    have sub : Icc left right ⊆ Ioo start stop := fun _ mem => ⟨one.1.trans_le mem.1, mem.2.trans_lt two.2⟩
    have diff : DifferentiableOn ℝ (biasAt laps delta) (Icc left right) := fun _ mem =>
      ((all _ (sub mem)).derivative.1.differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨label, mem, zero⟩ := exists_deriv_eq_slope _ before diff.continuousOn (diff.mono Ioo_subset_Icc_self)
    rw [same, sub_self, zero_div] at zero
    exact (all _ (sub (Ioo_subset_Icc_self mem))).derivative.2.1 zero
  intro left one right two same
  exact le_antisymm (le_of_not_gt fun later => ordered two one later same.symm)
    (le_of_not_gt fun earlier => ordered one two earlier same)

end LongestPeriod.Passage

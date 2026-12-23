module

public import Canard.RegularSlice

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

def regularPairs (fast slow : ℝ → ℝ) (lower upper eps : ℝ) : Set PairSpace :=
  {pair | pair.1 ∈ Ioo lower upper ∧ ∃ duration curve, SectionChart fast slow eps pair.1 pair.2 duration curve}

structure SmoothStrand (fast slow : ℝ → ℝ) (lower upper eps : ℝ) (strand : Set PairSpace) : Prop where
  connected : IsConnected strand
  regular : strand ⊆ regularPairs fast slow lower upper eps
  slices : ∀ pair ∈ strand, ∀ duration curve, SectionChart fast slow eps pair.1 pair.2 duration curve →
    ∃ left right, curve.base ∈ Ioo left right ∧ InjOn curve.pair (Ioo left right) ∧
      ContinuousOn curve.pair (Ioo left right) ∧ MapsTo curve.pair (Ioo left right) strand ∧
      ∀ param ∈ Ioo left right,
        SectionChart fast slow eps (curve.pair param).1 (curve.pair param).2 (curve.periods param) (curve.rebase param) ∧
        ∀ region ∈ 𝓝 param, ∀ᶠ other in 𝓝 (curve.pair param), ∀ time,
          Cycle (field fast slow eps other.1) other.2 time →
          ∃ value ∈ region ∩ Ioo left right, curve.pair value = other ∧ curve.periods value = time

variable {fast slow : ℝ → ℝ} {fold height lower upper eps duration : ℝ} {pair anchor : PairSpace}
  {curve : Variation} {strand : Set PairSpace}

theorem SectionChart.on_pairs (chart : SectionChart fast slow eps pair.1 pair.2 duration curve)
    (mem : pair.1 ∈ Ioo lower upper) :
    ∀ᶠ param in 𝓝 curve.base, curve.pair param ∈ regularPairs fast slow lower upper eps ∧
      SectionChart fast slow eps (curve.pair param).1 (curve.pair param).2 (curve.periods param) (curve.rebase param) := by
  have near := chart.nearby.self_of_nhds.1.continuousAt.fst.tendsto
  rw [chart.start] at near
  filter_upwards [near.eventually (Ioo_mem_nhds mem.1 mem.2), chart.rebase] with param inside next
  have valid : SectionChart fast slow eps (curve.pair param).1 (curve.pair param).2 (curve.periods param)
      (curve.rebase param) := by
    rw [Variation.pair, next.toRegularAt.cycle.trace_eq]
    exact next
  exact ⟨⟨inside, _, _, valid⟩, valid⟩

theorem component_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
    (member : anchor ∈ regularPairs fast slow lower upper eps) :
    SmoothStrand fast slow lower upper eps (connectedComponentIn (regularPairs fast slow lower upper eps) anchor) := by
  refine ⟨isConnected_connectedComponentIn_iff.mpr member, connectedComponentIn_subset _ _, ?_⟩
  intro pair belongs duration curve chart
  have mem := (connectedComponentIn_subset _ _ belongs).1
  obtain ⟨domain, near, inj⟩ := chart.toRegularAt.injective shape control positive mem
  obtain ⟨left, right, base, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem near (chart.on_pairs mem))
  have continuous : ContinuousOn curve.pair (Ioo left right) := fun _ here =>
    ((sub here).2.2.toRegularAt.pair_continuous shape control).continuousWithinAt
  have connected := isPreconnected_Ioo.image _ continuous
  have contains : pair ∈ curve.pair '' Ioo left right := ⟨curve.base, base, chart.toRegularAt.pair_eq⟩
  have included : curve.pair '' Ioo left right ⊆ regularPairs fast slow lower upper eps := by
    rintro _ ⟨_, here, rfl⟩
    exact (sub here).2.1
  have stay := connected.subset_connectedComponentIn contains included
  rw [← connectedComponentIn_eq belongs] at stay
  refine ⟨left, right, base, inj.mono (fun _ here => (sub here).1), continuous, mapsTo_iff_image_subset.mpr stay, ?_⟩
  intro param here
  have current := (sub here).2.2
  refine ⟨current, ?_⟩
  intro region around
  apply current.saturates shape control (property := fun other time =>
    ∃ value ∈ region ∩ Ioo left right, curve.pair value = other ∧ curve.periods value = time)
  filter_upwards [around, Ioo_mem_nhds here.1 here.2] with value within inside
  exact ⟨value, ⟨within, inside⟩, rfl, rfl⟩

theorem SmoothStrand.around (smooth : SmoothStrand fast slow lower upper eps strand)
    (mem : pair ∈ strand) (chart : SectionChart fast slow eps pair.1 pair.2 duration curve) :
    ∀ᶠ param in 𝓝 curve.base, curve.pair param ∈ strand := by
  obtain ⟨_, _, base, _, _, stay, _⟩ := smooth.slices _ mem _ _ chart
  exact (eventually_mem_set.mpr (Ioo_mem_nhds base.1 base.2)).mono fun _ here => stay here

theorem SmoothStrand.near (smooth : SmoothStrand fast slow lower upper eps strand)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (mem : pair ∈ strand) :
    ∀ᶠ other in 𝓝 pair, ∀ time, Cycle (field fast slow eps other.1) other.2 time → other ∈ strand := by
  obtain ⟨_, _, _, chart⟩ := smooth.regular mem
  exact chart.saturates shape control (property := fun other _ => other ∈ strand) (smooth.around mem chart)

theorem SectionChart.period_limit {Index : Type*} {along : Filter Index} {pairs : Index → PairSpace} {times : Index → ℝ}
    (chart : SectionChart fast slow eps pair.1 pair.2 duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (near : Tendsto pairs along (𝓝 pair))
    (actual : ∀ᶠ idx in along, Cycle (field fast slow eps (pairs idx).1) (pairs idx).2 (times idx)) :
    Tendsto times along (𝓝 duration) := by
  have limit := chart.nearby.self_of_nhds.2.1.continuousAt.tendsto
  rw [chart.period] at limit
  intro region around
  have ready := chart.saturates shape control (property := fun _ time => time ∈ region) (limit.eventually around)
  exact (actual.and (near.eventually ready)).mono fun _ ok => ok.2 _ ok.1

end LongestPeriod

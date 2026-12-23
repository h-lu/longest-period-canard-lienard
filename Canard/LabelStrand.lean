module

public import Canard.ExteriorTimes

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper threshold depth eps label : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def labelPair (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) : PairSpace :=
  (biasAt laps delta label, compactTrace (route.traceAt laps delta label))

theorem Represents.pair_eq {pair : PairSpace} {time delta : ℝ}
    (rep : Represents route laps delta label pair.1 pair.2 time) : labelPair route laps delta label = pair := by
  rw [labelPair, rep.1, rep.2.1, compactTrace_coe]

theorem Projected.on_strand (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < eps) (high : 0 < label)
    (projection : Projected route laps lower upper (cubeRoot eps) eps label) :
    labelPair route laps (cubeRoot eps) label ∈ regularPairs fast slow lower upper eps ∧
      ContinuousAt (labelPair route laps (cubeRoot eps)) label := by
  have chart := projection.section_chart shape control positive (Real.rpow_pos_of_pos positive _) high
  refine ⟨⟨projection.inside, route.periodAt laps (cubeRoot eps) label, labelCurve route laps (cubeRoot eps) label, ?_⟩,
    chart.toRegularAt.pair_continuous shape control⟩
  rw [labelPair, chart.toRegularAt.cycle.trace_eq]
  exact chart

theorem label_strand (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < eps) (high : 0 < threshold) (inhabited : (labelSet threshold depth (cubeRoot eps)).Nonempty)
    (ready : ∀ mark ∈ labelSet threshold depth (cubeRoot eps), Projected route laps lower upper (cubeRoot eps) eps mark) :
    ∃ strand, SmoothStrand fast slow lower upper eps strand ∧
      (∃ anchor, strand = connectedComponentIn (regularPairs fast slow lower upper eps) anchor) ∧
      MapsTo (labelPair route laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) strand := by
  let interval := labelSet threshold depth (cubeRoot eps)
  let embed := labelPair route laps (cubeRoot eps)
  have regular (value : ℝ) (mem : value ∈ interval) := Projected.on_strand shape control positive
    (high.trans mem.1) (ready value mem)
  have continuous : ContinuousOn embed interval := fun _ mem => (regular _ mem).2.continuousWithinAt
  have connected := isPreconnected_Ioo.image _ continuous
  have subset : embed '' interval ⊆ regularPairs fast slow lower upper eps := by
    rintro _ ⟨_, mem, rfl⟩
    exact (regular _ mem).1
  obtain ⟨base, inside⟩ := inhabited
  have start := mem_image_of_mem embed inside
  exact ⟨_, component_smooth shape control positive (subset start), ⟨_, rfl⟩,
    mapsTo_iff_image_subset.mpr (connected.subset_connectedComponentIn start subset)⟩

theorem separation_inside {orbit : Set Plane} {bias radius : ℝ}
    (small : radius ≤ min (-lower) upper) (near : separation fast fold height bias orbit < radius) :
    bias ∈ Ioo lower upper := by
  obtain ⟨left, right⟩ := lt_min_iff.mp (((le_max_left _ _).trans_lt near).trans_le small)
  exact ⟨by linarith [neg_le_abs bias], (le_abs_self bias).trans_lt right⟩

end LongestPeriod.Passage

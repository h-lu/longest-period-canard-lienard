module

public import Canard.LabelStrand

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff threshold depth size cost boundary : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Covers.strands (covers : Covers route laps lower upper threshold depth boundary) (positive : 0 < boundary)
    (inputs : LocalData fast slow fold height lower upper order coeff)
    (window : CriticalWindow route laps lower upper order threshold depth size cost) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ strand, SmoothStrand fast slow lower upper eps strand ∧
      MapsTo (labelPair route laps (cubeRoot eps)) (labelSet threshold depth (cubeRoot eps)) strand ∧
      ∀ pair : PairSpace, dist pair (transition inputs.shape) < radius → ∀ duration,
        Cycle (field fast slow eps pair.1) pair.2 duration → pair ∈ strand := by
  have shape := inputs.shape
  have control := inputs.bias
  let main := slowTime fast slow fold height
  have mainPos : 0 < main := slowTime_pos shape control
  obtain ⟨first, one, recover⟩ := covers.fixed shape control
  obtain ⟨second, two, rise⟩ := shallow_regular shape control inputs.units positive
  obtain ⟨third, three, upperBound⟩ := period_band shape control one_pos
  have positiveSize := lt_min (lt_min one two) (lt_min three (lt_min (half_pos shape.positive)
    (lt_min (neg_pos.mpr control.lowerNeg) control.upperPos)))
  obtain ⟨room, roomPos, roomLt⟩ := exists_between positiveSize
  obtain ⟨small, short⟩ := lt_min_iff.mp roomLt
  obtain ⟨narrow, interval⟩ := lt_min_iff.mp (lt_min_iff.mp short).2
  obtain ⟨gap, gapPos, away⟩ := shallow_gap shape control boundary (half_pos roomPos)
  obtain ⟨tol, tolPos, tolLt⟩ := exists_between (lt_min mainPos gapPos)
  obtain ⟨tight, tightPos, lowerBound⟩ := period_band shape control tolPos
  obtain ⟨labels, longest⟩ := window.choose_maximum
  refine ⟨_, lt_min tightPos roomPos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, window.works, longest, recover, rise, upperBound, lowerBound, away]
    with eps (pos : 0 < eps) ready choice deep shallow high long excluded
  obtain ⟨strand, smooth, center, included⟩ := label_strand shape control pos window.high ⟨_, choice.1⟩
    (fun label mem => (ready label mem).1)
  have collar : Collar shape control eps room ((main - tol) / eps) ((main + 1) / eps) strand := by
    refine ⟨pos, narrow, div_pos (sub_pos.mpr (lt_min_iff.mp tolLt).1) pos, smooth, center, ?_⟩
    intro pair near time cycle
    rw [PairSpace.separation shape] at near
    have inside := separation_inside interval.le near
    have member := Ioo_subset_Icc_self inside
    have bound := (high _ member _ _ cycle (near.trans (lt_min_iff.mp short).1)).2
    refine ⟨inside, (le_div_iff₀' pos).mpr bound.le, ?_⟩
    by_cases crossed : Deep fold height boundary eps pair.2
    · obtain ⟨label, big, point⟩ := crossed
      obtain ⟨mem, rep⟩ := deep _ member _ _ cycle (near.trans (lt_min_iff.mp small).1) label big point
      have hit := (rep.pair_eq (pair := pair)) ▸ included mem
      refine ⟨?_, fun outside => (outside hit).elim⟩
      rw [← rep.1, ← rep.2.1, ← rep.2.2]
      exact ⟨_, (ready label mem).1.section_chart shape control pos (Real.rpow_pos_of_pos pos _) (window.high.trans mem.1)⟩
    obtain ⟨⟨curve, chart, _⟩, notCritical⟩ := shallow _ member _ _ cycle (near.trans (lt_min_iff.mp small).2) crossed
    refine ⟨⟨curve, chart⟩, fun _ => ⟨notCritical, fun enough => ?_⟩⟩
    rw [PairSpace.separation shape]
    apply lt_of_not_ge
    intro far
    exact ((sub_lt_sub_left (lt_min_iff.mp tolLt).2 main).trans_le ((div_le_iff₀' pos).mp enough)).not_ge
      (excluded _ member _ _ cycle crossed far)
  refine ⟨strand, smooth, included, ?_⟩
  intro pair close duration cycle
  obtain ⟨near, within⟩ := lt_min_iff.mp close
  apply collar.contains within cycle
  rw [PairSpace.separation shape] at near within
  have member := Ioo_subset_Icc_self (separation_inside interval.le within)
  exact (div_le_iff₀' pos).mpr (long _ member _ _ cycle near).1.le

theorem single_strand (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ strand, SmoothStrand fast slow lower upper eps strand ∧
      ∀ pair : PairSpace, dist pair (transition inputs.shape) < radius → ∀ duration,
        Cycle (field fast slow eps pair.1) pair.2 duration → pair ∈ strand := by
  obtain ⟨_, _, _, _, _, _, _, window, _, positive, covers⟩ := deep_periods inputs
  obtain ⟨radius, pos, ready⟩ := covers.strands positive inputs window
  refine ⟨radius, pos, ?_⟩
  filter_upwards [ready] with eps facts
  obtain ⟨strand, smooth, _, complete⟩ := facts
  exact ⟨strand, smooth, complete⟩

end LongestPeriod.Passage

module

public import Canard.CompetitorLimits
public import Canard.SheetConvergence

@[expose] public section
noncomputable section
open Set Filter Topology Metric TopologicalSpace
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}

def Sample.data (sample : Sample) : Plane × Plane :=
  ((sample.center, sample.minimum), (sample.maximum, sample.top))

theorem Family.extract {seq : ℕ → Sample} (family : Family (map seq atTop) fast slow fold height lower upper) :
    ∃ center west east top, ∃ select : ℕ → ℕ, StrictMono select ∧
      Cluster (map (seq ∘ select) atTop) fast slow fold height lower upper center west east top := by
  obtain ⟨size, _, _, _, _, _, ready⟩ := family.bounds
  have box : IsCompact (Icc (-size) size ×ˢ Icc (-size) size) := isCompact_Icc.prod isCompact_Icc
  have bounded : ∀ᶠ idx in atTop, (Sample.data ∘ seq) idx ∈
      (Icc (-size) size ×ˢ Icc (-size) size) ×ˢ (Icc (-size) size ×ˢ Icc (-size) size) := by
    filter_upwards [eventually_map.mp family.valid, eventually_map.mp ready] with idx ok bound
    have stay := bound.1.stay
    have origin := (stay 0).1
    rw [ok.turns.base] at origin
    exact ⟨⟨abs_le.mp origin, abs_le.mp (stay (seq idx).west).1⟩,
      abs_le.mp (stay (seq idx).east).1, abs_le.mp (stay (seq idx).peak).2⟩
  obtain ⟨point, _, select, strict, converges⟩ := (box.prod box).tendsto_subseq' bounded.frequently
  have finer : map (seq ∘ select) atTop ≤ map seq atTop := by
    rw [← map_map]
    exact map_mono strict.tendsto_atTop
  exact ⟨_, _, _, _, select, strict, family.refine finer, tendsto_map'_iff.mpr converges.fst_nhds.fst_nhds,
    tendsto_map'_iff.mpr converges.fst_nhds.snd_nhds, tendsto_map'_iff.mpr converges.snd_nhds.fst_nhds,
    tendsto_map'_iff.mpr converges.snd_nhds.snd_nhds⟩

def separation (fast : ℝ → ℝ) (fold height bias : ℝ) (trace : Set Plane) : ℝ :=
  max |bias| (hausdorffDist trace (gamma fast fold height))

theorem period_gap_for (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (condition : ℝ → Set Plane → Prop)
    (rigid : ∀ {along : Filter Sample} [along.NeBot] {center west east top : ℝ},
      Cluster along fast slow fold height lower upper center west east top →
      (∀ᶠ sample in along, condition sample.eps sample.trace) →
      slowTime fast slow fold height ≤ itinerary fast slow fold center west top →
      center = 0 ∧ west = fold ∧ east = right fast height ∧ top = height)
    {radius : ℝ} (pos : 0 < radius) :
    ∃ gap > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → condition eps trace →
      radius ≤ separation fast fold height bias trace → eps * duration ≤ slowTime fast slow fold height - gap := by
  by_contra! failed
  let step := fun idx : ℕ => 1 / ((idx : ℝ) + 1)
  have tiny : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bad (idx : ℕ) : ∃ sample, Valid fast slow lower upper sample ∧ sample.eps ∈ Ioo 0 (step idx) ∧
      condition sample.eps sample.trace ∧ radius ≤ separation fast fold height sample.bias sample.trace ∧
      slowTime fast slow fold height - step idx < sample.period := by
    have positive : 0 < step idx := by unfold step; positivity
    obtain ⟨eps, small, bias, mem, trace, duration, cycle, allowed, outside, long⟩ :=
      frequently_iff.mp (failed _ positive) (Ioo_mem_nhdsGT positive)
    obtain ⟨sample, ok, rfl, rfl, rfl, rfl⟩ := sample_exists shape control small.1 mem cycle
    exact ⟨sample, ok, small, allowed, outside, long⟩
  choose seq ok small allowed outside long using bad
  have family : Family (map seq atTop) fast slow fold height lower upper := by
    refine ⟨shape, control, tendsto_map'_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩),
      eventually_map.mpr (.of_forall ok)⟩
    · exact squeeze_zero (fun idx => (small idx).1.le) (fun idx => (small idx).2.le) tiny
    exact .of_forall fun idx => (small idx).1
  obtain ⟨center, west, east, top, select, strict, limits⟩ := family.extract
  have high := le_of_tendsto_of_tendsto ((tiny.comp strict.tendsto_atTop).const_sub (slowTime fast slow fold height))
    (tendsto_map'_iff.mp limits.period_limit) (.of_forall fun idx => (long (select idx)).le)
  rw [sub_zero] at high
  obtain ⟨rfl, rfl, rfl, rfl⟩ := rigid limits (eventually_map.mpr (.of_forall fun idx => allowed (select idx))) high
  have close := limits.bias_limit.abs.max limits.planar
  rw [control.zero, abs_zero, max_self] at close
  obtain ⟨idx, near⟩ := (eventually_map.mp (close.eventually_lt_const pos)).exists
  exact (outside (select idx)).not_gt near

theorem period_gap_radius (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (gaps : Gaps fast slow fold height lower) {radius : ℝ} (pos : 0 < radius) :
    ∃ gap > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → radius ≤ separation fast fold height bias trace →
        eps * duration ≤ slowTime fast slow fold height - gap := by
  simpa only [true_implies] using period_gap_for shape control (fun _ _ => True)
    (fun limits _ => limits.winning_turns gaps) pos

def transition (shape : H1 fast fold height) : ℝ × NonemptyCompacts Plane :=
  (0, ⟨⟨gamma fast fold height, shape.gamma_compact⟩, shape.gamma_nonempty⟩)

theorem period_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (gaps : Gaps fast slow fold height lower) {region : Set (ℝ × NonemptyCompacts Plane)}
    (near : region ∈ 𝓝 (transition shape)) :
    ∃ gap > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ (trace : NonemptyCompacts Plane) duration,
      Cycle (field fast slow eps bias) trace duration → (bias, trace) ∉ region →
        eps * duration ≤ slowTime fast slow fold height - gap := by
  obtain ⟨radius, pos, fits⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨gap, positive, ready⟩ := period_gap_radius shape control gaps pos
  refine ⟨gap, positive, ?_⟩
  filter_upwards [ready] with eps bound bias member trace duration cycle outside
  apply bound bias member _ _ cycle
  have far := mt (@fits (bias, trace)) outside
  rw [mem_ball, not_lt, Prod.dist_eq, Real.dist_eq] at far
  change radius ≤ max |bias - 0| (hausdorffDist (trace : Set Plane) (gamma fast fold height)) at far
  rw [sub_zero] at far
  exact far

end LongestPeriod.Competitor

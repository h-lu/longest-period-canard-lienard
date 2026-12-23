module

public import Canard.Station

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

variable {Index : Type*} {along sub : Filter Index} {curve speed path : ℝ → ℝ}
  {cut root level start lo hi small large length eps bias entry barrier : ℝ}
  {station : Station curve speed cut root level} {widths biases entries starts stops clocks : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Track.stays_below (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (pos : 0 < eps) (tiny : |bias| ≤ small)
    (safe : barrier ∈ Icc lo hi) (begins : path 0 ≤ barrier) (above : entry ≤ curve barrier) :
    ∀ clock ∈ Icc 0 length, path clock ≤ barrier :=
  (box.velocity_regular pos tiny entry length).compare (right := fun _ => barrier) (rightRate := fun _ => 0)
    track.length_nonneg track.equation (fun time _ => hasDerivAt_const time barrier) begins track.bounded
    (fun _ _ => safe) (fun _ _ => le_rfl) (fun time mem => div_nonpos_of_nonpos_of_nonneg
      (by linarith [mem.1]) (mul_pos pos (box.speed_pos tiny safe)).le)

structure Runs (along : Filter Index) (station : Station curve speed cut root level) (start : ℝ)
    (widths biases entries starts stops : Index → ℝ) (paths : Index → ℝ → ℝ) : Prop where
  fits : start ∈ Ioc cut root
  small : Tendsto widths along (𝓝[>] 0)
  centered : Tendsto biases along (𝓝 0)
  near : Tendsto entries along (𝓝 level)
  begins : Tendsto starts along (𝓝 start)
  valid : ∀ᶠ idx in along, station.Run (widths idx) (biases idx) (entries idx) (starts idx) (paths idx) (stops idx)

theorem Runs.mono (runs : Runs along station start widths biases entries starts stops paths) (finer : sub ≤ along) :
    Runs sub station start widths biases entries starts stops paths :=
  ⟨runs.fits, runs.small.mono_left finer, runs.centered.mono_left finer, runs.near.mono_left finer,
    runs.begins.mono_left finer, runs.valid.filter_mono finer⟩

theorem Runs.tiny (runs : Runs along station start widths biases entries starts stops paths) :
    ∀ᶠ idx in along, |biases idx| ≤ station.small :=
  (runs.centered.eventually (Icc_mem_nhds (neg_lt_zero.mpr station.box.positive) station.box.positive)).mono
    fun _ mem => abs_le.mpr mem

theorem Runs.values (runs : Runs along station start widths biases entries starts stops paths)
    (inside : ∀ᶠ idx in along, clocks idx ∈ Icc 0 (stops idx)) :
    ∀ᶠ idx in along, paths idx (clocks idx) ∈ Icc cut station.hi := by
  filter_upwards [runs.valid, inside] with idx run mem
  exact run.range (paths idx (clocks idx), entries idx - clocks idx) ⟨clocks idx, mem, rfl⟩

theorem Runs.gap_limit (runs : Runs along station start widths biases entries starts stops paths)
    {delay : ℝ} (positive : 0 < delay) (inside : ∀ᶠ idx in along, clocks idx ∈ Icc delay (stops idx)) :
    Tendsto (fun idx => gap curve (entries idx) (paths idx) (clocks idx)) along (𝓝 0) := by
  have small := runs.small.mono_right nhdsWithin_le_nhds
  have bound := small.const_mul (ceiling station.small station.large)
  rw [mul_zero] at bound
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ bound
  filter_upwards [runs.valid, runs.small.eventually (station.box.slope_bound positive),
    runs.small.eventually self_mem_nhdsWithin, runs.tiny, inside] with idx run estimate pos tiny mem
  have positive : 0 < widths idx := pos
  have result := estimate _ tiny _ _ _ run.track _ (Icc_subset_Icc_right run.inside.2.le mem)
  rw [slope, abs_div, abs_of_pos positive, div_le_iff₀ positive] at result
  exact result

theorem Runs.stop_limit (runs : Runs along station start widths biases entries starts stops paths) :
    Tendsto stops along (𝓝 (level - curve cut)) := by
  have limit := runs.gap_limit (clocks := stops) station.window.long
    (runs.valid.mono fun _ run => right_mem_Icc.mpr run.inside.1.le)
  have result := (runs.near.sub_const (curve cut)).add limit
  rw [add_zero] at result
  apply result.congr'
  filter_upwards [runs.valid] with idx run
  rw [gap, run.hit]
  ring

theorem Runs.initial_layer [along.NeBot] (runs : Runs along station start widths biases entries starts stops paths)
    (inside : ∀ᶠ idx in along, clocks idx ∈ Icc 0 (stops idx)) (early : Tendsto clocks along (𝓝 0))
    {value : ℝ} (converges : Tendsto (fun idx => paths idx (clocks idx)) along (𝓝 value)) : value ∈ Icc start root := by
  have mem := isClosed_Icc.mem_of_tendsto converges (runs.values inside)
  have rootIn : root ∈ Icc station.lo station.hi :=
    ⟨(station.window.inside.1.trans station.inner.1).le, station.inner.2.le⟩
  have pos := runs.small.eventually self_mem_nhdsWithin
  constructor
  · by_contra! low
    obtain ⟨wall, beyond, before⟩ := exists_between low
    have safe : wall ∈ Ioo station.lo station.hi :=
      ⟨(station.window.inside.1.trans_le mem.1).trans beyond, (before.trans_le runs.fits.2).trans station.inner.2⟩
    have below := (station.box.mono (Ioo_subset_Icc_self safe) rootIn (before.trans_le runs.fits.2)).trans_eq station.exactLevel
    have approach := runs.near.sub early
    rw [sub_zero] at approach
    have bound : ∀ᶠ idx in along, wall ≤ paths idx (clocks idx) := by
      filter_upwards [runs.valid, pos, runs.tiny, inside, runs.begins.eventually_const_lt before,
        approach.eventually_const_lt below] with idx run positive tiny valid first last
      have stay := run.track.early_above station.box positive tiny safe (first.trans_eq run.start.symm)
        (Icc_subset_Icc_right run.inside.2.le valid) last
      exact (stay _ (right_mem_Icc.mpr valid.1)).le
    exact beyond.not_ge (ge_of_tendsto converges bound)
  · by_contra! high
    obtain ⟨wall, beyond, before⟩ := exists_between high
    have safe : wall ∈ Icc station.lo station.hi := ⟨rootIn.1.trans beyond.le, before.le.trans mem.2⟩
    have above := station.exactLevel.symm.trans_lt (station.box.mono rootIn safe beyond)
    have bound : ∀ᶠ idx in along, paths idx (clocks idx) ≤ wall := by
      filter_upwards [runs.valid, pos, runs.tiny, inside, runs.begins.eventually_lt_const (runs.fits.2.trans_lt beyond),
        runs.near.eventually_lt_const above] with idx run positive tiny valid first last
      exact run.track.stays_below station.box positive tiny safe (run.start.trans_le first.le) last.le _
        (Icc_subset_Icc_right run.inside.2.le valid)
    exact before.not_ge (le_of_tendsto converges bound)

def limitArc (curve : ℝ → ℝ) (cut root level start : ℝ) :=
  graphPiece curve cut root ∪ graphPiece (fun _ => level) start root

theorem Runs.upper (runs : Runs along station start widths biases entries starts stops paths) :
    Contained along (fun idx => arc (entries idx) (stops idx) (paths idx)) (limitArc curve cut root level start) := by
  apply exclude_escape (domain := fun idx => Icc 0 (stops idx))
    (sample := fun idx time => (paths idx time, entries idx - time))
  intro sub finer nontrivial clocks inside region opened covers misses
  have narrowed := runs.mono finer
  have compactTimes : ∀ᶠ idx in sub, clocks idx ∈ Icc 0 station.length := by
    filter_upwards [narrowed.valid, inside] with idx run mem
    exact Icc_subset_Icc_right run.inside.2.le mem
  obtain ⟨time, timeIn, fine, refines, live, timeLimit⟩ := compact_selection isCompact_Icc compactTimes
  obtain ⟨value, range, best, subset, existsIdx, converges⟩ := compact_selection isCompact_Icc
    ((narrowed.values inside).filter_mono refines)
  have selected := narrowed.mono (subset.trans refines)
  have good := inside.filter_mono (subset.trans refines)
  have times := timeLimit.mono_left subset
  have levels := selected.near.sub times
  have valid : (value, level - time) ∈ limitArc curve cut root level start := by
    rcases timeIn.1.eq_or_lt with rfl | pos
    · rw [sub_zero]
      exact Or.inr ⟨value, selected.initial_layer good times converges, rfl⟩
    have gapZero := selected.gap_limit (clocks := clocks) (half_pos pos)
      ((good.and (times.eventually_const_lt (half_lt_self pos))).mono fun _ pair => ⟨pair.2.le, pair.1.2⟩)
    have valueLimit := (station.box.smooth.continuous.tendsto _).comp converges
    have eq : curve value = level - time := sub_eq_zero.mp (tendsto_nhds_unique (valueLimit.sub levels) gapZero)
    have short := (station.box.mono.le_iff_le ⟨station.window.inside.1.le.trans range.1, range.2⟩
      ⟨(station.window.inside.1.trans station.inner.1).le, station.inner.2.le⟩).mp
      (eq.trans_le ((sub_le_self _ pos.le).trans_eq station.exactLevel.symm))
    exact Or.inl ⟨value, ⟨range.1, short⟩, Prod.ext rfl eq⟩
  have reached := (converges.prodMk_nhds levels).eventually (opened.mem_nhds (covers valid))
  obtain ⟨idx, here, notHere⟩ := (reached.and (misses.filter_mono (subset.trans refines))).exists
  exact notHere here

end LongestPeriod.Branch

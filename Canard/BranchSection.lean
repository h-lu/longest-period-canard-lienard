module

public import Canard.BranchStability

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

structure Window (curve : ℝ → ℝ) (lo hi cut level delay length radius : ℝ) : Prop where
  inside : cut ∈ Ioo lo hi
  positive : 0 < radius
  long : 0 < delay
  order : delay < length
  bottom : curve lo ≤ level - radius - length
  top : level + radius ≤ curve hi
  early : curve cut < level - radius - delay
  late : level + radius - length + radius < curve cut

structure Arrival (curve speed : ℝ → ℝ) (eps bias entry initial lo hi cut delay length : ℝ)
    (path : ℝ → ℝ) (stop : ℝ) : Prop where
  track : Track curve speed eps bias entry length lo hi path
  start : path 0 = initial
  inside : stop ∈ Ioo delay length
  hit : path stop = cut
  before : ∀ clock ∈ Ico 0 stop, cut < path clock
  after : ∀ clock ∈ Ioc stop length, path clock < cut

def datum (curve : ℝ → ℝ) (eps entry cut stop : ℝ) := (curve cut - (entry - stop)) / eps

variable {curve speed path other : ℝ → ℝ} {eps bias entry initial lo hi small large cut level delay length radius stop : ℝ}

theorem Strip.window (strip : Strip curve speed lo hi) (inside : cut ∈ Ioo lo hi)
    (higher : curve cut < level) (lower : level < curve hi) : ∃ delay length radius,
    Window curve lo hi cut level delay length radius := by
  have base := strip.mono (left_mem_Icc.mpr strip.order.le) (Ioo_subset_Icc_self inside) inside.1
  let radius := min (level - curve cut) (min (curve cut - curve lo) (curve hi - level)) / 8
  have pos : 0 < radius := div_pos (lt_min (sub_pos.mpr higher)
    (lt_min (sub_pos.mpr base) (sub_pos.mpr lower))) (by norm_num)
  have bounds : 8 * radius ≤ level - curve cut ∧ 8 * radius ≤ curve cut - curve lo ∧
      8 * radius ≤ curve hi - level := by
    rw [← le_min_iff, ← le_min_iff]
    unfold radius
    linarith
  refine ⟨(level - curve cut) / 2, level - curve cut + 3 * radius, radius, inside, pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith [bounds.1, bounds.2.1, bounds.2.2]

theorem Track.early_above (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (inside : cut ∈ Ioo lo hi) (start : cut < path 0) (duration : delay ∈ Icc 0 length)
    (early : curve cut < entry - delay) : ∀ clock ∈ Icc 0 delay, cut < path clock := by
  have near := (box.smooth.continuous.tendsto cut).eventually_lt_const early
  have chooseOne : ∀ᶠ pos in 𝓝[>] cut, pos ∈ Ioo lo hi ∧ pos < path 0 ∧ curve pos < entry - delay :=
    (show ∀ᶠ pos in 𝓝 cut, pos ∈ Ioo lo hi ∧ pos < path 0 ∧ curve pos < entry - delay from
      (isOpen_Ioo.eventually_mem inside).and ((eventually_lt_nhds start).and near)).filter_mono nhdsWithin_le_nhds
  obtain ⟨barrier, ⟨valid, below, gap⟩, above⟩ := (chooseOne.and eventually_mem_nhdsWithin).exists
  have safe := Ioo_subset_Icc_self valid
  have short := track.restrict duration
  have result := (box.velocity_regular positive tiny entry delay).compare (left := fun _ => barrier)
    (leftRate := fun _ => 0) duration.1 (fun clock _ => hasDerivAt_const clock barrier) short.equation below.le
    (fun _ _ => safe) short.bounded
    (fun _ mem => div_nonneg (by linarith [mem.2]) (mul_pos positive (box.speed_pos tiny safe)).le)
    (fun _ _ => le_rfl)
  exact fun _ mem => lt_of_lt_of_le above (result _ mem)

theorem Box.arrive (box : Box curve speed lo hi small large)
    (window : Window curve lo hi cut level delay length radius) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry, |entry - level| ≤ radius → ∀ initial ∈ Ioc cut hi,
      ∃ path stop, Arrival curve speed eps bias entry initial lo hi cut delay length path stop := by
  have long := window.long
  have order := window.order
  filter_upwards [self_mem_nhdsWithin, box.slope_bound long, box.descending long,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos window.positive box.ceiling_pos))]
    with eps mem bound descent negligible
  have positive : 0 < eps := mem
  intro bias tiny entry near initial start
  obtain ⟨one, two⟩ := abs_le.mp near
  obtain ⟨path, track, first⟩ := box.track positive tiny (long.trans order).le
    (by linarith [window.bottom] : curve lo ≤ entry - length) (by linarith [window.top])
    (show initial ∈ Icc lo hi from ⟨window.inside.1.le.trans start.1.le, start.2⟩)
  have early := track.early_above box positive tiny window.inside (start.1.trans_eq first.symm)
    ⟨long.le, order.le⟩ (by linarith [window.early])
  have late : path length < cut := by
    have smallGap := bound bias tiny entry length path track length (right_mem_Icc.mpr order.le)
    rw [slope, abs_div, abs_of_pos positive, div_le_iff₀ positive] at smallGap
    have close := (abs_le.mp smallGap).2
    unfold gap at close
    apply (box.toStrip.mono.lt_iff_lt (track.bounded (right_mem_Icc.mpr track.length_nonneg))
      (Ioo_subset_Icc_self window.inside)).mp
    linarith [window.late, (lt_div_iff₀ box.ceiling_pos).mp negligible]
  obtain ⟨stop, inside, hit⟩ := intermediate_value_Ioo' order.le (track.continuous.mono (Icc_subset_Icc_left long.le))
    (show cut ∈ Ioo (path length) (path delay) from ⟨late, early _ (right_mem_Icc.mpr long.le)⟩)
  have anti := descent bias tiny _ _ _ track
  have valid := Ioo_subset_Icc_self inside
  refine ⟨path, stop, track, first, inside, hit, ?_, ?_⟩
  · intro time mem
    rcases le_total time delay with before | after
    · exact early _ ⟨mem.1, before⟩
    exact hit.symm.trans_lt (anti ⟨after, mem.2.le.trans inside.2.le⟩ valid mem.2)
  · intro time mem
    exact (anti valid ⟨inside.1.le.trans mem.1.le, mem.2⟩ mem.1).trans_eq hit

theorem Arrival.unique (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    {finish : ℝ} (second : Arrival curve speed eps bias entry initial lo hi cut delay length other finish)
    (box : Box curve speed lo hi small large) (long : 0 < delay) (positive : 0 < eps) (tiny : |bias| ≤ small) :
    stop = finish ∧ EqOn path other (Icc 0 length) := by
  have same := arrival.track.unique second.track box positive tiny (arrival.start.trans second.start.symm)
  have hit := (same (show finish ∈ Icc 0 length from
    ⟨long.le.trans second.inside.1.le, second.inside.2.le⟩)).trans second.hit
  refine ⟨?_, same⟩
  rcases lt_trichotomy stop finish with early | eq | late
  · exact (hit.not_lt (arrival.after _ ⟨early, second.inside.2.le⟩)).elim
  · exact eq
  exact (hit.not_gt (arrival.before _ ⟨long.le.trans second.inside.1.le, late⟩)).elim

theorem Arrival.slope_eq (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop) :
    slope curve eps entry path stop = datum curve eps entry cut stop := by simp [slope, gap, datum, arrival.hit]

theorem Box.arrival_estimate (box : Box curve speed lo hi small large) (long : 0 < delay) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry initial cut length path stop,
      Arrival curve speed eps bias entry initial lo hi cut delay length path stop →
        |datum curve eps entry cut stop - refSlope curve speed bias cut| ≤ errorSize small large * eps := by
  filter_upwards [box.tracking long] with eps estimate
  intro bias tiny entry initial cut length path stop result
  have bound := estimate bias tiny _ _ _ result.track stop (Ioo_subset_Icc_self result.inside)
  rwa [deviation, result.slope_eq, result.hit] at bound

end LongestPeriod.Branch

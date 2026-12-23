module

public import Canard.TwoSheets
public import Canard.ArcTopology

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Competitor

variable {along : Filter Sample} {start stop : ℝ} {sheet : ℝ → ℝ} {pieces : Sample → Set ℝ}
  {region : Set Plane}

theorem moving_interval (first : Tendsto Sample.minimum along (𝓝 start))
    (last : Tendsto Sample.maximum along (𝓝 stop)) (order : start < stop)
    {window : Set ℝ} (opened : IsOpen window) (inside : Icc start stop ⊆ window) :
    ∀ᶠ sample in along, Icc sample.minimum sample.maximum ⊆ window := by
  obtain ⟨low, _, one, left⟩ := mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds (inside (left_mem_Icc.mpr order.le)))
  obtain ⟨_, high, two, right⟩ := mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds (inside (right_mem_Icc.mpr order.le)))
  filter_upwards [first.eventually_const_lt one.1, last.eventually_lt_const two.2] with sample before after
  intro pos mem
  rcases le_total pos start with early | late
  · exact left ⟨before.trans_le mem.1, early.trans_lt one.2⟩
  rcases le_total pos stop with mid | beyond
  · exact inside ⟨late, mid⟩
  exact right ⟨two.1.trans_le beyond, mem.2.trans_lt after⟩

namespace Approximates
variable (close : Approximates along sheet pieces) (cont : Continuous sheet)
  (first : Tendsto Sample.minimum along (𝓝 start)) (last : Tendsto Sample.maximum along (𝓝 stop)) (order : start < stop)
include close cont first last order

theorem contained (opened : IsOpen region) (inside : ∀ pos ∈ Icc start stop, (pos, sheet pos) ∈ region) :
    ∀ᶠ sample in along, ∀ time ∈ pieces sample, abscissa sample.path time ∈ Icc sample.minimum sample.maximum →
      sample.path time ∈ region := by
  let shifted := fun data : Plane => (data.2, sheet data.2 + data.1)
  have regular : Continuous shifted := continuous_snd.prodMk ((cont.comp continuous_snd).add continuous_fst)
  obtain ⟨params, near, positions, openPos, included, tube⟩ := compact_tube (center := (0 : ℝ))
    (sample := shifted) (isCompact_Icc (a := start) (b := stop)) opened (fun _ _ => regular.continuousAt)
    (fun pos mem => by simpa only [shifted, add_zero] using inside pos mem)
  obtain ⟨radius, pos, fits⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨error, tiny, all⟩ := close
  filter_upwards [tiny.eventually_lt_const pos, all, moving_interval first last order openPos included]
    with sample small ok covers
  intro time here withinRange
  have mem : altitude sample.path time - sheet (abscissa sample.path time) ∈ params := by
    apply fits
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (ok.1 _ here).trans_lt small
  simpa only [shifted, add_sub_cancel, abscissa, altitude, Prod.mk.eta] using tube _ mem _ (covers withinRange)

theorem approached : ∀ pos ∈ Icc start stop, Approached along Sample.trace (pos, sheet pos) := by
  let graph := fun pos => (pos, sheet pos)
  have regular : Continuous graph := continuous_id.prodMk cont
  have interiorHits : ∀ point ∈ graph '' Ioo start stop, Approached along Sample.trace point := by
    rintro _ ⟨pos, inside, rfl⟩ target opened mem
    obtain ⟨radius, width, fits⟩ := Metric.isOpen_iff.mp opened _ mem
    obtain ⟨error, tiny, all⟩ := close
    filter_upwards [tiny.eventually_lt_const width, all, first.eventually_lt_const inside.1, last.eventually_const_lt inside.2]
      with sample small ok before after
    obtain ⟨time, here, eq⟩ := ok.2 pos ⟨before, after⟩
    refine ⟨sample.path time, mem_range_self _, fits ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change dist (abscissa sample.path time) pos < radius
      rwa [eq, dist_self]
    change dist (altitude sample.path time) (sheet pos) < radius
    rw [Real.dist_eq, ← eq]
    exact (ok.1 _ here).trans_lt small
  intro pos mem
  exact approached_closure interiorHits _ (image_closure_subset_closure_image regular
    (mem_image_of_mem graph (show pos ∈ closure (Ioo start stop) by rwa [closure_Ioo order.ne])))

end Approximates

theorem Cluster.planar {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} [along.NeBot]
    (limits : Cluster along fast slow fold height lower upper 0 fold (right fast height) height) :
    Tendsto (fun sample => hausdorffDist sample.trace (gamma fast fold height)) along (𝓝 0) := by
  have order := limits.shape.negative.trans limits.shape.right_pos
  have regular := limits.shape.smooth.continuous
  refine eventual_hausdorff (limits.valid.mono fun _ ok => ⟨ok.turns.cycle.compact, ok.turns.cycle.nonempty⟩)
    limits.shape.gamma_compact limits.shape.gamma_nonempty ?_ ?_
  · intro target opened contains
    have bottom := limits.bottom_sheet.contained regular limits.first limits.last order opened
      (fun point mem => contains (Or.inl ⟨point, mem, rfl⟩))
    have top := limits.top_sheet.contained continuous_const limits.first limits.last order opened
      (fun point mem => contains (Or.inr ⟨mem, rfl⟩))
    filter_upwards [limits.valid, bottom, top] with sample valid low high
    change range sample.path ⊆ target
    rw [← valid.turns.image]
    rintro _ ⟨time, here, rfl⟩
    rcases lt_or_ge time sample.west with early | after
    · exact low _ (Or.inl ⟨here.1, early⟩) (valid.turns.positions time)
    rcases lt_or_ge sample.east time with late | before
    · exact low _ (Or.inr ⟨late, here.2⟩) (valid.turns.positions time)
    exact high _ ⟨after, before⟩ (valid.turns.positions time)
  rintro point (⟨pos, mem, rfl⟩ | ⟨mem, hit⟩)
  · exact limits.bottom_sheet.approached regular limits.first limits.last order pos mem
  have eq : point = (point.1, height) := Prod.ext rfl hit
  exact eq.symm ▸ limits.top_sheet.approached continuous_const limits.first limits.last order point.1 mem

end LongestPeriod.Competitor

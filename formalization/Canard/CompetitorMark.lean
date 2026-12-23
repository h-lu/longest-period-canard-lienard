module

public import Canard.Quadrants
public import Canard.MarkedSection
public import Canard.Hausdorff

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {eps bias center duration peak west east fold height lower upper delta label : ℝ}
  {path : ℝ → Plane} {trace : Set Plane}

theorem H2.center_properties (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
    (root : slow center = bias) : fold < center ∧ 0 < deriv slow center := by
  obtain ⟨point, after, positive, unique⟩ := control.root bias member
  rw [(unique _).mp root]
  exact ⟨after, positive⟩

namespace Competitor
open Passage

theorem Turns.marked (turns : Turns fast slow eps bias center duration peak west east path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (member : bias ∈ Icc lower upper) (pos : 0 < delta) (crossed : abscissa path west < fold) :
    ∃ label > 0, Marked fold height delta label (range path) := by
  have side := (control.center_properties member turns.root).1
  obtain ⟨point, _, hit, low⟩ := turns.lower_pass (pos := fold) ⟨crossed, side.trans turns.last⟩
  have image : (fold, altitude path point) ∈ range path := ⟨point, Prod.ext hit rfl⟩
  obtain ⟨first, here, eq⟩ := turns.lower_left side low image
  have drop := sub_pos.mpr (low.trans_eq shape.top)
  refine ⟨(height - altitude path point) / delta ^ 2, div_pos drop (pow_pos pos _), ?_⟩
  unfold Marked
  rw [mul_div_cancel₀ _ (pow_pos pos 2).ne', sub_sub_cancel]
  refine ⟨image, ?_⟩
  intro value below inside
  obtain ⟨second, there, same⟩ := turns.lower_left side (below.trans_eq shape.top.symm) inside
  have equal := turns.departing.injOn (Ioo_subset_Icc_self there) (Ioo_subset_Icc_self here)
    (show abscissa path second = abscissa path first from (congrArg Prod.fst same).trans (congrArg Prod.fst eq).symm)
  exact congrArg Prod.snd (same.symm.trans ((congrArg path equal).trans eq))

theorem marked_iff (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
    (member : bias ∈ Icc lower upper) (pos : 0 < delta) (cycle : Cycle (field fast slow eps bias) trace duration) :
    (∃ point ∈ trace, point.1 < fold) ↔ ∃! label, 0 < label ∧
      MarkedCycle fast slow fold height delta eps label bias duration trace := by
  obtain ⟨center, _, _, unique⟩ := control.root bias member
  have root := (unique center).mpr rfl
  obtain ⟨curve, top, first, last, rfl, turns⟩ := turns_exist shape control positive member root cycle
  constructor
  · rintro ⟨point, ⟨time, rfl⟩, lt⟩
    obtain ⟨base, high, marked⟩ := turns.marked shape control member pos ((turns.positions time).1.trans_lt lt)
    refine ⟨base, ⟨high, cycle, marked⟩, ?_⟩
    rintro other ⟨after, _, mark⟩
    have eq := marked.2 _ (sub_lt_self _ (mul_pos (pow_pos pos 2) after)) mark.1
    exact mul_left_cancel₀ (pow_pos pos 2).ne' (sub_right_inj.mp eq)
  rintro ⟨base, ⟨high, _, mark⟩, _⟩
  have side := (control.center_properties member root).1
  obtain ⟨point, mem, hit⟩ := turns.lower_left side
    ((sub_lt_self _ (mul_pos (pow_pos pos 2) high)).trans_eq shape.top.symm) mark.1
  exact ⟨curve first, mem_range_self _, (turns.departing (Ioo_subset_Icc_self mem)
    (right_mem_Icc.mpr turns.outward.inside.1.le) mem.2).trans_eq (congrArg Prod.fst hit)⟩

theorem mark_shallow {Index : Type*} {along : Filter Index} {traces : Index → Set Plane}
    {deltas labels : Index → ℝ} (shape : H1 fast fold height) (near : Contained along traces (gamma fast fold height))
    (marked : ∀ᶠ idx in along, Marked fold height (deltas idx) (labels idx) (traces idx)) :
    Tendsto (fun idx => deltas idx ^ 2 * labels idx) along (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro radius pos
  let region : Set Plane := {point | point.1 ≠ fold} ∪ {point | |height - point.2| < radius}
  have opened : IsOpen region := (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_lt (continuous_const.sub continuous_snd).abs continuous_const)
  have covers : gamma fast fold height ⊆ region := by
    rintro _ (⟨point, _, rfl⟩ | ⟨_, eq⟩)
    · by_cases same : point = fold
      · exact Or.inr (by simp [same, shape.top, pos])
      exact Or.inl same
    exact Or.inr (by simp [show _ = height from eq, pos])
  filter_upwards [near _ opened covers, marked] with idx inside hit
  have mem := (inside hit.1).resolve_left (fun ne => ne rfl)
  simpa only [mem_ofPred_eq, sub_sub_cancel, Real.dist_eq, sub_zero] using mem

end Competitor
end LongestPeriod

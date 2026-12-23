module

public import Canard.MiddleTracking

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {Target : Type*} [TopologicalSpace Target]

theorem compact_selection [along.NeBot] {domain : Set Target} {values : Index → Target}
    (compact : IsCompact domain) (inside : ∀ᶠ idx in along, values idx ∈ domain) :
    ∃ point ∈ domain, ∃ sub : Filter Index, sub ≤ along ∧ sub.NeBot ∧ Tendsto values sub (𝓝 point) := by
  obtain ⟨point, mem, cluster⟩ := compact (f := map values along) (le_principal_iff.mpr inside)
  refine ⟨point, mem, comap values (𝓝 point) ⊓ along, inf_le_right, ?_, tendsto_comap.mono_left inf_le_left⟩
  rwa [← map_neBot_iff values, Filter.push_pull']

theorem limit_by_selection {values : Index → Target} {point : Target}
    (refine : ∀ sub : Filter Index, sub ≤ along → sub.NeBot →
      ∃ fine : Filter Index, fine ≤ sub ∧ fine.NeBot ∧ Tendsto values fine (𝓝 point)) :
    Tendsto values along (𝓝 point) := by
  apply tendsto_def.mpr
  intro region near
  change ∀ᶠ idx in along, values idx ∈ region
  by_contra absent
  obtain ⟨fine, finer, nontrivial, limit⟩ := refine _ inf_le_left (frequently_iff_neBot.mp (not_eventually.mp absent))
  have misses : ∀ᶠ idx in fine, values idx ∉ region :=
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ proof => proof)).filter_mono finer
  exact ((limit.eventually (show ∀ᶠ value in 𝓝 point, value ∈ region from near)).and misses).exists.elim
    fun _ both => both.2 both.1

namespace Passage
open Blowup

structure Entrance (along : Filter Index) (fast slow : ℝ → ℝ) (fold height eta : ℝ)
    (deltas biases caps bases : Index → ℝ) (paths : Index → ℝ → ℝ) : Prop where
  inside : eta ∈ Ioo 0 height
  narrow : 6 * √eta ≤ -fold
  depth : ∀ᶠ idx in along, deltas idx ^ 2 * caps idx = eta
  escape : Escape along deltas biases caps bases
  boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx)
  solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) (paths idx)

def middlePoint (fast : ℝ → ℝ) (fold height drop : ℝ) :=
  sectionLift (phi fast fold) fold (middle fast fold (height - drop))

def middlePart (fast : ℝ → ℝ) (fold height eta : ℝ) := middlePoint fast fold height '' Icc 0 eta

variable {fast slow : ℝ → ℝ} {fold height lower upper eta width coord drop : ℝ}
  {deltas biases caps bases centers : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem middlePart_eq (shape : H1 fast fold height) (inside : eta ∈ Icc 0 height) :
    middlePart fast fold height eta = sectionLift (phi fast fold) fold '' Icc fold (middle fast fold (height - eta)) := by
  obtain ⟨endIn, value⟩ := shape.middle_spec (show height - eta ∈ Icc 0 height by
    constructor <;> linarith [inside.1, inside.2])
  apply Subset.antisymm
  · rintro _ ⟨depth, mem, rfl⟩
    obtain ⟨pointIn, eq⟩ := shape.middle_spec (show height - depth ∈ Icc 0 height by
      constructor <;> linarith [inside.2, mem.1, mem.2])
    exact mem_image_of_mem _ ⟨pointIn.1, (shape.mid_anti.le_iff_ge endIn pointIn).mp (by linarith [mem.2])⟩
  · rintro _ ⟨pos, mem, rfl⟩
    have posIn := Icc_subset_Icc le_rfl endIn.2 mem
    have above := shape.mid_anti.antitoneOn posIn endIn mem.2
    have below := shape.mid_anti.antitoneOn (left_mem_Icc.mpr shape.negative.le) posIn mem.1
    exact ⟨height - fast pos, ⟨by linarith [shape.top], by linarith⟩, by simp [middlePoint, shape.mid_inverse posIn]⟩

theorem balanced_point (shape : H1 fast fold height) (nonneg : 0 ≤ width) (tiny : 6 * width ≤ -fold)
    (range : coord ∈ Icc 0 6) (balanced : balance fast fold width coord = 1) :
    chartLift (width, coord, -1, 0) = middlePoint fast fold height (width ^ 2) := by
  have large : 0 < coord := range.1.lt_of_ne fun zero => by simp [← zero, balance] at balanced
  have inside : fold + width * coord ∈ Icc fold 0 := ⟨le_add_of_nonneg_right (mul_nonneg nonneg range.1),
    by nlinarith [range.2]⟩
  have value := balance_identity shape width coord
  rw [balanced, mul_one] at value
  have mid : middle fast fold (height - width ^ 2) = fold + width * coord := by
    rw [show height - width ^ 2 = fast (fold + width * coord) by linarith, shape.mid_inverse inside]
  have ray : (coord, -1, (0 : ℝ)) = dilate coord (sectionRay (phi fast fold) fold (fold + width * coord)) := by
    simp [sectionRay, dilate, show coord ^ 2 * phi fast fold (width * coord) = 1 from balanced]
  rw [middlePoint, mid, chartLift, ray, direction_dilate large (section_ne _ _ _), gain_dilate large (section_ne _ _ _)]
  simp [sectionLift, div_div_eq_mul_div]

theorem Entrance.mono (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    {sub : Filter Index} (finer : sub ≤ along) : Entrance sub fast slow fold height eta deltas biases caps bases paths :=
  ⟨entrance.inside, entrance.narrow, entrance.depth.filter_mono finer, entrance.escape.mono finer,
    entrance.boxes.filter_mono finer, entrance.solutions.filter_mono finer⟩

theorem Entrance.middle_depth (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (inside : ∀ᶠ idx in along, centers idx ∈ Icc (2 * bases idx) (caps idx)) :
    ∀ᶠ idx in along, deltas idx ^ 2 * centers idx ∈ Icc 0 eta := by
  filter_upwards [inside, entrance.depth, entrance.escape.recedes.eventually_ge_atTop 0]
    with idx member depth positive
  exact ⟨mul_nonneg (sq_nonneg _) (by linarith [member.1]),
    (mul_le_mul_of_nonneg_left member.2 (sq_nonneg _)).trans_eq depth⟩

theorem Entrance.middle_limit (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (inside : ∀ᶠ idx in along, centers idx ∈ Icc (2 * bases idx) (caps idx))
    (converges : Tendsto (fun idx => deltas idx ^ 2 * centers idx) along (𝓝 drop)) :
    Tendsto (fun idx => arcPoint fold height (deltas idx) (biases idx) (paths idx) (-centers idx))
      along (𝓝 (middlePoint fast fold height drop)) := by
  have large := entrance.escape.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have deep : Tendsto centers along atTop := tendsto_atTop_mono' along (inside.mono fun _ mem => mem.1) large
  have widths : Tendsto (fun idx => deltas idx * √(centers idx)) along (𝓝 (√drop)) := by
    refine converges.sqrt.congr' ?_
    filter_upwards [entrance.escape.positive] with idx pos
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le]
  have small : ∀ᶠ idx in along, 6 * (deltas idx * √(centers idx)) ≤ -fold := by
    filter_upwards [entrance.escape.positive, entrance.middle_depth inside] with idx pos mem
    have bound := Real.sqrt_le_sqrt mem.2
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le] at bound
    exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 6)).trans entrance.narrow
  have estimate := middle_balance shape entrance.escape.positive deep (inside.mono fun _ mem => mem.1)
    (inside.mono fun _ mem => mem.2) small entrance.boxes entrance.solutions
  let coords := fun idx => paths idx (-centers idx) / √(centers idx)
  have bounded : ∀ᶠ idx in along, coords idx ∈ Icc 0 6 := by
    filter_upwards [entrance.solutions, deep.eventually_ge_atTop 1, inside] with idx sol big mem
    simpa [coords, localLevel, localPath] using sol.forward_bounds big mem.1 mem.2 (span := 0)
      (by linarith) (time := 0) (by simp)
  have slowRate : Tendsto (fun idx => tau (centers idx)) along (𝓝 0) :=
    (deep.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp deep)).const_div_atTop 1
  apply limit_by_selection
  intro sub finer nontrivial
  have allowed := isClosed_Icc.mem_of_tendsto (converges.mono_left finer)
    ((entrance.middle_depth inside).filter_mono finer)
  obtain ⟨coord, range, fine, refined, ne, selected⟩ := compact_selection isCompact_Icc (bounded.filter_mono finer)
  have refines := refined.trans finer
  have continuous : Continuous (fun pair : Plane => balance fast fold pair.1 pair.2) := by
    have := shape.phi_smooth.continuous
    unfold balance; fun_prop
  have balanced := tendsto_nhds_unique ((continuous.tendsto (√drop, coord)).comp
    ((widths.mono_left refines).prodMk_nhds selected)) (estimate.mono_left refines)
  have identified := balanced_point shape (Real.sqrt_nonneg drop)
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt allowed.2) (by norm_num : (0 : ℝ) ≤ 6)).trans entrance.narrow)
    range balanced
  rw [Real.sq_sqrt allowed.1] at identified
  refine ⟨fine, refined, ne, ?_⟩
  rw [← identified]
  have ray := (widths.mono_left refines).prodMk_nhds
    (selected.prodMk_nhds ((tendsto_const_nhds (x := (-1 : ℝ))).prodMk_nhds (slowRate.mono_left refines)))
  refine ((chartLift_continuous (data := (√drop, coord, -1, 0)) (chart_lower_ne _ _)).tendsto.comp ray).congr' ?_
  filter_upwards [entrance.escape.positive.filter_mono refines, (deep.eventually_gt_atTop 0).filter_mono refines]
    with idx pos high
  exact (arcPoint_lower pos high).symm

end Passage
end LongestPeriod

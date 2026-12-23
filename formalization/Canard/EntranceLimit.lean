module

public import Canard.Entrance

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {Target : Type*} [MetricSpace Target]
  {first second : Index → Set Target} {left right : Set Target}

theorem Contained.union (before : Contained along first left) (after : Contained along second right) :
    Contained along (fun idx => first idx ∪ second idx) (left ∪ right) := by
  intro region opened covers
  filter_upwards [before region opened (subset_union_left.trans covers), after region opened (subset_union_right.trans covers)]
    with idx early late
  exact union_subset early late

theorem Approached.mono {point : Target} (near : Approached along first point)
    (sub : ∀ᶠ idx in along, first idx ⊆ second idx) : Approached along second point := by
  intro region opened inside
  filter_upwards [near region opened inside, sub] with idx reaches included
  exact reaches.mono (inter_subset_inter_left _ included)

namespace Passage
open Blowup

def entranceLimit (fast : ℝ → ℝ) (fold height eta : ℝ) := middlePart fast fold height eta ∪ negativeLimit

variable {fast slow : ℝ → ℝ} {fold height lower upper eta drop : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem entrances (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∀ eta ∈ Ioc 0 margin, ∀ (deltas biases bases : Index → ℝ),
      (∀ᶠ idx in along, 0 < deltas idx) → Tendsto biases along (𝓝 0) → Tendsto bases along atTop →
      Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0) →
      ∃ paths, Entrance along fast slow fold height eta deltas biases (fun idx => eta / deltas idx ^ 2) bases paths := by
  obtain ⟨size, pos, works⟩ := fold_boxes_scaled shape control units
  have neg := neg_pos.mpr shape.negative
  have high := shape.positive
  refine ⟨min size (min (height/2) ((-fold/6)^2)), by positivity, ?_⟩
  intro eta inside deltas biases bases positive biasSmall recedes shallow
  obtain ⟨fits, rest⟩ := le_min_iff.mp inside.2
  obtain ⟨low, narrow⟩ := le_min_iff.mp rest
  let caps := fun idx => eta / deltas idx ^ 2
  have room : ∀ᶠ idx in along, 2 * bases idx ≤ caps idx := by
    filter_upwards [positive, shallow.eventually_lt_const (half_pos inside.1)] with idx width small
    exact (le_div_iff₀ (pow_pos width 2)).mpr (by linarith)
  have escape : Escape along deltas biases caps bases := ⟨positive, biasSmall, recedes, shallow, room⟩
  have widths := escape.small.pow 2
  have tiny := biasSmall.abs
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at widths
  rw [abs_zero] at tiny
  have boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx) := by
    filter_upwards [positive, widths.eventually_lt_const inside.1,
      tiny.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)] with idx width small fine
    exact works eta ⟨inside.1, fits⟩ _ _ width small.le fine.le
  have has : ∀ᶠ idx in along, ∃ path, Crossing fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) path := by
    filter_upwards [boxes, room, recedes.eventually_ge_atTop 0] with idx box le nonneg
    exact crossing_exists shape control box ⟨nonneg, by linarith⟩
  obtain ⟨paths, solutions⟩ := eventually_select has
  refine ⟨paths, ⟨inside.1, by linarith⟩, ?_, ?_, escape, boxes, solutions⟩
  · linarith [Real.sqrt_le_iff.mpr (show 0 ≤ -fold / 6 ∧ eta ≤ (-fold / 6) ^ 2 from ⟨by positivity, narrow⟩)]
  · exact positive.mono fun _ width => mul_div_cancel₀ _ (pow_ne_zero _ width.ne')

theorem Entrance.middle_upper (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) :
    Contained along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx)
      (Icc (-caps idx) (-(2 * bases idx)))) (middlePart fast fold height eta) := by
  simp only [arcPoint_image]
  apply exclude_escape
  intro sub finer nontrivial levels member region opened covers misses
  have inside : ∀ᶠ idx in sub, -levels idx ∈ Icc (2 * bases idx) (caps idx) := by
    filter_upwards [member] with idx mem
    exact ⟨by linarith [mem.2], by linarith [mem.1]⟩
  obtain ⟨drop, range, fine, refined, ne, limit⟩ := compact_selection isCompact_Icc
    ((entrance.mono finer).middle_depth inside)
  have converges := (entrance.mono (refined.trans finer)).middle_limit shape (inside.filter_mono refined) limit
  have near := converges.eventually (opened.eventually_mem (covers (mem_image_of_mem _ range)))
  obtain ⟨idx, hit, fail⟩ := (near.and (misses.filter_mono refined)).exists
  exact fail (by simpa using hit)

theorem Entrance.middle_lower (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (inside : drop ∈ Icc 0 eta) :
    Approached along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) 0))
      (middlePoint fast fold height drop) := by
  let centers := fun idx => max (2 * bases idx) (drop / deltas idx ^ 2)
  have members : ∀ᶠ idx in along, centers idx ∈ Icc (2 * bases idx) (caps idx) := by
    filter_upwards [entrance.escape.positive, entrance.escape.room, entrance.depth] with idx width room depth
    exact ⟨le_max_left _ _, max_le room ((div_le_iff₀ (pow_pos width 2)).mpr (by linarith [inside.2]))⟩
  have small := (entrance.escape.shallow.const_mul 2).max (tendsto_const_nhds (x := drop))
  rw [mul_zero, max_eq_right inside.1] at small
  have converges : Tendsto (fun idx => deltas idx ^ 2 * centers idx) along (𝓝 drop) := by
    apply small.congr'
    filter_upwards [entrance.escape.positive] with idx width
    unfold centers
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),
      mul_div_cancel₀ _ (pow_ne_zero 2 width.ne'), mul_left_comm]
  refine approached_of_tendsto ?_ (entrance.middle_limit shape members converges)
  filter_upwards [members, entrance.escape.recedes.eventually_ge_atTop 0] with idx mem nonneg
  rw [arcPoint_image]
  exact mem_image_of_mem _ ⟨neg_le_neg mem.2, by linarith [mem.1]⟩

theorem Entrance.two_scales (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths) :
    Escape along deltas biases (fun idx => 2 * bases idx) bases ∧
    Escape along deltas biases caps (fun idx => 2 * bases idx) := by
  have escape := entrance.escape
  have small := escape.shallow.const_mul 2
  rw [mul_zero] at small
  refine ⟨⟨escape.positive, escape.biasSmall, escape.recedes, escape.shallow, Eventually.of_forall fun _ => le_rfl⟩,
    ⟨escape.positive, escape.biasSmall, escape.recedes.const_mul_atTop (by norm_num), ?_, ?_⟩⟩
  · exact small.congr' (Eventually.of_forall fun _ => mul_left_comm ..)
  · filter_upwards [escape.positive, entrance.depth, small.eventually_lt_const (half_pos entrance.inside.1)]
      with idx width depth tiny
    exact le_of_mul_le_mul_left (by linarith : deltas idx ^ 2 * (2 * (2 * bases idx)) ≤ deltas idx ^ 2 * caps idx)
      (pow_pos width 2)

theorem Entrance.lift_upper (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Contained along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) 0))
      (entranceLimit fast fold height eta) := by
  have negative := entrance.two_scales.1.negative_upper entrance.two_scales.2 shape control units entrance.solutions
  intro region opened covers
  filter_upwards [((entrance.middle_upper shape).union negative) region opened covers,
    entrance.escape.room, entrance.escape.recedes.eventually_ge_atTop 0] with idx both room nonneg
  have split := Icc_union_Icc_eq_Icc (neg_le_neg room) (show -(2 * bases idx) ≤ 0 by linarith)
  simpa only [arcPoint_image, ← image_union, split] using both

theorem Entrance.lift_lower (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ point ∈ entranceLimit fast fold height eta, Approached along (fun idx => liftedArc fold height (deltas idx)
      (biases idx) (paths idx) (Icc (-caps idx) 0)) point := by
  rintro point (⟨drop, inside, rfl⟩ | member | ⟨level, below, rfl⟩)
  · exact entrance.middle_lower shape inside
  · exact entrance.escape.equatorial_arc shape control units entrance.solutions _ member
  · exact entrance.escape.interior_left shape control units entrance.solutions level below

end Passage
end LongestPeriod

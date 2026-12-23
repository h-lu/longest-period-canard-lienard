module

public import Canard.TransmissionLog

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure StripData (fast slow : ℝ → ℝ) (fold eta delta bias cap : ℝ) : Prop where
  box : FoldBox fast slow fold delta bias cap
  pos : 0 < delta
  narrow : delta * wall cap ≤ -fold
  depth : delta ^ 2 * cap = eta
  bounded : bias ∈ Icc (-1) 1

def lateral (fold delta : ℝ) (path : ℝ → ℝ) (level : ℝ) := fold + delta * path level

def onPath (slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  potential slow fold bias (lateral fold delta path level)

variable {Index : Type*} {along : Filter Index} {fast slow path other : ℝ → ℝ}
  {fold height lower upper eta delta bias target base cap level : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Entrance.strips (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths) :
    ∀ᶠ idx in along, StripData fast slow fold eta (deltas idx) (biases idx) (caps idx) := by
  have small := entrance.escape.biasSmall.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
  filter_upwards [entrance.boxes, entrance.escape.positive, entrance.depth_range entrance.escape.small,
    entrance.depth, small] with idx box pos narrow depth tiny
  exact ⟨box, pos, narrow, depth, tiny⟩

theorem Assembled.near_strips (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ data in escaping, ∀ᶠ bias in 𝓝 (biasAt laps data.1 data.2),
      StripData fast slow fold route.eta data.1 bias (route.eta / data.1 ^ 2) := by
  filter_upwards [escape_near built.passage.entrance.strips, built.projection shape control units]
    with data near projection
  obtain ⟨reg, nonzero, _⟩ := projection.derivative
  have diff := reg.hasStrictDerivAt (reg.differentiableAt (by simp)).hasDerivAt (by simp)
  rw [← diff.map_nhds_eq nonzero, eventually_map]
  exact near

namespace StripData
variable (strip : StripData fast slow fold eta delta bias cap) (arc : Crossing fast slow fold delta bias cap base path)
include strip arc

theorem offset (mem : level ∈ Icc (-cap) 0) : |lateral fold delta path level - fold| ≤ -fold := by
  rw [lateral, add_sub_cancel_left, abs_mul, abs_of_pos strip.pos]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr (arc.in_graphBox mem).2) strip.pos.le).trans strip.narrow

theorem sample_mem (height : ℝ) (mem : level ∈ Icc (-cap) 0) :
    sample fold height delta bias path level ∈ solid slow fold height eta := by
  have bounds := abs_le.mp (strip.offset arc mem)
  have horizontal : lateral fold delta path level ∈ Icc (2 * fold) 0 := by constructor <;> linarith [bounds.1, bounds.2]
  have vertical : height + delta ^ 2 * level ∈ Icc (height - eta) height :=
    ⟨by linarith only [strip.depth, mul_le_mul_of_nonneg_left mem.1 (sq_nonneg delta)],
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) mem.2)⟩
  exact ⟨⟨⟨strip.bounded, vertical⟩, horizontal⟩, (strip.box.drift _ (abs_le.mpr (arc.in_graphBox mem).2)).1⟩

theorem middle_side (mem : level ∈ Icc (-cap) (-base)) : lateral fold delta path level ∈ Icc fold 0 := by
  have here : level ∈ Icc (-cap) 0 := ⟨mem.1, mem.2.trans (neg_nonpos.mpr arc.whereAt.1)⟩
  have sign : 0 ≤ path level := by
    rcases mem.2.eq_or_lt with rfl | early
    · exact arc.initial.ge
    have good := arc.positive _ (depth_mem_of_level here) (by linarith)
    rw [neg_neg] at good
    exact good.le
  exact ⟨le_add_of_nonneg_right (mul_nonneg strip.pos.le sign), (strip.sample_mem arc 0 here).1.2.2⟩

theorem left_side (mem : level ∈ Icc (-base) 0) : lateral fold delta path level ∈ Iic fold := by
  have sign := arc.nonpositive (-level) ⟨neg_nonneg.mpr mem.2, by linarith [mem.1]⟩
  rw [neg_neg] at sign
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos strip.pos.le sign)

theorem potential_rate (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc (-cap) 0) : HasDerivAt (onPath slow fold delta bias path)
    ((height + delta ^ 2 * level - fast (lateral fold delta path level)) / delta) level := by
  have diff := ((arc.equation _ mem).const_mul delta).const_add fold
  apply ((potential_diff control bias _).comp level diff).congr_deriv
  have pos := strip.pos
  have safe := arc.regular strip.box mem
  simp only [lateral, shape.fold_expand, slope, numerator, inner, speed] at safe ⊢
  field_simp
  ring

theorem potential_lower (control : H2 slow fold lower upper)
    (next : Crossing fast slow fold delta target cap base other) (mem : level ∈ Icc (-cap) 0)
    (order : lateral fold delta other level ≤ lateral fold delta path level) :
    1/2 * (lateral fold delta path level - lateral fold delta other level) - (-fold) * |bias - target| ≤
      onPath slow fold delta bias path level - onPath slow fold delta target other level := by
  let func := fun coord => potential slow fold bias (fold + delta * coord)
  have diff (coord : ℝ) : HasDerivAt func ((bias - slow (fold + delta * coord)) * delta) coord := by
    simpa only [mul_one, func, Function.comp_def] using (potential_diff control bias _).comp coord
      (((hasDerivAt_id' coord).const_mul delta).const_add fold)
  have reg : Differentiable ℝ func := fun coord => (diff coord).differentiableAt
  have low (coord : ℝ) (inside : coord ∈ interior (Icc (-wall cap) (wall cap))) : delta / 2 ≤ deriv func coord := by
    rw [(diff coord).deriv]
    exact (show delta / 2 = 1/2 * delta by ring).trans_le
      (mul_le_mul_of_nonneg_right (strip.box.drift _ (abs_le.mpr (interior_subset inside))).1 strip.pos.le)
  have le : other level ≤ path level := by
    unfold lateral at order
    exact (mul_le_mul_iff_right₀ strip.pos).mp (le_of_add_le_add_left order)
  have bound := (convex_Icc ..).mul_sub_le_image_sub_of_le_deriv reg.continuous.continuousOn reg.differentiableOn
    low _ (next.in_graphBox mem).2 _ (arc.in_graphBox mem).2 le
  have size : |(lateral fold delta other level - fold) * (bias - target)| ≤ -fold * |bias - target| := by
    rw [abs_mul, lateral, add_sub_cancel_left, abs_mul, abs_of_pos strip.pos]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (abs_le.mpr (next.in_graphBox mem).2)
      strip.pos.le).trans strip.narrow) (abs_nonneg _)
  have part := (abs_le.mp size).1
  simp only [onPath, lateral, func, potential] at part bound ⊢
  linarith

end StripData
end LongestPeriod.Passage

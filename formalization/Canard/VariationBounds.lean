module

public import Canard.CrossingVariation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

structure VariationBounds (fast slow : ℝ → ℝ) (fold delta bias cap base small large : ℝ) (path : ℝ → ℝ) : Prop where
  arc : Crossing fast slow fold delta bias cap base path
  formula : ∀ depth ∈ Icc 0 cap, sensitivity fast slow fold delta bias cap base (-depth) =
    base / (bias - slow fold) * Real.exp (∫ level in (-base)..(-depth), linearRate fast slow fold delta bias path level)
  propagation : ∀ first ∈ Icc 0 cap, ∀ last ∈ Icc 0 cap, Outward base first last →
    Real.exp (∫ level in (-first)..(-last), linearRate fast slow fold delta bias path level) ≤
      3 * Real.exp (4 * small) * Real.exp (-(small / 2 * |depthPower last - depthPower first|))
  peak : ∀ depth ∈ Icc 0 cap, 0 < sensitivity fast slow fold delta bias cap base (-depth) ∧
    sensitivity fast slow fold delta bias cap base (-depth) ≤ 2 * base * Real.exp (4 * small) *
      Real.exp (-(small / 2 * |depthPower depth - depthPower base|))
  mass : (∫ level in (-cap)..0, sensitivity fast slow fold delta bias cap base level) ∈
    Icc (Real.exp (-(2 * large)) / 2 * √base) (8 * Real.exp (4 * small) / small * √base)
  terminal : sensitivity fast slow fold delta bias cap base 0 ∈
    Icc (base / 2 * Real.exp (-(2 * large * depthPower base)))
      (2 * base * Real.exp (4 * small) * Real.exp (-(small / 2 * depthPower base)))

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base depth eta small large : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem shot_decreasing (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (mem : depth ∈ Icc 0 cap) :
    StrictAntiOn (fun label => shot fast slow fold delta cap (label, bias) (-depth)) (Ioo 0 cap) := by
  have fact (label : ℝ) (inside : label ∈ Ioo 0 cap) := shot_spec shape control box (Ioo_subset_Icc_self inside)
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..) (fun label inside =>
    ((fact label inside).shot_diff box shape control inside mem).continuousAt.continuousWithinAt) ?_
  intro label valid
  have inside := interior_subset valid
  have arc := fact label inside
  rw [(arc.shot_diff box shape control inside mem).deriv]
  exact neg_neg_of_pos (mul_pos (div_pos inside.1 (arc.drift_pos box arc.whereAt)) (Real.exp_pos _))

theorem Crossing.estimates (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (big : 1 ≤ base) (room : base < cap)
    (bounds : PulseBounds (responseRate fast slow fold delta bias path) (driftAt slow fold delta bias path)
      base cap small large) : VariationBounds fast slow fold delta bias cap base small large path := by
  have pos := zero_lt_one.trans_le big
  have valid : base ∈ Ioo 0 cap := ⟨pos, room⟩
  have order := pos.le.trans room.le
  have same := fun depth mem => arc.sensitivity_eq box shape control valid (depth := depth) mem
  refine ⟨arc, ?_, ?_, ?_, ?_, ?_⟩
  · intro point mem
    rw [sensitivity, (arc.shot_diff box shape control valid mem).deriv, neg_neg]
    simp only [driftAt, arc.initial, speed, inner, mul_zero, add_zero]
  · intro first one last two side
    rw [arc.exponential_split box shape control one two, mul_comm, mul_assoc]
    have smallRatio := (div_le_iff₀ (bounds.pos two)).mpr
      (show driftAt slow fold delta bias path first ≤ 3 * driftAt slow fold delta bias path last by
        linarith [(bounds.limits first one).2, (bounds.limits last two).1])
    exact mul_le_mul smallRatio (bounds.decay one two side) (kernel_pos _ _ _).le (by norm_num)
  · intro point mem
    rw [same point mem]
    exact ⟨mul_pos (div_pos pos (bounds.pos mem)) (kernel_pos _ _ _), bounds.pulse_decay mem⟩
  · have eq := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := cap) (μ := volume)
      (f := fun point => sensitivity fast slow fold delta bias cap base (-point))
      (g := pulse (responseRate fast slow fold delta bias path) (driftAt slow fold delta bias path) base)
      (by rw [uIcc_of_le order]; exact fun _ mem => same _ mem)
    rw [intervalIntegral.integral_comp_neg, neg_zero] at eq
    rw [eq]
    exact ⟨bounds.mass_lower big, bounds.mass_upper pos⟩
  · have eq := same 0 (left_mem_Icc.mpr order)
    rw [neg_zero] at eq
    rw [eq]
    exact bounds.terminal big

theorem Entrance.variation (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ small > 0, ∃ large > 0, ∀ᶠ idx in along, VariationBounds fast slow fold (deltas idx) (biases idx)
      (caps idx) (bases idx) small large (paths idx) := by
  obtain ⟨low, first, high, last, bounds⟩ := entrance.pulse_bounds shape control
  refine ⟨low, first, high, last, ?_⟩
  filter_upwards [bounds, entrance.solutions, entrance.boxes, entrance.escape.recedes.eventually_ge_atTop 1,
    entrance.escape.room] with idx estimate arc box big room
  exact arc.estimates box shape control big (by linarith) estimate

theorem uniform_variation (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∃ small > 0, ∃ large > 0, ∀ eta ∈ Ioc 0 margin, ∀ delta bias : ℝ,
      0 < delta → delta ^ 2 ≤ eta → |bias| ≤ 1/4 → ∀ base ∈ Icc 1 (eta / delta ^ 2 / 4),
      VariationBounds fast slow fold delta bias (eta / delta ^ 2) base small large
        (shot fast slow fold delta (eta / delta ^ 2) (base, bias)) := by
  obtain ⟨width, pos, boxes⟩ := fold_boxes_scaled shape control units
  have neg := shape.negative
  obtain ⟨low, first, high, last, bounds⟩ := bend_bounds shape
    (show -fold / 2 ∈ Ioo 0 (-fold) from ⟨by linarith, by linarith⟩)
  refine ⟨min width (fold ^ 2 / 100), lt_min pos (div_pos (sq_pos_of_ne_zero neg.ne) (by norm_num)),
    low / 32, by positivity, 6 * high, by positivity, ?_⟩
  intro sectionSize range widthAt parameter positive short tiny label valid
  have box := boxes sectionSize ⟨range.1, range.2.trans (min_le_left ..)⟩ widthAt parameter positive short tiny
  have mem : label ∈ Ioo 0 (sectionSize / widthAt ^ 2) := ⟨by linarith [valid.1], by linarith [valid.1, valid.2]⟩
  have arc := shot_spec shape control box (Ioo_subset_Icc_self mem)
  refine arc.estimates box shape control valid.1 mem.2 ⟨arc.response_profile box shape control first last bounds ?_,
    arc.drift_continuous control, fun _ here => arc.drift_bounds box here⟩
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow, sq_abs, wall_sq box.nonneg]
  have depth := mul_div_cancel₀ sectionSize (pow_ne_zero 2 positive.ne')
  linarith only [short, depth, range.1, range.2.trans (min_le_right ..)]

end LongestPeriod.Passage

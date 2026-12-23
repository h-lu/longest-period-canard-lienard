module

public import Canard.FoldBox
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure Wing (fast slow : ℝ → ℝ) (fold delta bias cap base side duration : ℝ) (path : ℝ → ℝ) : Prop where
  sideBound : |side| ≤ 1
  nonneg : 0 ≤ duration
  inside : ∀ time ∈ Icc 0 duration, base + side * time ∈ Icc 0 cap
  initial : path 0 = 0
  equation : ∀ time ∈ Icc 0 duration, HasDerivAt path
    (wingRate fast slow fold delta bias (base + side * time) (path time)) time
  bounds : ∀ time ∈ Icc 0 duration, path time ∈ Icc 0 (wall (base + side * time))

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base side duration time : ℝ}

theorem wing_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (sideBound : |side| ≤ 1) (ordered : 0 ≤ duration)
    (inside : ∀ time ∈ Icc 0 duration, base + side * time ∈ Icc 0 cap) :
    ∃ path, Wing fast slow fold delta bias cap base side duration path := by
  let upperWall := fun time => wall (base + side * time)
  let rate := fun time => 3 * (side / (2 * √(1 + (base + side * time))))
  have diff (time : ℝ) (member : time ∈ Icc 0 duration) : HasDerivAt upperWall (rate time) time := by
    have positive : 0 < 1 + (base + side * time) := by linarith [(inside time member).1]
    have step : HasDerivAt (fun point => 1 + (base + side * point)) side time :=
      ((((hasDerivAt_id' time).const_mul side).const_add base).const_add 1).congr_deriv (mul_one _)
    exact (HasDerivAt.sqrt step positive.ne').const_mul 3
  have barrier (time : ℝ) (member : time ∈ Icc 0 duration) :
      wingRate fast slow fold delta bias (base + side * time) (upperWall time) ≤ rate time := by
    apply (box.at_wall (inside time member)).trans
    have root := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (inside time member).1 (a := 1))
    have bound : -1/2 ≤ side / (2 * √(1 + (base + side * time))) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(abs_le.mp sideBound).1]
    unfold rate
    linarith
  have stays : MapsTo upperWall (Icc 0 duration) (Icc 0 (wall cap)) :=
    fun time member => ⟨wall_nonneg _, wall_mono (inside time member).2⟩
  have bottom : MapsTo (fun _ => (0 : ℝ)) (Icc 0 duration) (Icc 0 (wall cap)) :=
    fun _ _ => ⟨le_rfl, wall_nonneg _⟩
  obtain ⟨solution, initial, equation, bounds⟩ := (box.regular shape control base side).trapped_solution
    (initial := 0) ordered (wall_nonneg _) (fun point _ => hasDerivAt_const point (0 : ℝ)) diff
    ⟨le_rfl, wall_nonneg _⟩ bottom stays (fun point member => box.at_zero (inside point member).1) barrier
  exact ⟨solution, sideBound, ordered, inside, initial, equation, bounds⟩

theorem Wing.in_box (wing : Wing fast slow fold delta bias cap base side duration path) :
    MapsTo path (Icc 0 duration) (Icc 0 (wall cap)) :=
  fun point member => ⟨(wing.bounds point member).1,
    (wing.bounds point member).2.trans (wall_mono (wing.inside point member).2)⟩

theorem Wing.positive (wing : Wing fast slow fold delta bias cap base side duration path)
    (box : FoldBox fast slow fold delta bias cap) (member : time ∈ Icc 0 duration)
    (later : 0 < time) (above : 0 < base + side * time) : 0 < path time := by
  by_contra! nonpos
  have zero := le_antisymm nonpos (wing.bounds time member).1
  have rate : 0 < wingRate fast slow fold delta bias (base + side * time) (path time) := by
    simp only [zero, wingRate, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
    exact div_pos above (box.speed_pos (by rw [abs_zero]; exact wall_nonneg _))
  have slopes := (wing.equation time member).tendsto_slope.eventually (lt_mem_nhds rate)
  obtain ⟨point, positive, before, after⟩ := ((slopes.filter_mono (nhdsLT_le_nhdsNE time)).and
    (eventually_mem_nhdsWithin.and ((eventually_gt_nhds later).filter_mono nhdsWithin_le_nhds))).exists
  rw [slope_def_field, zero, sub_zero, lt_div_iff_of_neg (sub_neg.mpr before), zero_mul] at positive
  exact (not_lt.mpr (wing.bounds point ⟨after.le, le_trans (le_of_lt before) member.2⟩).1) positive

def gap (depth : ℝ) := 1 / (2 * √depth)

theorem gap_bounds {depth : ℝ} (large : 2 ≤ depth) : 0 < gap depth ∧ gap depth ≤ depth / 2 := by
  have root := Real.one_le_sqrt.mpr (show 1 ≤ depth by linarith)
  have positive : 0 < √depth := by linarith
  refine ⟨by unfold gap; positivity, ?_⟩
  rw [gap, div_le_iff₀ (by positivity)]
  nlinarith

theorem Wing.lower_bound (wing : Wing fast slow fold delta bias cap base side duration path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (member : time ∈ Icc 0 duration)
    (large : 2 ≤ base + side * time) (away : gap (base + side * time) ≤ time) :
    √(base + side * time) / 16 ≤ path time := by
  let depth := base + side * time
  let earlier := time - gap depth
  have depthPos : 0 < depth := by unfold depth; linarith
  have rootPos := Real.sqrt_pos_of_pos depthPos
  have rootSq := Real.sq_sqrt depthPos.le
  obtain ⟨gapPos, gapSmall⟩ := gap_bounds large
  have order : earlier ≤ time := sub_le_self _ gapPos.le
  have sub : Icc earlier time ⊆ Icc 0 duration := Icc_subset_Icc (sub_nonneg.mpr away) member.2
  let ramp := fun point => depth / 8 * (point - earlier)
  have last : ramp time = √depth / 16 := by
    simp only [ramp, earlier, sub_sub_cancel, gap]
    field_simp
    linarith
  have rampBounds (point : ℝ) (recent : point ∈ Icc earlier time) :
      ramp point ∈ Icc 0 (√depth / 16) := by
    rw [← last]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr recent.1),
      mul_le_mul_of_nonneg_left (sub_le_sub_right recent.2 _) (by positivity)⟩
  have rampIn : MapsTo ramp (Icc earlier time) (Icc 0 (wall cap)) := by
    intro point recent
    have rootLe := Real.sqrt_le_sqrt (show depth ≤ 1 + cap by
      unfold depth; linarith [(wing.inside time member).2])
    obtain ⟨lo, hi⟩ := rampBounds point recent
    exact ⟨lo, by unfold wall; linarith⟩
  have smallRate (point : ℝ) (recent : point ∈ Icc earlier time) :
      depth / 8 ≤ wingRate fast slow fold delta bias (base + side * point) (ramp point) := by
    have near : time - point ≤ gap depth := sub_le_comm.mp recent.1
    have half : depth / 2 ≤ base + side * point := by
      have product := mul_le_mul_of_nonneg_right (abs_le.mp wing.sideBound).2 (sub_nonneg.mpr recent.2)
      unfold depth at *
      linarith
    obtain ⟨lo, hi⟩ := rampBounds point recent
    have valid : |ramp point| ≤ wall cap := by rw [abs_of_nonneg lo]; exact (rampIn recent).2
    have sq : ramp point ^ 2 ≤ depth / 256 := by
      have le := pow_le_pow_left₀ lo hi 2
      rw [div_pow, rootSq] at le
      norm_num at le
      exact le
    rw [wingRate, le_div_iff₀ (box.speed_pos valid)]
    linarith [mul_le_mul_of_nonneg_left (box.curve _ valid).2 (sq_nonneg (ramp point)),
      mul_le_mul_of_nonneg_left (box.drift _ valid).2 depthPos.le]
  have rampDeriv (point : ℝ) (_ : point ∈ Icc earlier time) : HasDerivAt ramp (depth / 8) point := by
    exact (((hasDerivAt_id' point).sub_const earlier).const_mul (depth / 8)).congr_deriv (mul_one _)
  have initial : ramp earlier ≤ path earlier := by
    simpa [ramp] using (wing.bounds earlier (sub (left_mem_Icc.mpr order))).1
  rw [show √(base + side * time) / 16 = ramp time from last.symm]
  exact (box.regular shape control base side).compare order rampDeriv
    (fun point recent => wing.equation point (sub recent)) initial rampIn
    (wing.in_box.mono_left sub) smallRate (fun _ _ => le_rfl) time (right_mem_Icc.mpr order)

end LongestPeriod.Passage

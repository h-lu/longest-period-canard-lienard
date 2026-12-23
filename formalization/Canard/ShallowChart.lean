module

public import Canard.OutletSegment

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper start cut size radius price boundary limit : ℝ}
  {sample : Sample}

theorem Valid.controlled (valid : Valid fast slow lower upper sample) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (bounds : Outlet.Bounds fast slow fold height radius price)
    (stroke : FoldStroke sample start (fold + cut)) (no : ¬ Passage.Deep fold height boundary sample.eps sample.trace)
    (wide : 4 ≤ size) (large : 2 * boundary < size ^ 2) (thin : size * sample.delta ≤ cut)
    (small : (size * sample.delta) ^ 2 ≤ height - start) (high : fast (fold + cut) < start)
    (low : sample.leave (fold + cut) ≤ height + (size * sample.delta) ^ 2)
    (left : fold - size * sample.delta ≤ sample.minimum) (narrow : cut ≤ radius) (close : |sample.bias| ≤ radius) :
    Outlet.Controlled fast slow fold height start cut size sample.delta sample.bias
      (sample.leave (fold + cut)) radius price sample.leftGraph := by
  have pos := valid.delta_pos
  have enough : 0 < cut := (mul_pos (by linarith : 0 < size) pos).trans_le thin
  have gap := bounds.fall (fold + cut) (by simpa [abs_of_pos enough] using narrow)
  have order := stroke.early.trans (valid.cut_levels stroke).1
  refine ⟨⟨pos, wide, thin, small, by linarith, order, low, valid.cut_last stroke, ?_, ?_, ?_⟩, bounds, narrow, close⟩
  · intro point mem
    refine ⟨left.trans (valid.turns.positions _).1, ?_⟩
    rcases mem.2.lt_or_eq with early | rfl
    · exact (valid.stroke_below stroke ⟨mem.1, early⟩).le
    exact (valid.cut_last stroke).le
  · intro point mem early
    by_contra! below
    obtain ⟨inside, eq⟩ := valid.left_reading (Ioo_subset_Icc_self (valid.stroke_inside stroke mem))
    have late := valid.shallow_height shape control no inside below
    rw [eq] at late
    linarith only [early, late, mul_lt_mul_of_pos_right large (pow_pos pos 2)]
  intro point mem
  rw [valid.delta_cube]
  exact valid.left_derivative control (valid.stroke_inside stroke mem)

def span (height start : ℝ) := (height - start) / 2

structure Measured (fast slow : ℝ → ℝ) (fold height start cut size price : ℝ) (sample : Sample)
    (arc : Outlet.Map) : Prop where
  stroke : FoldStroke sample start (fold + cut)
  chart : Outlet.Chart fast slow start (fold + cut) sample.delta sample.bias (sample.leave (fold + cut))
    sample.leftGraph arc
  budget : Outlet.Budget slow fold size price start cut (span height start) sample.delta sample.bias
    (sample.leave (fold + cut)) arc
  rising : 1/4 ≤ fderiv ℝ (Outlet.elapsed arc start) (sample.leave (fold + cut), sample.bias) (1, 0)

theorem measured_strokes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : 0 < boundary)
    (bounds : Outlet.Bounds fast slow fold height radius price) (inside : start ∈ Ioo 0 height)
    (port : fold + cut ∈ Ioo fold 0) (high : fast (fold + cut) < start) (narrow : cut ≤ radius)
    (wide : 4 ≤ size) (enough : 2 * boundary < size ^ 2) (big : 2 * √boundary ≤ size) (late : limit ≤ size ^ 2)
    (early : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      sample.leave (fold + cut) ≤ height + sample.delta ^ 2 * limit)
    (cheap : Outlet.expense size price * cut ≤ 1/4) :
    ∀ᶠ sample in shallow fast slow fold height lower upper boundary, ∃ arc,
      Measured fast slow fold height start cut size price sample arc := by
  have limits := shallow_cluster shape control boundary
  have tiny := limits.delta.mono_right nhdsWithin_le_nhds
  have shrink := tiny.const_mul size
  rw [mul_zero] at shrink
  have square := shrink.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at square
  have flat := (tiny.const_mul (4 * size)).mul_const (2 * cut ^ 2)
  rw [mul_zero, zero_mul] at flat
  have slowLimit := limits.bias_limit.abs
  rw [control.zero, abs_zero] at slowLimit
  have fits : start + 2 * span height start ≤ height := by unfold span; linarith
  have pos : 0 < span height start := half_pos (sub_pos.mpr inside.2)
  have near := limits.leave_limit port
  filter_upwards [limits.valid, limits.strokes inside port high, shallow_condition, early,
    shallow_minimum shape control units positive, shrink.eventually_le_const (by linarith [port.1] : 0 < cut),
    square.eventually_le_const pos, flat.eventually_le_const (Outlet.loss_pos pos),
    slowLimit.eventually_le_const bounds.wide, near.eventually_const_lt (by linarith : start + span height start < height)]
    with sample valid stroke no leave minBound thin depth short close after
  have low : sample.leave (fold + cut) ≤ height + (size * sample.delta) ^ 2 := by
    linarith only [leave, mul_le_mul_of_nonneg_left late (sq_nonneg sample.delta)]
  have left : fold - size * sample.delta ≤ sample.minimum := by
    linarith only [minBound, mul_le_mul_of_nonneg_right big valid.delta_pos.le]
  have ready := valid.controlled shape control bounds stroke no wide enough thin (by linarith) high low left narrow close
  obtain ⟨arc, chart⟩ := ready.stroke.chart shape control valid.delta_pos
  have later := high.trans ready.order
  refine ⟨arc, stroke, chart, ready.budget shape control chart pos fits after.le depth short later, ?_⟩
  rw [← chart.cost]
  exact ready.cost_positive shape control (chart.motion 1 0) later cheap

theorem shallow_chart (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : 0 < boundary) :
    ∃ size price : ℝ, ∀ᶠ cut : ℝ in 𝓝[>] 0, fold + cut ∈ Ioo fold 0 ∧
      ∀ start ∈ Ioo 0 height, fast (fold + cut) < start →
        ∀ᶠ sample in shallow fast slow fold height lower upper boundary, ∃ arc,
          Measured fast slow fold height start cut size price sample arc := by
  obtain ⟨radius, price, bounds⟩ := Outlet.bounds_exist shape control units
  obtain ⟨limitCut, fits, limit, good, early⟩ := shallow_exit shape control units positive
  let size := 4 + 2 * √boundary + √limit
  have wide : 4 ≤ size := by unfold size; linarith [Real.sqrt_nonneg boundary, Real.sqrt_nonneg limit]
  have big : 2 * √boundary ≤ size := by unfold size; linarith [Real.sqrt_nonneg limit]
  have enough : 2 * boundary < size ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) big 2, Real.sq_sqrt positive.le]
  have late : limit ≤ size ^ 2 := Real.sqrt_le_iff.mp
    (show √limit ≤ size by unfold size; linarith [Real.sqrt_nonneg boundary]) |>.2
  have cost := Outlet.expense_pos wide bounds.positive
  refine ⟨size, price, ?_⟩
  have tiny : Tendsto (fun cut : ℝ => cut) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, tiny.eventually_le_const fits.1, tiny.eventually_le_const bounds.wide,
    tiny.eventually_le_const (div_pos (by norm_num : (0 : ℝ) < 1/4) cost)] with cut pos small narrow cheap
  have cutPos : 0 < cut := pos
  have left : cut ≤ limitCut := small
  have port : fold + cut ∈ Ioo fold 0 := ⟨by linarith, by linarith [fits.2]⟩
  exact ⟨port, fun _ inside high => measured_strokes shape control units positive bounds inside port high narrow wide
    enough big late (early cut ⟨cutPos, left⟩) ((le_div_iff₀' cost).mp cheap)⟩

end LongestPeriod.Competitor

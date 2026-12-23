module

public import Canard.StrokeVariation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

def Sample.pin (sample : Sample) (height boundary : ℝ) := height - (boundary + 1) * sample.delta ^ 2

def refPrice (fast slow : ℝ → ℝ) (fold level : ℝ) := density slow 0 (middle fast fold level)

structure Priced (fast slow : ℝ → ℝ) (fold height lower upper boundary start cut radius size : ℝ)
    (sample : Sample) : Prop where
  shape : H1 fast fold height
  control : H2 slow fold lower upper
  units : Normalized fast slow fold
  prices : LocalPrices fast slow fold height radius size
  valid : Valid fast slow lower upper sample
  stroke : FoldStroke sample start (fold + cut)
  inside : start ∈ Ioo 0 height
  port : fold + cut ∈ Ioo fold 0
  high : fast (fold + cut) < start
  width : cut ≤ radius
  positive : 0 < boundary
  no : ¬ Deep fold height boundary sample.eps sample.trace
  small : |sample.bias| ≤ cut
  left : fold - cut ≤ sample.minimum
  fits : start ≤ sample.pin height boundary

namespace Priced
variable {fast slow : ℝ → ℝ} {fold height lower upper boundary start cut radius size level : ℝ} {sample : Sample}
  (data : Priced fast slow fold height lower upper boundary start cut radius size sample)
include data

theorem cut_pos : 0 < cut := by linarith [data.port.1]

theorem ordered : sample.pin height boundary ≤ height :=
  sub_le_self _ (mul_nonneg (by linarith [data.positive]) (sq_nonneg _))

theorem actual (mem : level ∈ Icc start (sample.leave (fold + cut))) : |sample.leftGraph level - fold| ≤ cut := by
  have lower : fold - cut ≤ sample.leftGraph level := data.left.trans (data.valid.turns.positions _).1
  have upper : sample.leftGraph level ≤ fold + cut := by
    rcases mem.2.lt_or_eq with before | rfl
    · exact (data.valid.stroke_below data.stroke ⟨mem.1, before⟩).le
    exact (data.valid.cut_last data.stroke).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem root (mem : level ∈ Icc start height) :
    middle fast fold level ∈ Icc fold (fold + cut) ∧ fast (middle fast fold level) = level := by
  obtain ⟨inside, eq⟩ := data.shape.middle_spec ⟨data.inside.1.le.trans mem.1, mem.2⟩
  have lt := (data.high.trans_le mem.1).trans_eq eq.symm
  exact ⟨⟨inside.1, ((data.shape.mid_anti.lt_iff_gt (Ioo_subset_Icc_self data.port) inside).mp lt).le⟩, eq⟩

theorem root_close (mem : level ∈ Icc start height) : |middle fast fold level - fold| ≤ cut := by
  have inside := (data.root mem).1
  rw [abs_of_nonneg (sub_nonneg.mpr inside.1)]
  linarith [inside.2]

theorem first_estimate (mem : level ∈ Icc start (sample.leave (fold + cut)))
    (early : level ≤ sample.pin height boundary) :
    density slow sample.bias (sample.leftGraph level) ≤ refPrice fast slow fold level + size * |sample.bias| +
      (8 * size * sample.delta ^ 2) * |sample.motion fast slow level| := by
  have pos := data.valid.delta_pos
  have square := pow_pos pos 2
  have reading := data.valid.stroke_inside data.stroke mem
  have first : fold ≤ sample.leftGraph level := by
    by_contra! below
    obtain ⟨here, eq⟩ := data.valid.left_reading (Ioo_subset_Icc_self reading)
    have later := data.valid.shallow_height data.shape data.control data.no here below
    rw [eq] at later
    unfold Sample.pin at early
    linarith
  have arc := (data.actual mem).trans data.width
  have range : level ∈ Icc start height := ⟨mem.1, early.trans data.ordered⟩
  obtain ⟨other, hit⟩ := data.root range
  have upper : sample.leftGraph level ≤ fold + radius := by linarith [(abs_le.mp arc).2]
  have gap := data.prices.gap ⟨first, upper⟩ ⟨other.1, other.2.trans (by linarith [data.width])⟩
    (delta := sample.delta) (by rw [hit]; unfold Sample.pin at early; linarith [mul_pos data.positive square])
  rw [hit, abs_sub_comm (fast _)] at gap
  have drift := data.valid.left_speed data.control reading
  have safe := data.prices.drift _ (data.small.trans data.width) _ arc
  have eq : |level - fast (sample.leftGraph level)| =
      |sample.motion fast slow level| * (sample.eps * (sample.bias - slow (sample.leftGraph level))) := by
    rw [Sample.motion, approachRate, abs_div, abs_of_pos (mul_pos data.valid.turns.positive drift),
      div_mul_cancel₀ _ (mul_pos data.valid.turns.positive drift).ne']
  have estimate : |level - fast (sample.leftGraph level)| ≤ |sample.motion fast slow level| * (sample.delta ^ 3 * 2) := by
    rw [eq, data.valid.delta_cube]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left safe data.valid.turns.positive.le) (abs_nonneg _)
  have close : |sample.leftGraph level - middle fast fold level| ≤ 8 * sample.delta ^ 2 * |sample.motion fast slow level| := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [gap, estimate]
  have price := (abs_le.mp (data.prices.price _ (data.small.trans data.width) _ arc _
    ((data.root_close range).trans data.width))).2
  unfold refPrice
  linarith only [price, mul_le_mul_of_nonneg_left close data.prices.positive.le]

theorem last_estimate (mem : level ∈ Icc start (sample.leave (fold + cut))) :
    density slow sample.bias (sample.leftGraph level) ≤ 1 + 2 * size * cut := by
  have price := (abs_le.mp (data.prices.price _ (data.small.trans data.width) _ ((data.actual mem).trans data.width)
    fold (by simpa using data.prices.wide.le))).2
  rw [show density slow 0 fold = 1 by simp [density, data.units.2]] at price
  linarith only [price, mul_le_mul_of_nonneg_left (add_le_add data.small (data.actual mem)) data.prices.positive.le]

theorem reference_estimate (mem : level ∈ Icc start height) : 1 - size * cut ≤ refPrice fast slow fold level := by
  have price := (abs_le.mp (data.prices.price 0 (by simpa using data.prices.wide.le) _
    ((data.root_close mem).trans data.width) fold (by simpa using data.prices.wide.le))).1
  rw [show density slow 0 fold = 1 by simp [density, data.units.2], abs_zero, zero_add] at price
  unfold refPrice
  linarith only [price, mul_le_mul_of_nonneg_left (data.root_close mem) data.prices.positive.le]

end Priced
end LongestPeriod.Competitor

module

public import Canard.ShiftedFold

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace LongestPeriod.Passage

def rowBias (center plus minus : Plane) := Stencil.centered center.2 plus.2 minus.2

def rowPos (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (center plus minus : Plane) (time : ℝ) : Stencil ℝ :=
  let read := fun data => positionAt fast slow fold delta cap data time
  ⟨read center, read plus, read minus, read (fixedParam center plus), read (fixedParam center minus)⟩

def rowCharge (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (center plus minus : Plane) (time : ℝ) :=
  charge slow fold (rowBias center plus minus) (rowPos fast slow fold delta cap center plus minus time)

def rowRate (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (center : Plane) (time : ℝ) :=
  -(feedbackRate fast slow center.2 (positionAt fast slow fold delta cap center time) / delta)

def rowChargeBound (lip size delta cap radius step error : ℝ) :=
  2 * (lip * step / delta * radius) + (1 + size) * (size * error) / delta * cap

def rowPosBound (lip size delta cap radius step error : ℝ) :=
  size * (rowChargeBound lip size delta cap radius step error + size * error)

structure FoldPair (fast slow : ℝ → ℝ) (fold eta delta cap : ℝ) (center plus minus : Plane)
    (width radius step : ℝ) : Prop where
  first : FoldSide fast slow fold eta delta cap center plus radius step
  last : FoldSide fast slow fold eta delta cap center minus radius step
  short : radius ≤ width

variable {fast slow : ℝ → ℝ} {fold height lower upper eta delta cap radius step time width size : ℝ}
  {center plus minus : Plane} {lip : ℝ≥0}

namespace FoldPair
variable (pair : FoldPair fast slow fold eta delta cap center plus minus width radius step)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (gauge : PotentialGauge fast slow fold (driftRegion slow fold) width size)
  (bound : LipschitzOnWith lip fast (Icc (2 * fold) 0))
include pair shape control

theorem fit (mem : time ∈ Icc (-cap) 0) : GaugeFit (driftRegion slow fold) (rowBias center plus minus)
    (rowPos fast slow fold delta cap center plus minus time) width radius step := by
  obtain ⟨one, two, three⟩ := pair.first.close _ mem
  obtain ⟨left, right, last⟩ := pair.last.close _ mem
  have params := Stencil.centered_close ((Real.dist_eq _ _).trans_le pair.first.tiny)
    ((Real.dist_eq _ _).trans_le pair.last.tiny)
  exact ⟨pair.first.central.position_inside shape control pair.first.valid mem, params.mono pair.first.order le_rfl,
    ⟨one, left, two, right, three, last⟩, pair.short⟩

theorem derivative (mem : time ∈ Icc (-cap) 0) : HasDerivAt (rowCharge fast slow fold delta cap center plus minus)
    (-((rowPos fast slow fold delta cap center plus minus time).map fast).total / delta) time := by
  apply ((pair.first.centered_rate shape control mem).fun_add
    (pair.last.centered_rate shape control mem)).congr_deriv
  simp only [rowPos, Stencil.map, Stencil.total]
  ring

theorem direction : (∀ point ∈ Icc (-cap) (-center.1), 0 ≤ rowRate fast slow fold delta cap center point) ∧
    (∀ point ∈ Icc (-center.1) 0, rowRate fast slow fold delta cap center point ≤ 0) := by
  have strip := pair.first.central
  have valid := pair.first.valid
  have arc := shot_spec shape control strip.box (Ioo_subset_Icc_self valid)
  have start : -center.1 ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have good (point : ℝ) (here : point ∈ Icc (-cap) 0) :
      0 < center.2 - slow (positionAt fast slow fold delta cap center point) :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (strip.position_inside shape control valid here).2
  constructor
  · intro point here
    have interior := strip.middle_side arc here
    apply neg_nonneg.mpr
    refine div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_
      (good _ (Icc_subset_Icc_right start.2 here)).le) strip.pos.le
    rcases interior.1.eq_or_lt with same | left
    · exact ((shape.stationary _).mpr (Or.inl same.symm)).le
    rcases interior.2.eq_or_lt with same | right
    · exact ((shape.stationary _).mpr (Or.inr same)).le
    exact (shape.mid_sign ⟨left, right⟩).le
  · intro point here
    apply neg_nonpos.mpr
    refine div_nonneg (div_nonneg ?_ (good _ (Icc_subset_Icc_left start.1 here)).le) strip.pos.le
    have less : positionAt fast slow fold delta cap center point ≤ fold := strip.left_side arc here
    rcases less.eq_or_lt with same | left
    · exact ((shape.stationary _).mpr (Or.inl same)).ge
    exact (shape.left_sign left).le

include gauge bound

theorem charge_bound (mem : time ∈ Icc (-cap) 0) : |rowCharge fast slow fold delta cap center plus minus time| ≤
    rowChargeBound lip size delta cap radius step (mismatch (rowBias center plus minus) radius step) := by
  let actual := rowCharge fast slow fold delta cap center plus minus
  let rate := rowRate fast slow fold delta cap center
  let change := fun point => -((rowPos fast slow fold delta cap center plus minus point).map fast).total / delta
  let error := (1 + size) * (size * mismatch (rowBias center plus minus) radius step) / delta
  have valid := pair.first.valid
  have start : -center.1 ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have init : |actual (-center.1)| ≤ 2 * (lip * step / delta * radius) := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (pair.first.contact shape control bound)
      (pair.last.contact shape control bound))
  have small (point : ℝ) (here : point ∈ Icc (-cap) 0) : |change point - rate point * actual point| ≤ error := by
    have main := gauge.feedback_error (pair.fit shape control here)
    rw [show change point - rate point * actual point =
      -(((rowPos fast slow fold delta cap center plus minus point).map fast).total -
        feedbackRate fast slow center.2 (positionAt fast slow fold delta cap center point) * actual point) / delta by
          unfold change rate rowRate; ring, abs_div, abs_neg, abs_of_pos pair.first.central.pos]
    exact div_le_div_of_nonneg_right main pair.first.central.pos.le
  obtain ⟨early, late⟩ := pair.direction shape control
  have result := outward_error (path := actual) start (fun _ here => (pair.derivative shape control here).congr_deriv
    (add_sub_cancel _ _).symm) early late small mem
  rw [sub_neg_eq_add, zero_add] at result
  exact result.trans (add_le_add_left init _)

theorem position_bound (mem : time ∈ Icc (-cap) 0) :
    |(rowPos fast slow fold delta cap center plus minus time).total| ≤
      rowPosBound lip size delta cap radius step (mismatch (rowBias center plus minus) radius step) :=
  gauge.position_bound (pair.fit shape control mem) (pair.charge_bound shape control gauge bound mem)

end FoldPair
end LongestPeriod.Passage

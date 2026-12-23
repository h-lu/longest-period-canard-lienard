module

public import Canard.DepthGauge
public import Canard.BiasStrip

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth top eta size : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem chord_cost {func : ℝ → ℝ} (smooth : ContDiff ℝ ∞ func) {radius : ℝ} (pos : 0 ≤ radius) :
    ∃ cost ≥ 0, ∀ offset, |offset| ≤ radius → |func offset - func 0| ≤ cost * |offset| := by
  have zero : (0 : ℝ) ∈ Icc (-radius) radius := abs_le.mp (by rwa [abs_zero])
  have regular := (smooth_dslope smooth 0).continuous.abs
  obtain ⟨peak, _, high⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero⟩ regular.continuousOn
  refine ⟨_, abs_nonneg (dslope func 0 peak), ?_⟩
  intro offset within
  have eq := chord_mul func 0 offset
  rw [sub_zero] at eq
  rw [← eq, abs_mul, mul_comm |offset|]
  exact mul_le_mul_of_nonneg_right (high (abs_le.mp within)) (abs_nonneg _)

theorem fold_deviation (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ cost ≥ 0, ∀ offset, |offset| ≤ -fold →
      |1 - 2 * phi fast fold offset| ≤ cost * |offset| ∧
      |bend fast fold (fold + offset) - 1| ≤ cost * |offset| ∧
      |-slow (fold + offset) - 1| ≤ cost * |offset| := by
  have radius := neg_nonneg.mpr shape.negative.le
  have curve : ContDiff ℝ ∞ (fun arg => 1 - 2 * phi fast fold arg) := by have := shape.phi_smooth; fun_prop
  have slope : ContDiff ℝ ∞ (fun arg => bend fast fold (fold + arg)) := by
    have := smooth_dslope (contDiff_infty_iff_deriv.mp shape.smooth).2 fold
    unfold bend
    fun_prop
  have drift : ContDiff ℝ ∞ (fun arg => -slow (fold + arg)) := by have := control.smooth; fun_prop
  obtain ⟨first, _, one⟩ := chord_cost curve radius
  obtain ⟨second, _, two⟩ := chord_cost slope radius
  obtain ⟨third, _, three⟩ := chord_cost drift radius
  refine ⟨max 0 (max first (max second third)), le_max_left .., ?_⟩
  intro offset small
  have below := le_max_right (0 : ℝ) (max first (max second third))
  have left := one offset small
  have middle := two offset small
  have right := three offset small
  rw [shape.phi_zero units, show (1 : ℝ) - 2 * (1/2) = 0 by norm_num, sub_zero] at left
  rw [add_zero, show bend fast fold fold = 1 by rw [bend, dslope_same, units.1]] at middle
  rw [add_zero, units.2] at right
  exact ⟨left.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans below) (abs_nonneg _)),
    middle.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans ((le_max_right ..).trans below)) (abs_nonneg _)),
    right.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans ((le_max_right ..).trans below)) (abs_nonneg _))⟩

structure GaugeControl (fast slow : ℝ → ℝ) (fold eta delta bias cap base size : ℝ) (path : ℝ → ℝ) : Prop where
  strip : StripData fast slow fold eta delta bias cap
  arc : Crossing fast slow fold delta bias cap base path
  large : 1 ≤ size
  uniform : ∀ depth ∈ Icc 0 cap, ∀ top : ℝ, 1 ≤ top → depth ≤ top →
    |1 - 2 * phi fast fold (delta * trail path depth)| ≤ size * delta * √top ∧
    |bend fast fold (fold + delta * trail path depth) - 1| ≤ size * delta * √top ∧
    |driftAt slow fold delta bias path depth - 1| ≤ size * delta * √top

theorem Crossing.trail_size (arc : Crossing fast slow fold delta bias cap base path)
    (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top) : |trail path depth| ≤ 6 * √top :=
  (arc.above _ mem).trans ((wall_mono high).trans (wall_ratio big))

theorem Entrance.gauge_control (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (tiny : ∀ᶠ idx in along, |biases idx| ≤ deltas idx) :
    ∃ size : ℝ, ∀ᶠ idx in along,
      GaugeControl fast slow fold eta (deltas idx) (biases idx) (caps idx) (bases idx) size (paths idx) := by
  obtain ⟨cost, nonneg, all⟩ := fold_deviation shape control units
  refine ⟨6 * cost + 1, ?_⟩
  filter_upwards [entrance.strips, entrance.solutions, tiny] with idx strip arc small
  refine ⟨strip, arc, by linarith, ?_⟩
  intro point mem scale big wide
  let offset := deltas idx * trail (paths idx) point
  have pos := strip.pos
  have eq : |offset| = deltas idx * |trail (paths idx) point| := by rw [show offset = deltas idx * _ from rfl, abs_mul, abs_of_pos pos]
  have bound : |offset| ≤ -fold := eq.trans_le ((mul_le_mul_of_nonneg_left
    ((arc.above _ mem).trans (wall_mono mem.2)) pos.le).trans strip.narrow)
  obtain ⟨first, middle, last⟩ := all offset bound
  have short : cost * |offset| ≤ 6 * cost * deltas idx * √scale := by
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (arc.trail_size mem big wide) pos.le) nonneg).trans_eq
      (by ring)
  have thick : deltas idx ≤ deltas idx * √scale := le_mul_of_one_le_right pos.le (Real.one_le_sqrt.mpr big)
  have low : cost * |offset| ≤ (6 * cost + 1) * deltas idx * √scale := by linarith
  refine ⟨first.trans low, middle.trans low, ?_⟩
  rw [show driftAt slow fold (deltas idx) (biases idx) (paths idx) point - 1 =
    biases idx + (-slow (fold + offset) - 1) by change biases idx - slow (fold + offset) - 1 = _; ring]
  exact (abs_add_le _ _).trans (by linarith only [short, small, thick, last])

end LongestPeriod.Passage

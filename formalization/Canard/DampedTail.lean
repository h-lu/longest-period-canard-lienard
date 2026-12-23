module

public import Canard.StripCompare
public import Canard.PoleSection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {path rate damping roof slope : ℝ → ℝ} {start stop : ℝ}

theorem damped_above (order : start ≤ stop) (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time) time)
    (reg : ∀ time ∈ Icc start stop, HasDerivAt roof (slope time) time)
    (initial : path start ≤ roof start) (nonneg : ∀ time ∈ Icc start stop, 0 ≤ roof time)
    (good : ∀ time ∈ Icc start stop, 0 ≤ damping time)
    (below : ∀ time ∈ Icc start stop, rate time + damping time * path time < slope time) : path stop ≤ roof stop := by
  have main (time : ℝ) (mem : time ∈ Icc start stop) :
      HasDerivAt (fun arg => path arg - roof arg) (rate time - slope time) time :=
    (diff _ mem).fun_sub (reg _ mem)
  refine sub_nonpos.mp (outward_barrier (left_mem_Icc.mpr order) main (sub_nonpos.mpr initial) ?_ ?_ _
    (right_mem_Icc.mpr order))
  · intro time mem above
    rw [Icc_self, mem_singleton_iff] at mem
    exact False.elim ((sub_nonpos.mpr initial).not_gt (mem ▸ above))
  intro time mem above
  have pos := (nonneg time mem).trans (sub_pos.mp above).le
  exact sub_neg.mpr ((le_add_of_nonneg_right (mul_nonneg (good time mem) pos)).trans_lt (below _ mem))

theorem damped_bound (order : start ≤ stop) (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time) time)
    (reg : ∀ time ∈ Icc start stop, HasDerivAt roof (slope time) time)
    (initial : |path start| ≤ roof start) (nonneg : ∀ time ∈ Icc start stop, 0 ≤ roof time)
    (good : ∀ time ∈ Icc start stop, 0 ≤ damping time)
    (below : ∀ time ∈ Icc start stop, |rate time + damping time * path time| < slope time) : |path stop| ≤ roof stop := by
  have one := damped_above order diff reg (le_trans (le_abs_self _) initial) nonneg good
    (fun _ mem => (abs_lt.mp (below _ mem)).2)
  have two := damped_above (path := fun time => -path time) (rate := fun time => -rate time) order
    (fun _ mem => (diff _ mem).neg) reg (le_trans (neg_le_abs _) initial) nonneg good
    (fun time mem => by linarith only [(abs_lt.mp (below time mem)).1])
  exact abs_le.mpr ⟨neg_le.mp two, one⟩

variable {fast slow curve : ℝ → ℝ} {fold delta bias bound initial radius size charge limit : ℝ}

theorem Departure.tail_bound (arc : Departure fast slow fold delta bias bound initial stop curve)
    (box : ExitBox fast slow fold delta bias bound) (pos : 0 < delta) (edge : delta * bound = radius)
    (mem : start ∈ Icc 0 stop) (high : 0 ≤ curve start) (short : stop ≤ limit)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time) time)
    (small : |path start| ≤ size * delta) (good : ∀ time ∈ Icc start stop, 0 ≤ damping time)
    (valid : 0 ≤ charge) (cost : ∀ time ∈ Icc start stop,
      |rate time + damping time * path time| ≤ charge * delta * (1 + delta * curve time ^ 2)) :
    |path stop| ≤ (size + (charge + 1) * (limit + 4 * radius)) * delta := by
  let roof := fun time => size * delta + (charge + 1) * delta * (time + 4 * delta * curve time)
  let slopeAt := fun time => (charge + 1) * delta * (1 + 4 * delta *
    slope fast slow fold (inner delta bias) time (curve time))
  have sub := Icc_subset_Icc_left (b := stop) mem.1
  have reg (time : ℝ) (here : time ∈ Icc start stop) : HasDerivAt roof (slopeAt time) time :=
    (((hasDerivAt_id' time).fun_add ((arc.equation time (sub here)).const_mul (4 * delta))).const_mul
      ((charge + 1) * delta)).const_add _
  have greater (time : ℝ) (here : time ∈ Icc start stop) : size * delta ≤ roof time := by
    have := high.trans (arc.rising.monotoneOn mem (sub here) here.1)
    have := (sub here).1
    exact le_add_of_nonneg_right (by positivity)
  have below (time : ℝ) (here : time ∈ Icc start stop) :
      |rate time + damping time * path time| < slopeAt time := by
    have low := box.growth (sub here).1 (arc.bounded (sub here))
    have increase := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one charge) pos)
      (by positivity : 0 < 1 + delta * curve time ^ 2)
    apply ((cost time here).trans_lt increase).trans_le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left low pos.le, mul_nonneg pos.le (sub here).1]
  have positive := (abs_nonneg _).trans small
  have estimate := damped_bound mem.2 diff reg (small.trans (greater _ (left_mem_Icc.mpr mem.2)))
    (fun _ here => positive.trans (greater _ here)) good below
  unfold roof at estimate
  rw [arc.last, mul_assoc 4, edge] at estimate
  exact estimate.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left short _)
    (by positivity : 0 ≤ (charge + 1) * delta)) _).trans_eq (by ring))

end LongestPeriod.Passage

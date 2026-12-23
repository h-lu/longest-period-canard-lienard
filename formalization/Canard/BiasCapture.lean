module

public import Canard.BarrierFlow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Central

variable {fast slow : ℝ → ℝ} {fold height lower upper cap slope bound eps bias sign center duration peak west east : ℝ}
  {path : ℝ → Plane} {along : Filter Sample}

theorem Turns.cuts (turns : Turns fast slow eps bias center duration peak west east path)
    (inside : center ∈ Ioo (-cap) cap) (first : abscissa path west < -cap) (last : cap < abscissa path east) :
    (∃ time ∈ Ioo 0 west, abscissa path time = -cap) ∧ (∃ time ∈ Ioo east duration, abscissa path time = cap) := by
  have cont : Continuous (abscissa path) := turns.sol.continuous.fst
  have left := inside.1.trans_eq turns.base.symm
  have right := turns.finish.trans_lt inside.2
  constructor
  · obtain ⟨time, here, eq⟩ := intermediate_value_Icc' turns.outward.inside.1.le cont.continuousOn ⟨first.le, left.le⟩
    exact ⟨time, ⟨here.1.lt_of_ne (fun same => left.ne' ((congrArg _ same).trans eq)),
      here.2.lt_of_ne (fun same => first.ne ((congrArg _ same.symm).trans eq))⟩, eq⟩
  obtain ⟨time, here, eq⟩ := intermediate_value_Icc' turns.inward.inside.2.le cont.continuousOn ⟨right.le, last.le⟩
  exact ⟨time, ⟨here.1.lt_of_ne (fun same => last.ne' ((congrArg _ same).trans eq)),
    here.2.lt_of_ne (fun same => right.ne ((congrArg _ same.symm).trans eq))⟩, eq⟩

theorem Barrier.capture (barrier : Barrier fast slow cap slope bound) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (left : fold < -cap)
    (turns : Turns fast slow eps bias center duration peak west east path)
    (inside : center ∈ Ioo (-cap) cap) (first : abscissa path west < -cap) (last : cap < abscissa path east)
    (close : ∀ time ∈ Ico 0 west ∪ Ioc east duration, ∀ pos, |pos| = cap → abscissa path time = pos →
      |fast pos - altitude path time - eps * principal fast slow pos| < cap ^ 3) : |bias| < ceiling slope bound * eps := by
  obtain ⟨⟨early, near, beginAt⟩, ⟨late, far, endAt⟩⟩ := turns.cuts inside first last
  by_contra! high
  obtain ⟨sign, unit, eq⟩ := choose_sign bias
  rw [← eq] at high
  have endpoints (time : ℝ) (mem : time ∈ Ico 0 west ∪ Ioc east duration) (pos : ℝ)
      (edge : |pos| = cap) (hit : abscissa path time = pos) :
      |barrierValue fast slow eps sign (path time) + pos ^ 3| < cap ^ 3 := by
    unfold barrierValue
    rw [show (path time).1 = pos from hit, sub_add_cancel, abs_mul, unit, one_mul]
    exact close _ mem _ edge hit
  have begin := endpoints early (Or.inl (Ioo_subset_Ico_self near)) _
    ((abs_neg cap).trans (abs_of_pos barrier.width)) beginAt
  have finish := endpoints late (Or.inr (Ioo_subset_Ioc_self far)) _ (abs_of_pos barrier.width) endAt
  have through {start stop : ℝ} (order : start ≤ stop) :=
    barrier.propagate shape control left turns.positive turns.sol unit high order
  have atZero : barrierValue fast slow eps sign (path 0) < 0 := by
    rw [← turns.closed]
    refine through far.2.le ?_ (by linarith only [(abs_lt.mp finish).2])
    intro time mem
    have here := Icc_subset_Icc_left far.1.le mem
    exact ⟨inside.1.le.trans (turns.finish.symm.trans_le (turns.returning.antitoneOn here
      (right_mem_Icc.mpr turns.inward.inside.2.le) mem.2)),
      (turns.returning.antitoneOn (Ioo_subset_Icc_self far) here mem.1).trans_eq endAt⟩
  have atLeft : barrierValue fast slow eps sign (path early) < 0 := by
    refine through near.1.le ?_ atZero
    intro time mem
    have here := Icc_subset_Icc_right near.2.le mem
    exact ⟨beginAt.symm.trans_le (turns.departing.antitoneOn here (Ioo_subset_Icc_self near) mem.2),
      (turns.departing.antitoneOn (left_mem_Icc.mpr turns.outward.inside.1.le) here mem.1).trans
        (turns.base.trans_le inside.2.le)⟩
  linarith only [atLeft, (abs_lt.mp begin).1]

def Captures (fast slow : ℝ → ℝ) (fold height lower upper scale : ℝ) :=
  ∀ {along : Filter Sample}, Cluster along fast slow fold height lower upper 0 fold (right fast height) height →
    ∀ᶠ sample in along, |sample.bias| < scale * sample.eps

theorem captures (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ scale > 0, Captures fast slow fold height lower upper scale := by
  obtain ⟨cap, slope, bound, barrier, left, right⟩ := barrier_exists shape control
  refine ⟨ceiling slope bound, ceiling_pos barrier.positive barrier.large, ?_⟩
  intro along limits
  obtain ⟨error, tiny, goods⟩ := limits.bottom_sheet
  have small := limits.small.mono_right nhdsWithin_le_nhds
  have close (pos : ℝ) : ∀ᶠ sample in along, error sample + |sample.eps * principal fast slow pos| < cap ^ 3 := by
    have tends := tiny.add (small.mul_const (principal fast slow pos)).abs
    rw [zero_mul, abs_zero, add_zero] at tends
    exact tends.eventually_lt_const (pow_pos barrier.width _)
  filter_upwards [limits.valid, limits.first.eventually_lt_const left, limits.last.eventually_const_lt right,
    limits.root (Ioo_mem_nhds (neg_lt_zero.mpr barrier.width) barrier.width), goods, close cap, close (-cap)]
    with sample valid first last inside ready plus minus
  refine barrier.capture shape control left valid.turns inside first last ?_
  intro time here pos edge hit
  have price : error sample + |sample.eps * principal fast slow pos| < cap ^ 3 := by
    rcases (abs_eq barrier.width.le).mp edge with rfl | rfl
    · exact plus
    exact minus
  have diff := ready.1 time here
  rw [hit, abs_sub_comm] at diff
  exact (abs_sub _ _).trans_lt ((add_le_add_left diff _).trans_lt price)

end LongestPeriod.Competitor

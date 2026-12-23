module

public import Canard.Station

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

variable {curve speed path other : ℝ → ℝ}
  {cut root level eps bias target entry initial stop newEntry newInitial finish scale edge : ℝ}

def Station.factor (station : Station curve speed cut root level) :=
  ((station.large + (1 + |curve station.hi - curve station.lo| / station.small) /
    decay station.small station.large) / station.small / moves station.small station.large + 1)

def Station.Responsive (station : Station curve speed cut root level) (scale eps : ℝ) :=
  scale * eps ≤ station.small ∧ Descends curve speed station.lo station.hi station.small station.large station.delay eps

variable (station : Station curve speed cut root level)

theorem Station.factor_pos : 0 < station.factor := by
  have first := station.box.positive
  have last := station.box.large_pos
  have rate := station.box.decay_pos
  have step := station.box.moves_pos
  unfold factor
  positivity

theorem Station.responsive (scale : ℝ) : ∀ᶠ eps : ℝ in 𝓝[>] 0, station.Responsive scale eps := by
  have toward : Tendsto (fun eps : ℝ => scale * eps) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul scale
  exact (toward.eventually_le_const station.box.positive).and (station.box.negative_velocity station.window.long)

theorem Station.datum_bound (ready : station.Responsive scale eps) (pos : 0 < eps)
    (first : station.Run eps bias entry initial path stop) (last : station.Run eps target newEntry newInitial other finish)
    (tiny : |bias| ≤ scale * eps) (near : |target| ≤ scale * eps) (param : |bias - target| ≤ edge)
    (height : |entry - newEntry| ≤ edge) (start : |initial - newInitial| ≤ edge) :
    |datum curve eps entry cut stop - datum curve eps newEntry cut finish| ≤ station.factor * edge / eps := by
  apply (first.datum_stability last station.box station.window.long pos ready.2 (tiny.trans ready.1)
    (near.trans ready.1)).trans
  have step := station.box.moves_pos
  have rate := station.box.decay_pos
  have small := station.box.positive
  have large := station.box.large_pos
  have short := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (div_pos rate pos).le station.window.long.le))
  have change := mul_le_mul_of_nonneg_left (le_abs_self (curve station.hi - curve station.lo))
    (show 0 ≤ |bias - target| / station.small by positivity)
  have shift : |bias - target| * ((curve station.hi - curve station.lo) / station.small) ≤
      edge * (|curve station.hi - curve station.lo| / station.small) := by
    simp only [div_mul_eq_mul_div, mul_div_assoc] at change
    exact change.trans (mul_le_mul_of_nonneg_right param (by positivity))
  have time := (mul_le_of_le_one_right (mul_nonneg large.le (abs_nonneg (initial - newInitial))) short).trans
    (mul_le_mul_of_nonneg_left start large.le)
  unfold response factor
  refine div_le_div_of_nonneg_right (le_trans (add_le_add (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add time (div_le_div_of_nonneg_right (add_le_add height shift) rate.le)) small.le) step.le) height) ?_) pos.le
  exact le_of_eq (by ring)

end LongestPeriod.Branch

module

public import Canard.StripTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height size low high eps bias center duration peak west east start stop time level : ℝ}
  {path : ℝ → Plane}

theorem Cage.backward_rise (cage : Cage fast slow eps bias center size low high path)
    (sol : Solves (field fast slow eps bias) path) (order : start ≤ stop)
    (falls : ∀ time ∈ Ioo start stop, velocity fast path time ≤ -√eps) :
    altitude path stop - altitude path start ≤ √eps * high * (2 * size) := by
  have horizontal : Differentiable ℝ (abscissa path) := fun time => (sol.horizontal time).differentiableAt
  have vertical : Differentiable ℝ (altitude path) := fun time => (sol.vertical time).differentiableAt
  have rate : ∀ time ∈ Ioo start stop, √eps ≤ deriv (-(abscissa path)) time := by
    intro time mem
    rw [deriv.neg]
    exact le_neg.mp ((sol.horizontal time).deriv.trans_le (falls time mem))
  exact running_bound cage.small.1 cage.high_pos order horizontal.neg vertical rate
    (fun time _ => (abs_le.mp (cage.vertical_rate sol time)).2)
    (show (-(abscissa path)) stop - (-(abscissa path)) start ≤ 2 * size by
      simpa only [Pi.neg_apply, neg_sub_neg] using cage.interval_width stop start)

theorem fast_min (shape : H1 fast fold height) {first last : ℝ} (before : last ≤ 0) (inside : level ∈ Icc first last) :
    min (fast first) (fast last) ≤ fast level := by
  rcases le_total level fold with early | late
  · exact min_le_of_left_le (shape.left_mono.monotoneOn (inside.1.trans early) early inside.1)
  exact min_le_of_right_le (shape.mid_anti.antitoneOn ⟨late, inside.2.trans before⟩ ⟨late.trans inside.2, before⟩ inside.2)

namespace Turns

variable (turns : Turns fast slow eps bias center duration peak west east path)
  (cage : Cage fast slow eps bias center size low high path) (shape : H1 fast fold height)
include turns cage shape

theorem head_floor (mem : time ∈ Icc 0 west) (nonpos : abscissa path time ≤ 0) :
    min (fast (abscissa path west)) (fast (abscissa path time)) ≤ altitude path time + overshoot size high eps := by
  let floorVal := min (fast (abscissa path west)) (fast (abscissa path time))
  have heightBound : floorVal ≤ altitude path west := (min_le_left _ _).trans_eq turns.west_level.symm
  change floorVal ≤ altitude path time + (√eps + √eps * high * (2 * size))
  rcases le_or_gt (floorVal - √eps) (altitude path time) with enough | need
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc mem.2 cont.continuousOn
    ⟨need.le, (sub_le_self _ (Real.sqrt_nonneg eps)).trans heightBound⟩
  have rise := cage.backward_rise turns.sol mid.1 (by
    intro moment inside
    have earlier : moment ∈ Icc 0 west := ⟨mem.1.trans inside.1.le, inside.2.le.trans mid.2⟩
    have here := Icc_subset_Icc_right turns.outward.inside.2.le earlier
    have le := turns.rises.monotoneOn here ⟨mem.1.trans mid.1, mid.2.trans turns.outward.inside.2.le⟩ inside.2.le
    have bound : floorVal ≤ fast (abscissa path moment) := fast_min shape nonpos
      ⟨(turns.positions moment).1, turns.departing.antitoneOn mem earlier inside.1.le⟩
    change altitude path moment - fast (abscissa path moment) ≤ -√eps
    linarith)
  linarith

theorem tail_floor (mem : time ∈ Icc east duration) (nonneg : 0 ≤ abscissa path time) :
    fast (abscissa path time) ≤ altitude path time + overshoot size high eps := by
  have heightBound := (shape.right_mono.monotoneOn nonneg (nonneg.trans (turns.positions time).2)
    (turns.positions time).2).trans_eq turns.east_level.symm
  unfold overshoot
  rcases le_or_gt (fast (abscissa path time) - √eps) (altitude path time) with enough | need
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc' mem.1 cont.continuousOn
    ⟨need.le, (sub_le_self _ (Real.sqrt_nonneg eps)).trans heightBound⟩
  have loss := cage.backward_bound turns.sol mid.2 (by
    intro moment inside
    have later : moment ∈ Icc east duration := ⟨mid.1.trans inside.1.le, inside.2.le.trans mem.2⟩
    have here := Icc_subset_Icc_left turns.inward.inside.1.le later
    have le := turns.falls.antitoneOn ⟨turns.inward.inside.1.le.trans mid.1, mid.2.trans mem.2⟩ here inside.1.le
    have dist := turns.returning.antitoneOn later mem inside.2.le
    have bound := shape.right_mono.monotoneOn nonneg (nonneg.trans dist) dist
    change altitude path moment - fast (abscissa path moment) ≤ -√eps
    linarith)
  linarith

theorem west_ceiling (mem : time ∈ Icc west peak) (early : abscissa path time ≤ fold) :
    altitude path time ≤ fast (abscissa path time) + overshoot size high eps := by
  have le := (turns.positions time).1
  have start := turns.west_level.trans_le (shape.left_mono.monotoneOn (le.trans early) early le)
  unfold overshoot
  rcases le_or_gt (altitude path time) (fast (abscissa path time) + √eps) with low | big
  · linarith [cage.cost_pos]
  have cont : Continuous (altitude path) := turns.sol.continuous.snd
  obtain ⟨point, mid, hit⟩ := intermediate_value_Icc mem.1 cont.continuousOn
    ⟨start.trans (le_add_of_nonneg_right (Real.sqrt_nonneg eps)), big.le⟩
  have cost := cage.forward_bound turns.sol mid.2 (by
    intro moment inside
    have here : moment ∈ Icc west peak := ⟨mid.1.trans inside.1.le, inside.2.le.trans mem.2⟩
    have high := turns.rises.monotoneOn ⟨turns.outward.inside.1.le.trans mid.1, mid.2.trans mem.2⟩
      ⟨turns.outward.inside.1.le.trans here.1, here.2⟩ inside.1.le
    have away := turns.advancing.monotoneOn (Icc_subset_Icc_right turns.inward.inside.1.le here)
      (Icc_subset_Icc_right turns.inward.inside.1.le mem) inside.2.le
    have bound := shape.left_mono.monotoneOn (away.trans early) early away
    change √eps ≤ altitude path moment - fast (abscissa path moment)
    linarith)
  linarith [(abs_le.mp cost).2]

end Turns
end LongestPeriod.Competitor

module

public import Canard.MovingAnchor
public import Canard.RouteResponse
public import Canard.Marker

@[expose] public section
noncomputable section
open Filter Set Topology
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper delta rate cut second : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {lap other : Lap} {laps : Index → Lap}

structure Route.Anchor (route : Route fast slow fold height) (delta cut : ℝ) (lap : Lap) : Prop where
  run : route.Run delta lap
  approach : Approach fast slow fold height (height - route.eta) (delta ^ 3) lap.bias cut
    (atHeight fold height delta lap.foldPath)
  forward : Forward fast slow fold height (fold + route.radius) (delta ^ 3) lap.bias cut (route.outgoing delta lap)
    (atHeight fold height delta lap.foldPath)

structure Route.Controlled (route : Route fast slow fold height)
    (box : HeightControl fast slow fold height (fold + route.radius)) (rate delta cut : ℝ) (lap : Lap) : Prop
    extends route.Anchor delta cut lap where
  ready : route.Ready (delta ^ 3)
  tiny : |lap.bias| ≤ box.width
  short : box.size * (route.outgoing delta lap - cut) ≤ rate
  small : route.gain (delta ^ 3) * Real.exp (rate / delta ^ 3) * (3 + 4 * (-fold)) ≤ 1/2

theorem Assembled.controlled (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (box : HeightControl fast slow fold height (fold + route.radius)) (positive : 0 < rate)
    (limit : Tendsto (fun eps : ℝ => route.gain eps * Real.exp (rate / eps)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ idx in along, route.Controlled box rate (deltas idx) (height - deltas idx ^ 2 * bases idx) (laps idx) := by
  have attenuate := (limit.comp built.scale.cube).mul_const (3 + 4 * (-fold))
  rw [zero_mul] at attenuate
  have early := built.scale.shallow.const_sub height
  have late := ((built.scale.small.pow 2).mul (built.passage.stop_limit shape control units)).const_add height
  have len := (late.sub early).const_mul (box.size : ℝ)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, sub_zero, sub_self, mul_zero] at len
  have near := built.passage.departure.biasSmall.abs
  rw [abs_zero] at near
  filter_upwards [built.runs, built.passage.entrance.approach shape, built.passage.forward shape control units route.departure,
    built.scale.cube.eventually route.ready, near.eventually_le_const box.wide, len.eventually_le_const positive,
    attenuate.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num)] with idx run one two ready tiny short small
  exact ⟨⟨run, one, two⟩, ready, tiny, short, small⟩

theorem incoming_eq (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :
    route.incoming delta lap = atHeight fold height delta lap.foldPath (height - route.eta) := by
  simp only [Route.incoming, startAt, atHeight, sub_sub_cancel]

namespace Route.Controlled

variable {box : HeightControl fast slow fold height (fold + route.radius)}
  (first : route.Controlled box rate delta cut lap) (last : route.Anchor delta second other)
include first last

theorem shift_response (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < rate) (near : |other.bias| ≤ box.width) :
    |lap.bias - other.bias| ≤ (max (2 * height) box.span / delta ^ 3) * |cut - second| ∧
    |lap.bias - other.bias| ≤ route.gain (delta ^ 3) * Real.exp (rate / delta ^ 3) * (3 + 4 * (-fold)) *
      2 * (max (2 * height) box.span / delta ^ 3 * |cut - second|) := by
  let eps := delta ^ 3
  let distance := |lap.bias - other.bias|
  let change := max (2 * height) box.span / eps * |cut - second|
  let boost := Real.exp (rate / eps)
  let factor := 3 + 4 * (-fold)
  let edge := factor * (distance + change) * boost
  have pos : 0 < eps := first.ready.positive
  have high := shape.positive
  have neg := shape.negative
  have tiny : 0 ≤ distance := abs_nonneg _
  have nonneg : 0 ≤ change := by unfold change; positivity
  have large : 1 ≤ boost := Real.one_le_exp_iff.mpr (div_pos positive pos).le
  have total : 0 ≤ distance + change := add_nonneg tiny nonneg
  have sizes : distance + change ≤ factor * (distance + change) :=
    le_mul_of_one_le_left total (by unfold factor; linarith)
  have gain : factor * (distance + change) ≤ edge := le_mul_of_one_le_right (total.trans sizes) large
  have param : distance ≤ edge := (le_add_of_nonneg_right nonneg).trans (sizes.trans gain)
  have input : |route.incoming delta lap - route.incoming delta other| ≤ edge := by
    rw [incoming_eq, incoming_eq]
    apply (first.approach.entry_shift last.approach shape control).trans
    have low : 2 * height / eps * |cut - second| ≤ change := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left ..) pos.le) (abs_nonneg _)
    apply le_trans _ gain
    change 3 * (2 * height / eps * |cut - second|) + 4 * (-fold) * distance ≤ _
    unfold factor
    linarith only [low, tiny, mul_nonneg (neg_nonneg.mpr neg.le) nonneg]
  have output : |route.outgoing delta lap - route.outgoing delta other| ≤ edge := by
    apply (first.forward.exit_shift last.forward box shape route.departure.2 first.tiny near).trans
    have small : box.span / eps * |cut - second| ≤ change := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right ..) pos.le) (abs_nonneg _)
    have comp : Real.exp (box.size * (route.outgoing delta lap - cut) / eps) ≤ boost :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right first.short pos.le)
    exact mul_le_mul ((max_le (le_add_of_nonneg_right nonneg) (small.trans (le_add_of_nonneg_left tiny))).trans sizes)
      comp (Real.exp_pos _).le (total.trans sizes)
  have close : distance ≤ route.gain eps * edge := first.run.response last.run first.ready param input output
  have half : route.gain eps * boost * factor ≤ 1/2 := first.small
  unfold edge at close
  change distance ≤ change ∧ distance ≤ route.gain eps * boost * factor * 2 * change
  exact ⟨by linarith only [close, mul_le_mul_of_nonneg_right half total],
    by linarith only [close, mul_le_mul_of_nonneg_right half tiny]⟩

theorem shift_bound (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < rate) (near : |other.bias| ≤ box.width) :
    |lap.bias - other.bias| ≤ (max (2 * height) box.span / delta ^ 3) * |cut - second| :=
  (first.shift_response last shape control positive near).1

theorem unique (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < rate) (same : cut = second) (small : route.scale * delta ^ 3 ≤ box.width) : lap.bias = other.bias := by
  have estimate := first.shift_bound last shape control positive (last.run.tiny.le.trans small)
  rw [same, sub_self, abs_zero, mul_zero] at estimate
  exact sub_eq_zero.mp (abs_nonpos_iff.mp estimate)

end Route.Controlled
end LongestPeriod.Passage

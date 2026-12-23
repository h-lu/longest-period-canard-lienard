module

public import Canard.StationResponse
public import Canard.Assembly

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

namespace Central

variable {slow : ℝ → ℝ} {cap low high : ℝ}

theorem Band.attenuated (band : Band slow cap low high) (scale factor : ℝ) :
    ∃ rate > 0, Tendsto (fun eps : ℝ => cost eps cap low high scale * factor / eps * Real.exp (rate / eps))
      (𝓝[>] 0) (𝓝 0) := by
  let rate := drift low high * cap ^ 2 / 2
  have positive : 0 < rate := half_pos (mul_pos band.drift_pos (pow_pos band.length 2))
  refine ⟨rate, positive, ?_⟩
  have small := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (Real.continuous_sqrt.tendsto (0 : ℝ))
  have main := (((exp_flat positive 1).mul small).const_mul (Real.exp (lossRate low scale * cap) * high * factor)).div_const
    (massFloor cap low high scale)
  simp only [zero_mul, mul_zero, zero_div, pow_one] at main
  apply main.congr'
  filter_upwards [self_mem_nhdsWithin] with eps active
  have pos : 0 < eps := active
  have big := band.positive.trans_le band.ordered
  have nonzero : 0 < massFloor cap low high scale := Real.exp_pos _
  rw [cost, attenuation, weight, show -(rate / eps) = -(drift low high / eps * cap ^ 2) + rate / eps by
    unfold rate; ring, Real.exp_add]
  field_simp
  rw [Real.sq_sqrt pos.le]

end Central

namespace Passage

variable {fast slow : ℝ → ℝ} {fold height delta eps edge : ℝ}
  {route : Route fast slow fold height} {lap other : Lap}

def Route.incoming (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  startAt fold route.eta delta lap.foldPath

def Route.outgoing (_route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  exitAt height delta lap.stop

def Route.factor (route : Route fast slow fold height) :=
  3 * max route.sections.middlePart.factor route.sections.rightPart.factor

def Route.gain (route : Route fast slow fold height) (eps : ℝ) :=
  Central.cost eps route.cut route.low route.high route.scale * route.factor / eps

structure Route.Ready (route : Route fast slow fold height) (eps : ℝ) : Prop where
  positive : 0 < eps
  long : √eps ≤ route.cut
  short : eps * route.channel.cost ≤ 1/2
  first : route.sections.middlePart.Responsive route.scale eps
  last : route.sections.rightPart.Responsive route.scale eps

theorem Route.ready (route : Route fast slow fold height) : ∀ᶠ eps : ℝ in 𝓝[>] 0, route.Ready eps := by
  have small : Tendsto (fun eps : ℝ => eps * route.channel.cost) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const route.channel.cost
  filter_upwards [self_mem_nhdsWithin, route.corridor.toBand.long, small.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    route.sections.middlePart.responsive route.scale, route.sections.rightPart.responsive route.scale]
    with eps pos long short first last
  exact ⟨pos, long, short, first, last⟩

theorem Route.gain_pos (route : Route fast slow fold height) (pos : 0 < eps) : 0 < route.gain eps :=
  div_pos (mul_pos (route.corridor.toBand.cost_pos pos route.scale)
    (mul_pos (by norm_num) (lt_max_of_lt_left route.sections.middlePart.factor_pos))) pos

theorem Route.attenuated (route : Route fast slow fold height) : ∃ rate > 0,
    Tendsto (fun eps : ℝ => route.gain eps * Real.exp (rate / eps)) (𝓝[>] 0) (𝓝 0) :=
  route.corridor.toBand.attenuated route.scale route.factor

theorem Route.Run.matched (run : route.Run delta lap) :
    Central.MatchedAt fast slow (delta ^ 3) lap.bias route.cut route.low route.high
      (Branch.datum (Branch.mirror fast) (delta ^ 3) (height - route.eta) route.cut lap.first)
      (Branch.datum fast (delta ^ 3) (lap.jump route.port) route.cut lap.last) :=
  (Central.matched_iff route.sections.positive).mpr
    ⟨lap.center, run.circuit.closed.segment, run.circuit.closed.firstAt, run.circuit.closed.lastAt⟩

theorem Route.Run.response (run : route.Run delta lap) (next : route.Run delta other)
    (ready : route.Ready (delta ^ 3)) (param : |lap.bias - other.bias| ≤ edge)
    (first : |route.incoming delta lap - route.incoming delta other| ≤ edge)
    (last : |route.outgoing delta lap - route.outgoing delta other| ≤ edge) :
    |lap.bias - other.bias| ≤ route.gain (delta ^ 3) * edge := by
  have pos := ready.positive
  have nonneg := (abs_nonneg _).trans param
  have wide : edge ≤ 3 * edge := by linarith
  have fixed : ∀ value : ℝ, |value - value| ≤ 3 * edge := fun value => by simp [nonneg]
  have jump := run.jump.stability next.jump pos run.bounded next.bounded ready.short route.port
    (right_mem_Icc.mpr route.channel.order.le)
  have endGap : |lap.jump route.port - other.jump route.port| ≤ 3 * edge := by
    unfold Route.outgoing at last
    linarith only [jump, last, param, mul_le_mul_of_nonneg_right ready.short (abs_nonneg (lap.bias - other.bias))]
  have beginGap : |-(startAt fold route.eta delta lap.foldPath) - -(startAt fold route.eta delta other.foldPath)| ≤
      3 * edge := by
    rw [neg_sub_neg, abs_sub_comm]
    exact first.trans wide
  have negGap : |-lap.bias - -other.bias| ≤ 3 * edge := by rw [neg_sub_neg, abs_sub_comm]; exact param.trans wide
  have left := route.sections.middlePart.datum_bound ready.first pos run.circuit.legs.first next.circuit.legs.first
    (by simpa only [abs_neg] using run.tiny.le) (by simpa only [abs_neg] using next.tiny.le) negGap (fixed _) beginGap
  have right := route.sections.rightPart.datum_bound ready.last pos run.circuit.legs.last next.circuit.legs.last
    run.tiny.le next.tiny.le (param.trans wide) endGap (fixed _)
  have one : route.sections.middlePart.factor * (3 * edge) ≤ route.factor * edge := by
    unfold Route.factor
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right (le_max_left route.sections.middlePart.factor
      route.sections.rightPart.factor) nonneg]
  have two : route.sections.rightPart.factor * (3 * edge) ≤ route.factor * edge := by
    unfold Route.factor
    linarith only [mul_le_mul_of_nonneg_right (le_max_right route.sections.middlePart.factor
      route.sections.rightPart.factor) nonneg]
  apply (run.matched.stability next.matched route.corridor.toBand pos run.tiny.le next.tiny.le ready.long
    (left.trans (div_le_div_of_nonneg_right one pos.le)) (right.trans (div_le_div_of_nonneg_right two pos.le))).trans_eq
  unfold Route.gain
  ring

end Passage
end LongestPeriod

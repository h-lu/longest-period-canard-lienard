module

public import Canard.JetAverage
public import Canard.CriticalBalance

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow core tail safe : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.firstPulse (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  let cap := route.eta / data.1 ^ 2
  sensitivity fast slow fold data.1 (laps data).bias cap data.2 (-cap)

def Route.fixedGain (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  (deriv (route.periodAt laps data.1) data.2 + route.approachResponse laps data) * data.1 ^ 3 / route.outScale laps data

def edgeSample (fast slow core safe : ℝ → ℝ) (fold height : ℝ) (laps : Plane → Lap) (data : Plane) :=
  boundaryWeight fast slow core safe height ∘ sample fold height data.1 (laps data).bias (laps data).foldPath

def Route.jetGain (route : Route fast slow fold height) (laps : Plane → Lap) (core safe : ℝ → ℝ) (data : Plane) :=
  let edge := edgeSample fast slow core safe fold height laps data
  route.fixedGain laps data - data.1 ^ 2 * edge 0 +
    data.1 ^ 2 * (route.firstPulse laps data / route.transmission laps data) * edge (-(route.eta / data.1 ^ 2))

def Route.jetOdd (route : Route fast slow fold height) (laps : Plane → Lap) (core tail safe : ℝ → ℝ)
    (order : ℕ) (data : Plane) :=
  oddMean fast slow core tail safe fold height data.1 (laps data).bias (route.eta / data.1 ^ 2) data.2 order
    (laps data).foldPath

def Route.jetChord (route : Route fast slow fold height) (laps : Plane → Lap) (core safe : ℝ → ℝ) (data : Plane) :=
  chordMean fast slow core safe fold height data.1 (laps data).bias (route.eta / data.1 ^ 2) data.2 (laps data).foldPath

namespace Assembled
variable (atlas : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (basis : Airy.Basis)
include atlas shape control

theorem relative_first : FlatError (fun data => route.firstPulse laps data / route.transmission laps data) := by
  apply atlas.relative_flat shape control
  obtain ⟨rate, pos, bound⟩ := atlas.passage.entrance.initial_flat shape control
  exact ⟨rate, pos, bound.mono fun _ here => (abs_of_pos here.1).le.trans here.2⟩

include units basis

theorem fixed_gain_limit : Tendsto (route.fixedGain laps) escaping (𝓝 (returnGain fast slow fold height basis)) := by
  have flat := (atlas.relative_flat shape control (atlas.period_response shape control units)).square
  have sum := (atlas.remaining_limit shape control units basis).add flat
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [atlas.projection shape control units] with data projected
  have diff := projected.derivative.2.2.differentiableAt (by simp)
  have change : deriv (route.scaledPeriod laps data.1) data.2 = data.1 ^ 3 * deriv (route.periodAt laps data.1) data.2 :=
    (diff.hasDerivAt.const_mul (data.1 ^ 3)).deriv
  rw [change, Route.fixedGain, Route.outScale, physicalScale, Route.transmission, div_div, mul_comm _ (data.1 ^ 2),
    ← add_div]
  congr 1
  ring

theorem jet_gain_limit (jet : DensityJet fast slow fold height order coeff core tail safe) :
    Tendsto (route.jetGain laps core safe) escaping (𝓝 (returnGain fast slow fold height basis)) := by
  obtain ⟨size, _, bound⟩ := (jet.boundary_test atlas.passage.entrance shape control units).bounded
  have small := atlas.scale.small.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at small
  have last : Tendsto (fun data : Plane => data.1 ^ 2 * edgeSample fast slow core safe fold height laps data 0)
      escaping (𝓝 0) := by
    apply small.zero_mul_isBoundedUnder_le
    refine ⟨size, eventually_map.mpr ?_⟩
    filter_upwards [bound, atlas.passage.entrance.boxes] with data test box
    exact test 0 (right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))
  have head := small.mul (atlas.relative_first shape control).vanishes
  rw [zero_mul] at head
  have first : Tendsto (fun data : Plane => data.1 ^ 2 * (route.firstPulse laps data / route.transmission laps data) *
      edgeSample fast slow core safe fold height laps data (-(route.eta / data.1 ^ 2))) escaping (𝓝 0) := by
    apply head.zero_mul_isBoundedUnder_le
    refine ⟨size, eventually_map.mpr ?_⟩
    filter_upwards [bound, atlas.passage.entrance.boxes] with data test box
    exact test _ (left_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))
  have sum := ((atlas.fixed_gain_limit shape control units basis).sub last).add first
  rw [sub_zero, add_zero] at sum
  exact sum

end Assembled
end LongestPeriod.Passage

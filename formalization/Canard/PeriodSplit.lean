module

public import Canard.BareFactor

@[expose] public section
noncomputable section
open Filter Set Topology
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.returnCost (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  Central.slowIntegral (fun _ => 1) route.cut lap.center + (lap.beforeCost slow (fun _ => 1) +
    route.jumpCost (fun _ => 1) delta lap + lap.afterCost slow (fun _ => 1))

def Route.remaining (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  let lap := laps (delta, label)
  cost slow (fun _ => 1) fold delta lap.bias lap.foldPath 0 lap.stop + route.returnCost delta lap

def Route.scaledPeriod (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  delta ^ 3 * route.periodAt laps delta label

def Route.approachResponse (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  let cap := route.eta / data.1 ^ 2
  responseIntegral fast slow fold data.1 (laps data).bias cap data.2
    (densityRate slow fold data.1 (laps data).bias (laps data).foldPath) (-cap) 0

theorem FlatError.congr {first last : Plane → ℝ} (small : FlatError first) (same : first =ᶠ[escaping] last) :
    FlatError last := by
  obtain ⟨rate, pos, bound⟩ := small
  exact ⟨rate, pos, (bound.and same).mono fun _ here => here.2 ▸ here.1⟩

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold)
include built shape control

theorem datum_eq : ∀ᶠ data in escaping,
    onBranch laps route.eta (exitDatum fast slow fold) data.1 data.2 = (laps data).foldPath 0 := by
  have enter := built.passage.entrance
  filter_upwards [enter.solutions, enter.boxes, enter.escape.interior] with data arc box valid
  exact arc.shot_eq box shape control valid (right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))

theorem period_split : ∀ᶠ data in escaping,
    route.scaledPeriod laps data.1 data.2 = onBranch laps route.eta (entranceCost fast slow fold) data.1 data.2 +
      route.remaining laps data.1 data.2 := by
  have enter := built.passage.entrance
  have exit := built.passage.departure
  filter_upwards [enter.solutions, enter.strips, enter.escape.interior, exit.solutions, exit.boxes]
    with data arc strip valid depart out
  have eq := strip.price_eq arc shape control valid
  have same : onBranch laps route.eta (entranceCost fast slow fold) data.1 data.2 =
      cost slow (fun _ => 1) fold data.1 (laps data).bias (laps data).foldPath (-(route.eta / data.1 ^ 2)) 0 := by
    simpa only [onBranch, biasAt, cost, integrand, weighted, one_mul, sampleCost, priceAt, sample] using eq
  rw [same, Route.scaledPeriod, Route.periodAt, ← route.slowCost_one _ strip.pos, Route.slowCost, Route.foldCost,
    cost_add arc depart strip.box out control continuous_const]
  unfold Route.remaining Route.returnCost
  dsimp only
  ring

theorem fixed_price_diff : ∀ᶠ data in escaping,
    HasDerivAt (atFixed laps route.eta (entranceCost fast slow fold) data)
      (-(data.1 ^ 3) * route.approachResponse laps data) data.2 := by
  have enter := built.passage.entrance
  filter_upwards [enter.solutions, enter.boxes, enter.escape.interior] with data arc box valid
  exact arc.cost_diff box shape control valid

include units

theorem actual_datum_diff : FlatError (fun data => deriv (fun label => (laps (data.1, label)).foldPath 0) data.2 +
    onBranch laps route.eta (transmitted fast slow fold) data.1 data.2) := by
  apply (built.datum_derivative shape control units).flat.congr
  filter_upwards [escape_near (built.datum_eq shape control)] with data same
  have eq : onBranch laps route.eta (exitDatum fast slow fold) data.1 =ᶠ[𝓝 data.2]
      fun label => (laps (data.1, label)).foldPath 0 := same
  rw [eq.deriv_eq, sub_eq_add_neg]
  rfl

theorem rest_diff : ∀ᶠ data in escaping, DifferentiableAt ℝ (route.remaining laps data.1) data.2 ∧
    deriv (route.remaining laps data.1) data.2 = deriv (route.scaledPeriod laps data.1) data.2 -
      deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2 := by
  filter_upwards [escape_near (built.period_split shape control), built.projection shape control units,
    (built.price_derivative shape control units).moving] with data near projected reg
  have full : DifferentiableAt ℝ (route.scaledPeriod laps data.1) data.2 :=
    (projected.derivative.2.2.differentiableAt (by simp)).const_mul _
  have diff := full.hasDerivAt.fun_sub reg.hasDerivAt
  have result : HasDerivAt (route.remaining laps data.1) (deriv (route.scaledPeriod laps data.1) data.2 -
      deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2) data.2 := by
    apply diff.congr_of_eventuallyEq
    filter_upwards [near] with label same
    rw [same, add_sub_cancel_left]
  exact ⟨result.differentiableAt, result.deriv⟩

theorem period_response : FlatError (fun data => deriv (route.scaledPeriod laps data.1) data.2 -
    deriv (route.remaining laps data.1) data.2 + data.1 ^ 3 * route.approachResponse laps data) := by
  apply (built.price_derivative shape control units).flat.congr
  filter_upwards [built.fixed_price_diff shape control, built.rest_diff shape control units] with data first second
  rw [first.deriv, second.2]
  ring

end Assembled
end LongestPeriod.Passage

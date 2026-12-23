module

public import Canard.ReturnResponse

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}

def Route.returnSlope (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  deriv (route.remaining laps data.1) data.2 / route.outScale laps data

def Route.bare (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  onBranch laps route.eta (bareFactor fast slow fold) data.1 data.2

def Route.balanceLevel (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  -(deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2 /
    (data.1 ^ 3 * (2 * √(2 * data.2)))) / route.returnSlope laps data

def Route.periodWeight (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  (2 * √(2 * data.2)) * route.returnSlope laps data

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
  (basis : Airy.Basis)
include built localData basis

omit localData in
theorem balance_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : Tendsto (route.balanceLevel laps) escaping
    (𝓝 (deriv (density slow 0) fold / returnGain fast slow fold height basis)) := by
  have pos := returnGain_pos shape control units basis
  have limit := (built.closed_density_limit shape control units).neg.div
    (built.remaining_limit shape control units basis) pos.ne'
  rw [neg_neg] at limit
  exact limit

theorem level_limit : Tendsto (route.balanceLevel laps) escaping
    (𝓝 (coeff / returnGain fast slow fold height basis)) := by
  simpa only [localData.finite.deriv_eq localData.shape localData.bias, ite_true] using
    built.balance_limit basis localData.shape localData.bias localData.units

omit basis localData in
theorem derivative_balance {order : ℕ} (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∀ᶠ data in escaping,
    0 < route.periodWeight laps data ∧ deriv (route.periodAt laps data.1) data.2 =
      route.periodWeight laps data * (route.bare laps data - route.balanceLevel laps data) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have shape := inputs.shape
  have control := inputs.bias
  have units := inputs.units
  have good := (built.remaining_limit shape control units basis).eventually_const_lt
    (returnGain_pos shape control units basis)
  filter_upwards [good, built.scale.positive, built.scale.recedes.eventually_gt_atTop 0,
    built.rest_diff shape control units, built.projection shape control units, built.outScale_pos shape control]
    with data pos width big eq projected nonzero
  change 0 < route.returnSlope laps data at pos
  have root : 0 < √(2 * data.2) := by positivity
  refine ⟨mul_pos (by positivity) pos, ?_⟩
  have reg := projected.derivative.2.2.differentiableAt (by simp)
  have change := (reg.hasDerivAt.const_mul (data.1 ^ 3)).deriv
  have split := eq.2
  unfold Route.scaledPeriod at split
  rw [change] at split
  have product : route.returnSlope laps data * route.outScale laps data =
      deriv (route.remaining laps data.1) data.2 := div_mul_cancel₀ _ nonzero.ne'
  rw [split] at product
  have identity : route.outScale laps data = data.1 ^ 3 * (2 * √(2 * data.2)) * route.bare laps data := by
    simp only [Route.outScale, physicalScale, Route.transmission, Route.bare, onBranch, bareFactor]
    field_simp
  rw [identity] at product
  rw [Route.periodWeight, Route.balanceLevel]
  field_simp
  linarith only [product]

omit basis localData in
theorem critical_balance {order : ℕ} (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∀ᶠ data in escaping, deriv (route.periodAt laps data.1) data.2 = 0 ↔
    route.bare laps data = route.balanceLevel laps data := by
  filter_upwards [built.derivative_balance inputs] with data identity
  rw [identity.2, mul_eq_zero, or_iff_right identity.1.ne', sub_eq_zero]

theorem critical_factor (scale : Scale along deltas bases)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    Tendsto (fun idx => route.bare laps (deltas idx, bases idx)) along
      (𝓝 (coeff / returnGain fast slow fold height basis)) := by
  apply ((built.level_limit localData basis).comp scale.toward).congr'
  filter_upwards [scale.toward.eventually (built.critical_balance localData), critical] with idx identity zero
  exact (identity.mp zero).symm

omit basis in
theorem critical_excursion (scale : Scale along deltas bases)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => (fold - route.leftmost (deltas idx) (laps (deltas idx, bases idx))) ^ 3) ~[along]
      (fun idx => deltas idx ^ 3 * Real.log (1 / deltas idx ^ 3)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have positive := div_pos localData.positive (returnGain_pos localData.shape localData.bias localData.units basis)
  exact built.balanced_excursion localData.shape localData.bias localData.units scale positive
    (built.critical_factor localData basis scale critical)

end Assembled
end LongestPeriod.Passage

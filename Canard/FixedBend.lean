module

public import Canard.BentLabel
public import Canard.CriticalBalance

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def BendReady (func : ℝ → ℝ) (base : ℝ) :=
  (∀ᶠ point in 𝓝 base, DifferentiableAt ℝ func point) ∧ DifferentiableAt ℝ (deriv func) base

def fixedJet (laps : Plane → Lap) (eta : ℝ) (func : Observable) (data : Plane) :=
  bendJet (atFixed laps eta func data) data.2

variable {fast slow func path : ℝ → ℝ} {fold height lower upper delta bias cap base coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {error : Plane → ℝ}

theorem BendReady.smooth (smooth : ContDiffAt ℝ ∞ func base) : BendReady func base := by
  have reg : ContDiffAt ℝ ∞ (deriv func) base := smooth.derivWithin (by simp)
  exact ⟨((smooth.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ here => here.differentiableAt (by simp),
    reg.differentiableAt (by simp)⟩

theorem FlatError.power (small : FlatError error) (order : ℕ) :
    Tendsto (fun data => error data / data.1 ^ order) escaping (𝓝 0) := by
  have result := (small.scaled order).mul (universal_scale.small.pow (2 * order))
  rw [zero_mul] at result
  apply result.congr'
  filter_upwards [universal_scale.positive] with data pos
  rw [← pow_mul, show 3 * order = order + 2 * order by omega, pow_add,
    ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')]

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
include arc box shape control valid

theorem cost_ready : BendReady (entranceCost fast slow fold delta bias cap) base := by
  refine ⟨?_, (arc.cost_second box shape control valid).differentiableAt⟩
  filter_upwards [Ioo_mem_nhds valid.1 valid.2] with label here
  exact ((shot_spec shape control box (Ioo_subset_Icc_self here)).cost_diff box shape control here).differentiableAt

theorem datum_jet : bendJet (exitDatum fast slow fold delta bias cap) base =
    -(transmitted fast slow fold delta bias cap base / √(2 * base)) *
      (deriv (logTransmission fast slow fold delta bias cap) base / √(2 * base) + 1) := by
  have step := arc.shot_second box shape control valid (right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))
  rw [bendJet, show exitDatum fast slow fold delta bias cap =
      (fun label => shot fast slow fold delta cap (label, bias) 0) from rfl, step.deriv,
    (arc.log_diff box shape control valid).deriv]
  simp only [stripAcceleration, transmitted, sensitivity, startRate, accumulatedBend]
  have pos := valid.1
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity : 0 ≤ base * 2)]
  ring

theorem entry_jet : bendJet (entryShot fast slow fold delta bias cap) base =
    -(delta * sensitivity fast slow fold delta bias cap base (-cap)) *
      (((startRate slow fold delta bias base - accumulatedBend fast slow fold delta bias cap base path (-cap)) /
        √base / 2 + 1 / √2) / √base) := by
  have step := arc.shot_second box shape control valid (left_mem_Icc.mpr (neg_nonpos.mpr box.nonneg))
  have eq : deriv (entryShot fast slow fold delta bias cap) = fun label =>
      delta * deriv (fun point => shot fast slow fold delta cap (point, bias) (-cap)) label := by
    funext label
    unfold entryShot lateral
    rw [deriv_const_add, deriv_const_mul_field]
  rw [bendJet, eq, deriv_const_mul_field, step.deriv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [stripAcceleration, sensitivity]
  have pos := valid.1
  field_simp
  ring_nf
  rw [Real.sq_sqrt pos.le]
  ring

end Crossing

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built

theorem fixed_price_jet (localData : LocalData fast slow fold height lower upper 0 coeff) :
    Tendsto (fun data => fixedJet laps route.eta (entranceCost fast slow fold) data / data.1 ^ 3) escaping
      (𝓝 (-(2 * coeff))) := by
  have enter := built.passage.entrance
  have second := (enter.cost_curvature localData.shape localData.bias localData.units).div_const 2
  have result := second.add ((enter.cost_limit localData).const_mul 2)
  rw [zero_div, zero_add, mul_neg] at result
  apply result.congr
  intro data
  simp only [fixedJet, atFixed, biasAt, bendJet]
  ring

include shape control units

theorem entry_branch : ∀ᶠ data in escaping,
    ContDiffAt ℝ ∞ (onBranch laps route.eta (entryShot fast slow fold) data.1) data.2 ∧
      ContDiffAt ℝ ∞ (atFixed laps route.eta (entryShot fast slow fold) data) data.2 := by
  apply built.branch_smooth shape control units
  have enter := built.passage.entrance
  filter_upwards [built.near_strips shape control units, enter.solutions, enter.escape.interior] with data near arc valid
  have result := arc.shot_smooth shape control (near.mono fun _ strip => strip.box) valid
    (right_mem_Icc.mpr near.self_of_nhds.box.nonneg)
  exact contDiffAt_const.add (contDiffAt_const.mul result)

theorem fixed_entry_jet (order : ℕ) :
    Tendsto (fun data => fixedJet laps route.eta (entryShot fast slow fold) data / data.1 ^ order) escaping (𝓝 0) := by
  have enter := built.passage.entrance
  have rate := ((enter.initial_rate_limit shape control units).div_const 2).add_const (1 / √2)
  have low := rate.div_atTop (Real.tendsto_sqrt_atTop.comp built.scale.recedes)
  have result := ((built.frozen_entry_flat shape control).power order).mul low
  rw [zero_mul] at result
  apply result.congr'
  filter_upwards [enter.solutions, enter.boxes, enter.escape.interior, built.frozen_entry shape control]
    with data arc box valid first
  rw [first.2.1, fixedJet, atFixed, biasAt, arc.entry_jet box shape control valid]
  simp only [Function.comp_apply]
  ring

omit shape control units in
theorem fixed_datum_jet (localData : LocalData fast slow fold height lower upper 0 coeff)
    {along : Filter Plane} (finer : along ≤ escaping)
    (critical : ∀ᶠ data in along, deriv (route.periodAt laps data.1) data.2 = 0) :
    Tendsto (fun data => fixedJet laps route.eta (exitDatum fast slow fold) data / data.1) along (𝓝 0) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have enter := built.passage.entrance
  have ratio := ((built.level_limit localData basis).mono_left finer).congr'
    (((built.critical_balance localData).filter_mono finer).and critical |>.mono fun _ hit => (hit.1.mp hit.2).symm)
  have logRate := (enter.log_limit localData.shape localData.bias localData.units).mono_left finer
  have result := (ratio.const_mul (-2)).mul (logRate.add_const 1)
  rw [neg_add_cancel, mul_zero] at result
  apply result.congr'
  filter_upwards [(enter.solutions.and (enter.boxes.and enter.escape.interior)).filter_mono finer]
    with data ready
  rw [fixedJet, atFixed, biasAt, ready.1.datum_jet ready.2.1 localData.shape localData.bias ready.2.2]
  simp only [Route.bare, onBranch, bareFactor, biasAt]
  ring

end Assembled
end LongestPeriod.Passage

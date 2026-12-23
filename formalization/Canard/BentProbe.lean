module

public import Canard.FixedBend

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def bending (along : Filter Plane) : Filter Probe :=
  along.bind fun data => (𝓝[≠] (0 : ℝ)).map (Prod.mk data)

def stationaryFilter {fast slow : ℝ → ℝ} {fold height : ℝ}
    (route : Route fast slow fold height) (laps : Plane → Lap) :=
  escaping ⊓ 𝓟 {data : Plane | deriv (route.periodAt laps data.1) data.2 = 0}

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {along : Filter Plane}
  {values : Plane → ℝ → ℝ} {scale : Plane → ℝ} {gain : ℝ}

theorem stationary_finer : stationaryFilter route laps ≤ escaping := inf_le_left

theorem stationary_zero : ∀ᶠ data in stationaryFilter route laps, deriv (route.periodAt laps data.1) data.2 = 0 :=
  (eventually_principal.mpr fun _ here => here).filter_mono inf_le_right

namespace BentProbe

def shift (sign : ℝ) (test : Probe) : Plane := (test.1.1, bent test.1.2 (sign * test.2))

def difference (values : Plane → ℝ → ℝ) (test : Probe) :=
  secondStep (values test.1 test.1.2) (values test.1 (shift 1 test).2) (values test.1 (shift (-1) test).2)

def quadraticScale (scale : Plane → ℝ) (test : Probe) := test.2 ^ 2 * scale test.1

theorem eventually {prop : Probe → Prop} : (∀ᶠ test in bending along, prop test) ↔
    ∀ᶠ data in along, ∀ᶠ step in 𝓝[≠] (0 : ℝ), prop (data, step) := by
  simp only [bending, eventually_bind, eventually_map]

theorem source : Tendsto (Prod.fst : Probe → Plane) (bending along) along := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ mem => eventually.mpr ((eventually_mem_set.mpr mem).mono fun _ inside => Eventually.of_forall fun _ => inside)

theorem step : Tendsto (Prod.snd : Probe → ℝ) (bending along) (𝓝[≠] 0) := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ mem => eventually.mpr (Eventually.of_forall fun _ => eventually_mem_set.mpr mem)

theorem near {prop : Plane → ℝ → Prop} (sign : ℝ) (neighborhood : ∀ᶠ data in along, ∀ᶠ label in 𝓝 data.2,
    prop data label) : ∀ᶠ test in bending along, prop test.1 (shift sign test).2 := by
  apply eventually.mpr
  have limit : Tendsto (fun step : ℝ => sign * step) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul sign |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact neighborhood.mono fun data valid => ((bent_near data.2).comp limit).eventually valid

theorem result (finer : along ≤ escaping) (sign : ℝ) : Tendsto (shift sign) (bending along) escaping := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ mem => near (prop := fun data label => (data.1, label) ∈ _) sign
    ((escape_near (eventually_mem_set.mpr mem)).filter_mono finer)

theorem limit_iff {samples : Probe → ℝ} {targets : Plane → ℝ}
    (within : ∀ᶠ data in along, Tendsto (fun step => samples (data, step)) (𝓝[≠] 0) (𝓝 (targets data))) :
    Tendsto samples (bending along) (𝓝 gain) ↔ Tendsto targets along (𝓝 gain) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  constructor
  · intro limit radius pos
    filter_upwards [within, eventually.mp (limit _ (half_pos pos))] with data inner bound
    obtain ⟨label, left, right⟩ := ((Metric.tendsto_nhds.mp inner _ (half_pos pos)).and bound).exists
    rw [dist_comm] at left
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add left right).trans_eq (add_halves _))
  intro limit radius pos
  apply eventually.mpr
  filter_upwards [within, limit _ (half_pos pos)] with data inner bound
  filter_upwards [Metric.tendsto_nhds.mp inner _ (half_pos pos)] with label close
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add close bound).trans_eq (add_halves _))

theorem bend_iff (finer : along ≤ escaping) (ready : ∀ᶠ data in along, BendReady (values data) data.2) :
    Tendsto (fun test => difference values test / quadraticScale scale test) (bending along) (𝓝 gain) ↔
    Tendsto (fun data => bendJet (values data) data.2 / scale data) along (𝓝 gain) := by
  apply limit_iff
  filter_upwards [ready, (universal_scale.recedes.eventually_gt_atTop 0).filter_mono finer] with data reg big
  apply ((bend_limit reg.1 reg.2 big).div_const (scale data)).congr
  intro step
  simp only [difference, shift, quadraticScale, one_mul, neg_one_mul, div_div]

theorem drift_iff (sign : ℝ) (ready : ∀ᶠ data in along, DifferentiableAt ℝ (values data) data.2) :
    Drift (bending along) (fun test => test.2 * scale test.1) (fun test => values test.1 test.1.2)
      (fun test => values test.1 (shift sign test).2) gain ↔
    Tendsto (fun data => deriv (values data) data.2 / √(2 * data.2) * sign / scale data) along (𝓝 gain) := by
  apply limit_iff
  filter_upwards [ready] with data here
  have line := (hasDerivAt_id' (0 : ℝ)).const_mul sign
  have diff := (bent_rate here).comp_of_eq 0 line (by simp)
  rw [mul_one] at diff
  apply (diff.tendsto_slope.div_const (scale data)).congr
  intro point
  simp only [slope_def_field, Function.comp_apply, mul_zero, bent_zero, sub_zero, shift, div_div]

end BentProbe

theorem Assembled.critical_response (built : Atlas route laps)
    (localData : LocalData fast slow fold height lower upper 0 coeff) (basis : Airy.Basis) :
    Tendsto (route.bare laps) (stationaryFilter route laps) (𝓝 (coeff / returnGain fast slow fold height basis)) :=
  ((built.level_limit localData basis).mono_left stationary_finer).congr'
    (((built.critical_balance localData).filter_mono stationary_finer).and stationary_zero |>.mono fun _ hit =>
      (hit.1.mp hit.2).symm)

end LongestPeriod.Passage

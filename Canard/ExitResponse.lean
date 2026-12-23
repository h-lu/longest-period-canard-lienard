module

public import Canard.ScaledResponse

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def airyGain (basis : Airy.Basis) := -deriv basis.exitMap (Airy.airyX 0)

theorem airyGain_pos (basis : Airy.Basis) : 0 < airyGain basis :=
  neg_pos.mpr (basis.exit_deriv_neg _)

theorem escaping_nontrivial : escaping.NeBot := sample_scale.toward.neBot

variable {fast slow : ℝ → ℝ} {fold height lower upper radius : ℝ}
  {signal : ℝ → ExitBase} {readout : ExitBase × Plane → Plane}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.transmission (route : Route fast slow fold height) (laps : Plane → Lap) (data : Plane) :=
  onBranch laps route.eta (transmitted fast slow fold) data.1 data.2

def outgoing (slow : ℝ → ℝ) (fold : ℝ) (laps : Plane → Lap) (delta label : ℝ) :=
  let lap := laps (delta, label)
  exitPair slow fold delta lap.bias lap.stop lap.foldPath

theorem ExitChart.jet_at_airy (chart : ExitChart fast slow fold radius (Airy.airyX 0) signal readout)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (basis : Airy.Basis) (positive : 0 < radius) (box : ExitBox fast slow fold 1 0 radius) :
    readout (signal 0, Airy.airyX 0, 0) = (Airy.airyPole, Airy.airyPole) ∧
    fderiv ℝ readout (signal 0, Airy.airyX 0, 0) (0, -1, 0) = (airyGain basis, airyGain basis) := by
  have same := chart.boundary shape control units basis positive box
  have first := same.eq_of_nhds
  simp only [limitingPair, basis.exit_at_attractor] at first
  refine ⟨first, ?_⟩
  let start := Airy.airyX 0
  let lift := fun coord : ℝ => (signal 0, coord, (0 : ℝ))
  have liftDiff : HasDerivAt lift (0, 1, 0) start :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have result := ((chart.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt start liftDiff)
  have diff := (basis.exit_smooth.differentiable (by simp) start).hasDerivAt
  have value := result.unique ((diff.prodMk diff).congr_of_eventuallyEq same)
  rw [show ((0, -1, 0) : ExitBase × Plane) = -(0, 1, 0) by simp, map_neg, value]
  rfl

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold)
include built

theorem zero_exit_box : ExitBox fast slow fold 1 0 route.radius := by
  have live := escaping_nontrivial
  have family := built.passage.departure
  constructor
  · intro coord mem
    obtain ⟨data, pos, box⟩ := (family.positive.and family.boxes).exists
    have fits : |coord / data.1| ≤ route.radius / data.1 := by
      rw [abs_div, abs_of_pos pos]; exact div_le_div_of_nonneg_right mem pos.le
    have good := box.curve _ fits
    rw [mul_div_cancel₀ _ pos.ne'] at good
    rwa [one_mul]
  · intro coord mem
    have limit := family.biasSmall.sub_const (slow (fold + coord))
    simp only [speed, inner, one_mul]
    apply isClosed_Icc.mem_of_tendsto limit
    filter_upwards [family.positive, family.boxes] with data pos box
    have fits : |coord / data.1| ≤ route.radius / data.1 := by
      rw [abs_div, abs_of_pos pos]; exact div_le_div_of_nonneg_right mem pos.le
    have good := box.drift _ fits
    simp only [speed, inner, mul_div_cancel₀ _ pos.ne'] at good
    exact good

include shape control units

theorem bias_flat : FlatError (fun data => deriv (biasAt laps data.1) data.2) := by
  obtain ⟨rate, pos, bound⟩ := built.flat_derivative shape control units
  exact ⟨rate, pos, bound.mono fun _ hit => hit.2⟩

theorem bias_response : ScaledResponse (route.transmission laps) (biasAt laps) 0 0 := by
  refine ScaledResponse.mk_real built.passage.departure.biasSmall ?_
    (built.relative_flat shape control (built.bias_flat shape control units)).vanishes
  exact (built.projection shape control units).mono fun _ projected => projected.derivative.1.differentiableAt (by simp)

theorem initial_response : ScaledResponse (route.transmission laps)
    (fun delta label => (laps (delta, label)).foldPath 0) (Airy.airyX 0) (-1) := by
  have actual := built.passage.initial_limit shape control units
  have same := built.datum_eq shape control
  exact (ScaledResponse.mk_real (values := onBranch laps route.eta (exitDatum fast slow fold))
    (actual.congr' (same.mono fun _ eq => eq.symm)) (built.datum_derivative shape control units).moving
    (built.datum_limit shape control units)).congr same

theorem exit_response (basis : Airy.Basis) : ScaledResponse (route.transmission laps)
    (outgoing slow fold laps) (Airy.airyPole, Airy.airyPole) (airyGain basis, airyGain basis) := by
  have positive : 0 < route.radius := by linarith [route.departure.1]
  have box := built.zero_exit_box
  obtain ⟨signal, readout, chart⟩ := exit_chart shape control units basis positive box.phi_pos (Airy.airyX 0)
  have lead := ScaledResponse.const ((chart.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (route.transmission laps)
  have pair := (built.initial_response shape control units).pair (built.bias_response shape control units)
  have transfer := (lead.pair pair).map chart.smooth
  obtain ⟨center, gain⟩ := chart.jet_at_airy shape control units basis positive box
  rw [center, gain] at transfer
  apply transfer.congr
  have tends := built.scale.small.prodMk_nhds pair.approaches
  have family := built.passage.departure
  filter_upwards [tends.eventually chart.represents, family.positive, family.boxes, family.solutions]
    with data eq width valid departure
  exact eq width valid _ _ departure

end Assembled
end LongestPeriod.Passage

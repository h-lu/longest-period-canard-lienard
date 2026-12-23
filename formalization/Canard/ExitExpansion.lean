module

public import Canard.TimeLog

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage
open Airy

def weightGain (fast slow weight : ℝ → ℝ) (fold height : ℝ) :=
  weighted slow weight 0 fold - weighted slow weight 0 (right fast height)

variable {fast slow weight : ℝ → ℝ} {fold height lower upper : ℝ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {family : Index → Lap}

theorem weightGain_one (fast slow : ℝ → ℝ) (fold height : ℝ) :
    weightGain fast slow (fun _ => 1) fold height = jumpTime fast slow fold height := by
  rw [weightGain, weighted_one, jumpTime]

theorem weightGain_eq (units : Normalized fast slow fold) (weight : ℝ → ℝ) (height : ℝ) :
    weightGain fast slow weight fold height = weight fold - weighted slow weight 0 (right fast height) := by
  unfold weightGain
  rw [weighted, density, zero_sub, units.2, inv_one, mul_one]

namespace Assembled
variable (built : Assembled along deltas bases route family) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include built shape control units

theorem exit_log (reg : ContDiff ℝ ∞ weight)
    (near : (fun idx => (family idx).foldPath 0 - airyX 0) =O[along] deltas) :
    (fun idx => (family idx).exitChange fast slow weight fold height (deltas idx) -
      weightGain fast slow weight fold height * airyPole -
      (2 * deriv (weighted slow weight 0) fold + foldCorrection fast slow fold * weightGain fast slow weight fold height) *
        deltas idx * logWidth (deltas idx)) =O[along] deltas := by
  have exit := built.passage.departure
  have pos : 0 < route.radius := by linarith only [route.departure.1]
  have high := exit.height_log pos shape control units airy_pole near built.bias_thin
  have elapsed := exit.time_log pos shape control units reg airy_pole near built.bias_thin
  refine (elapsed.add (high.const_mul_left (weightGain fast slow weight fold height))).congr ?_ (fun _ => rfl)
  intro idx
  dsimp only [Pi.add_apply, Lap.exitChange, Lap.exitWeight]
  rw [weightGain_eq units]
  ring

theorem weighted_expansion (reg : ContDiff ℝ ∞ weight)
    (near : (fun idx => (family idx).foldPath 0 - airyX 0) =O[along] deltas) :
    (fun idx => deltas idx ^ 3 * periodIntegral (field fast slow (deltas idx ^ 3) (family idx).bias)
      (route.orbit (deltas idx) (family idx)) (route.period (deltas idx) (family idx)) weight -
      weightedTime fast slow weight fold height +
      weightedLoss fast slow weight fold height (height - deltas idx ^ 2 * bases idx) -
      deltas idx ^ 2 * weightGain fast slow weight fold height * airyPole - deltas idx ^ 3 *
      (deriv (weighted slow weight 0) fold + foldCorrection fast slow fold * weightGain fast slow weight fold height) *
        logWidth (deltas idx)) =O[along] (fun idx => deltas idx ^ 3) := by
  have exit := built.exit_log shape control units reg near
  have correction := (isBigO_refl (fun idx => deltas idx ^ 2) along).mul exit
  simp only [← pow_succ] at correction
  refine ((built.reduced_cost shape control units reg).add correction).congr' ?_ EventuallyEq.rfl
  filter_upwards [built.runs, built.integral_eq shape control reg.continuous] with idx run eq
  have same := eq _ run.cycle.path.1 run.cycle.path.2.1
  dsimp only [Pi.add_apply, periodIntegral]
  rw [same]
  ring

theorem exit_period (near : (fun idx => (family idx).foldPath 0 - airyX 0) =O[along] deltas) :
    (fun idx => ((family idx).exitChange fast slow (fun _ => 1) fold height (deltas idx) -
      jumpTime fast slow fold height * airyPole -
      (2 * deriv (density slow 0) fold + foldCorrection fast slow fold * jumpTime fast slow fold height) *
        deltas idx * logWidth (deltas idx)) / deltas idx) =O[along] (fun _ => (1 : ℝ)) := by
  have approx := built.exit_log shape control units (contDiff_const (c := (1 : ℝ))) near
  simp only [weighted_one, weightGain_one] at approx
  exact scale_quotient approx built.scale.positive

end Assembled
end LongestPeriod.Passage

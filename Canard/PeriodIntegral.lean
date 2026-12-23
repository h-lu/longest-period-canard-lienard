module

public import Canard.ObserveLap

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

def representative (rhs : Plane → Plane) (trace : Set Plane) (duration : ℝ) :=
  Classical.epsilon fun path : ℝ → Plane => Solves rhs path ∧ range path = trace ∧
    (∃ time, path time ≠ path 0) ∧ IsLeast (periods path) duration

def periodIntegral (rhs : Plane → Plane) (trace : Set Plane) (duration : ℝ) (weight : ℝ → ℝ) :=
  ∫ time in (0 : ℝ)..duration, weight (representative rhs trace duration time).1

variable {rhs : Plane → Plane} {trace : Set Plane} {duration : ℝ} {weight : ℝ → ℝ}

theorem Cycle.path (cycle : Cycle rhs trace duration) :
    let full := representative rhs trace duration
    Solves rhs full ∧ range full = trace ∧ (∃ time, full time ≠ full 0) ∧ IsLeast (periods full) duration :=
  Classical.epsilon_spec cycle

theorem Cycle.integral_eq (cycle : Cycle rhs trace duration) (smooth : ContDiff ℝ 1 rhs)
    (weight : ℝ → ℝ) {full : ℝ → Plane} (sol : Solves rhs full) (image : range full = trace) :
    periodIntegral rhs trace duration weight = ∫ time in (0 : ℝ)..duration, weight (full time).1 := by
  let canonical := representative rhs trace duration
  obtain ⟨follows, covers, _, ⟨pos, periodic⟩, _⟩ := cycle.path
  have closed : Observed rhs trace (canonical 0) (canonical 0) duration (fun state => weight state.1)
      (periodIntegral rhs trace duration weight) := by
    refine ⟨pos, canonical, fun time _ => follows time, rfl, ?_, ?_, rfl⟩
    · simpa only [zero_add] using periodic 0
    · simpa only [zero_add] using (periodic.image_Icc pos 0).trans covers
  exact (closed.full_period smooth sol image).symm

theorem periodIntegral_one (rhs : Plane → Plane) (trace : Set Plane) (duration : ℝ) :
    periodIntegral rhs trace duration (fun _ => 1) = duration := by
  simp [periodIntegral]

namespace Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {laps : Index → Lap}

theorem Assembled.weighted_limit (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : ContDiff ℝ 1 weight) :
    Tendsto (fun idx => deltas idx ^ 3 * periodIntegral (field fast slow (deltas idx ^ 3) (laps idx).bias)
      (route.orbit (deltas idx) (laps idx)) (route.period (deltas idx) (laps idx)) weight) along
      (𝓝 (weightedTime fast slow weight fold height)) := by
  apply (built.slow_limit shape control units regular).congr'
  filter_upwards [built.runs, built.integral_eq shape control regular.continuous] with idx run eq
  exact (eq _ run.cycle.path.1 run.cycle.path.2.1).symm

end Passage
end LongestPeriod

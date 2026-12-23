module

public import Canard.ExactVariation
public import Canard.MomentAverage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def oddMean (fast slow core tail safe : ℝ → ℝ) (fold height delta bias cap base : ℝ) (order : ℕ) (path : ℝ → ℝ) :=
  responseIntegral fast slow fold delta bias cap base
    (momentWeight base path (oddWeight fast slow core tail safe fold height order ∘ sample fold height delta bias path)
      order) (-cap) 0 / (2 * √(2 * base))

def chordMean (fast slow core safe : ℝ → ℝ) (fold height delta bias cap base : ℝ) (path : ℝ → ℝ) :=
  responseIntegral fast slow fold delta bias cap base
    (chordWeight fast slow core safe height ∘ sample fold height delta bias path) (-cap) 0 / (2 * √(2 * base))

variable {Index : Type*} {along : Filter Index} {fast slow core tail safe path : ℝ → ℝ}
  {fold height lower upper delta bias base cap coeff eta : ℝ} {order : ℕ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem odd_scaling (fast slow core tail safe path : ℝ → ℝ) (fold height delta bias cap : ℝ) (order : ℕ)
    (pos : 0 < base) : responseIntegral fast slow fold delta bias cap base
      (oddSample fast slow core tail safe fold height delta bias order path) (-cap) 0 / (2 * √(2 * base)) =
      (delta ^ 2 * base) ^ order * oddMean fast slow core tail safe fold height delta bias cap base order path := by
  have factor (level : ℝ) : (delta * path level) ^ (2 * order) =
      (delta ^ 2 * base) ^ order * (path level / √base) ^ (2 * order) := by
    rw [pow_mul, pow_mul, ← mul_pow, div_pow, Real.sq_sqrt pos.le, mul_pow]
    field_simp
  unfold oddMean responseIntegral
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  simp only [oddSample, factor, momentWeight, Function.comp_apply, mul_assoc]

namespace DensityJet
variable (jet : DensityJet fast slow fold height order coeff core tail safe)
  (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include jet entrance shape control units

theorem odd_average : Tendsto (fun idx => oddMean fast slow core tail safe fold height (deltas idx) (biases idx)
    (caps idx) (bases idx) order (paths idx)) along (𝓝 coeff) := by
  have test := entrance.physical_test shape control units (weight := oddWeight fast slow core tail safe fold height order)
    (fun _ _ => (jet.odd_continuous shape control).continuousAt)
  have result := entrance.moment_average shape control units order test
  rw [show oddWeight fast slow core tail safe fold height order ((0, height), fold) = _ from jet.at_zero units,
    show 2 ^ order * (((2 * order + 1 : ℕ) : ℝ) * (coeff / 2 ^ order)) / ((2 * order + 1 : ℕ) : ℝ) = coeff
      by field_simp] at result
  exact result

theorem chord_average : Tendsto (fun idx => chordMean fast slow core safe fold height (deltas idx) (biases idx)
    (caps idx) (bases idx) (paths idx)) along (𝓝 (chordWeight fast slow core safe height ((0, height), fold))) :=
  entrance.average shape control units (entrance.physical_test shape control units
    (weight := chordWeight fast slow core safe height) (fun _ _ => (jet.chord_continuous shape control).continuousAt))

theorem boundary_test : TestWeight along bases caps
    (fun idx => boundaryWeight fast slow core safe height ∘ sample fold height (deltas idx) (biases idx) (paths idx))
    (boundaryWeight fast slow core safe height ((0, height), fold)) :=
  entrance.physical_test shape control units (fun _ _ => (jet.boundary_continuous shape control).continuousAt)

end DensityJet
end LongestPeriod.Passage

module

public import Canard.CrossingFlux
public import Canard.LeadingVariation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def chordWeight (fast slow core safe : ℝ → ℝ) (height : ℝ) (point : Sample) :=
  (point.1.1 - slow point.2) * chordFirst (evenDensity core safe point.1.1) (height - point.1.2) (height - fast point.2)

def boundaryWeight (fast slow core safe : ℝ → ℝ) (height : ℝ) (point : Sample) :=
  (point.1.1 - slow point.2) * dslope (evenDensity core safe point.1.1) (height - point.1.2) (height - fast point.2)

def oddWeight (fast slow core tail safe : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (point : Sample) :=
  oddProfile fast slow core tail safe fold height order point.1.1 point.2

def jetRange (fast slow core : ℝ → ℝ) (fold height delta bias cap : ℝ) (path : ℝ → ℝ) :=
  ∀ level ∈ Icc (-cap) 0, -slow (lateral fold delta path level) ∈ foldBand ∧
    1 + bias * core (crossingDrop fast fold height delta path level) ∈ foldBand

variable {Index : Type*} {along : Filter Index} {fast slow core tail safe path : ℝ → ℝ}
  {fold height lower upper delta bias base cap coeff eta level : ℝ} {order : ℕ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

namespace DensityJet
variable (jet : DensityJet fast slow fold height order coeff core tail safe) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper)
include jet shape control

theorem chord_continuous : Continuous (chordWeight fast slow core safe height) := by
  have := shape.smooth.continuous
  exact (continuous_fst.fst.sub (control.smooth.continuous.comp continuous_snd)).mul
    ((chord_first_family jet.even_smooth).continuous.comp
      (f := fun point : Sample => ((point.1.1, height - point.1.2), height - fast point.2)) (by fun_prop))

theorem boundary_continuous : Continuous (boundaryWeight fast slow core safe height) := by
  have := shape.smooth.continuous
  exact (continuous_fst.fst.sub (control.smooth.continuous.comp continuous_snd)).mul
    ((chord_family jet.even_smooth).continuous.comp
      (f := fun point : Sample => ((point.1.1, height - point.1.2), height - fast point.2)) (by fun_prop))

theorem odd_continuous : Continuous (oddWeight fast slow core tail safe fold height order) :=
  (jet.profile_smooth shape control).continuous.comp (continuous_fst.fst.prodMk continuous_snd)

omit control in
theorem eventual_range (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths) :
    ∀ᶠ idx in along, jetRange fast slow core fold height (deltas idx) (biases idx) (caps idx) (paths idx) := by
  have cont : Continuous (fun pos => core (height - fast pos)) :=
    jet.center.continuous.comp (continuous_const.sub shape.smooth.continuous)
  obtain ⟨size, bound⟩ := (isCompact_Icc (a := 2 * fold) (b := 0)).exists_bound_of_continuousOn cont.continuousOn
  have small := entrance.escape.biasSmall.abs.mul_const size
  rw [abs_zero, zero_mul] at small
  filter_upwards [entrance.strips, entrance.solutions, small.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    entrance.escape.biasSmall.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ)/4 < 0) (by norm_num : (0 : ℝ) < 1/4))]
    with idx strip arc short tiny
  intro level mem
  have drift : biases idx - slow (lateral fold (deltas idx) (paths idx) level) ∈ Icc (1/2) (3/2) :=
    strip.box.drift _ (abs_le.mpr (arc.in_graphBox mem).2)
  have estimate : |core (crossingDrop fast fold height (deltas idx) (paths idx) level)| ≤ size :=
    bound _ (strip.sample_mem arc height mem).1.2
  have close := (mul_le_mul_of_nonneg_left estimate (abs_nonneg (biases idx))).trans_lt short
  rw [← abs_mul, abs_lt] at close
  exact ⟨⟨by linarith [tiny.2, drift.1], by linarith [tiny.1, drift.2]⟩,
    ⟨by linarith [close.1], by linarith [close.2]⟩⟩

theorem on_strip (arc : Crossing fast slow fold delta bias cap base path) (box : FoldBox fast slow fold delta bias cap)
    (range : jetRange fast slow core fold height delta bias cap path) (mem : level ∈ Icc (-cap) 0) :
    densityRate slow fold delta bias path level = -deriv fast (lateral fold delta path level) *
      deriv (evenDensity core safe bias) (crossingDrop fast fold height delta path level) +
      (delta * path level) ^ (2 * order) * oddWeight fast slow core tail safe fold height order
        (sample fold height delta bias path level) := by
  have here := abs_le.mpr (arc.in_graphBox mem).2
  have curve := box.curve _ here
  have drift : bias - slow (lateral fold delta path level) ∈ Icc (1/2) (3/2) := box.drift _ here
  have split := jet.price_split shape control (pos := lateral fold delta path level) (bias := bias)
    (by rw [lateral, add_sub_cancel_left]; exact ⟨by linarith [curve.1], by linarith [curve.2]⟩)
    (range _ mem).1 ⟨by linarith [drift.1], by linarith [drift.2]⟩ (range _ mem).2
  rw [show lateral fold delta path level - fold = _ from add_sub_cancel_left _ _] at split
  exact split

end DensityJet
end LongestPeriod.Passage

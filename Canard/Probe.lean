module

public import Canard.StationPayment
public import Canard.JumpResponse

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

abbrev Probe := Plane × ℝ

def probing : Filter Probe := escaping.bind fun data => (𝓝[≠] data.2).map (Prod.mk data)

namespace Probe

def shift (test : Probe) : Plane := (test.1.1, test.2)

def step (scale : Plane → ℝ) (test : Probe) := (test.2 - test.1.2) * scale test.1

def width (test : Probe) := test.1.1

theorem eventually {prop : Probe → Prop} : (∀ᶠ test in probing, prop test) ↔
    ∀ᶠ data in escaping, ∀ᶠ label in 𝓝[≠] data.2, prop (data, label) := by
  simp only [probing, eventually_bind, eventually_map]

theorem source : Tendsto (Prod.fst : Probe → Plane) probing escaping := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ mem => eventually.mpr ((eventually_mem_set.mpr mem).mono fun _ inside => Eventually.of_forall fun _ => inside)

theorem result : Tendsto shift probing escaping := by
  rw [tendsto_iff_forall_eventually_mem]
  intro domain mem
  exact eventually.mpr ((escape_near (eventually_mem_set.mpr mem)).mono fun _ near =>
    near.filter_mono nhdsWithin_le_nhds)

theorem small : Tendsto width probing (𝓝[>] 0) :=
  (tendsto_nhdsWithin_iff.mpr ⟨universal_scale.small, universal_scale.positive⟩).comp source

theorem limit_iff {samples : Probe → ℝ} {values : Plane → ℝ} {goal : ℝ}
    (within : ∀ᶠ data in escaping, Tendsto (fun label => samples (data, label)) (𝓝[≠] data.2) (𝓝 (values data))) :
    Tendsto samples probing (𝓝 goal) ↔ Tendsto values escaping (𝓝 goal) := by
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

theorem drift_iff {scale : Plane → ℝ} {sample : Plane → ℝ → ℝ} {gain : ℝ}
    (regular : ∀ᶠ data in escaping, DifferentiableAt ℝ (sample data) data.2) :
    Drift probing (step scale) (fun test => sample test.1 test.1.2) (fun test => sample test.1 test.2) gain ↔
      Tendsto (fun data => deriv (sample data) data.2 / scale data) escaping (𝓝 gain) := by
  apply limit_iff
  filter_upwards [regular] with data diff
  exact (diff.hasDerivAt.tendsto_slope.div_const (scale data)).congr fun label => by
    rw [slope_def_field, div_div]; rfl

theorem change_iff {scale : Plane → ℝ} {values : ℝ → ℝ → ℝ} {gain : ℝ}
    (regular : ∀ᶠ data in escaping, DifferentiableAt ℝ (values data.1) data.2) :
    Drift probing (step scale) (fun test => values test.1.1 test.1.2) (fun test => values test.1.1 test.2) gain ↔
      Tendsto (fun data => deriv (values data.1) data.2 / scale data) escaping (𝓝 gain) :=
  drift_iff (sample := fun data => values data.1) regular

theorem near {values : ℝ → ℝ → ℝ} (regular : ∀ᶠ data in escaping, ContinuousAt (values data.1) data.2)
    {radii : Plane → ℝ} (pos : ∀ᶠ data in escaping, 0 < radii data) :
    ∀ᶠ test in probing, |values test.1.1 test.2 - values test.1.1 test.1.2| ≤ radii test.1 := by
  apply eventually.mpr
  filter_upwards [regular, pos] with data cont good
  exact ((Metric.tendsto_nhds.mp cont.tendsto _ good).mono fun _ bound =>
    (Real.dist_eq _ _).symm.le.trans bound.le).filter_mono nhdsWithin_le_nhds

end Probe

theorem ScaledResponse.drift {scale : Plane → ℝ} {values : ℝ → ℝ → ℝ} {point gain : ℝ}
    (actual : ScaledResponse scale values point gain) :
    Drift probing (Probe.step scale) (fun test => values test.1.1 test.1.2) (fun test => values test.1.1 test.2) gain :=
  (Probe.change_iff actual.regular).mpr actual.real

end LongestPeriod.Passage

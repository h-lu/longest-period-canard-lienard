module

public import Canard.RecognizeLabel
public import Canard.LabeledPeriods
public import Canard.PeakPeriod

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open Competitor

def Deep (fold height boundary eps : ℝ) (trace : Set Plane) :=
  ∃ label > boundary, mark fold height (cubeRoot eps) label ∈ trace

def Covers {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (lower upper threshold depth boundary : ℝ) :=
  ∀ᶠ sample in nearby fast slow fold height lower upper,
    ∀ label > boundary, mark fold height (cubeRoot sample.eps) label ∈ sample.trace →
      label ∈ labelSet threshold depth (cubeRoot sample.eps) ∧
      Represents route laps (cubeRoot sample.eps) label sample.bias sample.trace sample.duration

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff threshold depth boundary : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Recognizes.covers (recog : Recognizes route laps lower upper)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (threshold : ℝ) (deep : 0 < depth) :
    ∃ boundary > 0, Covers route laps lower upper threshold depth boundary := by
  have ready : ∀ᶠ data in escaping, data.2 ∈ labelSet threshold depth data.1 := by
    filter_upwards [universal_scale.positive, universal_scale.recedes.eventually_gt_atTop threshold,
      universal_scale.shallow.eventually_lt_const deep] with data pos big small
    exact ⟨big, (lt_div_iff₀' (pow_pos pos 2)).mpr small⟩
  exact recog.labels shape control ready

theorem Covers.fixed (covers : Covers route laps lower upper threshold depth boundary)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → separation fast fold height bias trace < radius →
      ∀ label > boundary, mark fold height (cubeRoot eps) label ∈ trace →
        label ∈ labelSet threshold depth (cubeRoot eps) ∧ Represents route laps (cubeRoot eps) label bias trace duration :=
  fixed_neighborhood (property := fun eps bias trace duration => ∀ label > boundary,
    mark fold height (cubeRoot eps) label ∈ trace → label ∈ labelSet threshold depth (cubeRoot eps) ∧
    Represents route laps (cubeRoot eps) label bias trace duration) shape control covers

theorem deep_periods (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap) (threshold depth size cost : ℝ),
      Recognizes route laps lower upper ∧ CriticalWindow route laps lower upper order threshold depth size cost ∧
      ∃ boundary > 0, Covers route laps lower upper threshold depth boundary := by
  obtain ⟨route, laps, recog⟩ := recognizes inputs.shape inputs.bias inputs.units
  obtain ⟨threshold, depth, size, cost, window⟩ := recog.atlas.critical_window inputs
  exact ⟨route, laps, threshold, depth, size, cost, recog, window,
    recog.covers inputs.shape inputs.bias threshold window.deep⟩

def Defeats (period bias : ℝ) (orbit : Set Plane) (other target : ℝ) (trace : Set Plane) :=
  other < period ∨ bias = target ∧ orbit = trace ∧ period = other

structure DeepPeak (fast slow : ℝ → ℝ) (fold height lower upper boundary : ℝ)
    (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop extends
    SharpFamily fast slow fold height lower upper labels biases periods minima traces where
  positive : 0 < boundary
  large : Tendsto labels (𝓝[>] 0) atTop
  comparisonNear : ∀ᶠ sample in nearby fast slow fold height lower upper,
    Deep fold height boundary sample.eps sample.trace →
      Defeats (periods sample.eps) (biases sample.eps) (traces sample.eps) sample.duration sample.bias sample.trace
  onlyNear : ∀ᶠ sample in nearby fast slow fold height lower upper, ∀ label > boundary,
    mark fold height (cubeRoot sample.eps) label ∈ sample.trace →
      Hyperbolic fast slow sample.eps sample.bias sample.trace sample.duration ∧
      (BiasCritical fast slow sample.eps sample.bias sample.trace sample.duration
        (mark fold height (cubeRoot sample.eps) label) ↔ label = labels sample.eps)

theorem deep_peak (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ boundary labels biases periods minima traces,
      DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces := by
  obtain ⟨route, laps, recog⟩ := recognizes inputs.shape inputs.bias inputs.units
  obtain ⟨labels, peaks⟩ := recog.atlas.window_peaks inputs
  obtain ⟨threshold, _, depth, deep, all⟩ := recog.atlas.peak_arc inputs peaks
  obtain ⟨boundary, pos, covers⟩ := recog.covers inputs.shape inputs.bias threshold deep
  have ready := (nearby_cluster inputs.shape inputs.bias).small.eventually all
  have scale := bracketed_scale (peaks.mono fun _ peak => Ioo_subset_Icc_self peak.inside)
  refine ⟨boundary, _, _, _, _, _, recog.atlas.sharp_family inputs peaks, pos, scale.recedes.comp cubeRoot_limit, ?_, ?_⟩
  · filter_upwards [ready, covers] with sample arc recover marked
    obtain ⟨label, big, hit⟩ := marked
    obtain ⟨mem, biasEq, traceEq, periodEq⟩ := recover _ big hit
    rcases eq_or_ne label (labels (cubeRoot sample.eps)) with rfl | ne
    · exact Or.inr ⟨biasEq, traceEq, periodEq⟩
    exact Or.inl (periodEq.symm.trans_lt (arc.beats label mem ne))
  filter_upwards [ready, covers] with sample arc recover label big hit
  obtain ⟨mem, biasEq, traceEq, periodEq⟩ := recover _ big hit
  rw [← biasEq, ← traceEq, ← periodEq]
  have projection := arc.projected label mem
  exact ⟨projection.hyperbolic, (projection.critical_iff inputs.shape inputs.bias arc.positive
    (arc.high.trans mem.1)).trans (arc.critical label mem)⟩

end LongestPeriod.Passage

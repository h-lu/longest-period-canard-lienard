module

public import Canard.RecoverAnchor
public import Canard.EscapeDomain

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Passage
open Competitor

def Represents {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (delta label bias : ℝ) (trace : Set Plane) (period : ℝ) :=
  biasAt laps delta label = bias ∧ route.traceAt laps delta label = trace ∧ route.periodAt laps delta label = period

structure Recognizes {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (lower upper : ℝ) : Prop where
  atlas : Atlas route laps
  captured : Captures fast slow fold height lower upper route.scale
  recovers : ∀ᶠ data in escaping, ∀ bias ∈ Icc lower upper, |bias| < route.scale * data.1 ^ 3 →
    ∀ orbit period, Cycle (field fast slow (data.1 ^ 3) bias) orbit period → mark fold height data.1 data.2 ∈ orbit →
      Represents route laps data.1 data.2 bias orbit period

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} {route : Route fast slow fold height}
  {laps : Plane → Lap}

theorem recognizes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap), Recognizes route laps lower upper := by
  obtain ⟨scale, _, small⟩ := captures shape control
  obtain ⟨route, laps, high, ⟨stops, paths, wide⟩, built⟩ := assemble_with_scale shape control units universal_scale scale
  refine ⟨route, laps, built, ?_, ?_⟩
  · intro along limits
    filter_upwards [small limits, limits.valid] with sample tiny valid
    exact tiny.trans_le (mul_le_mul_of_nonneg_right high valid.turns.positive.le)
  have recovers := wide.recover (route := route) shape control units universal_scale
  filter_upwards [recovers, built.unique shape control units, universal_scale.positive]
    with data all sole pos bias member tiny orbit period cycle hit
  obtain ⟨lap, anchor, eq⟩ := all bias member tiny orbit period cycle hit
  have equal : (laps data).bias = bias := (sole.2 lap anchor).1.trans eq
  have matching := sole.1.run.cycle
  rw [equal] at matching
  exact ⟨equal, matching.common cycle ((smooth_field shape.smooth control.smooth _ _).of_le (by simp))
    (sole.1.point pos) hit⟩

theorem shallow_marks (shape : H1 fast fold height) (control : H2 slow fold lower upper) {depth : ℝ}
    (positive : 0 < depth) : ∀ᶠ sample in nearby fast slow fold height lower upper, ∀ delta label,
      mark fold height delta label ∈ sample.trace → delta ^ 2 * label < depth := by
  have family := (nearby_cluster shape control).toFamily
  have dist : Tendsto (Sample.distance fast fold height) (nearby fast slow fold height lower upper) (𝓝 0) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
  have planar := squeeze_zero (fun sample : Sample => hausdorffDist_nonneg (s := sample.trace) (t := gamma fast fold height))
    (fun _ => le_max_right _ _) dist
  let region : Set Plane := {point | point.1 ≠ fold} ∪ {point | height - depth < point.2}
  have opened : IsOpen region := (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_snd)
  have covers : gamma fast fold height ⊆ region := by
    rintro _ (⟨pos, _, rfl⟩ | ⟨_, hit⟩)
    · by_cases same : pos = fold
      · exact Or.inr (by simpa only [mem_ofPred_eq, same, shape.top] using sub_lt_self height positive)
      exact Or.inl same
    exact Or.inr ((sub_lt_self _ positive).trans_eq (show _ = height from hit).symm)
  filter_upwards [(trace_criterion shape family planar).1 region opened covers] with sample close delta label hit
  exact (sub_lt_sub_iff_left height).mp ((close hit).resolve_left (fun ne => ne rfl))

theorem Recognizes.labels (recog : Recognizes route laps lower upper)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {property : Plane → Prop} (ready : ∀ᶠ data in escaping, property data) :
    ∃ threshold > 0, ∀ᶠ sample in nearby fast slow fold height lower upper, ∀ label > threshold,
      mark fold height (cubeRoot sample.eps) label ∈ sample.trace →
        property (cubeRoot sample.eps, label) ∧
        Represents route laps (cubeRoot sample.eps) label sample.bias sample.trace sample.duration := by
  obtain ⟨⟨width, threshold, depth⟩, ⟨wide, high, deep⟩, works⟩ := escaping_basis.eventually_iff.mp (ready.and recog.recovers)
  have limits := nearby_cluster shape control
  refine ⟨threshold, high, ?_⟩
  filter_upwards [limits.valid, recog.captured limits, shallow_marks shape control deep,
    (cubeRoot_limit.comp limits.small).eventually (Ioo_mem_nhdsGT wide)] with sample valid tiny shallow small label large hit
  have both := works (x := (cubeRoot sample.eps, label)) ⟨small, large,
    mul_pos (pow_pos small.1 2) (high.trans large), shallow _ _ hit⟩
  have all := both.2 sample.bias valid.member
  simp only [cubeRoot_cube valid.turns.positive] at all
  exact ⟨both.1, all tiny sample.trace sample.duration valid.turns.cycle hit⟩

end LongestPeriod.Passage

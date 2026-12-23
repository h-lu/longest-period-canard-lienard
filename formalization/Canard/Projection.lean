module

public import Canard.EscapeDomain

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {eps bases : Index → ℝ} {route : Route fast slow fold height} {laps : Plane → Lap}

structure Projected (route : Route fast slow fold height) (laps : Plane → Lap)
    (lower upper delta eps label : ℝ) : Prop where
  inside : biasAt laps delta label ∈ Ioo lower upper
  sole : route.Sole delta (height - delta ^ 2 * label) (laps (delta, label))
  chart : LabelChart fast slow fold height delta eps label (biasAt laps delta)
    (route.periodAt laps delta) (route.traceAt laps delta)
  hyperbolic : Hyperbolic fast slow eps (biasAt laps delta label) (route.traceAt laps delta label)
    (route.periodAt laps delta label)
  attracting : 0 ≤ weightedTime fast slow (deriv fast) fold height →
    Attracting fast slow eps (biasAt laps delta label) (route.traceAt laps delta label) (route.periodAt laps delta label)
  repelling : weightedTime fast slow (deriv fast) fold height < 0 →
    Repelling fast slow eps (biasAt laps delta label) (route.traceAt laps delta label) (route.periodAt laps delta label)

theorem Projected.derivative {delta epsilon label : ℝ} (projection : Projected route laps lower upper delta epsilon label) :
    ContDiffAt ℝ ∞ (biasAt laps delta) label ∧ deriv (biasAt laps delta) label ≠ 0 ∧
    ContDiffAt ℝ ∞ (route.periodAt laps delta) label := projection.chart.regular.self_of_nhds.2

theorem Assembled.projection (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ data in escaping, Projected route laps lower upper data.1 (data.1 ^ 3) data.2 := by
  filter_upwards [built.actual shape control units, built.unique shape control units,
    built.chart shape control units, built.stability shape control units] with data actual sole chart stable
  exact ⟨actual.1, sole, chart, stable.1, stable.2.1, stable.2.2⟩

theorem projection_domain (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap), Atlas route laps ∧
      ∃ width > 0, ∃ threshold > 0, ∃ depth > 0, ∀ delta ∈ Ioo 0 width, ∀ label > threshold,
        delta ^ 2 * label < depth → Projected route laps lower upper delta (delta ^ 3) label := by
  obtain ⟨route, laps, built⟩ := assemble shape control units universal_scale
  obtain ⟨⟨width, threshold, depth⟩, ⟨wide, high, deep⟩, works⟩ := escaping_basis.eventually_iff.mp
    (built.projection shape control units)
  refine ⟨route, laps, built, width, wide, threshold, high, depth, deep, ?_⟩
  intro delta pos label large short
  exact works (x := (delta, label)) ⟨pos, large, mul_pos (pow_pos pos.1 2) (high.trans large), short⟩

theorem escape_projection (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : ∀ᶠ idx in along, 0 < eps idx)
    (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap), Atlas route laps ∧
      CrossingFamily along fast slow fold height lower upper eps bases
        (fun idx => biasAt laps (cubeRoot (eps idx)) (bases idx))
        (fun idx => route.periodAt laps (cubeRoot (eps idx)) (bases idx))
        (fun idx => route.leftmost (cubeRoot (eps idx)) (laps (cubeRoot (eps idx), bases idx)))
        (fun idx => route.traceAt laps (cubeRoot (eps idx)) (bases idx)) ∧
      (∀ᶠ idx in along, Projected route laps lower upper (cubeRoot (eps idx)) (eps idx) (bases idx)) ∧
      ∃ terms, Central.Series fast slow route.cut terms ∧ ∀ order : ℕ,
        (fun idx => biasAt laps (cubeRoot (eps idx)) (bases idx) - Central.partialBias terms order (eps idx)) =O[along]
          (fun idx => eps idx ^ (order + 1)) := by
  have data : Scale along (cubeRoot ∘ eps) bases :=
    ⟨positive.mono fun _ pos => Real.rpow_pos_of_pos pos _, recedes, shallow⟩
  obtain ⟨route, laps, built⟩ := assemble shape control units universal_scale
  have selected := built.reindex data
  obtain ⟨terms, regular, error⟩ := selected.expansion shape control
  refine ⟨route, laps, built, selected.family shape control units positive, ?_, terms, regular, ?_⟩
  · filter_upwards [positive, data.toward.eventually (built.projection shape control units)] with idx pos main
    simpa only [Function.comp_apply, cubeRoot_cube pos] using main
  · intro order
    exact (error order).congr' (positive.mono fun idx pos => by simp only [Function.comp_apply, cubeRoot_cube pos]; rfl)
      (positive.mono fun idx pos => by simp only [Function.comp_apply, cubeRoot_cube pos])

end LongestPeriod.Passage

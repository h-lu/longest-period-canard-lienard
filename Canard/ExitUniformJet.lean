module

public import Canard.ExitJet

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Passage

theorem uniform_bias {property : ExitInput → ℝ → Prop} {window : Set ℝ} (compact : IsCompact window)
    (weaken : ∀ data, Monotone (property data))
    (localBound : ∀ initial ∈ window, ∃ bound : ℝ, ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput),
      0 < data.1 → property data bound) (factor : ℝ) :
    ∃ bound : ℝ, ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ initial ∈ window, ∀ bias : ℝ,
      |bias| ≤ factor * delta ^ 3 → property (delta, initial, bias) bound := by
  refine compact.induction_on (p := fun domain => ∃ bound : ℝ, ∀ᶠ delta : ℝ in 𝓝[>] 0,
    ∀ initial ∈ domain, ∀ bias : ℝ, |bias| ≤ factor * delta ^ 3 → property (delta, initial, bias) bound) ?_ ?_ ?_ ?_
  · exact ⟨0, Eventually.of_forall fun _ _ mem => (notMem_empty _ mem).elim⟩
  · rintro smaller larger subset ⟨bound, good⟩
    exact ⟨bound, good.mono fun _ valid initial mem => valid initial (subset mem)⟩
  · rintro first second ⟨left, good⟩ ⟨right, valid⟩
    refine ⟨max left right, ?_⟩
    filter_upwards [good, valid] with delta one two initial mem bias tiny
    rcases mem with hit | hit
    · exact weaken _ (le_max_left _ _) (one _ hit bias tiny)
    · exact weaken _ (le_max_right _ _) (two _ hit bias tiny)
  · intro initial mem
    obtain ⟨bound, near⟩ := localBound initial mem
    obtain ⟨radius, pos, works⟩ := Metric.eventually_nhds_iff.mp near
    refine ⟨ball initial radius, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pos), bound, ?_⟩
    have small : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    have tiny := (small.pow 3).const_mul factor
    rw [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at tiny
    filter_upwards [small.eventually (ball_mem_nhds _ pos), tiny.eventually_lt_const pos,
      eventually_mem_nhdsWithin] with delta withinBound narrow positive coord close bias fits
    refine works ?_ positive
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨withinBound, close, by rw [Real.dist_eq, sub_zero]; exact fits.trans_lt narrow⟩

structure ExitEstimates (fast slow : ℝ → ℝ) (fold radius : ℝ) (basis : Airy.Basis)
    (window : Set ℝ) (factor : ℝ) : Prop where
  realizes : ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ initial ∈ window, ∀ bias : ℝ, |bias| ≤ factor * delta ^ 3 →
    ∃ stop path, Departure fast slow fold delta bias (radius / delta) initial stop path ∧
      departureValue fast slow fold radius delta (initial, bias) = exitPair slow fold delta bias stop path
  mixed : ∃ bound : ℝ, ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ initial ∈ window, ∀ bias : ℝ, |bias| ≤ factor * delta ^ 3 →
    MixedControl 3 (departureValue fast slow fold radius delta) (initial, bias) bound
  pure : ∀ tolerance > 0, ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ initial ∈ window, ∀ bias : ℝ, |bias| ≤ factor * delta ^ 3 →
    PureControl basis 3 (departureValue fast slow fold radius delta) (initial, bias) tolerance

variable {fast slow : ℝ → ℝ} {fold height lower upper radius : ℝ}

theorem ExitZone.estimates (zone : ExitZone fast slow fold radius)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) {window : Set ℝ} (compact : IsCompact window)
    (factor : ℝ) : ExitEstimates fast slow fold radius basis window factor := by
  have charts := exit_chart shape control units basis zone.positive zone.zero_box.phi_pos
  constructor
  · have available := uniform_bias (property := fun data _ => |data.2.2| < 1/4 ∧ data.1 * |data.2.1| < radius)
      compact (fun _ => monotone_const) (fun initial _ => by
        refine ⟨0, ?_⟩
        have cont : Continuous fun data : ExitInput => data.1 * |data.2.1| := by fun_prop
        have width := (cont.tendsto (0, initial, 0)).eventually_lt_const (by simpa using zone.positive)
        have small := (continuous_snd.snd.abs.tendsto ((0, initial, 0) : ExitInput)).eventually_lt_const
          (show |(0 : ℝ)| < 1/4 by norm_num)
        exact (small.and width).mono (fun _ valid _ => valid)) factor
    obtain ⟨_, fits⟩ := available
    filter_upwards [fits, eventually_mem_nhdsWithin] with delta room width initial mem bias tiny
    obtain ⟨small, short⟩ := room initial mem bias tiny
    have box := zone.boxes _ _ width small.le
    obtain ⟨path, stop, solution⟩ := departure_exists shape control box ((lt_div_iff₀' width).mpr short)
    exact ⟨stop, path, solution, solution.value shape control box⟩
  · apply uniform_bias (property := fun data => MixedControl 3
      (departureValue fast slow fold radius data.1) data.2) compact _ _ factor
    · intro data left right order small
      exact ⟨small.1, fun index mem => (small.2 index mem).trans order⟩
    · intro initial _
      obtain ⟨_, _, chart⟩ := charts initial
      exact chart.mixed shape control zone 3
  · intro tolerance pos
    have localBound (initial : ℝ) (_ : initial ∈ window) : ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput),
        0 < data.1 → PureControl basis 3 (departureValue fast slow fold radius data.1) data.2 tolerance := by
      obtain ⟨_, _, chart⟩ := charts initial
      exact chart.pure shape control units basis zone 3 pos
    exact (uniform_bias (property := fun data _ => PureControl basis 3
        (departureValue fast slow fold radius data.1) data.2 tolerance) compact
      (fun _ => monotone_const) (fun initial mem => ⟨0, localBound initial mem⟩) factor).choose_spec

theorem uniform_exit_jet (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) :
    ∃ size > 0, ∀ radius ∈ Ioc 0 size, ∀ window : Set ℝ, IsCompact window → ∀ factor : ℝ,
      ExitEstimates fast slow fold radius basis window factor := by
  obtain ⟨size, pos, works⟩ := exit_zones shape control units
  exact ⟨size, pos, fun _ mem _ compact => (works _ mem).estimates shape control units basis compact⟩

end LongestPeriod.Passage

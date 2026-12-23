module

public import Canard.PeriodIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace LongestPeriod.Passage
open Blowup

def cubeRoot (eps : ℝ) := eps ^ (3 : ℝ)⁻¹

theorem cubeRoot_cube {eps : ℝ} (positive : 0 < eps) : cubeRoot eps ^ 3 = eps := by
  simpa [cubeRoot] using Real.rpow_inv_natCast_pow positive.le (by decide : (3 : ℕ) ≠ 0)

theorem cubeRoot_limit : Tendsto cubeRoot (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ pos => Real.rpow_pos_of_pos pos _⟩
  have cont : Continuous cubeRoot := Real.continuous_rpow_const (by norm_num)
  simpa [cubeRoot] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (cont.tendsto 0)

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {eps deltas bases : Index → ℝ} {route : Route fast slow fold height} {laps : Index → Lap}

structure CrossingFamily (along : Filter Index) (fast slow : ℝ → ℝ) (fold height lower upper : ℝ)
    (eps bases biases periods minima : Index → ℝ) (traces : Index → Set Plane) : Prop where
  actual : ∀ᶠ idx in along, biases idx ∈ Ioo lower upper ∧
    Cycle (field fast slow (eps idx) (biases idx)) (traces idx) (periods idx) ∧
    Marked fold height (cubeRoot (eps idx)) (bases idx) (traces idx) ∧
    IsLeast (Prod.fst '' traces idx) (minima idx)
  bias : Tendsto biases along (𝓝 0)
  leading : Tendsto (fun idx => eps idx * periods idx) along (𝓝 (slowTime fast slow fold height))
  weighted : ∀ weight : ℝ → ℝ, ContDiff ℝ 1 weight →
    Tendsto (fun idx => eps idx * periodIntegral (field fast slow (eps idx) (biases idx)) (traces idx)
      (periods idx) weight) along (𝓝 (weightedTime fast slow weight fold height))
  excursion : (fun idx => fold - minima idx) ~[along] (fun idx => √(2 * (cubeRoot (eps idx) ^ 2 * bases idx)))
  lifted : Tendsto (fun idx => hausdorffDist (liftSet fold height (eps idx) (traces idx))
    (liftedLimit fast fold height)) along (𝓝 0)
  planar : Tendsto (fun idx => hausdorffDist (traces idx) (gamma fast fold height)) along (𝓝 0)

theorem Assembled.family (built : Assembled along (cubeRoot ∘ eps) bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (positive : ∀ᶠ idx in along, 0 < eps idx) :
    CrossingFamily along fast slow fold height lower upper eps bases (fun idx => (laps idx).bias)
      (fun idx => route.period (cubeRoot (eps idx)) (laps idx))
      (fun idx => route.leftmost (cubeRoot (eps idx)) (laps idx)) (fun idx => route.orbit (cubeRoot (eps idx)) (laps idx)) := by
  obtain ⟨lifted, planar⟩ := built.hausdorff shape control units
  refine ⟨?_, built.passage.departure.biasSmall, (built.period_limit shape control units).congr' ?_,
    ?_, built.excursion shape control units, lifted.congr' ?_, planar⟩
  · filter_upwards [positive, built.actual shape control units] with idx pos result
    exact ⟨result.1, (show Cycle (field fast slow (eps idx) (laps idx).bias) _ _ by
      have sol := result.2.1
      simp only [Function.comp_apply, cubeRoot_cube pos] at sol
      exact sol), result.2.2⟩
  · filter_upwards [positive] with idx pos
    rw [Function.comp_apply, cubeRoot_cube pos]
  · intro weight regular
    apply (built.weighted_limit shape control units regular).congr'
    filter_upwards [positive] with idx pos
    rw [Function.comp_apply, cubeRoot_cube pos]
  · filter_upwards [positive] with idx pos
    rw [Function.comp_apply, cubeRoot_cube pos]

theorem escape_cycles (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : ∀ᶠ idx in along, 0 < eps idx)
    (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ biases periods minima traces, CrossingFamily along fast slow fold height lower upper eps bases
      biases periods minima traces ∧ ∃ cut > 0, ∃ terms, Central.Series fast slow cut terms ∧ ∀ order : ℕ,
        (fun idx => biases idx - Central.partialBias terms order (eps idx)) =O[along]
          (fun idx => eps idx ^ (order + 1)) := by
  have data : Scale along (cubeRoot ∘ eps) bases :=
    ⟨positive.mono fun _ pos => Real.rpow_pos_of_pos pos _, recedes, shallow⟩
  obtain ⟨route, laps, built⟩ := assemble shape control units data
  obtain ⟨terms, series, expansion⟩ := built.expansion shape control
  refine ⟨_, _, _, _, built.family shape control units positive, _, route.sections.positive, terms, series, ?_⟩
  intro order
  exact (expansion order).congr' (positive.mono fun idx pos => by simp only [Function.comp_apply, cubeRoot_cube pos])
    (positive.mono fun idx pos => by simp only [Function.comp_apply, cubeRoot_cube pos])

theorem vdp_escape_cycles (positive : ∀ᶠ idx in along, 0 < eps idx) (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ biases periods minima traces, CrossingFamily along cubic id (-1) (1/6) (-1/2) (1/2) eps bases
      biases periods minima traces ∧ Tendsto (fun idx => eps idx * periods idx) along (𝓝 (9/8)) ∧
      (∀ᶠ idx in along, biases idx < 0) ∧
      (fun idx => biases idx - (-eps idx - 12 * eps idx ^ 2)) =O[along] (fun idx => eps idx ^ 3) := by
  obtain ⟨biases, periods, minima, traces, family, cut, length, terms, series, expansion⟩ :=
    escape_cycles cubic_shape vdp_bias vdp_units positive recedes shallow
  refine ⟨biases, periods, minima, traces, family, by simpa only [vdp_slowTime] using family.leading, ?_, ?_⟩
  · filter_upwards [positive, family.actual] with idx pos actual
    exact lt_of_not_ge fun nonneg => vdp_no_cycle pos nonneg _ actual.2.1
  · simpa only [series.vdp_second length] using expansion 2

theorem sample_scale : Scale (𝓝[>] (0 : ℝ)) cubeRoot (fun eps => (cubeRoot eps)⁻¹) := by
  refine ⟨cubeRoot_limit.eventually self_mem_nhdsWithin, cubeRoot_limit.inv_tendsto_nhdsGT_zero,
    (cubeRoot_limit.mono_right nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [cubeRoot_limit.eventually self_mem_nhdsWithin] with eps pos
  have positive : 0 < cubeRoot eps := pos
  field_simp

theorem cycles_exist (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ (biases periods : ℝ → ℝ) (traces : ℝ → Set Plane), (∀ᶠ eps : ℝ in 𝓝[>] 0, biases eps ∈ Ioo lower upper ∧
      Cycle (field fast slow eps (biases eps)) (traces eps) (periods eps)) ∧
      Tendsto biases (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun eps => eps * periods eps) (𝓝[>] 0) (𝓝 (slowTime fast slow fold height)) ∧
      Tendsto (fun eps => hausdorffDist (liftSet fold height eps (traces eps)) (liftedLimit fast fold height))
        (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun eps => hausdorffDist (traces eps) (gamma fast fold height)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨biases, periods, minima, traces, family, _⟩ := escape_cycles (eps := id) shape control units
    eventually_mem_nhdsWithin sample_scale.recedes sample_scale.shallow
  exact ⟨biases, periods, traces, family.actual.mono fun _ result => ⟨result.1, result.2.1⟩, family.bias,
    family.leading, family.lifted, family.planar⟩

end LongestPeriod.Passage

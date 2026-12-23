module

public import Canard.ShallowTime

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary coeff : ℝ}
  {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}

theorem second_period (expansion :
    (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0] (fun _ => (1 : ℝ))) :
    Tendsto (fun eps => (eps * periods eps - slowTime fast slow fold height) / cubeRoot eps ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (jumpTime fast slow fold height * Airy.airyPole)) := by
  have small := cubeRoot_limit.mono_right nhdsWithin_le_nhds
  have loss := ((isBigO_refl cubeRoot (𝓝[>] 0)).mul expansion).trans_tendsto (by simpa using small)
  have fine := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp cubeRoot_limit.inv_tendsto_nhdsGT_zero
  have log : Tendsto (fun eps => cubeRoot eps * logWidth (cubeRoot eps)) (𝓝[>] 0) (𝓝 0) := by
    exact fine.congr fun eps => by simp [logWidth, div_inv_eq_mul, mul_comm]
  have model := (loss.add (log.const_mul (jumpTime fast slow fold height * foldCorrection fast slow fold -
    deriv (density slow 0) fold))).add_const (jumpTime fast slow fold height * Airy.airyPole)
  rw [mul_zero, add_zero, zero_add] at model
  refine model.congr' ?_
  filter_upwards [self_mem_nhdsWithin, cubeRoot_limit.eventually self_mem_nhdsWithin]
    with eps pos (width : 0 < cubeRoot eps)
  dsimp only [periodModel]
  field_simp
  linear_combination periods eps * cubeRoot_cube pos

theorem shallow_loses (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < boundary) (expansion :
      (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0] (fun _ => (1 : ℝ))) :
    ∀ᶠ sample in nearby fast slow fold height lower upper, periods sample.eps ≤ sample.duration →
      Deep fold height boundary sample.eps sample.trace := by
  obtain ⟨gain, before, early⟩ := shallow_period shape control units pos
  have limits := shallow_cluster shape control boundary
  have loss : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      sample.duration < periods sample.eps := by
    filter_upwards [limits.valid, early, limits.small.eventually ((second_period expansion).eventually_const_lt before)]
      with sample valid upper greater
    have better := (lt_div_iff₀ (pow_pos valid.delta_pos 2)).mp greater
    apply lt_of_mul_lt_mul_left _ valid.turns.positive.le
    exact upper.trans_lt (by linarith only [better])
  exact (eventually_inf_principal.mp loss).mono fun _ short long => Classical.byContradiction fun no =>
    long.not_gt (short no)

theorem DeepPeak.beats_near (peak : DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces)
    (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∀ᶠ sample in nearby fast slow fold height lower upper,
      Defeats (periods sample.eps) (biases sample.eps) (traces sample.eps) sample.duration sample.bias sample.trace := by
  filter_upwards [peak.comparisonNear, shallow_loses inputs.shape inputs.bias inputs.units peak.positive
    (peak.period_expansion inputs)] with sample comparison deep
  rcases lt_or_ge sample.duration (periods sample.eps) with short | long
  · exact Or.inl short
  exact comparison (deep long)

theorem DeepPeak.global (peak : DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces)
    (inputs : LocalData fast slow fold height lower upper 0 coeff) (gaps : Gaps fast slow fold height lower) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration →
      Defeats (periods eps) (biases eps) (traces eps) duration bias trace := by
  have wins := localizes (property := fun eps bias trace duration =>
    Defeats (periods eps) (biases eps) (traces eps) duration bias trace)
    inputs.shape inputs.bias gaps (periods := periods) peak.leading (peak.beats_near inputs)
  filter_upwards [wins] with eps best bias member trace duration cycle
  exact (lt_or_ge duration (periods eps)).elim Or.inl (best bias member trace duration cycle)

end LongestPeriod.Passage

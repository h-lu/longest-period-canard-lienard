module

public import Canard.PulseWindow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

structure Localized {Index : Type*} (along : Filter Index) (bases caps : Index → ℝ)
    (family : Index → ℝ → ℝ) (value : ℝ) : Prop where
  left : Tendsto (fun idx => leftWidth (bases idx) (caps idx)) along atTop
  right : Tendsto (fun idx => depthPower (bases idx)) along atTop
  regular : ∀ᶠ idx in along, ContinuousOn (family idx) (pulseWindow (bases idx) (caps idx))
  tail : ∃ size > 0, ∃ decay > 0, ∀ᶠ idx in along, ∀ point ∈ pulseWindow (bases idx) (caps idx),
    |family idx point| ≤ size * Real.exp (-(decay * |point|))
  uniform : ∀ radius > 0, TendstoUniformlyOn family (fun point => value * Equator.bell point) along (Icc (-radius) radius)

structure TestWeight {Index : Type*} (along : Filter Index) (bases caps : Index → ℝ)
    (weights : Index → ℝ → ℝ) (value : ℝ) : Prop where
  regular : ∀ᶠ idx in along, ContinuousOn (weights idx) (Icc (-(caps idx)) 0)
  bounded : ∃ size > 0, ∀ᶠ idx in along, ∀ level ∈ Icc (-(caps idx)) 0, |weights idx level| ≤ size
  limit : ∀ sub ≤ along, ∀ samples : Index → ℝ, ∀ point, Tendsto samples sub (𝓝 point) →
    Tendsto (fun idx => weights idx (localLevel (bases idx) (samples idx))) sub (𝓝 value)

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper eta value : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths weights family : Index → ℝ → ℝ}

theorem Localized.future (core : Localized along bases caps family value) :
    Tendsto (fun idx => ∫ point in (0 : ℝ)..depthPower (bases idx), family idx point) along (𝓝 (value * √2)) := by
  obtain ⟨size, pos, decay, good, event⟩ := core.tail
  have sub : ∀ᶠ idx in along, Icc 0 (depthPower (bases idx)) ⊆ pulseWindow (bases idx) (caps idx) :=
    (core.left.eventually_ge_atTop 0).mono fun _ le => Icc_subset_Icc_left (neg_nonpos.mpr le)
  apply integral_exhaustion core.right good pos.le (continuous_const.mul Equator.bell_continuous) _ _ _ (right_bell_limit value)
  · exact (core.regular.and sub).mono fun _ facts => facts.1.mono facts.2
  · filter_upwards [event, sub] with idx tail subset
    intro point mem
    simpa only [abs_of_nonneg mem.1] using tail point (subset mem)
  · exact fun radius big => (core.uniform radius big).mono (Icc_subset_Icc_left (neg_nonpos.mpr big.le))

theorem Localized.past (core : Localized along bases caps family value) :
    Tendsto (fun idx => ∫ point in (-(leftWidth (bases idx) (caps idx)))..0, family idx point)
      along (𝓝 (value * √2)) := by
  obtain ⟨size, pos, decay, good, event⟩ := core.tail
  have sub : ∀ᶠ idx in along, MapsTo Neg.neg (Icc 0 (leftWidth (bases idx) (caps idx)))
      (pulseWindow (bases idx) (caps idx)) := by
    filter_upwards [core.right.eventually_ge_atTop 0] with idx le
    exact fun _ mem => ⟨neg_le_neg mem.2, (neg_nonpos.mpr mem.1).trans le⟩
  let flipped := fun idx point => family idx (-point)
  have cont : Continuous (fun point => value * Equator.bell (-point)) :=
    continuous_const.mul (Equator.bell_continuous.comp continuous_neg)
  have reg : ∀ᶠ idx in along, ContinuousOn (flipped idx) (Icc 0 (leftWidth (bases idx) (caps idx))) :=
    (core.regular.and sub).mono fun _ facts => facts.1.comp continuous_neg.continuousOn facts.2
  have small : ∀ᶠ idx in along, ∀ point ∈ Icc 0 (leftWidth (bases idx) (caps idx)),
      |flipped idx point| ≤ size * Real.exp (-(decay * point)) := by
    filter_upwards [event, sub] with idx tail subset
    intro point mem
    simpa only [abs_neg, abs_of_nonneg mem.1, flipped] using tail _ (subset mem)
  have uniform (radius : ℝ) (big : 0 < radius) : TendstoUniformlyOn flipped
      (fun point => value * Equator.bell (-point)) along (Icc 0 radius) := by
    apply ((core.uniform radius big).comp Neg.neg).mono
    exact fun _ mem => ⟨neg_le_neg mem.2, (neg_nonpos.mpr mem.1).trans big.le⟩
  simpa only [flipped, intervalIntegral.integral_comp_neg, neg_zero] using
    integral_exhaustion core.left good pos.le cont reg small uniform (left_bell_limit value)

def weightedPulse (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (weight : ℝ → ℝ) (point : ℝ) :=
  weight (localLevel base point) * localPulse fast slow fold delta bias cap base point

theorem Entrance.localized (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (test : TestWeight along bases caps weights value) :
    Localized along bases caps (fun idx => weightedPulse fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (weights idx)) value := by
  refine ⟨entrance.escape.left_growth, entrance.escape.right_growth, ?_, ?_, ?_⟩
  · filter_upwards [entrance.local_regular shape control, test.regular, entrance.escape.interior] with idx reg cont valid
    exact (cont.comp (show ContinuousOn (localLevel (bases idx)) _ by unfold localLevel; fun_prop)
      (pulse_maps valid.1)).mul reg
  · obtain ⟨small, low, large, high, event⟩ := entrance.variation shape control
    obtain ⟨size, pos, bounded⟩ := test.bounded
    refine ⟨size * (2 * Real.exp (4 * small)), by positivity, small / 2, half_pos low, ?_⟩
    filter_upwards [event, bounded, entrance.escape.interior] with idx bounds bound valid
    intro point mem
    rw [weightedPulse, abs_mul, mul_assoc size]
    exact mul_le_mul (bound _ (pulse_maps valid.1 mem)) (pulse_envelope bounds valid.1 low mem) (abs_nonneg _) pos.le
  · intro radius large
    apply uniform_of_selection isCompact_Icc (continuous_const.mul Equator.bell_continuous).continuousOn
    intro sub finer _ points active point _ tends
    have pulse := ((entrance.mono finer).pulse_uniform shape control units large).tendsto_comp
      Equator.bell_continuous.continuousWithinAt (tendsto_nhdsWithin_iff.mpr ⟨tends, active⟩)
    exact (test.limit sub finer points point tends).mul pulse

end LongestPeriod.Passage

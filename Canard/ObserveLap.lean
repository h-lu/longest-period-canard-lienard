module

public import Canard.RegularObservation
public import Canard.CycleCost

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow weight path : ℝ → ℝ}
  {fold height lower upper cap base bound delta bias stop : ℝ} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Index → Lap}

theorem observe_fold (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < delta)
    (box : FoldBox fast slow fold delta bias cap) (out : ExitBox fast slow fold delta bias bound)
    (regular : Continuous weight) :
    Observed (field fast slow (delta ^ 3) bias) (arc fold height delta bias path (Icc (-cap) stop))
      (endpoint fold height delta path (-cap)) (endpoint fold height delta path stop)
      (delta⁻¹ * elapsed slow fold delta bias path (-cap) stop) (scaled (delta ^ 3) weight)
      (cost slow weight fold delta bias path (-cap) stop) := by
  have safe (time : ℝ) (mem : time ∈ Icc (-cap) stop) : 0 < speed slow fold (inner delta bias) (path time) := by
    rcases le_total time 0 with earlier | later
    · exact crossing.regular box ⟨mem.1, earlier⟩
    · exact (show (0 : ℝ) < 1/2 by norm_num).trans_le (out.drift _ (exit.bounded ⟨later, mem.2⟩)).1
  have cont := integrand_continuous control regular (HasDerivAt.continuousOn (combined_equation crossing exit)) safe
  have value (level : ℝ) : reading height (inner delta bias) (endpoint fold height delta path level) = level := by
    simp [reading, inner, endpoint, mul_div_cancel_left₀ _ (pow_ne_zero 2 positive.ne')]
  have smooth := control.smooth.continuous
  rw [cost, ← intervalIntegral.integral_const_mul]
  refine (physical_segment crossing exit shape control positive box out).observe
    (coord := reading height (inner delta bias)) (velocity := velocity slow (inner delta bias))
    (value _) (value _) (continuousOn_const.mul cont) (by unfold velocity; fun_prop) ?_ ?_
  · intro full time diff
    apply (((((second_change _ full time diff).sub_const height).div_const (delta ^ 2)).sub_const 0).div_const
      1).congr_deriv
    simp only [velocity, field, inner]
    field_simp
  · rintro _ ⟨level, mem, rfl⟩
    dsimp only
    rw [(position_read (data := inner delta bias) (height := height) positive zero_lt_one level (path level)).1]
    refine ⟨mem, ?_⟩
    have nonzero := (safe level mem).ne'
    simp only [integrand, weighted, scaled, density, velocity, speed, position, inner] at nonzero ⊢
    field_simp

theorem Assembled.observe (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : Continuous weight) :
    ∀ᶠ idx in along, let lap := laps idx; let delta := deltas idx
      let initial := Central.point fast (delta ^ 3) route.cut (lap.center route.cut)
      Observed (field fast slow (delta ^ 3) lap.bias) (route.orbit delta lap) initial initial
        (route.period delta lap) (scaled (delta ^ 3) weight) (route.slowCost weight delta lap) := by
  have small := built.passage.departure.biasSmall.abs
  rw [abs_zero] at small
  filter_upwards [built.runs, built.scale.positive, built.passage.entrance.solutions,
    built.passage.departure.solutions, built.passage.entrance.boxes, built.passage.departure.boxes,
    built.passage.entrance.depth, built.passage.fixed,
    small.eventually (ge_mem_nhds route.sections.middlePart.box.positive),
    small.eventually (ge_mem_nhds route.sections.rightPart.box.positive)]
    with idx run pos crossing exit box out depth fixed left right
  have positive := pow_pos pos 3
  have cont := scaled_continuous (deltas idx ^ 3) regular
  have center := run.circuit.closed.segment.observe shape route.corridor.toBand positive regular
  have before := run.circuit.legs.first.observe_backward route.sections.middlePart.box control positive left
    route.sections.middlePart.window.long regular
  have after := run.circuit.legs.last.observe route.sections.rightPart.box positive right
    route.sections.rightPart.window.long regular
  have up := observe_fold crossing exit shape control pos box out regular
  simp only [endpoint, mul_neg, depth, ← sub_eq_add_neg, exit.last, fixed] at up
  have jump := run.jump.observe shape regular
  rw [neg_neg, ← run.circuit.closed.firstAt] at before
  rw [← run.circuit.closed.lastAt] at after
  exact center.append ((before.append (up.append jump cont) cont).append after cont) cont

theorem Assembled.integral_eq (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : Continuous weight) :
    ∀ᶠ idx in along, let lap := laps idx; let delta := deltas idx
      ∀ full : ℝ → Plane, Solves (field fast slow (delta ^ 3) lap.bias) full → range full = route.orbit delta lap →
        delta ^ 3 * (∫ time in (0 : ℝ)..route.period delta lap, weight (full time).1) =
          route.slowCost weight delta lap := by
  filter_upwards [built.observe shape control regular] with idx obs
  intro lap delta full sol covers
  rw [← intervalIntegral.integral_const_mul]
  exact obs.full_period ((smooth_field shape.smooth control.smooth _ _).of_le (by simp)) sol covers

end LongestPeriod.Passage

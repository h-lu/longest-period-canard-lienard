module

public import Canard.FoldLimit

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace LongestPeriod

def TraceSegment (rhs : Plane → Plane) (trace : Set Plane) (entry leave : Plane) (duration : ℝ) : Prop :=
  0 < duration ∧ ∃ trajectory : ℝ → Plane, Follows rhs trajectory (Icc 0 duration) ∧
    trajectory 0 = entry ∧ trajectory duration = leave ∧ trajectory '' Icc 0 duration = trace

variable {rhs : Plane → Plane} {curve : ℝ → Plane} {rate : ℝ → ℝ} {start stop : ℝ}

theorem time_change (order : start < stop) (regular : ContinuousOn rate (Icc start stop))
    (positive : ∀ level ∈ Icc start stop, 0 < rate level)
    (diff : ∀ level ∈ Icc start stop, HasDerivAt curve (rate level • rhs (curve level)) level) :
    TraceSegment rhs (curve '' Icc start stop) (curve start) (curve stop) (∫ level in start..stop, rate level) := by
  let clipped := fun level => rate (projIcc start stop order.le level)
  have continuous : Continuous clipped := regular.comp_continuous continuous_projIcc.subtype_val
    (fun level => (projIcc start stop order.le level).property)
  have pos (level : ℝ) : 0 < clipped level := positive _ (projIcc start stop order.le level).property
  have same : EqOn clipped rate (Icc start stop) := by
    intro level inside
    simp [clipped, projIcc_of_mem order.le inside]
  let forward := fun level => ∫ time in start..level, clipped time
  have deriv (level : ℝ) : HasDerivAt forward (clipped level) level :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      (continuous.stronglyMeasurableAtFilter _ _) continuous.continuousAt
  have cont : Continuous forward := continuous_iff_continuousAt.mpr fun _ => (deriv _).continuousAt
  have inc : StrictMono forward := strictMono_of_deriv_pos fun time => (deriv time).deriv.symm ▸ pos time
  have begins : forward start = 0 := intervalIntegral.integral_same
  have ends : forward stop = ∫ level in start..stop, rate level :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le order.le]; exact same)
  let backward := Function.invFunOn forward (Icc (start - 1) (stop + 1))
  have inverse := clock_inverse (show start - 1 ≤ stop + 1 by linarith) cont
    (fun time _ => deriv time) (fun time _ => pos time)
  have cancel (level : ℝ) (member : level ∈ Icc start stop) : backward (forward level) = level :=
    inverse.direct ⟨by linarith [member.1], by linarith [member.2]⟩
  have onto : SurjOn forward (Icc start stop) (Icc (forward start) (forward stop)) :=
    intermediate_value_Icc order.le cont.continuousOn
  have equality : backward '' Icc (forward start) (forward stop) = Icc start stop := by
    apply Subset.antisymm
    · rintro _ ⟨time, inside, rfl⟩
      obtain ⟨level, mem, rfl⟩ := onto inside
      rwa [cancel level mem]
    · exact (show LeftInvOn backward forward (Icc start stop) from fun _ mem => cancel _ mem).surjOn
        inc.monotone.mapsTo_Icc
  rw [← ends]
  refine ⟨begins.symm.trans_lt (inc order), curve ∘ backward, ?_, ?_, ?_, ?_⟩
  · intro time member
    obtain ⟨level, inside, rfl⟩ := onto (by rwa [begins])
    have active : forward level ∈ Ioo (forward (start - 1)) (forward (stop + 1)) :=
      ⟨inc (by linarith [inside.1]), inc (by linarith [inside.2])⟩
    have back : HasDerivAt backward (clipped (backward (forward level)))⁻¹ (forward level) := inverse.derivative _ active
    have member' : backward (forward level) ∈ Icc start stop := by rwa [cancel level inside]
    apply ((diff _ member').scomp _ back).congr_deriv
    rw [same member', inv_smul_smul₀ (positive _ member').ne']
    rfl
  · rw [Function.comp_apply, ← begins, cancel start (left_mem_Icc.mpr order.le)]
  · rw [Function.comp_apply, cancel stop (right_mem_Icc.mpr order.le)]
  · rw [Set.image_comp, ← begins, equality]

namespace Passage

def elapsed (slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (start stop : ℝ) :=
  ∫ level in start..stop, (speed slow fold (inner delta bias) (path level))⁻¹

def endpoint (fold height delta : ℝ) (path : ℝ → ℝ) (level : ℝ) : Plane :=
  (fold + delta * path level, height + delta ^ 2 * level)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base bound : ℝ}

theorem EquationOn.physical (eq : EquationOn fast slow fold (inner delta bias) path (Icc start stop))
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < delta) (order : start < stop)
    (regular : ∀ level ∈ Icc start stop, 0 < speed slow fold (inner delta bias) (path level)) :
    TraceSegment (field fast slow (delta ^ 3) bias) (arc fold height delta bias path (Icc start stop))
      (endpoint fold height delta path start) (endpoint fold height delta path stop)
      (delta⁻¹ * elapsed slow fold delta bias path start stop) := by
  have trace : arc fold height delta bias path (Icc start stop) = endpoint fold height delta path '' Icc start stop := by
    simp [arc, position, inner]
    rfl
  rw [trace, elapsed, ← intervalIntegral.integral_const_mul]
  apply time_change order
  · have cont := HasDerivAt.continuousOn eq
    have smooth := control.smooth.continuous
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ (fun _ mem => (regular _ mem).ne'))
    unfold speed inner; fun_prop
  · exact fun _ mem => mul_pos (inv_pos.mpr positive) (inv_pos.mpr (regular _ mem))
  · intro level member
    have first := ((eq level member).const_mul delta).const_add fold
    have second := ((hasDerivAt_id' level).const_mul (delta ^ 2)).const_add height
    apply (first.prodMk second).congr_deriv
    have drift := (regular _ member).ne'
    have relation := fast_equation shape (inner delta bias) level (path level)
    simp only [inner, position, one_mul, zero_add] at relation
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, field, endpoint, relation, slope, inner]
      ring_nf
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul, field, endpoint, mul_one]
      change delta ^ 2 = delta⁻¹ * (speed slow fold (inner delta bias) (path level))⁻¹ *
        (delta ^ 3 * speed slow fold (inner delta bias) (path level))
      field_simp

theorem physical_segment (crossing : Crossing fast slow fold delta bias cap base path)
    (exit : Departure fast slow fold delta bias bound (path 0) stop path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < delta)
    (box : FoldBox fast slow fold delta bias cap) (out : ExitBox fast slow fold delta bias bound) :
    TraceSegment (field fast slow (delta ^ 3) bias) (arc fold height delta bias path (Icc (-cap) stop))
      (endpoint fold height delta path (-cap)) (endpoint fold height delta path stop)
      (delta⁻¹ * elapsed slow fold delta bias path (-cap) stop) := by
  have order := (neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2)).trans_lt exit.pos
  apply (combined_equation crossing exit).physical shape control positive order
  intro level mem
  rcases le_total level 0 with earlier | later
  · exact crossing.regular box ⟨mem.1, earlier⟩
  · exact (show (0 : ℝ) < 1/2 by norm_num).trans_le (out.drift _ (exit.bounded ⟨later, mem.2⟩)).1

end Passage
end LongestPeriod

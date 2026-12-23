module

public import Canard.PassageScale
public import Canard.Exclusion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

structure IncreasingClock (forward backward rate : ℝ → ℝ) (start stop : ℝ) : Prop where
  increasing : StrictMonoOn forward (Icc start stop)
  direct : LeftInvOn backward forward (Icc start stop)
  inverse : RightInvOn backward forward (Icc (forward start) (forward stop))
  maps : MapsTo backward (Icc (forward start) (forward stop)) (Icc start stop)
  regular : ContinuousOn backward (Icc (forward start) (forward stop))
  derivative : ∀ reading ∈ Ioo (forward start) (forward stop),
    HasDerivAt backward (rate (backward reading))⁻¹ reading

theorem clock_inverse {forward rate : ℝ → ℝ} {start stop : ℝ} (order : start ≤ stop)
    (continuous : Continuous forward)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt forward (rate time) time)
    (positive : ∀ time ∈ Icc start stop, 0 < rate time) :
    IncreasingClock forward (Function.invFunOn forward (Icc start stop)) rate start stop := by
  have mono : StrictMonoOn forward (Icc start stop) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := rate) (convex_Icc ..) continuous.continuousOn
      (fun time member => (diff time (interior_subset member)).hasDerivWithinAt)
      (fun time member => positive time (interior_subset member))
  have covers : SurjOn forward (Icc start stop) (Icc (forward start) (forward stop)) :=
    intermediate_value_Icc order continuous.continuousOn
  have maps : MapsTo (Function.invFunOn forward (Icc start stop))
      (Icc (forward start) (forward stop)) (Icc start stop) :=
    fun _ member => Function.invFunOn_mem (covers member)
  have inverse := covers.rightInvOn_invFunOn
  have reg := continuous_branch isCompact_Icc continuous mono.injOn maps (fun _ member => inverse member)
  refine ⟨mono, mono.injOn.leftInvOn_invFunOn, inverse, maps, reg, ?_⟩
  intro reading member
  have inside := maps (Ioo_subset_Icc_self member)
  have near := Icc_mem_nhds member.1 member.2
  exact HasDerivAt.of_local_left_inverse (reg.continuousAt near) (diff _ inside) (positive _ inside).ne'
    (Eventually.mono near fun _ belongs => inverse belongs)

namespace Passage

def epsilon (data : Parameters) := data.1 ^ 3 * data.2.2.2

def position (fold height : ℝ) (data : Parameters) (clock coord : ℝ) : Plane :=
  (fold + data.1 * coord, height + data.1 ^ 2 * (data.2.2.1 + data.2.2.2 * clock))

def reading (height : ℝ) (data : Parameters) (point : Plane) :=
  ((point.2 - height) / data.1 ^ 2 - data.2.2.1) / data.2.2.2

def coordinate (fold : ℝ) (data : Parameters) (point : Plane) := (point.1 - fold) / data.1

def velocity (slow : ℝ → ℝ) (data : Parameters) (point : Plane) := data.1 * (data.2.1 - slow point.1)

variable {fast slow : ℝ → ℝ} {fold height start stop : ℝ} {data : Parameters}
  {trajectory : ℝ → Plane}

theorem read_position (width : 0 < data.1) (rate : 0 < data.2.2.2) (point : Plane) :
    position fold height data (reading height data point) (coordinate fold data point) = point := by
  simp [position, reading, coordinate, mul_div_cancel₀ _ width.ne', mul_div_cancel₀ _ rate.ne',
    mul_div_cancel₀ _ (pow_ne_zero 2 width.ne')]

theorem position_read (width : 0 < data.1) (rate : 0 < data.2.2.2) (clock coord : ℝ) :
    reading height data (position fold height data clock coord) = clock ∧
    coordinate fold data (position fold height data clock coord) = coord := by
  simp [position, reading, coordinate, mul_div_cancel_left₀ _ width.ne', mul_div_cancel_left₀ _ rate.ne',
    mul_div_cancel_left₀ _ (pow_ne_zero 2 width.ne')]

theorem fast_equation (shape : H1 fast fold height) (data : Parameters) (clock coord : ℝ) :
    (position fold height data clock coord).2 - fast (position fold height data clock coord).1 =
      data.1 ^ 2 * numerator fast fold data clock coord := by
  simp only [position, numerator, shape.fold_expand]
  ring

theorem reading_diff (width : 0 < data.1) (rate : 0 < data.2.2.2)
    (solution : Solves (field fast slow (epsilon data) data.2.1) trajectory) (time : ℝ) :
    HasDerivAt (reading height data ∘ trajectory) (velocity slow data (trajectory time)) time := by
  apply (((((solution.vertical time).sub_const height).div_const (data.1 ^ 2)).sub_const data.2.2.1).div_const
    data.2.2.2).congr_deriv
  unfold epsilon velocity
  field_simp

theorem reading_inverse (width : 0 < data.1) (rate : 0 < data.2.2.2)
    (solution : Solves (field fast slow (epsilon data) data.2.1) trajectory)
    (order : start ≤ stop) (positive : ∀ time ∈ Icc start stop, slow (trajectory time).1 < data.2.1)
    (height : ℝ) :
    IncreasingClock (reading height data ∘ trajectory)
      (Function.invFunOn (reading height data ∘ trajectory) (Icc start stop))
      (velocity slow data ∘ trajectory) start stop := by
  refine clock_inverse order ?_ (fun time _ => reading_diff width rate solution time) ?_
  · exact continuous_iff_continuousAt.mpr fun time => (reading_diff width rate solution time).continuousAt
  · exact fun time member => mul_pos width (sub_pos.mpr (positive time member))

theorem equation_of_trajectory (shape : H1 fast fold height) (width : 0 < data.1) (rate : 0 < data.2.2.2)
    (solution : Solves (field fast slow (epsilon data) data.2.1) trajectory)
    (order : start ≤ stop) (positive : ∀ time ∈ Icc start stop, slow (trajectory time).1 < data.2.1) :
    let forward := reading height data ∘ trajectory
    let backward := Function.invFunOn forward (Icc start stop)
    let scaled := coordinate fold data ∘ trajectory ∘ backward
    EquationOn fast slow fold data scaled (Ioo (forward start) (forward stop)) ∧
    (∀ clock ∈ Icc (forward start) (forward stop),
      position fold height data clock (scaled clock) = trajectory (backward clock)) ∧
    ∀ clock ∈ Ioo (forward start) (forward stop), HasDerivAt (fun point => epsilon data * backward point)
      (data.1 ^ 2 * data.2.2.2 / speed slow fold data (scaled clock)) clock := by
  intro forward backward scaled
  have inverse := reading_inverse width rate solution order positive height
  have original (clock : ℝ) (member : clock ∈ Icc (forward start) (forward stop)) :
      position fold height data clock (scaled clock) = trajectory (backward clock) := by
    have equal := read_position (fold := fold) (height := height) width rate (trajectory (backward clock))
    have right : reading height data (trajectory (backward clock)) = clock := inverse.inverse member
    rw [right] at equal
    exact equal
  have speedEq (clock : ℝ) (member : clock ∈ Icc (forward start) (forward stop)) :
      (velocity slow data ∘ trajectory) (backward clock) = data.1 * speed slow fold data (scaled clock) := by
    change velocity slow data (trajectory (backward clock)) = _
    rw [← original clock member]
    rfl
  refine ⟨?_, original, ?_⟩
  · intro clock member
    have inside := Ioo_subset_Icc_self member
    have step := ((solution.horizontal (backward clock)).sub_const fold).div_const data.1
    have change : HasDerivAt backward (data.1 * speed slow fold data (scaled clock))⁻¹ clock := by
      rw [← speedEq clock inside]
      exact inverse.derivative clock member
    apply (step.comp clock change).congr_deriv
    have eq := fast_equation shape data clock (scaled clock)
    rw [original clock inside] at eq
    rw [eq, slope, mul_inv]
    field_simp
  · intro clock member
    have inside := Ioo_subset_Icc_self member
    have change : HasDerivAt backward (data.1 * speed slow fold data (scaled clock))⁻¹ clock := by
      rw [← speedEq clock inside]
      exact inverse.derivative clock member
    apply (change.const_mul _).congr_deriv
    rw [epsilon, mul_inv]
    field_simp

end Passage
end LongestPeriod

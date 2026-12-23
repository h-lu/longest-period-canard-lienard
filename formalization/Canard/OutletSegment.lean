module

public import Canard.OutletPartials

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Outlet

def image (arc : Map) (start : ℝ) (data : Plane) :=
  (fun level => ((arc data level).1, level)) '' Icc start data.1

variable {fast slow jump : ℝ → ℝ} {fold height lower upper start port delta beyond : ℝ}
  {data : Plane} {arc : Map} {channel : Jump.Channel fast slow height port beyond}
  (valid : Valid fast slow start port delta arc data)
include valid

theorem Valid.stroke : StrokeAt fast slow start port delta data.2 data.1 (fun level => (arc data level).1) :=
  ⟨valid.order, congrArg Prod.fst valid.terminal, valid.safe,
    fun _ mem => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (valid.equation _ mem)⟩

theorem Valid.price_cont (control : H2 slow fold lower upper) :
    ContinuousOn (fun level => density slow data.2 (arc data level).1) (Icc start data.1) :=
  (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
    (HasDerivAt.continuousOn valid.equation).fst)).inv₀ (fun _ mem => (valid.safe _ mem).ne')

theorem Valid.time (control : H2 slow fold lower upper) :
    elapsed arc start data = ∫ level in start..data.1, density slow data.2 (arc data level).1 := by
  have prim : ∀ point ∈ uIcc start data.1, HasDerivAt (fun level => (arc data level).2)
      (density slow data.2 (arc data point).1) point := by
    rw [uIcc_of_le valid.order.le]
    exact fun _ mem => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (valid.equation _ mem)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim ((valid.price_cont control).intervalIntegrable_of_Icc
    valid.order.le), valid.terminal]
  exact (zero_sub _).symm

theorem Valid.physical (control : H2 slow fold lower upper) (pos : 0 < delta) :
    TraceSegment (field fast slow (delta ^ 3) data.2) (image arc start data)
      (incoming arc start data, start) (port, data.1) (elapsed arc start data / delta ^ 3) := by
  have power := pow_pos pos 3
  rw [valid.time control, ← intervalIntegral.integral_div]
  have segment := time_change (curve := fun level => ((arc data level).1, level))
    (rhs := field fast slow (delta ^ 3) data.2) valid.order ((valid.price_cont control).div_const (delta ^ 3))
    (fun _ mem => div_pos (inv_pos.mpr (valid.safe _ mem)) power)
  have eq : ∀ level ∈ Icc start data.1, HasDerivAt (fun point => ((arc data point).1, point))
      ((density slow data.2 (arc data level).1 / delta ^ 3) •
        field fast slow (delta ^ 3) data.2 ((arc data level).1, level)) level := by
    intro level mem
    have speed := valid.safe _ mem
    apply ((valid.stroke.equation _ mem).prodMk (hasDerivAt_id' level)).congr_deriv
    ext <;> simp only [field, density, Passage.approachRate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  simpa only [valid.terminal, image, incoming] using segment eq

theorem Valid.bridge (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta)
    (high : 0 < start) (run : channel.Run (delta ^ 3) data.2 data.1 jump) :
    Branch.Bridge fast slow start beyond (delta ^ 3) data.2 (incoming arc start data) (jump beyond)
      (image arc start data ∪ graphPiece jump port beyond)
      (elapsed arc start data / delta ^ 3 + Jump.time fast jump port beyond) := by
  have avoid : Central.avoidsLowerRay (image arc start data) := by
    rintro _ ⟨point, mem, rfl⟩ _
    exact high.le.trans mem.1
  exact ⟨(valid.physical control pos).append (run.physical shape), avoid.union run.avoid⟩

end LongestPeriod.Outlet

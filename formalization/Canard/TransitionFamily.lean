module

public import Canard.BiasCapture

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} {along : Filter Sample}

theorem trace_criterion (shape : H1 fast fold height) (family : Family along fast slow fold height lower upper)
    (planar : Tendsto (fun sample => hausdorffDist sample.trace (gamma fast fold height)) along (𝓝 0)) :
    Contained along Sample.trace (gamma fast fold height) ∧
    ∀ point ∈ gamma fast fold height, Approached along Sample.trace point := by
  classical
  let traces := fun sample => if Valid fast slow lower upper sample then sample.trace else gamma fast fold height
  have good (sample : Sample) : IsCompact (traces sample) ∧ (traces sample).Nonempty := by
    unfold traces
    split
    · rename_i valid; exact ⟨valid.turns.cycle.compact, valid.turns.cycle.nonempty⟩
    exact ⟨shape.gamma_compact, shape.gamma_nonempty⟩
  have eq : Sample.trace =ᶠ[along] traces := family.valid.mono fun _ valid => (ite_eq_left valid).symm
  have near := (hausdorff_iff (fun sample => (good sample).1) (fun sample => (good sample).2)
    shape.gamma_compact shape.gamma_nonempty).mp (planar.congr' (eq.mono fun _ hit => congrArg
      (fun trace => hausdorffDist trace (gamma fast fold height)) hit))
  constructor
  · intro region opened contains
    filter_upwards [eq, near.1 region opened contains] with sample same sub
    rwa [same]
  intro point mem region opened inside
  filter_upwards [eq, near.2 point mem region opened inside] with sample same hit
  rwa [same]

theorem extreme_limit {read : Plane → ℝ} {value : ℝ} {values : Sample → ℝ}
    (contained : Contained along Sample.trace (gamma fast fold height))
    (approached : ∀ point ∈ gamma fast fold height, Approached along Sample.trace point)
    (cont : Continuous read) (peak : value ∈ read '' gamma fast fold height)
    (upperBound : ∀ point ∈ gamma fast fold height, read point ≤ value)
    (realized : ∀ᶠ sample in along, values sample ∈ read '' sample.trace ∧
      ∀ point ∈ sample.trace, read point ≤ values sample) : Tendsto values along (𝓝 value) := by
  obtain ⟨point, mem, rfl⟩ := peak
  apply tendsto_order.mpr
  constructor
  · intro floor less
    filter_upwards [realized, approached _ mem _ (isOpen_lt continuous_const cont) less] with sample ok hit
    obtain ⟨state, here, high⟩ := hit
    exact lt_of_lt_of_le high (ok.2 state here)
  intro bound high
  filter_upwards [realized, contained _ (isOpen_lt cont continuous_const)
    (fun state here => (upperBound state here).trans_lt high)] with sample ok sub
  obtain ⟨state, here, eq⟩ := ok.1
  exact eq.symm.trans_lt (sub here)

theorem Family.transition (family : Family along fast slow fold height lower upper)
    (small : Tendsto Sample.bias along (𝓝 0))
    (planar : Tendsto (fun sample => hausdorffDist sample.trace (gamma fast fold height)) along (𝓝 0)) :
    Cluster along fast slow fold height lower upper 0 fold (right fast height) height := by
  have control := family.control
  have shape := family.shape
  have order := (shape.negative.trans shape.right_pos).le
  have left : (fold, height) ∈ gamma fast fold height := Or.inr ⟨left_mem_Icc.mpr order, rfl⟩
  have last : (right fast height, height) ∈ gamma fast fold height := Or.inr ⟨right_mem_Icc.mpr order, rfl⟩
  have rangeX : ∀ point ∈ gamma fast fold height, point.1 ∈ Icc fold (right fast height) := by
    rintro _ (⟨pos, here, rfl⟩ | ⟨here, _⟩) <;> exact here
  obtain ⟨contained, approached⟩ := trace_criterion shape family planar
  refine ⟨family, ?_, ?_, ?_, ?_⟩
  · have origin : (0 : ℝ) ∈ Icc lower upper := ⟨control.lowerNeg.le, control.upperPos.le⟩
    have close := (control.equilibrium_continuous _ origin).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨small, family.valid.mono fun _ ok => ok.member⟩)
    rw [control.equilibrium_zero] at close
    apply close.congr'
    filter_upwards [family.valid] with sample valid
    obtain ⟨_, _, _, unique⟩ := control.root sample.bias valid.member
    exact ((unique _).mp (control.equilibrium_at valid.member)).trans ((unique _).mp valid.turns.root).symm
  · have low : Tendsto (fun sample => -sample.minimum) along (𝓝 (-fold)) := by
      apply extreme_limit contained approached (continuous_fst.neg) ⟨_, left, rfl⟩
        (fun point mem => neg_le_neg (rangeX point mem).1)
      filter_upwards [family.valid] with sample ok
      refine ⟨⟨_, mem_range_self sample.west, rfl⟩, ?_⟩
      rintro _ ⟨time, rfl⟩
      exact neg_le_neg (ok.turns.positions time).1
    simpa only [neg_neg] using low.neg
  · apply extreme_limit contained approached continuous_fst ⟨_, last, rfl⟩ (fun point mem => (rangeX point mem).2)
    filter_upwards [family.valid] with sample ok
    refine ⟨⟨_, mem_range_self sample.east, rfl⟩, ?_⟩
    rintro _ ⟨time, rfl⟩
    exact (ok.turns.positions time).2
  apply extreme_limit contained approached continuous_snd ⟨_, left, rfl⟩
  · rintro _ (⟨pos, here, rfl⟩ | ⟨_, eq⟩)
    · rcases le_total pos 0 with before | after
      · exact shape.before_origin before
      exact (shape.right_mono.monotoneOn after shape.right_pos.le here.2).trans_eq
        (shape.right_spec (right_mem_Icc.mpr shape.positive.le)).2
    exact le_of_eq eq
  filter_upwards [family.valid] with sample ok
  refine ⟨⟨_, mem_range_self sample.peak, rfl⟩, ?_⟩
  rintro _ ⟨time, rfl⟩
  exact (ok.turns.levels time).2

end LongestPeriod.Competitor

module

public import Canard.MarkedSection

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod.Passage

structure LabelChart (fast slow : ℝ → ℝ) (fold height delta eps base : ℝ)
    (biases durations : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop where
  regular : ∀ᶠ label in 𝓝 base, MarkedCycle fast slow fold height delta eps label (biases label) (durations label)
      (traces label) ∧ ContDiffAt ℝ ∞ biases label ∧ deriv biases label ≠ 0 ∧ ContDiffAt ℝ ∞ durations label
  representatives : ∃ paths : ℝ → ℝ → Plane, ∀ᶠ label in 𝓝 base,
    let path := paths label
    Follows (field fast slow eps (biases label)) path (Icc 0 (durations label)) ∧
    path 0 = mark fold height delta label ∧ path (durations label) = path 0 ∧
    path '' Icc 0 (durations label) = traces label ∧
    ∀ time ∈ Icc 0 (durations label), ContDiffAt ℝ ∞ (fun pair : Plane => paths pair.1 pair.2) (label, time)
  unique : ∀ᶠ data : Plane in 𝓝 (base, biases base), ∀ duration orbit,
    MarkedCycle fast slow fold height delta eps data.1 data.2 duration orbit →
      biases data.1 = data.2 ∧ durations data.1 = duration ∧ traces data.1 = orbit

variable {fast slow biases durations : ℝ → ℝ} {fold height lower upper delta eps base : ℝ} {traces : ℝ → Set Plane}

theorem label_chart (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < delta) (after : 0 < base) (variation : LinearChange biases base)
    (actual : ∀ᶠ label in 𝓝 base, MarkedCycle fast slow fold height delta eps label (biases label)
      (durations label) (traces label))
    (stable : Hyperbolic fast slow eps (biases base) (traces base) (durations base)) :
    LabelChart fast slow fold height delta eps base biases durations traces := by
  have chosen := actual.self_of_nhds
  obtain ⟨levels, lengths, paths, branch⟩ := stable.continuation chosen.1 shape control chosen.2.1
    (mark_transverse shape pos after)
  have localEq := marked_branch branch chosen shape control pos after
  have near : Tendsto (fun label => (label, biases label)) (𝓝 base) (𝓝 (base, biases base)) :=
    tendsto_id.prodMk_nhds variation.continuous
  have identify : ∀ᶠ label in 𝓝 base,
      levels (biases label) = height - delta ^ 2 * label ∧ lengths (biases label) = durations label ∧
      paths (biases label) '' Icc 0 (durations label) = traces label := by
    filter_upwards [near.eventually localEq, actual] with label eq cycle
    exact eq _ _ cycle
  let project := fun param => (height - levels param) / delta ^ 2
  have smooth : ∀ᶠ param in 𝓝 (biases base), ContDiffAt ℝ ∞ project param :=
    branch.family.mono fun _ good => (contDiffAt_const.sub good.1).div_const _
  have asLabel (label param : ℝ) (eq : levels param = height - delta ^ 2 * label) : project param = label := by
    rw [show project param = (height - levels param) / delta ^ 2 from rfl, eq, sub_sub_cancel,
      mul_div_cancel_left₀ _ (pow_pos pos 2).ne']
  have recovers := identify.mono fun label triple => asLabel label _ triple.1
  have inverse := variation.inverse smooth recovers
  have retract := variation.retract smooth recovers
  have along := variation.continuous.tendsto.eventually branch.family
  refine ⟨?_, ⟨fun label => paths (biases label), ?_⟩, ?_⟩
  · have same : durations =ᶠ[𝓝 base] lengths ∘ biases := identify.mono fun _ triple => triple.2.1.symm
    filter_upwards [actual, inverse, along, same.eventuallyEq_nhds] with label cycle reg family eq
    exact ⟨cycle, reg.1, reg.2, (family.2.1.comp label reg.1).congr_of_eventuallyEq eq⟩
  · filter_upwards [inverse, along, identify] with label reg family eq
    obtain ⟨_, _, sol, start, ends, _, joint⟩ := family
    dsimp only at sol start ends joint ⊢
    rw [eq.2.1] at sol ends joint
    refine ⟨sol, start.trans ?_, ends, eq.2.2, ?_⟩
    · rw [eq.1]; rfl
    intro time mem
    have pre : ContDiffAt ℝ ∞ (fun pair : Plane => (biases pair.1, pair.2)) (label, time) :=
      (reg.1.comp _ (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
    exact (joint _ mem).comp (label, time) pre
  · have projected : Tendsto (Prod.snd : Plane → ℝ) (𝓝 (base, biases base)) (𝓝 (biases base)) := continuousAt_snd
    have labels : Tendsto (Prod.fst : Plane → ℝ) (𝓝 (base, biases base)) (𝓝 base) := continuousAt_fst
    filter_upwards [localEq, projected.eventually retract, labels.eventually identify] with data test recover center
    intro duration orbit cycle
    obtain ⟨atLevel, time, image⟩ := test duration orbit cycle
    have eq : biases data.1 = data.2 := by rw [← asLabel _ _ atLevel]; exact recover
    have period : durations data.1 = duration := center.2.1.symm.trans (by rw [eq, time])
    exact ⟨eq, period, center.2.2.symm.trans (by rw [eq, period, image])⟩

end LongestPeriod.Passage

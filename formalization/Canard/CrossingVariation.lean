module

public import Canard.AnchorOpening

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def shot (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (data : Plane) : ℝ → ℝ :=
  Classical.epsilon (Crossing fast slow fold delta data.2 cap data.1)

def sensitivity (fast slow : ℝ → ℝ) (fold delta bias cap base level : ℝ) :=
  -deriv (fun label => shot fast slow fold delta cap (label, bias) level) base

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth : ℝ}
  {flow : GraphEvolution} {opening : Plane → ℝ}

theorem shot_spec (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (mem : base ∈ Icc 0 cap) :
    Crossing fast slow fold delta bias cap base (shot fast slow fold delta cap (base, bias)) :=
  Classical.epsilon_spec (crossing_exists shape control box mem)

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path)
  (patch : Centered fast slow fold delta bias cap base path flow)
  (chosen : ImplicitSection (anchorEval delta base flow) (base, bias) 0 opening)
include arc patch chosen

theorem initiated_eq (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ pair in 𝓝 (base, bias), ∀ other, Crossing fast slow fold delta pair.2 cap pair.1 other →
      ∀ depth ∈ Icc 0 cap, initiated delta base flow opening pair depth = other (-depth) := by
  have launchMap : ContinuousAt (fun pair : Plane => launch delta base pair.2 (opening pair)) (base, bias) := by
    have reg := chosen.smooth.self_of_nhds.continuousAt
    unfold launch inner
    fun_prop
  have near := launchMap.tendsto
  simp only [chosen.center] at near
  have inside : base ∈ Ioo 0 cap := ⟨patch.after, sub_neg.mp patch.before⟩
  filter_upwards [near.eventually (arc.launches patch), chosen.satisfies,
    continuousAt_fst (Ioo_mem_nhds inside.1 inside.2)] with pair sol root mem
  intro other next point here
  have zero := root.trans (arc.anchor_fiber patch).eq_of_nhds
  have eq := sol.identify shape control inside mem next zero
    (show base - point ∈ Icc (base - cap) base from ⟨sub_le_sub_left here.2 _, sub_le_self _ here.1⟩)
  unfold initiated
  rw [eq, recenter, graph, show base - point - base = -point by ring]

theorem initiated_smooth (mem : depth ∈ Icc 0 cap) :
    ContDiffAt ℝ ∞ (fun pair => initiated delta base flow opening pair depth) (base, bias) := by
  have reg := patch.regular (base - depth) ⟨sub_le_sub_left mem.2 _, sub_le_self _ mem.1⟩
  rw [arc.origin] at reg
  let start := fun pair : Plane => launch delta base pair.2 (opening pair)
  have smooth : ContDiffAt ℝ ∞ start (base, bias) := by
    have good := chosen.smooth.self_of_nhds
    unfold start launch inner
    fun_prop
  have same : (inner delta bias, -base, (0 : ℝ)) = start (base, bias) := by
    unfold start launch; rw [chosen.center]
  rw [same] at reg
  exact (reg.comp _ smooth).snd

theorem initiated_diff (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (mem : depth ∈ Icc 0 cap) :
    HasDerivAt (fun label => initiated delta base flow opening (label, bias) depth)
      (Real.exp (∫ level in (-base)..(-depth), linearRate fast slow fold delta bias path level) *
        (-(base / driftAt slow fold delta bias path base))) base := by
  have fiber := patch.fiber (time := base - depth) ⟨sub_le_sub_left mem.2 _, sub_le_self _ mem.1⟩
  rw [arc.origin] at fiber
  have atRoot : HasDerivAt (fun value => (flow (launch delta base bias value) (base - depth)).2)
      (clockVolume fast slow fold (inner delta bias) (recenter base path) (base - depth)) (opening (base, bias)) := by
    rw [chosen.center]; exact fiber
  have diff := atRoot.comp base (arc.opening_diff patch shape control chosen)
  rw [arc.clock_volume box shape control mem] at diff
  exact diff

omit patch chosen in
theorem shot_diff (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : base ∈ Ioo 0 cap) (mem : depth ∈ Icc 0 cap) :
    HasDerivAt (fun label => shot fast slow fold delta cap (label, bias) (-depth))
      (-(base / driftAt slow fold delta bias path base *
        Real.exp (∫ level in (-base)..(-depth), linearRate fast slow fold delta bias path level))) base := by
  obtain ⟨evolve, valid⟩ := arc.centered box shape control inside
  obtain ⟨solve, sectionEq⟩ := arc.opening_exists valid shape control
  have diff := arc.initiated_diff valid sectionEq box shape control mem
  apply (diff.congr_deriv (by ring)).congr_of_eventuallyEq
  have near : Tendsto (fun label => (label, bias)) (𝓝 base) (𝓝 (base, bias)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [near.eventually (arc.initiated_eq valid sectionEq shape control),
    Icc_mem_nhds inside.1 inside.2] with label same here
  exact (same _ (shot_spec shape control box here) depth mem).symm

omit patch chosen in
theorem sensitivity_eq (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : base ∈ Ioo 0 cap) (mem : depth ∈ Icc 0 cap) :
    sensitivity fast slow fold delta bias cap base (-depth) =
      pulse (responseRate fast slow fold delta bias path) (driftAt slow fold delta bias path) base depth := by
  rw [sensitivity, (arc.shot_diff box shape control inside mem).deriv, neg_neg,
    arc.exponential_split box shape control arc.whereAt mem, pulse]
  have first := arc.drift_pos box arc.whereAt
  have last := arc.drift_pos box mem
  field_simp

omit patch chosen in
theorem shot_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (boxes : ∀ᶠ param in 𝓝 bias, FoldBox fast slow fold delta param cap)
    (inside : base ∈ Ioo 0 cap) (mem : depth ∈ Icc 0 cap) :
    ContDiffAt ℝ ∞ (fun pair => shot fast slow fold delta cap pair (-depth)) (base, bias) := by
  obtain ⟨evolve, valid⟩ := arc.centered boxes.self_of_nhds shape control inside
  obtain ⟨solve, sectionEq⟩ := arc.opening_exists valid shape control
  apply (arc.initiated_smooth valid sectionEq mem).congr_of_eventuallyEq
  filter_upwards [arc.initiated_eq valid sectionEq shape control, continuousAt_snd boxes,
    continuousAt_fst (Icc_mem_nhds inside.1 inside.2)] with pair same box here
  exact (same _ (shot_spec shape control box here) depth mem).symm

end Crossing
end LongestPeriod.Passage

module

public import Canard.CenteredFlow

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def anchorEval (delta base : ℝ) (flow : GraphEvolution) (pair : Plane × ℝ) :=
  (flow (launch delta base pair.1.2 pair.2) (base - pair.1.1)).2

def initiated (delta base : ℝ) (flow : GraphEvolution) (opening : Plane → ℝ) (pair : Plane) (depth : ℝ) :=
  (flow (launch delta base pair.2 (opening pair)) (base - depth)).2

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base depth : ℝ}
  {flow : GraphEvolution} {opening : Plane → ℝ}

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path)
  (patch : Centered fast slow fold delta bias cap base path flow)
include arc patch

theorem launches : ∀ᶠ input in 𝓝 (launch delta base bias 0),
    ClockPath fast slow fold (base - cap) base input (flow input) := by
  have near := patch.paths
  rw [arc.origin] at near
  exact near

theorem anchor_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ pair in 𝓝 ((base, bias), (0 : ℝ)), ContDiffAt ℝ ∞ (anchorEval delta base flow) pair := by
  have lift : Continuous (fun pair : Plane × ℝ => launch delta base pair.1.2 pair.2) := by
    unfold launch inner
    fun_prop
  have close := (lift.tendsto ((base, bias), 0)).eventually (arc.launches patch).eventually_nhds
  have time : Tendsto (fun pair : Plane × ℝ => base - pair.1.1) (𝓝 ((base, bias), 0)) (𝓝 0) := by
    have cont : Continuous (fun pair : Plane × ℝ => base - pair.1.1) := by fun_prop
    simpa only [sub_self] using cont.tendsto ((base, bias), 0)
  filter_upwards [close, time.eventually (Ioo_mem_nhds patch.before patch.after)] with pair near here
  have smooth := graph_joint shape control patch.before patch.after near here
  exact (smooth.comp pair (f := fun args : Plane × ℝ => (base - args.1.1, launch delta base args.1.2 args.2))
    (by unfold launch inner; fun_prop)).snd

theorem anchor_fiber : (fun value => anchorEval delta base flow ((base, bias), value)) =ᶠ[𝓝 0] id := by
  have lift : Continuous (launch delta base bias) := by unfold launch; fun_prop
  filter_upwards [(lift.tendsto 0).eventually (arc.launches patch)] with value sol
  simp only [anchorEval, sub_self, sol.initial]
  rfl

theorem anchor_speed : HasDerivAt (fun label => anchorEval delta base flow ((label, bias), 0))
    (base / driftAt slow fold delta bias path base) base := by
  have same : (fun label => anchorEval delta base flow ((label, bias), 0)) =ᶠ[𝓝 base] fun label => path (-label) := by
    have inside : base ∈ Ioo 0 cap := ⟨patch.after, sub_neg.mp patch.before⟩
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with label mem
    have center := patch.center (show base - label ∈ Icc (base - cap) base from
      ⟨sub_le_sub_left mem.2.le _, sub_le_self _ mem.1.le⟩)
    rw [arc.origin] at center
    change (flow (inner delta bias, -base, 0) (base - label)).2 = _
    rw [center, recenter, graph, show base - label - base = -label by ring]
  have diff := (arc.equation (-base) ⟨neg_le_neg arc.whereAt.2, neg_nonpos.mpr arc.whereAt.1⟩).comp base
    (hasDerivAt_id' base).neg
  apply (diff.congr_of_eventuallyEq same).congr_deriv
  simp [slope, numerator, inner, driftAt, arc.initial, neg_div]

theorem opening_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ opening, ImplicitSection (anchorEval delta base flow) (base, bias) 0 opening :=
  implicit_section (arc.anchor_smooth patch shape control)
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (arc.anchor_fiber patch)) one_ne_zero

theorem opening_diff (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (chosen : ImplicitSection (anchorEval delta base flow) (base, bias) 0 opening) :
    HasDerivAt (fun label => opening (label, bias)) (-(base / driftAt slow fold delta bias path base)) base := by
  let read := anchorEval delta base flow
  let linear := fderiv ℝ read ((base, bias), 0)
  have diff : HasFDerivAt read linear ((base, bias), 0) :=
    ((arc.anchor_smooth patch shape control).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have labelDiff := (hasDerivAt_id' base).prodMk (hasDerivAt_const base bias)
  have first : linear ((1, 0), 0) = base / driftAt slow fold delta bias path base :=
    (diff.comp_hasDerivAt (l := read) base (labelDiff.prodMk (hasDerivAt_const base (0 : ℝ)))).unique (arc.anchor_speed patch)
  have last : linear (0, 1) = 1 := (diff.comp_hasDerivAt (l := read) (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) (base, bias)).prodMk (hasDerivAt_id' (0 : ℝ)))).unique
    ((hasDerivAt_id _).congr_of_eventuallyEq (arc.anchor_fiber patch))
  let move := fun label => opening (label, bias)
  have reg : HasDerivAt move (deriv move base) base :=
    ((chosen.smooth.self_of_nhds.differentiableAt (by simp)).comp base labelDiff.differentiableAt).hasDerivAt
  have exactAt : HasFDerivAt read linear ((base, bias), move base) := by unfold move; rw [chosen.center]; exact diff
  have along := exactAt.comp_hasDerivAt base (labelDiff.prodMk reg)
  have eq : linear ((1, 0), deriv move base) = 0 := along.unique
    ((hasDerivAt_const base (read ((base, bias), 0))).congr_of_eventuallyEq
      (labelDiff.continuousAt.tendsto.eventually chosen.satisfies))
  have split : (((1, 0), deriv move base) : Plane × ℝ) = ((1, 0), 0) + deriv move base • (0, (1 : ℝ)) := by
    ext <;> simp
  rw [split, map_add, map_smul, first, last, smul_eq_mul, mul_one] at eq
  exact reg.congr_deriv (by linarith)

end Crossing
end LongestPeriod.Passage

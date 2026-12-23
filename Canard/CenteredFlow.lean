module

public import Canard.GraphFlow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def recenter (base : ℝ) (path : ℝ → ℝ) (time : ℝ) := graph path (time - base)

def launch (delta base bias value : ℝ) : Parameters × Plane := (inner delta bias, -base, value)

abbrev Centered (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) (flow : GraphEvolution) :=
  GraphFlow fast slow fold (base - cap) base (inner delta bias) (recenter base path) flow

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base label value depth time : ℝ}
  {flow : GraphEvolution} {data : Parameters × Plane} {start stop : ℝ}

theorem ClockPath.smooth (sol : ClockPath fast slow fold start stop data (flow data))
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (mem : time ∈ Ioo start stop) :
    ContDiffAt ℝ 1 (fun state => rhs fast slow fold (data.1, state)) (flow data time) := by
  have joint := (rhs_smooth shape control).contDiffAt ((domain_open control).mem_nhds
    (sol.safe time (Ioo_subset_Icc_self mem)))
  exact (joint.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp _
    (f := fun state => (data.1, state)) (by fun_prop)

theorem graph_joint (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop)
    (valid : ∀ᶠ input in 𝓝 data, ClockPath fast slow fold start stop input (flow input))
    (inside : time ∈ Ioo start stop) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × Parameters × Plane => flow pair.2 pair.1) (time, data) := by
  obtain ⟨first, long, early⟩ := exists_between (lt_min before inside.1)
  obtain ⟨last, late, short⟩ := exists_between (max_lt after inside.2)
  obtain ⟨left, one⟩ := lt_min_iff.mp early
  obtain ⟨right, two⟩ := max_lt_iff.mp late
  have sub : Icc first last ⊆ Ioo start stop := fun _ mem => ⟨long.trans_le mem.1, mem.2.trans_lt short⟩
  have sol := valid.self_of_nhds
  obtain ⟨localFlow, near, _, regular⟩ := window_solution (reference := flow data) (param := data.1)
    left right (domain_open control) (rhs_smooth shape control)
    (fun _ mem => sol.safe _ (Ioo_subset_Icc_self (sub mem))) (fun _ mem => sol.equation _ (sub mem))
  rw [sol.initial, Prod.mk.eta] at near regular
  apply (regular time ⟨one, two⟩).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst (Ioo_mem_nhds one two), continuousAt_snd (valid.and near)]
    with pair mem inputs
  exact Follows.agree isOpen_Ioo isPreconnected_Ioo (first := flow pair.2)
    (rhs := fun state => rhs fast slow fold (pair.2.1, state))
    (fun _ member => inputs.1.equation _ (sub (Ioo_subset_Icc_self member))) inputs.2.2.1
    (fun _ member => inputs.1.smooth shape control (sub (Ioo_subset_Icc_self member)))
    (show (0 : ℝ) ∈ Ioo first last from ⟨left, right⟩) (inputs.1.initial.trans inputs.2.1.symm) mem

theorem Crossing.recentered (arc : Crossing fast slow fold delta bias cap label path) (base : ℝ) :
    Follows (fun state => rhs fast slow fold (inner delta bias, state)) (recenter base path) (Icc (base - cap) base) := by
  intro clock mem
  have here : clock - base ∈ Icc (-cap) 0 := ⟨by linarith [mem.1], sub_nonpos.mpr mem.2⟩
  exact ((arc.equation.follows _ here).scomp clock ((hasDerivAt_id' clock).sub_const base)).congr_deriv
    (by simp [recenter])

theorem Crossing.origin (arc : Crossing fast slow fold delta bias cap base path) :
    recenter base path 0 = (-base, 0) := by simp [recenter, graph, arc.initial]

theorem Crossing.centered (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : base ∈ Ioo 0 cap) :
    ∃ flow, Centered fast slow fold delta bias cap base path flow := by
  refine graph_flow shape control (sub_neg.mpr inside.2) inside.1 ?_ (arc.recentered base)
  intro clock mem
  exact arc.regular box ⟨by linarith [mem.1], sub_nonpos.mpr mem.2⟩

theorem Crossing.clock_volume (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (mem : depth ∈ Icc 0 cap) :
    clockVolume fast slow fold (inner delta bias) (recenter base path) (base - depth) =
    Real.exp (∫ level in (-base)..(-depth), linearRate fast slow fold delta bias path level) := by
  have sub := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (base - cap) base from ⟨sub_nonpos.mpr arc.whereAt.2, arc.whereAt.1⟩)
    (show base - depth ∈ Icc (base - cap) base from ⟨sub_le_sub_left mem.2 base, sub_le_self _ mem.1⟩)
  apply congrArg Real.exp
  have same := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := base - depth)
    (linearRate fast slow fold delta bias path) base
  rw [zero_sub, sub_right_comm, sub_self, zero_sub] at same
  apply Eq.trans _ same
  apply intervalIntegral.integral_congr
  intro clock valid
  have here : clock - base ∈ Icc (-cap) 0 := ⟨by linarith [(sub valid).1], sub_nonpos.mpr (sub valid).2⟩
  exact trace_rhs shape control (arc.regular box here) _

theorem ClockPath.identify (sol : ClockPath fast slow fold (base - cap) base
    (launch delta base bias value) (flow (launch delta base bias value)))
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (valid : base ∈ Ioo 0 cap) (mem : label ∈ Ioo 0 cap)
    (arc : Crossing fast slow fold delta bias cap label path)
    (root : (flow (launch delta base bias value) (base - label)).2 = 0) :
    EqOn (flow (launch delta base bias value)) (recenter base path) (Icc (base - cap) base) := by
  have actual := arc.recentered base
  have whereAt : base - label ∈ Ioo (base - cap) base := ⟨sub_lt_sub_left mem.2 _, sub_lt_self _ mem.1⟩
  have common : flow (launch delta base bias value) (base - label) = recenter base path (base - label) := by
    have first := sol.first ⟨(sub_neg.mpr valid.2).le, valid.1.le⟩ (Ioo_subset_Icc_self whereAt)
    have same : base - label - base = -label := by ring
    apply Prod.ext
    · rw [first]; simp only [launch, recenter, graph]; ring
    · simpa only [recenter, graph, same, arc.initial] using root
  have inside := Follows.agree isOpen_Ioo isPreconnected_Ioo sol.equation
    (fun _ here => actual _ (Ioo_subset_Icc_self here)) (fun _ here => sol.smooth shape control here) whereAt common
  exact inside.of_subset_closure sol.regular (HasDerivAt.continuousOn actual) Ioo_subset_Icc_self
    (by rw [closure_Ioo (sub_lt_self _ (mem.1.trans mem.2)).ne])

end LongestPeriod.Passage

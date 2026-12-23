module

public import Canard.ImplicitSection
public import Canard.FlowWindow
public import Canard.Geometry

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

abbrev Evolution := ℝ × Plane → ℝ → Plane

def biased (fast slow : ℝ → ℝ) (eps : ℝ) (data : ℝ × Plane) := field fast slow eps data.1 data.2

def Evolves (fast slow : ℝ → ℝ) (eps start stop : ℝ) (evolve : Evolution) (data : ℝ × Plane) :=
  evolve data 0 = data.2 ∧ Follows (field fast slow eps data.1) (evolve data) (Ioo start stop)

def transport (evolve : Evolution) (bias : ℝ) (point : Plane) (time : ℝ) :=
  fderiv ℝ (fun initial => evolve (bias, initial) time) point

structure FlowPatch (fast slow : ℝ → ℝ) (eps bias start stop : ℝ) (path : ℝ → Plane)
    (evolve : Evolution) : Prop where
  before : start < 0
  after : 0 < stop
  paths : ∀ᶠ data in 𝓝 (bias, path 0), Evolves fast slow eps start stop evolve data
  center : EqOn (evolve (bias, path 0)) path (Ioo start stop)
  smooth : ∀ᶠ data in 𝓝 (bias, path 0), ∀ time ∈ Ioo start stop,
    ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ × Plane => evolve pair.2 pair.1) (time, data)
  volume : ∀ time ∈ Ioo start stop, let linear := transport evolve bias (path 0) time
    I41.det2 (linear (1, 0)) (linear (0, 1)) = Real.exp (-(∫ clock in (0 : ℝ)..time, deriv fast (path clock).1))

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias start stop time : ℝ}
  {path : ℝ → Plane} {evolve : Evolution}

theorem biased_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) (eps : ℝ) :
    ContDiff ℝ ∞ (biased fast slow eps) := by
  have := shape.smooth
  have := control.smooth
  unfold biased field
  fun_prop

theorem trace_field (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (eps bias : ℝ) (point : Plane) :
    I41.trace2 (fderiv ℝ (field fast slow eps bias) point) = -deriv fast point.1 := by
  have left := (shape.diff point.1).hasDerivAt.hasFDerivAt.comp point hasFDerivAt_fst
  have right := ((contDiff_infty_iff_deriv.mp control.smooth).1 point.1).hasDerivAt.hasFDerivAt.comp
    point hasFDerivAt_fst
  have diff := (hasFDerivAt_snd.sub left).prodMk ((right.const_sub bias).const_smul eps)
  erw [diff.fderiv]
  simp [I41.trace2]

theorem evolve_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop) {data : ℝ × Plane}
    (valid : ∀ᶠ input in 𝓝 data, Evolves fast slow eps start stop evolve input)
    (inside : time ∈ Ioo start stop) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ × Plane => evolve pair.2 pair.1) (time, data) := by
  obtain ⟨first, long, early⟩ := exists_between (lt_min before inside.1)
  obtain ⟨last, late, short⟩ := exists_between (max_lt after inside.2)
  obtain ⟨left, one⟩ := lt_min_iff.mp early
  obtain ⟨right, two⟩ := max_lt_iff.mp late
  have subset : Icc first last ⊆ Ioo start stop := fun _ mem => ⟨long.trans_le mem.1, mem.2.trans_lt short⟩
  have equation := valid.self_of_nhds
  have eq : Follows (fun state => biased fast slow eps (data.1, state)) (evolve data) (Icc first last) :=
    fun _ mem => equation.2 _ (subset mem)
  obtain ⟨localFlow, near, _, regular⟩ := window_solution left right isOpen_univ
    (biased_smooth shape control eps).contDiffOn (fun _ _ => mem_univ _) eq
  rw [equation.1, Prod.mk.eta] at near regular
  apply (regular time ⟨one, two⟩).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst (Ioo_mem_nhds one two), continuousAt_snd (valid.and near)]
    with pair mem inputs
  have smooth := (smooth_field shape.smooth control.smooth eps pair.2.1).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  exact Follows.agree isOpen_Ioo isPreconnected_Ioo
    (rhs := field fast slow eps pair.2.1) (first := evolve pair.2)
    (fun _ member => inputs.1.2 _ (subset (Ioo_subset_Icc_self member))) inputs.2.2.1
    (fun _ _ => smooth.contDiffAt) (show (0 : ℝ) ∈ Ioo first last from ⟨left, right⟩)
    (inputs.1.1.trans inputs.2.1.symm) mem

theorem flow_patch (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop) (sol : Follows (field fast slow eps bias) path (Icc start stop)) :
    ∃ evolve, FlowPatch fast slow eps bias start stop path evolve := by
  have smooth := (biased_smooth shape control eps).contDiffOn (s := univ)
  have inside (clock : ℝ) (_ : clock ∈ Icc start stop) : (bias, path clock) ∈ (univ : Set (ℝ × Plane)) := mem_univ _
  have within (clock : ℝ) (mem : clock ∈ Icc start stop) := (sol clock mem).hasDerivWithinAt (s := Icc start stop)
  obtain ⟨solution⟩ := I41.exists_parametricODESolution before.le after.le isOpen_univ smooth inside rfl within
  have order := before.le.trans after.le
  let evolve : Evolution := fun data clock => solution.solMap data (I41.clampIcc start stop order clock)
  have eq (data : ℝ × Plane) (clock : ℝ) (mem : clock ∈ Icc start stop) :
      evolve data clock = solution.solMap data ⟨clock, mem⟩ := by
    simp [evolve, I41.clampIcc, projIcc_of_mem order mem]
  have valid : ∀ᶠ data in 𝓝 (bias, path 0), Evolves fast slow eps start stop evolve data := by
    filter_upwards [solution.solMap_zero, solution.solMap_derivWithin] with data initial diff
    refine ⟨(eq data 0 ⟨before.le, after.le⟩).trans (initial before.le after.le), ?_⟩
    intro clock mem
    rw [eq data clock (Ioo_subset_Icc_self mem)]
    exact (diff order ⟨clock, Ioo_subset_Icc_self mem⟩).hasDerivAt (Icc_mem_nhds mem.1 mem.2)
  refine ⟨evolve, before, after, valid, fun clock mem => (eq _ clock (Ioo_subset_Icc_self mem)).trans
    (solution.solMap_self _), valid.eventually_nhds.mono
    (fun _ localValid _ member => evolve_smooth shape control before after localValid member), ?_⟩
  intro clock mem linear
  have atTime := Ioo_subset_Icc_self mem
  have value : linear = fderiv ℝ (fun initial => solution.solMap (bias, initial) ⟨clock, atTime⟩) (path 0) := by
    unfold linear transport
    rw [show (fun initial => evolve (bias, initial) clock) = _ from funext (fun initial => eq (bias, initial) clock atTime)]
  rw [value, I41.liouville_formula before.le after.le isOpen_univ smooth inside solution atTime,
    ← intervalIntegral.integral_neg]
  exact congrArg Real.exp (intervalIntegral.integral_congr fun _ _ => trace_field shape control eps bias _)

end LongestPeriod

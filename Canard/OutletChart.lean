module

public import Canard.OutletSystem

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Outlet

abbrev Map := Plane → ℝ → Plane

structure Valid (fast slow : ℝ → ℝ) (start port delta : ℝ) (arc : Map) (data : Plane) : Prop where
  order : start < data.1
  terminal : arc data data.1 = (port, 0)
  safe : ∀ level ∈ Icc start data.1, 0 < data.2 - slow (arc data level).1
  equation : ∀ level ∈ Icc start data.1, HasDerivAt (arc data)
    ((level - fast (arc data level).1) / (delta ^ 3 * (data.2 - slow (arc data level).1)),
      density slow data.2 (arc data level).1) level

structure Chart (fast slow : ℝ → ℝ) (start port delta bias exit : ℝ) (path : ℝ → ℝ) (arc : Map) : Prop where
  center : ∀ level ∈ Icc start exit, (arc (exit, bias) level).1 = path level
  nearby : ∀ᶠ data in 𝓝 (exit, bias), Valid fast slow start port delta arc data ∧
    ∀ level ∈ Icc start exit, ContDiffAt ℝ ∞ (fun pair : Plane × ℝ => arc pair.1 pair.2) (data, level) ∧
      HasDerivAt (arc data) ((level - fast (arc data level).1) / (delta ^ 3 * (data.2 - slow (arc data level).1)),
        density slow data.2 (arc data level).1) level

variable {fast slow path : ℝ → ℝ} {fold height lower upper start port delta bias exit level left right time : ℝ}
  {data : Plane} {flow : Flow} {arc : Map}

theorem read_first (sol : Runs (system fast slow delta) (zone slow) left right flow (launch port data))
    (zero : (0 : ℝ) ∈ Ioo left right) (inside : time ∈ Ioo left right) :
    (flow (launch port data) time).1 = data.1 + time := by
  have prim : ∀ point ∈ uIcc 0 time, HasDerivAt (fun arg => (flow (launch port data) arg).1) (1 : ℝ) point := by
    intro point mem
    have here : point ∈ Ioo left right := (ordConnected_Ioo.uIcc_subset zero inside) mem
    exact (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt point (sol.2.1 point here)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt prim intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, sol.1] at eq
  rw [eq_sub_iff_add_eq] at eq
  exact eq.symm.trans (add_comm _ _)

theorem read_eq (sol : Runs (system fast slow delta) (zone slow) left right flow (launch port data))
    (zero : (0 : ℝ) ∈ Ioo left right) (inside : level - data.1 ∈ Ioo left right) :
    0 < data.2 - slow (read flow port data level).1 ∧ HasDerivAt (read flow port data)
      ((level - fast (read flow port data level).1) / (delta ^ 3 * (data.2 - slow (read flow port data level).1)),
        density slow data.2 (read flow port data level).1) level := by
  refine ⟨sol.2.2 _ (Ioo_subset_Icc_self inside), ?_⟩
  have diff := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt _ (sol.2.1 _ inside)
  apply (diff.scomp level ((hasDerivAt_id' level).sub_const data.1)).congr_deriv
  rw [one_smul]
  dsimp only [system]
  rw [read_first sol zero inside, add_sub_cancel]
  rfl

theorem StrokeAt.chart (stroke : StrokeAt fast slow start port delta bias exit path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (pos : 0 < delta) : ∃ arc, Chart fast slow start port delta bias exit path arc := by
  obtain ⟨left, before, right, after, flow, center, near⟩ := stroke.window shape control pos
  have early := stroke.order
  have zero : (0 : ℝ) ∈ Ioo left right := ⟨by linarith, after⟩
  refine ⟨read flow port, center, ?_⟩
  have lift : Continuous (launch port) := by unfold launch; fun_prop
  have begin : Continuous (fun data : Plane => start - data.1) := by fun_prop
  have finish : Continuous (fun data : Plane => exit - data.1) := by fun_prop
  filter_upwards [(lift.tendsto (exit, bias)).eventually near,
    (begin.tendsto (exit, bias)).eventually_const_lt before,
    (finish.tendsto (exit, bias)).eventually_lt_const (show exit - exit < right by linarith),
    (continuous_fst.tendsto (exit, bias)).eventually_const_lt early] with data patch one two three
  obtain ⟨sol, smooth⟩ := patch
  have inside (point : ℝ) (mem : point ∈ Icc start data.1) : point - data.1 ∈ Ioo left right :=
    ⟨one.trans_le (sub_le_sub_right mem.1 _), (sub_nonpos.mpr mem.2).trans_lt after⟩
  refine ⟨⟨three, ?_, fun _ mem => (read_eq sol zero (inside _ mem)).1,
    fun _ mem => (read_eq sol zero (inside _ mem)).2⟩, ?_⟩
  · rw [read, sub_self, sol.1]; rfl
  intro point mem
  have valid : point - data.1 ∈ Ioo left right :=
    ⟨one.trans_le (sub_le_sub_right mem.1 _), (sub_le_sub_right mem.2 _).trans_lt two⟩
  refine ⟨?_, (read_eq sol zero valid).2⟩
  exact ((smooth _ valid).comp (data, point)
    (f := fun pair : Plane × ℝ => (pair.2 - pair.1.1, launch port pair.1)) (by unfold launch; fun_prop)).snd

end LongestPeriod.Outlet

module

public import Canard.WindowSection
public import Canard.TailEquation

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev ExitInput := ℝ × Plane

namespace Head

abbrev State := ℝ × Plane

def field (fast slow : ℝ → ℝ) (fold : ℝ) (point : Plane × State) : State :=
  let data := inner point.1.1 point.1.2
  (slope fast slow fold data point.2.2.1 point.2.1, 1, (speed slow fold data point.2.1)⁻¹)

def tube (slow : ℝ → ℝ) (fold : ℝ) : Set (Plane × State) :=
  {point | 0 < speed slow fold (inner point.1.1 point.1.2) point.2.1}

def launch (input : ExitInput) : Plane × State := ((input.1, input.2.2), input.2.1, 0, 0)

def track (reference : ℝ → ℝ) (time : ℝ) : State := (reference time, time, time)

def markMap := ContinuousLinearMap.fst ℝ ℝ Plane

variable {fast slow reference path : ℝ → ℝ} {fold height lower upper pole cut mark size : ℝ}
  {data : ExitInput} {result : ℝ × State}

theorem tube_open (control : H2 slow fold lower upper) : IsOpen (tube slow fold) := by
  have regular := control.smooth.continuous
  apply isOpen_lt continuous_const
  unfold speed inner
  fun_prop

theorem field_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContDiffOn ℝ ∞ (field fast slow fold) (tube slow fold) := by
  have first := shape.phi_smooth
  have second := control.smooth
  refine ContDiffOn.prodMk (ContDiffOn.fun_div ?_ ?_ ?_) (contDiffOn_const.prodMk (ContDiffOn.inv ?_ ?_))
  · unfold numerator inner; fun_prop
  · unfold speed inner; fun_prop
  · exact fun _ mem => LT.lt.ne' mem
  · unfold speed inner; fun_prop
  · exact fun _ mem => LT.lt.ne' mem

theorem at_center (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (reference : ℝ → ℝ) (time : ℝ) : field fast slow fold ((0, 0), track reference time) =
      (time + reference time ^ 2 / 2, 1, 1) := by
  simp only [field, inner, track, zero_width shape units, zero_speed units, zero_add, one_mul, inv_one]

theorem from_pole (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (model : RegularPole reference pole) (inside : cut ∈ Ioo 0 pole) :
    ∃ (size : ℝ) (solve : ExitInput → ℝ × State),
      solve (0, reference 0, 0) = (cut, track reference cut) ∧ ContDiffAt ℝ ∞ solve (0, reference 0, 0) ∧
      ∀ᶠ input in 𝓝 ((0, reference 0, 0) : ExitInput),
        Hit (field fast slow fold) (tube slow fold) markMap (reference cut) size (launch input) (solve input) := by
  obtain ⟨start, neg, deriv⟩ := model.regular
  obtain ⟨stop, after, before⟩ := exists_between inside.2
  have follows : Follows (fun state => field fast slow fold ((0, 0), state))
      (track reference) (Icc start stop) := by
    intro time mem
    simp only [at_center shape units]
    exact (deriv time ⟨mem.1, mem.2.trans_lt before⟩).prodMk ((hasDerivAt_id' time).prodMk (hasDerivAt_id' time))
  have safe (time : ℝ) (_ : time ∈ Icc start stop) : ((0, 0), track reference time) ∈ tube slow fold := by
    change 0 < speed slow fold (inner 0 0) (reference time)
    rw [inner, zero_speed units]; norm_num
  have transverse : markMap (field fast slow fold ((0, 0), track reference cut)) ≠ 0 := by
    rw [at_center shape units]
    exact (add_pos_of_pos_of_nonneg inside.1 (by positivity : 0 ≤ reference cut ^ 2 / 2)).ne'
  obtain ⟨size, solve, exactAt, smooth, valid⟩ := window_section neg ⟨inside.1, after⟩
    (tube_open control) (field_smooth shape control) safe follows transverse
  have injection : ContDiffAt ℝ ∞ launch (0, reference 0, 0) := by unfold launch; fun_prop
  refine ⟨size, solve ∘ launch, exactAt, smooth.comp (f := launch) _ injection, ?_⟩
  exact injection.continuousAt.tendsto.eventually valid

def observe (result : ℝ × State) : Plane := (result.1, result.2.2.2)

theorem read_hit (hit : Hit (field fast slow fold) (tube slow fold) markMap mark size (launch data) result)
    (control : H2 slow fold lower upper) :
    ∃ coord, coord 0 = data.2.1 ∧ coord result.1 = mark ∧
      EquationOn fast slow fold (inner data.1 data.2.2) coord (Icc 0 result.1) ∧
      (∀ arg ∈ Icc 0 result.1, |coord arg| ≤ size) ∧
      result.2.2.2 = elapsed slow fold data.1 data.2.2 coord 0 result.1 := by
  obtain ⟨path, first, last, follows, inside⟩ := hit.follows
  let coord := fun time => (path time).1
  let clock := fun time => (path time).2.1
  let cost := fun time => (path time).2.2
  let proj := ContinuousLinearMap.snd ℝ ℝ Plane
  have timeDiff (time : ℝ) (mem : time ∈ Icc 0 result.1) : HasDerivAt clock 1 time :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp proj).hasFDerivAt.comp_hasDerivAt time (follows _ mem)
  have same (time : ℝ) (mem : time ∈ Icc 0 result.1) : clock time = time := by
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := time) (f := clock)
      (f' := fun _ => 1) (fun arg member => timeDiff arg
        (Icc_subset_Icc_right mem.2 (by rwa [uIcc_of_le mem.1] at member))) (intervalIntegrable_const)
    have zero : clock 0 = 0 := congrArg (fun state : State => state.2.1) first
    simpa [zero] using eq.symm
  refine ⟨coord, congrArg Prod.fst first, (congrArg Prod.fst last).trans hit.position, ?_, ?_, ?_⟩
  · intro time mem
    have diff : HasDerivAt coord (slope fast slow fold (inner data.1 data.2.2) (clock time) (coord time)) time :=
      markMap.hasFDerivAt.comp_hasDerivAt time (follows _ mem)
    rwa [same time mem] at diff
  · intro time mem
    have bound := (inside time mem).2
    rw [Prod.norm_def] at bound
    exact (Real.norm_eq_abs _).symm.trans_le ((le_max_left _ _).trans bound)
  · let weight := fun arg => (speed slow fold (inner data.1 data.2.2) (coord arg))⁻¹
    have regular : ContinuousOn weight (Icc 0 result.1) := by
      have cont : ContinuousOn coord (Icc 0 result.1) := (HasDerivAt.continuousOn follows).fst
      have smooth := control.smooth.continuous
      apply ContinuousOn.inv₀
      · unfold speed inner; fun_prop
      · exact fun _ mem => LT.lt.ne' (inside _ mem).1
    have diff (arg : ℝ) (member : arg ∈ uIcc 0 result.1) : HasDerivAt cost (weight arg) arg := by
      rw [uIcc_of_le hit.positive.le] at member
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj).hasFDerivAt.comp_hasDerivAt arg (follows _ member)
    have zero : cost 0 = 0 := congrArg (fun state : State => state.2.2) first
    change _ = ∫ arg in (0 : ℝ)..result.1, weight arg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt diff (regular.intervalIntegrable_of_Icc hit.positive.le),
      zero, sub_zero]
    exact (congrArg (fun state : State => state.2.2) last).symm

end Head
end LongestPeriod.Passage

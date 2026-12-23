module

public import Canard.WindowRead

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.ScalarRead

abbrev Variable := Plane × Plane
abbrev State := ℝ × Plane

def project (input : Plane × State) : Variable := (input.1, input.2.1, input.2.2.1)

def system (rate price : Variable → ℝ) (input : Plane × State) : State :=
  (1, rate (project input), price (project input))

def total (price : Variable → ℝ) (param : Plane) (path : ℝ → ℝ) (pivot point : ℝ) :=
  ∫ time in pivot..point, price (param, time, path time)

def Readings (price : Variable → ℝ) (params : Plane → Plane) (paths : Plane → ℝ → ℝ)
    (base : Plane) (start stop pivot : ℝ) (read : Plane × ℝ → Plane) :=
  ∀ᶠ data in 𝓝 base, ∀ time ∈ Icc start stop,
    read (data, time) = (paths data time, total price (params data) (paths data) pivot time) ∧
      ContDiffAt ℝ ∞ read (data, time)

variable {tube : Set Variable} {rate price : Variable → ℝ} {params : Plane → Plane}
  {paths : Plane → ℝ → ℝ} {base : Plane} {start stop pivot : ℝ} {read : Plane × ℝ → Plane}

theorem primitive {func : ℝ → ℝ} (reg : ContinuousOn func (Icc start stop)) (inside : pivot ∈ Icc start stop) :
    ∃ clock : ℝ → ℝ, ∀ time ∈ Icc start stop,
      clock time = (∫ level in pivot..time, func level) ∧ HasDerivAt clock (func time) time := by
  have order := inside.1.trans inside.2
  let clipped := fun time => func (projIcc start stop order time)
  have cont : Continuous clipped := reg.comp_continuous continuous_projIcc.subtype_val
    (fun time => (projIcc start stop order time).property)
  have same : EqOn clipped func (Icc start stop) := fun point mem => by simp [clipped, projIcc_of_mem order mem]
  refine ⟨fun time => ∫ level in pivot..time, clipped level, ?_⟩
  intro time mem
  exact ⟨intervalIntegral.integral_congr (same.mono (uIcc_subset_Icc inside mem)),
    (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt).congr_deriv (same mem)⟩

theorem readings (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ rate tube) (reg : ContDiffOn ℝ ∞ price tube)
    (inside : pivot ∈ Icc start stop)
    (family : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ params data ∧
      ContDiffAt ℝ ∞ (fun input => paths input pivot) data ∧
      ∀ time ∈ Icc start stop, (params data, time, paths data time) ∈ tube ∧
        HasDerivAt (paths data) (rate (params data, time, paths data time)) time) :
    ∃ read, Readings price params paths base start stop pivot read := by
  have projection : ContDiff ℝ ∞ project := by unfold project; fun_prop
  have sys : ContDiffOn ℝ ∞ (system rate price) (project ⁻¹' tube) :=
    contDiffOn_const.prodMk ((smooth.comp projection.contDiffOn (fun _ mem => mem)).prodMk
      (reg.comp projection.contDiffOn (fun _ mem => mem)))
  have clocks : ∀ᶠ data in 𝓝 base, ∃ clock : ℝ → ℝ, ∀ time ∈ Icc start stop,
      clock time = total price (params data) (paths data) pivot time ∧
      HasDerivAt clock (price (params data, time, paths data time)) time := by
    filter_upwards [family] with data good
    have cont : ContinuousOn (paths data) (Icc start stop) := fun _ mem =>
      (good.2.2 _ mem).2.continuousAt.continuousWithinAt
    exact primitive (reg.continuousOn.comp (continuousOn_const.prodMk ((continuousOn_id' _).prodMk cont))
      (fun _ mem => (good.2.2 _ mem).1)) inside
  obtain ⟨clock, works⟩ := Passage.eventually_select clocks
  let curves := fun data time => (time, paths data time, clock data time)
  have prepared : ∀ᶠ data in 𝓝 base,
      ContDiffAt ℝ ∞ (fun input => (params input, curves input pivot)) data ∧
      (∀ time ∈ Icc start stop, (params data, curves data time) ∈ project ⁻¹' tube) ∧
      Follows (fun state => system rate price (params data, state)) (curves data) (Icc start stop) := by
    filter_upwards [family, works.eventually_nhds] with data good near
    refine ⟨good.1.prodMk (contDiffAt_const.prodMk (good.2.1.prodMk ?_)),
      fun _ mem => (good.2.2 _ mem).1, fun time mem => (hasDerivAt_id' time).prodMk
        (((good.2.2 _ mem).2).prodMk (near.self_of_nhds _ mem).2)⟩
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact near.mono fun _ spec => (spec _ inside).1.trans intervalIntegral.integral_same
  obtain ⟨flow, good⟩ := window_read (opened.preimage projection.continuous) sys inside prepared
  refine ⟨fun pair => (flow pair).2, ?_⟩
  filter_upwards [works, good] with data correct spec time mem
  exact ⟨(congrArg Prod.snd (spec time mem).1).trans (Prod.ext rfl (correct time mem).1), (spec time mem).2.snd⟩

namespace Readings
variable (values : Readings price params paths base start stop pivot read) {hit : Plane → ℝ}
include values

theorem moving (near : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ hit data ∧ hit data ∈ Icc start stop) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ (fun input => paths input (hit input)) data ∧
      ContDiffAt ℝ ∞ (fun input => total price (params input) (paths input) pivot (hit input)) data := by
  filter_upwards [(values.and near).eventually_nhds] with data localData
  have spec := localData.self_of_nhds
  have smooth := (spec.1 _ spec.2.2).2.comp data (f := fun input => (input, hit input))
    (contDiffAt_id.prodMk spec.2.1)
  have same : (fun input => (paths input (hit input), total price (params input) (paths input) pivot (hit input)))
      =ᶠ[𝓝 data] (fun input => read (input, hit input)) := localData.mono fun _ both => (both.1 _ both.2.2).1.symm
  have full := smooth.congr_of_eventuallyEq same
  exact ⟨full.fst, full.snd⟩

theorem fixed {point : ℝ} (inside : point ∈ Icc start stop) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ (fun input => paths input point) data ∧
      ContDiffAt ℝ ∞ (fun input => total price (params input) (paths input) pivot point) data :=
  values.moving (hit := fun _ => point) (Eventually.of_forall fun _ => ⟨contDiffAt_const, inside⟩)

theorem crossing {target slope : ℝ}
    (unique : ∀ᶠ data in 𝓝 base, hit data ∈ Ioo start stop ∧
      ∀ time ∈ Ioo start stop, paths data time = target ↔ time = hit data)
    (diff : HasDerivAt (paths base) slope (hit base)) (transverse : slope ≠ 0) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ hit data ∧
      ContDiffAt ℝ ∞ (fun input => total price (params input) (paths input) pivot (hit input)) data := by
  let equation := fun pair => (read pair).1
  have inside := unique.self_of_nhds.1
  have same (time : ℝ) (mem : time ∈ Ioo start stop) : equation (base, time) = paths base time :=
    congrArg Prod.fst (values.self_of_nhds _ (Ioo_subset_Icc_self mem)).1
  have center := (same _ inside).trans ((unique.self_of_nhds.2 _ inside).mpr rfl)
  have smooth : ∀ᶠ pair in 𝓝 (base, hit base), ContDiffAt ℝ ∞ equation pair := by
    filter_upwards [continuousAt_fst values, continuousAt_snd (Ioo_mem_nhds inside.1 inside.2)] with pair spec mem
    exact (spec _ (Ioo_subset_Icc_self mem)).2.fst
  have tangent : HasDerivAt (fun time => equation (base, time)) slope (hit base) :=
    diff.congr_of_eventuallyEq (show ∀ᶠ time in 𝓝 (hit base), equation (base, time) = paths base time from
      (show ∀ᶠ time in 𝓝 (hit base), time ∈ Ioo start stop from Ioo_mem_nhds inside.1 inside.2).mono same)
  obtain ⟨solve, solution⟩ := implicit_section smooth tangent transverse
  have close : ∀ᶠ data in 𝓝 base, solve data ∈ Ioo start stop :=
    solution.smooth.self_of_nhds.continuousAt (isOpen_Ioo.mem_nhds (solution.center.symm ▸ inside))
  have sameHit : hit =ᶠ[𝓝 base] solve := by
    filter_upwards [unique, close, values, solution.satisfies] with data only mem spec eq
    apply ((only.2 _ mem).mp _).symm
    exact (congrArg Prod.fst (spec _ (Ioo_subset_Icc_self mem)).1).symm.trans (eq.trans center)
  have regular : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ hit data ∧ hit data ∈ Icc start stop := by
    filter_upwards [sameHit.eventuallyEq_nhds, solution.smooth, unique] with data eq good only
    exact ⟨good.congr_of_eventuallyEq eq, Ioo_subset_Icc_self only.1⟩
  exact (regular.and (values.moving regular)).mono fun _ both => ⟨both.1.1, both.2.2⟩

end Readings
end LongestPeriod.ScalarRead

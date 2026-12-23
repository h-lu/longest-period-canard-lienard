module

public import Canard.VerticalTransit

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod

theorem compact_time_neighborhood {Param : Type*} [TopologicalSpace Param] {center : Param}
    {duration : ℝ} (nonneg : 0 ≤ duration) {property : Param × ℝ → Prop}
    (localValid : ∀ time ∈ Icc 0 duration, ∀ᶠ pair in 𝓝 (center, time), property pair) :
    ∃ limit > duration, ∀ᶠ data in 𝓝 center, ∀ time ∈ Icc 0 limit, property (data, time) := by
  have sub : {center} ×ˢ Icc 0 duration ⊆ interior {pair | property pair} := by
    rintro ⟨data, time⟩ ⟨rfl : data = center, mem⟩
    exact mem_interior_iff_mem_nhds.mpr (localValid time mem)
  obtain ⟨params, times, first, last, here, covers, good⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc isOpen_interior sub
  obtain ⟨limit, more, after⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (last.mem_nhds (covers (right_mem_Icc.mpr nonneg))))
  refine ⟨limit, more, ?_⟩
  filter_upwards [first.mem_nhds (here (mem_singleton _))] with data inside
  intro time member
  have included : time ∈ times := (le_total time duration).elim (fun early => covers ⟨member.1, early⟩)
    (fun late => after ⟨late, member.2⟩)
  exact interior_subset (good (a := (data, time)) ⟨inside, included⟩)

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias start stop duration : ℝ}
  {path : ℝ → Plane} {evolve : Evolution} {clock target : Plane → ℝ}

theorem FlowPatch.no_immediate (flow : FlowPatch fast slow eps bias start stop path evolve)
    (sol : Solves (field fast slow eps bias) path) (transverse : crossingSpeed fast (path 0) ≠ 0) :
    ∀ᶠ pair in 𝓝 ((bias, (path 0).2), (0 : ℝ)),
      (flight evolve (path 0).1 pair).1 = (path 0).1 → pair.2 = 0 := by
  obtain ⟨zero, value, localHit⟩ := flow.transit sol ⟨flow.before, flow.after⟩ transverse
  have back : Tendsto (fun pair : Plane × ℝ => (pair.1, (0 : ℝ))) (𝓝 ((bias, (path 0).2), (0 : ℝ)))
      (𝓝 ((bias, (path 0).2), (0 : ℝ))) := continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [localHit.unique, back.eventually localHit.unique, continuousAt_fst flow.near_launch]
    with pair unique initial good
  intro fixed
  have first := congrArg Prod.fst good.1
  exact (unique.mp fixed).symm.trans (initial.mp first)

def misses (evolve : Evolution) (sectionX : ℝ) (clock : Plane → ℝ) (arg : (Plane × ℝ) × ℝ) : Prop :=
  arg.2 ∈ Ioo 0 (clock arg.1.1) → flight evolve sectionX (arg.1.1, arg.2) ≠ (sectionX, arg.1.2)

theorem VerticalTransit.local_misses
    (pass : VerticalTransit evolve bias duration (path 0) (path 0) clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (sol : Solves (field fast slow eps bias) path)
    (least : IsLeast (periods path) duration) (short : duration < stop)
    (transverse : crossingSpeed fast (path 0) ≠ 0) (tick : ℝ) (inside : tick ∈ Icc 0 duration) :
    ∀ᶠ arg in 𝓝 (((bias, (path 0).2), (path 0).2), tick), misses evolve (path 0).1 clock arg := by
  let base := (bias, (path 0).2)
  let center := ((base, (path 0).2), tick)
  have near : Tendsto (fun arg : (Plane × ℝ) × ℝ => (arg.1.1, arg.2)) (𝓝 center) (𝓝 (base, tick)) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto center
  rcases inside.1.eq_or_lt with early | after
  · rw [← early] at near
    filter_upwards [near.eventually (flow.no_immediate sol transverse)] with arg good
    intro window hit
    have first := congrArg Prod.fst hit
    exact window.1.ne' (good first)
  rcases inside.2.eq_or_lt with late | before
  · rw [late] at near
    filter_upwards [near.eventually pass.unique] with arg good
    intro window hit
    have first := congrArg Prod.fst hit
    exact window.2.ne' (good.mp first)
  have smooth : ContDiff ℝ 1 (field fast slow eps bias) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  have apart : path tick ≠ path 0 := fun eq => after.ne' (sol.injOn_period smooth least
    ⟨after.le, before⟩ ⟨le_rfl, least.1.1⟩ eq)
  have mem : tick ∈ Ioo start stop := ⟨flow.before.trans after, before.trans short⟩
  have one := (flow.flight_smooth mem).self_of_nhds.continuousAt.tendsto.comp near
  have two : Tendsto (fun arg : (Plane × ℝ) × ℝ => ((path 0).1, arg.1.2)) (𝓝 center) (𝓝 (path 0)) :=
    (continuous_const.prodMk continuous_fst.snd).tendsto center
  have ne : flight evolve (path 0).1 (base, tick) ≠ path 0 := fun eq => apart ((flow.center mem).symm.trans eq)
  exact ((one.sub two).eventually_ne (sub_ne_zero.mpr ne)).mono fun _ diff _ => sub_ne_zero.mp diff

theorem VerticalTransit.first
    (pass : VerticalTransit evolve bias duration (path 0) (path 0) clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (sol : Solves (field fast slow eps bias) path)
    (least : IsLeast (periods path) duration) (short : duration < stop)
    (transverse : crossingSpeed fast (path 0) ≠ 0) :
    ∃ window ∈ 𝓝 (path 0).2, ∀ᶠ data in 𝓝 (bias, (path 0).2),
      ∀ tick ∈ Ioo 0 (clock data), ∀ level ∈ window,
        evolve (launch (path 0).1 data) tick ≠ ((path 0).1, level) := by
  obtain ⟨limit, bound, valid⟩ := compact_time_neighborhood least.1.1.le
    (pass.local_misses flow shape control sol least short transverse)
  obtain ⟨params, region, window, around, noHit⟩ := mem_nhds_prod_iff.mp valid
  refine ⟨window, around, ?_⟩
  have near : Tendsto clock (𝓝 (bias, (path 0).2)) (𝓝 duration) := by
    rw [← pass.hit]; exact pass.smooth.self_of_nhds.1.continuousAt
  filter_upwards [region, near.eventually_lt_const bound] with data good shortTime
  intro tick inside level mem
  exact noHit (a := (data, level)) ⟨good, mem⟩ tick ⟨inside.1.le, (inside.2.trans shortTime).le⟩ inside

end LongestPeriod

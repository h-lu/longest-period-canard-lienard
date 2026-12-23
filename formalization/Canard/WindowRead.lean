module

public import Canard.ShallowChart

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {State : Type} [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
  {rhs : Plane × State → State} {tube : Set (Plane × State)} {param : Plane}
  {path : ℝ → State} {flow : Plane × State → ℝ → State}
  {start stop pivot left right : ℝ} {base : Plane}

theorem Runs.identify (sol : Runs rhs tube left right flow (param, path 0))
    (opened : IsOpen tube) (reg : ContDiffOn ℝ ∞ rhs tube)
    (early : left < start) (late : stop < right) (zero : (0 : ℝ) ∈ Icc start stop)
    (safe : ∀ time ∈ Icc start stop, (param, path time) ∈ tube)
    (curve : Follows (fun state => rhs (param, state)) path (Icc start stop)) :
    EqOn (flow (param, path 0)) path (Icc start stop) := by
  have openSlice : IsOpen {state | (param, state) ∈ tube} := opened.preimage (continuous_const.prodMk continuous_id)
  have smooth := sliced_smooth opened reg param
  obtain ⟨past, before, future, after, extended, same, solves, inside⟩ :=
    curve.pad (zero.1.trans zero.2) openSlice smooth (fun _ mem => safe _ mem)
  have sub : Icc start stop ⊆ Ioo (max past left) (min future right) := fun _ mem =>
    ⟨(max_lt before early).trans_le mem.1, mem.2.trans_lt (lt_min after late)⟩
  have first : Ioo (max past left) (min future right) ⊆ Ioo left right :=
    Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have last : Ioo (max past left) (min future right) ⊆ Icc past future :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  have equal := Follows.agree isOpen_Ioo isPreconnected_Ioo (first := extended) (second := flow (param, path 0))
    (rhs := fun state => rhs (param, state)) (fun _ mem => solves _ (last mem))
    (fun _ mem => sol.2.1 _ (first mem)) (fun _ mem => smooth.contDiffAt (openSlice.mem_nhds (inside (last mem))))
    (sub zero) ((same zero).trans sol.1.symm)
  exact fun _ mem => (equal (sub mem)).symm.trans (same mem)

theorem window_read {params : Plane → Plane} {paths : Plane → ℝ → State}
    (opened : IsOpen tube) (reg : ContDiffOn ℝ ∞ rhs tube) (within : pivot ∈ Icc start stop)
    (family : ∀ᶠ data in 𝓝 base,
      ContDiffAt ℝ ∞ (fun input => (params input, paths input pivot)) data ∧
      (∀ time ∈ Icc start stop, (params data, paths data time) ∈ tube) ∧
      Follows (fun state => rhs (params data, state)) (paths data) (Icc start stop)) :
    ∃ read : Plane × ℝ → State, ∀ᶠ data in 𝓝 base, ∀ time ∈ Icc start stop,
      read (data, time) = paths data time ∧ ContDiffAt ℝ ∞ read (data, time) := by
  let shifted := fun data time => paths data (time + pivot)
  let seed := fun data => (params data, shifted data 0)
  have zero : (0 : ℝ) ∈ Icc (start - pivot) (stop - pivot) := ⟨sub_nonpos.mpr within.1, sub_nonneg.mpr within.2⟩
  have shift (time : ℝ) (mem : time ∈ Icc (start - pivot) (stop - pivot)) : time + pivot ∈ Icc start stop :=
    ⟨sub_le_iff_le_add.mp mem.1, le_sub_iff_add_le.mp mem.2⟩
  have prepared : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ seed data ∧
      (∀ time ∈ Icc (start - pivot) (stop - pivot), (params data, shifted data time) ∈ tube) ∧
      Follows (fun state => rhs (params data, state)) (shifted data) (Icc (start - pivot) (stop - pivot)) := by
    filter_upwards [family] with data info
    refine ⟨by simpa only [seed, shifted, zero_add] using info.1, fun _ mem => info.2.1 _ (shift _ mem), ?_⟩
    intro time mem
    simpa [shifted, Function.comp_def] using (info.2.2 _ (shift _ mem)).scomp time ((hasDerivAt_id' time).add_const pivot)
  obtain ⟨past, future, evolve, window⟩ := smooth_window opened reg zero prepared.self_of_nhds.2.1
    prepared.self_of_nhds.2.2
  refine ⟨fun pair => evolve (seed pair.1) (pair.2 - pivot), ?_⟩
  filter_upwards [prepared, prepared.self_of_nhds.1.continuousAt.tendsto.eventually window.nearby]
    with data info available time mem
  have hit : time - pivot ∈ Icc (start - pivot) (stop - pivot) :=
    ⟨sub_le_sub mem.1 le_rfl, sub_le_sub mem.2 le_rfl⟩
  have same := Runs.identify (path := shifted data) available.1 opened reg window.before window.after zero
    info.2.1 info.2.2 hit
  refine ⟨same.trans (by simp [shifted]), ?_⟩
  exact (available.2 _ ⟨window.before.trans_le hit.1, hit.2.trans_lt window.after⟩).comp (data, time)
    (f := fun pair : Plane × ℝ => (pair.2 - pivot, seed pair.1))
    ((contDiffAt_snd.sub contDiffAt_const).prodMk (info.1.comp (data, time) (f := Prod.fst) contDiffAt_fst))

end LongestPeriod

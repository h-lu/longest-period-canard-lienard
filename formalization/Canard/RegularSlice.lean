module

public import Canard.ChartNeighborhood

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

def Variation.rebase (curve : Variation) (param : ℝ) : Variation := {curve with base := param}

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {orbit : Set Plane}
  {curve : Variation}

theorem RegularAt.inverse (arc : RegularAt fast slow eps bias orbit duration curve) :
    ∃ read : Plane → ℝ, ∀ᶠ param in 𝓝 curve.base, read (curve.data param) = param := by
  have smooth := arc.nearby.self_of_nhds.1
  have diff := (smooth.differentiableAt (by simp)).hasDerivAt
  by_cases first : (deriv curve.data curve.base).1 = 0
  · have second : (deriv curve.data curve.base).2 ≠ 0 := fun zero => arc.moving (Prod.ext first zero)
    have tangent := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt curve.base diff
    have strict := smooth.snd.hasStrictDerivAt tangent (by simp)
    exact ⟨(strict.localInverse _ _ _ second) ∘ Prod.snd, strict.eventually_left_inverse second⟩
  have tangent := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt curve.base diff
  have strict := smooth.fst.hasStrictDerivAt tangent (by simp)
  exact ⟨(strict.localInverse _ _ _ first) ∘ Prod.fst, strict.eventually_left_inverse first⟩

theorem RegularAt.speed_near (arc : RegularAt fast slow eps bias orbit duration curve) :
    ∀ᶠ param in 𝓝 curve.base, (curve.data param).2 < fast curve.pos ∧ (curve.data curve.base).2 < fast curve.pos ∨
      fast curve.pos < (curve.data param).2 ∧ fast curve.pos < (curve.data curve.base).2 := by
  have limit := arc.nearby.self_of_nhds.1.continuousAt.snd.tendsto
  have unequal : (curve.data curve.base).2 ≠ fast curve.pos := sub_ne_zero.mp arc.transverse
  rcases unequal.lt_or_gt with below | above
  · exact (limit.eventually_lt_const below).mono fun _ near => Or.inl ⟨near, below⟩
  exact (limit.eventually_const_lt above).mono fun _ near => Or.inr ⟨near, above⟩

theorem RegularAt.rebase (arc : RegularAt fast slow eps bias orbit duration curve) :
    ∀ᶠ param in 𝓝 curve.base, RegularAt fast slow eps (curve.data param).1 (curve.traces param)
      (curve.periods param) (curve.rebase param) := by
  have diff := (arc.nearby.self_of_nhds.1.derivWithin (m := 0) (by simp)).continuousAt
  filter_upwards [arc.nearby.eventually_nhds, diff.eventually_ne arc.moving, arc.speed_near] with param near moves cross
  refine ⟨rfl, rfl, rfl, ?_, moves, near⟩
  exact sub_ne_zero.mpr (cross.elim (fun low => low.1.ne) fun high => high.1.ne')

theorem SectionChart.rebase (chart : SectionChart fast slow eps bias orbit duration curve) :
    ∀ᶠ param in 𝓝 curve.base, SectionChart fast slow eps (curve.data param).1 (curve.traces param)
      (curve.periods param) (curve.rebase param) := by
  obtain ⟨read, center, nearby⟩ := chart.recovers
  obtain ⟨inverse, undo⟩ := chart.toRegularAt.inverse
  have close := chart.nearby.self_of_nhds.1.continuousAt.tendsto
  have limit := nearby.self_of_nhds.1.continuousAt.tendsto.comp close
  rw [center] at limit
  filter_upwards [chart.toRegularAt.rebase, close.eventually nearby.eventually_nhds, undo, limit.eventually undo]
    with param arc valid one two
  refine ⟨arc, read, ?_, valid⟩
  have current := arc.nearby.self_of_nhds
  have back := (valid.self_of_nhds.2 _ _ current.2.2.1 current.2.2.2).1
  exact two.symm.trans ((congrArg inverse back).trans one)

theorem Competitor.Turns.upper_unique {path : ℝ → Plane} {center peak west east pos level other : ℝ}
    (turns : Competitor.Turns fast slow eps bias center duration peak west east path)
    (high : fast pos < level) (one : (pos, level) ∈ range path)
    (above : fast pos < other) (two : (pos, other) ∈ range path) : level = other := by
  have positive {value : ℝ} (lt : fast pos < value) (mem : (pos, value) ∈ range path) :
      ∃ time ∈ Icc west east, path time = (pos, value) := by
    obtain ⟨time, here, eq⟩ := (show (pos, value) ∈ path '' Icc 0 duration by rwa [turns.image])
    have speed : 0 < Competitor.velocity fast path time := by rw [Competitor.velocity, eq]; exact sub_pos.mpr lt
    exact ⟨time, ⟨le_of_not_gt fun early => speed.not_ge (turns.outward.before time ⟨here.1, early⟩).le,
      le_of_not_gt fun late => speed.not_ge (turns.final_leg ⟨late, here.2⟩).le⟩, eq⟩
  obtain ⟨first, early, left⟩ := positive high one
  obtain ⟨last, late, right⟩ := positive above two
  have eq := turns.advancing.injOn early late ((congrArg Prod.fst left).trans (congrArg Prod.fst right).symm)
  exact congrArg Prod.snd (left.symm.trans ((congrArg path eq).trans right))

theorem RegularAt.injective (arc : RegularAt fast slow eps bias orbit duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps) (mem : bias ∈ Ioo lower upper) :
    ∃ region ∈ 𝓝 curve.base, InjOn curve.pair region := by
  obtain ⟨read, undo⟩ := arc.inverse
  have limit := arc.nearby.self_of_nhds.1.continuousAt.fst.tendsto
  rw [arc.start] at limit
  have good := undo.and (arc.speed_near.and (arc.nearby.and (limit.eventually (Ioo_mem_nhds mem.1 mem.2))))
  refine ⟨_, good, ?_⟩
  intro first one last two eq
  have same := congrArg (fun data : PairSpace => data.1) eq
  change (curve.data first).1 = (curve.data last).1 at same
  have trace := congrArg (fun data : PairSpace => (data.2 : Set Plane)) eq
  change (compactTrace (curve.traces first) : Set Plane) = compactTrace (curve.traces last) at trace
  rw [one.2.2.1.2.2.1.trace_eq, two.2.2.1.2.2.1.trace_eq] at trace
  have member := Ioo_subset_Icc_self one.2.2.2
  obtain ⟨path, peak, west, east, image, turns⟩ := Competitor.turns_exist shape control positive member
    (control.equilibrium_at member) one.2.2.1.2.2.1
  have here := one.2.2.1.2.2.2
  have there := two.2.2.1.2.2.2
  rw [← image] at here
  rw [← trace, ← image] at there
  have levels : (curve.data first).2 = (curve.data last).2 := by
    rcases one.2.1 with low | high <;> rcases two.2.1 with below | above
    · exact turns.lower_unique low.1 here below.1 there
    · exact (low.2.not_ge above.2.le).elim
    · exact (high.2.not_ge below.2.le).elim
    exact turns.upper_unique high.1 here above.1 there
  exact one.1.symm.trans ((congrArg read (Prod.ext same levels)).trans two.1)

end LongestPeriod

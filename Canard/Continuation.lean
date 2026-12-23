module

public import Canard.SectionModel

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod

structure BiasContinuation (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) (point : Plane)
    (levels lengths : ℝ → ℝ) (paths : ℝ → ℝ → Plane) : Prop where
  transverse : crossingSpeed fast point ≠ 0
  initial : levels bias = point.2
  period : lengths bias = duration
  image : paths bias '' Icc 0 duration = trace
  family : ∀ᶠ param in 𝓝 bias, let full := paths param; let period := lengths param
    ContDiffAt ℝ ∞ levels param ∧ ContDiffAt ℝ ∞ lengths param ∧
    Follows (field fast slow eps param) full (Icc 0 period) ∧ full 0 = (point.1, levels param) ∧
    full period = full 0 ∧ Cycle (field fast slow eps param) (full '' Icc 0 period) period ∧
    ∀ time ∈ Icc 0 period, ContDiffAt ℝ ∞ (fun pair : Plane => paths pair.1 pair.2) (param, time)
  complete : ∀ᶠ pair in 𝓝 ((bias, point.2), duration), let data := pair.1
    closedTrip (field fast slow eps data.1) (point.1, data.2) pair.2 ↔
      levels data.1 = data.2 ∧ lengths data.1 = pair.2

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {trace : Set Plane}
  {point : Plane} {clock target : Plane → ℝ} {level period : ℝ → ℝ} {paths : ℝ → ℝ → Plane}

theorem Hyperbolic.continuation (stable : Hyperbolic fast slow eps bias trace duration)
    (cycle : Cycle (field fast slow eps bias) trace duration) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (inside : point ∈ trace) (transverse : crossingSpeed fast point ≠ 0) :
    ∃ levels lengths paths, BiasContinuation fast slow eps bias trace duration point levels lengths paths := by
  obtain ⟨path, sol, covers, rfl, least⟩ := cycle.through inside
  have pos := least.1.1
  have top := lt_add_one duration
  have window : duration ∈ Ioo (-1 : ℝ) (duration + 1) := ⟨by linarith, top⟩
  have base : path duration = path 0 := by simpa only [zero_add] using least.1.2 0
  obtain ⟨evolve, flow⟩ := flow_patch shape control (show (-1 : ℝ) < 0 by norm_num) (pos.trans top)
    (path := path) (eps := eps) (bias := bias) (fun time _ => sol time)
  obtain ⟨clock, target, pass⟩ := flow.transit sol window (by rw [base]; exact transverse)
  rw [base] at pass
  have model := pass.return_map flow shape control sol least top transverse
  obtain ⟨level, branch⟩ := stable.section cycle shape control inside model
  let data := fun param => (param, level param)
  let period := fun param => clock (data param)
  let paths := fun param => evolve (launch (path 0).1 (data param))
  have start : data bias = (bias, (path 0).2) := Prod.ext rfl branch.center
  have hit : period bias = duration := by rw [show period bias = clock (data bias) from rfl, start, model.hit]
  have close : Tendsto data (𝓝 bias) (𝓝 (bias, (path 0).2)) := by
    rw [← start]; exact tendsto_id.prodMk_nhds branch.smooth.self_of_nhds.continuousAt
  have join : displacement target (bias, (path 0).2) = 0 := sub_eq_zero.mpr model.fixed
  refine ⟨level, period, paths, transverse, branch.center, hit, ?_, ?_, ?_⟩
  · have eq : EqOn (paths bias) path (Icc 0 duration) := by
      unfold paths
      rw [start, launch_base]
      exact fun _ mem => flow.center ⟨flow.before.trans_le mem.1, mem.2.trans_lt top⟩
    rw [eq.image_eq]
    simpa only [zero_add] using (least.1.2.image_Icc pos 0).trans covers
  · have near : Tendsto (fun param => launch (path 0).1 (data param)) (𝓝 bias) (𝓝 (bias, path 0)) :=
      ((launch_continuous _).tendsto _).comp close
    have short : ∀ᶠ param in 𝓝 bias, period param < duration + 1 :=
      close.eventually (model.smooth.self_of_nhds.1.continuousAt.eventually
        (gt_mem_nhds (model.hit.symm ▸ top)))
    filter_upwards [branch.smooth, branch.satisfies, close.eventually model.smooth,
      close.eventually (model.cycles flow rfl shape control top), near.eventually flow.smooth, short]
      with param smooth fixed regular valid joint bound
    have condition : target (data param) = (data param).2 := sub_eq_zero.mp (fixed.trans join)
    obtain ⟨equation, begins, ends, actual⟩ := valid condition
    have input : ContDiffAt ℝ ∞ data param := contDiffAt_id.prodMk smooth
    refine ⟨smooth, regular.1.comp _ input, equation, begins, ends, actual, ?_⟩
    intro time mem
    have ready := joint time ⟨flow.before.trans_le mem.1, mem.2.trans_lt bound⟩
    have pre : ContDiffAt ℝ ∞ (fun pair : Plane => (pair.2, pair.1, (path 0).1, level pair.1)) (param, time) :=
      contDiffAt_snd.prodMk (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
        (smooth.comp (param, time) (f := Prod.fst) contDiffAt_fst)))
    exact ready.comp (param, time) pre
  · filter_upwards [pass.characterize flow shape control pos top, continuousAt_fst.tendsto.eventually branch.unique]
      with pair earlier localEq
    have test : target pair.1 = pair.1.2 ↔ level pair.1.1 = pair.1.2 := by
      rw [← localEq, join]
      exact sub_eq_zero.symm
    refine earlier.trans ?_
    rw [test]
    apply and_congr_right
    intro eq
    simp only [period, data, eq, Prod.mk.eta]

theorem BiasContinuation.unique (branch : BiasContinuation fast slow eps bias trace duration point level period paths)
    {otherLevel otherPeriod : ℝ → ℝ} {otherPaths : ℝ → ℝ → Plane}
    (second : BiasContinuation fast slow eps bias trace duration point otherLevel otherPeriod otherPaths) :
    ∀ᶠ param in 𝓝 bias, level param = otherLevel param ∧ period param = otherPeriod param := by
  have first : Tendsto otherLevel (𝓝 bias) (𝓝 point.2) := by
    rw [← second.initial]; exact second.family.self_of_nhds.1.continuousAt
  have last : Tendsto otherPeriod (𝓝 bias) (𝓝 duration) := by
    rw [← second.period]; exact second.family.self_of_nhds.2.1.continuousAt
  have near := (tendsto_id.prodMk_nhds first).prodMk_nhds last
  filter_upwards [near.eventually branch.complete, near.eventually second.complete] with param one two
  exact one.mp (two.mpr ⟨rfl, rfl⟩)

end LongestPeriod

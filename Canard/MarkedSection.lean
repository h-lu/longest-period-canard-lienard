module

public import Canard.AnchorUnique
public import Canard.InverseSelector

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def mark (fold height delta label : ℝ) : Plane := (fold, height - delta ^ 2 * label)

def MarkedCycle (fast slow : ℝ → ℝ) (fold height delta eps label bias period : ℝ) (trace : Set Plane) :=
  Cycle (field fast slow eps bias) trace period ∧ Marked fold height delta label trace

variable {fast slow levels lengths : ℝ → ℝ} {fold height lower upper delta eps label bias period : ℝ}
  {trace : Set Plane} {paths : ℝ → ℝ → Plane} {clock target : Plane → ℝ}

theorem mark_transverse (shape : H1 fast fold height) (pos : 0 < delta) (after : 0 < label) :
    crossingSpeed fast (mark fold height delta label) ≠ 0 := by
  simp only [crossingSpeed, mark, shape.top, sub_right_comm height, sub_self, zero_sub]
  exact neg_ne_zero.mpr (mul_pos (pow_pos pos 2) after).ne'

theorem MarkedCycle.closed (actual : MarkedCycle fast slow fold height delta eps label bias period trace) :
    closedTrip (field fast slow eps bias) (mark fold height delta label) period := by
  obtain ⟨path, sol, _, initial, least⟩ := actual.1.through actual.2.1
  exact ⟨least.1.1, path, fun time _ => sol time, initial, by simpa only [zero_add, mark] using (least.1.2 0).trans initial⟩

theorem MarkedCycle.recognize (actual : MarkedCycle fast slow fold height delta eps label bias period trace)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {final duration : ℝ} {window : Set ℝ} {path : ℝ → Plane}
    (returns : ReturnArc (field fast slow eps bias) fold (height - delta ^ 2 * label) final duration window path)
    (inside : height - delta ^ 2 * label ∈ window) (below : final < height) :
    final = height - delta ^ 2 * label ∧ duration = period := by
  have regular : ContDiff ℝ 1 (field fast slow eps bias) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  obtain ⟨full, sol, covers, first, _⟩ := actual.1.through actual.2.1
  have agrees := returns.sol.shared (other := full) (later := duration) (fun time _ => sol time) regular
    (returns.begins.trans first.symm) (right_mem_Icc.mpr returns.positive.le) le_rfl
  have mem : (fold, final) ∈ trace := by
    rw [← covers]
    exact ⟨_, agrees.symm.trans returns.ends⟩
  have eq := actual.2.2 final below mem
  subst final
  exact ⟨rfl, ((returns.cycle inside).common actual.1 regular
    ⟨0, left_mem_Icc.mpr returns.positive.le, returns.begins⟩ actual.2.1).2⟩

theorem marked_time (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < delta) (after : 0 < label)
    (model : ReturnMap fast slow eps bias (mark fold height delta label) period clock target) :
    ∀ᶠ data : Plane in 𝓝 (label, bias), ∀ duration orbit,
      MarkedCycle fast slow fold height delta eps data.1 data.2 duration orbit →
        clock (data.2, height - delta ^ 2 * data.1) = duration := by
  obtain ⟨window, near, first⟩ := model.first
  let toSection := fun data : Plane => (data.2, height - delta ^ 2 * data.1)
  have cont : Continuous toSection := by unfold toSection; fun_prop
  have start := cont.tendsto (label, bias)
  have below : target (toSection (label, bias)) < height :=
    model.fixed.trans_lt (sub_lt_self _ (mul_pos (pow_pos pos 2) after))
  have endBound := model.smooth.self_of_nhds.2.continuousAt.eventually (gt_mem_nhds below)
  filter_upwards [start.eventually first, start.eventually endBound, start.snd_nhds.eventually near]
    with data found small member
  intro duration orbit cycle
  obtain ⟨path, returns⟩ := found
  exact (cycle.recognize shape control returns member small).2

theorem marked_branch (branch : BiasContinuation fast slow eps bias trace period (mark fold height delta label)
    levels lengths paths) (actual : MarkedCycle fast slow fold height delta eps label bias period trace)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) (after : 0 < label) :
    ∀ᶠ data : Plane in 𝓝 (label, bias), ∀ duration orbit,
      MarkedCycle fast slow fold height delta eps data.1 data.2 duration orbit →
        levels data.2 = height - delta ^ 2 * data.1 ∧ lengths data.2 = duration ∧
        paths data.2 '' Icc 0 duration = orbit := by
  obtain ⟨clock, target, model, _⟩ := actual.1.return_map shape control actual.2.1 branch.transverse
  let toSection := fun data : Plane => (data.2, height - delta ^ 2 * data.1)
  have cont : Continuous toSection := by unfold toSection; fun_prop
  have start := cont.tendsto (label, bias)
  have duration : Tendsto (clock ∘ toSection) (𝓝 (label, bias)) (𝓝 period) := by
    rw [← model.hit]
    exact model.smooth.self_of_nhds.1.continuousAt.tendsto.comp start
  have near := (start.prodMk_nhds duration).eventually branch.complete
  filter_upwards [near, marked_time shape control pos after model, start.fst_nhds.eventually branch.family]
    with data localEq time family
  intro length orbit cycle
  have eq := time length orbit cycle
  obtain ⟨levelEq, lengthEq⟩ := localEq.mp (by rw [Function.comp_apply]; exact eq.symm ▸ cycle.closed)
  change levels data.2 = height - delta ^ 2 * data.1 at levelEq
  have same : lengths data.2 = length := lengthEq.trans eq
  refine ⟨levelEq, same, ?_⟩
  have regular : ContDiff ℝ 1 (field fast slow eps data.2) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  have hit : paths data.2 0 = (fold, height - delta ^ 2 * data.1) := family.2.2.2.1.trans (by rw [← levelEq]; rfl)
  have segment : Follows (field fast slow eps data.2) (paths data.2) (Icc 0 length) := by
    rw [← same]
    exact family.2.2.1
  obtain ⟨full, sol, covers, initial, least⟩ := cycle.1.through cycle.2.1
  have agree : EqOn (paths data.2) full (Icc 0 length) := fun _ mem => segment.shared
    (later := length) (fun time _ => sol time) regular (hit.trans initial.symm) mem mem.2
  rw [agree.image_eq]
  simpa only [zero_add] using (least.1.2.image_Icc least.1.1 0).trans covers

end LongestPeriod.Passage

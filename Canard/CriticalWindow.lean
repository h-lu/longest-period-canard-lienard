module

public import Canard.WindowSigns

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

def labelSet (threshold depth delta : ℝ) := Ioo threshold (depth / delta ^ 2)

structure CriticalWindow {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (lower upper : ℝ) (order : ℕ) (threshold depth size cost : ℝ) : Prop where
  high : 0 < threshold
  deep : 0 < depth
  positive : 0 < size
  bounded : 0 < cost
  works : ∀ᶠ eps in 𝓝[>] 0, ∀ label ∈ labelSet threshold depth (cubeRoot eps),
    Projected route laps lower upper (cubeRoot eps) eps label ∧
    (label ≤ lowMark (cubeRoot eps) → 0 < deriv (route.periodAt laps (cubeRoot eps)) label) ∧
    (size * cubeRoot eps < (cubeRoot eps ^ 2 * label) ^ (order + 1) →
      deriv (route.periodAt laps (cubeRoot eps)) label < 0) ∧
    (deriv (route.periodAt laps (cubeRoot eps)) label = 0 →
      |route.periodAt laps (cubeRoot eps) label - periodModel fast slow fold height (cubeRoot eps)| ≤ cost)

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff depth threshold size cost : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {eps labels : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Assembled.critical_window (atlas : Atlas route laps)
    (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ threshold depth size cost, CriticalWindow route laps lower upper order threshold depth size cost := by
  obtain ⟨size, positive, late⟩ := atlas.late_decrease inputs
  obtain ⟨cost, bounded, estimate⟩ := atlas.uniform_period inputs
  have regular := atlas.projection inputs.shape inputs.bias inputs.units
  obtain ⟨⟨width, threshold, depth⟩, ⟨wide, high, deep⟩, all⟩ := escaping_basis.eventually_iff.mp
    (regular.and ((atlas.early_increase inputs).and (late.and estimate)))
  refine ⟨threshold, depth, size, cost, high, deep, positive, bounded, ?_⟩
  filter_upwards [self_mem_nhdsWithin, cubeRoot_limit.eventually (Ioo_mem_nhdsGT wide),
    cubeRoot_limit.eventually bracket_order] with eps pos tiny limits
  intro label mem
  have big := high.trans mem.1
  have ready := all (x := (cubeRoot eps, label))
    ⟨tiny, mem.1, mul_pos (pow_pos tiny.1 2) big, (lt_div_iff₀' (pow_pos tiny.1 2)).mp mem.2⟩
  have projection := ready.1
  rw [cubeRoot_cube pos] at projection
  refine ⟨projection, ?_, ready.2.2⟩
  intro before
  apply ready.2.1
  apply le_trans _ limits.2.2.1.le
  exact before.eq_or_lt.elim (fun same => (congrArg action same).le) (fun earlier => (action_strict big earlier).le)

namespace CriticalWindow
variable (window : CriticalWindow route laps lower upper order threshold depth size cost)
  (small : Tendsto eps along (𝓝[>] 0))
  (inside : ∀ᶠ idx in along, labels idx ∈ labelSet threshold depth (cubeRoot (eps idx)))
  (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (cubeRoot (eps idx))) (labels idx) = 0)
include window small inside critical

theorem scale : Scale along (cubeRoot ∘ eps) labels := by
  have width := cubeRoot_limit.comp small
  have pos := width.eventually (show ∀ᶠ delta in 𝓝[>] (0 : ℝ), 0 < delta from eventually_mem_nhdsWithin)
  have event := small.eventually window.works
  refine ⟨pos, tendsto_atTop_mono' _ ?_ (low_scale.recedes.comp width), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · filter_upwards [inside, critical, event] with idx mem zero all
    exact le_of_not_gt fun before => (all _ mem).2.1 before.le |>.ne zero.symm
  · intro target below
    filter_upwards [pos, inside] with idx good mem
    exact below.trans (mul_pos (pow_pos good 2) (window.high.trans mem.1))
  intro target above
  have limit := (width.mono_right nhdsWithin_le_nhds).const_mul size
  rw [mul_zero] at limit
  filter_upwards [inside, critical, event, limit.eventually_lt_const (pow_pos above (order + 1))]
    with idx mem zero all tiny
  apply lt_of_pow_lt_pow_left₀ (order + 1) above.le
  exact lt_of_le_of_lt (le_of_not_gt fun large => (all _ mem).2.2.1 large |>.ne zero) tiny

theorem family (atlas : Atlas route laps) (inputs : LocalData fast slow fold height lower upper order coeff) :
    CrossingFamily along fast slow fold height lower upper eps labels
      (fun idx => biasAt laps (cubeRoot (eps idx)) (labels idx))
      (fun idx => route.periodAt laps (cubeRoot (eps idx)) (labels idx))
      (fun idx => route.leftmost (cubeRoot (eps idx)) (laps (cubeRoot (eps idx), labels idx)))
      (fun idx => route.traceAt laps (cubeRoot (eps idx)) (labels idx)) :=
  (atlas.reindex (window.scale small inside critical)).family inputs.shape inputs.bias inputs.units
    (small.eventually eventually_mem_nhdsWithin)

end CriticalWindow
end LongestPeriod.Passage

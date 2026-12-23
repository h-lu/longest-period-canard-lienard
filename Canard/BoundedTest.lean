module

public import Canard.ResponseDerivative

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

structure BoundedTest {Index : Type*} (along : Filter Index) (caps : Index → ℝ)
    (weights : Index → ℝ → ℝ) : Prop where
  regular : ∀ᶠ idx in along, ContinuousOn (weights idx) (Icc (-(caps idx)) 0)
  bounded : ∃ size > 0, ∀ᶠ idx in along, ∀ level ∈ Icc (-(caps idx)) 0, |weights idx level| ≤ size

variable {Index : Type*} {along : Filter Index} {deltas biases bases caps scalar : Index → ℝ}
  {weights other : Index → ℝ → ℝ} {value target : ℝ}

theorem Escape.sample_inside (escape : Escape along deltas biases caps bases)
    (tends : Tendsto scalar along (𝓝 value)) :
    ∀ᶠ idx in along, localLevel (bases idx) (scalar idx) ∈ Icc (-(caps idx)) 0 := by
  filter_upwards [escape.interior, escape.left_growth.eventually_ge_atTop (1 - value),
    escape.right_growth.eventually_ge_atTop (value + 1), tends.eventually
      (Icc_mem_nhds (sub_one_lt value) (lt_add_one value))] with idx valid left right mem
  exact pulse_maps valid.1 ⟨by linarith [mem.1], mem.2.trans right⟩

namespace BoundedTest

theorem mul (first : BoundedTest along caps weights) (last : BoundedTest along caps other) :
    BoundedTest along caps (fun idx level => weights idx level * other idx level) := by
  obtain ⟨size, pos, one⟩ := first.bounded
  obtain ⟨large, good, two⟩ := last.bounded
  refine ⟨?_, ⟨size * large, mul_pos pos good, ?_⟩⟩
  · filter_upwards [first.regular, last.regular] with idx left right
    exact left.fun_mul right
  · filter_upwards [one, two] with idx left right
    intro level mem
    rw [abs_mul]
    exact mul_le_mul (left _ mem) (right _ mem) (abs_nonneg _) pos.le

theorem sub (first : BoundedTest along caps weights) (last : BoundedTest along caps other) :
    BoundedTest along caps (fun idx level => weights idx level - other idx level) := by
  obtain ⟨size, pos, one⟩ := first.bounded
  obtain ⟨large, good, two⟩ := last.bounded
  refine ⟨?_, ⟨size + large, add_pos pos good, ?_⟩⟩
  · filter_upwards [first.regular, last.regular] with idx left right
    exact left.sub right
  · filter_upwards [one, two] with idx left right
    intro level mem
    exact (abs_sub _ _).trans (add_le_add (left _ mem) (right _ mem))

end BoundedTest

namespace TestWeight

theorem envelope (test : TestWeight along bases caps weights value) : BoundedTest along caps weights :=
  ⟨test.regular, test.bounded⟩

theorem of_limit (bases caps : Index → ℝ) (tends : Tendsto scalar along (𝓝 value)) :
    TestWeight along bases caps (fun idx _ => scalar idx) value := by
  refine ⟨Eventually.of_forall fun _ => continuousOn_const, ⟨|value| + 1, by positivity, ?_⟩,
    fun _ finer _ _ _ => tends.mono_left finer⟩
  filter_upwards [tends.abs.eventually (ge_mem_nhds (lt_add_one |value|))] with idx bound
  exact fun _ _ => bound

theorem mul (first : TestWeight along bases caps weights value) (last : TestWeight along bases caps other target) :
    TestWeight along bases caps (fun idx level => weights idx level * other idx level) (value * target) := by
  have reg := first.envelope.mul last.envelope
  exact ⟨reg.regular, reg.bounded, fun sub finer samples point tends =>
    (first.limit sub finer samples point tends).mul (last.limit sub finer samples point tends)⟩

theorem sub (first : TestWeight along bases caps weights value) (last : TestWeight along bases caps other target) :
    TestWeight along bases caps (fun idx level => weights idx level - other idx level) (value - target) := by
  have reg := first.envelope.sub last.envelope
  exact ⟨reg.regular, reg.bounded, fun sub finer samples point tends =>
    (first.limit sub finer samples point tends).sub (last.limit sub finer samples point tends)⟩

theorem congr (first : TestWeight along bases caps weights value) (same : weights =ᶠ[along] other) :
    TestWeight along bases caps other value := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [first.regular, same] with idx reg eq
    rwa [← eq]
  · obtain ⟨size, pos, event⟩ := first.bounded
    refine ⟨size, pos, ?_⟩
    filter_upwards [event, same] with idx bound eq
    rwa [← eq]
  · intro sub finer samples point tends
    exact (first.limit sub finer samples point tends).congr' ((same.filter_mono finer).mono fun _ eq => congrFun eq _)

theorem zero_mul_bounded (first : TestWeight along bases caps weights 0) (last : BoundedTest along caps other)
    (escape : Escape along deltas biases caps bases) :
    TestWeight along bases caps (fun idx level => weights idx level * other idx level) 0 := by
  have reg := first.envelope.mul last
  refine ⟨reg.regular, reg.bounded, ?_⟩
  intro sub finer samples point tends
  obtain ⟨size, pos, event⟩ := last.bounded
  have bound := ((first.limit sub finer samples point tends).norm.mul_const size)
  rw [norm_zero, zero_mul] at bound
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [event.filter_mono finer, (escape.mono finer).sample_inside tends] with idx short inside
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (short _ inside) (abs_nonneg _)

end TestWeight
end LongestPeriod.Passage

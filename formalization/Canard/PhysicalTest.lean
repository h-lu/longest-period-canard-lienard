module

public import Canard.WeightAverage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev Sample := Plane × ℝ

def sample (fold height delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) : Sample :=
  ((bias, height + delta ^ 2 * level), fold + delta * path level)

def solid (slow : ℝ → ℝ) (fold height eta : ℝ) : Set Sample :=
  ((Icc (-1) 1 ×ˢ Icc (height - eta) height) ×ˢ Icc (2 * fold) 0) ∩
    {point | 1/2 ≤ point.1.1 - slow point.2}

def RegularTest (slow : ℝ → ℝ) (weight : Sample → ℝ) : Prop :=
  ∀ point : Sample, 0 < point.1.1 - slow point.2 → ContinuousAt weight point

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta clock : ℝ} {weight : Sample → ℝ}
  {deltas biases caps bases points : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem solid_compact (control : H2 slow fold lower upper) (height eta : ℝ) :
    IsCompact (solid slow fold height eta) := by
  have cont := control.smooth.continuous
  exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.fst.sub (cont.comp continuous_snd)))

theorem sample_continuous (fold height delta bias : ℝ) {domain : Set ℝ} (reg : ContinuousOn path domain) :
    ContinuousOn (sample fold height delta bias path) domain := by unfold sample; fun_prop

theorem Entrance.sample_inside (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths) :
    ∀ᶠ idx in along, MapsTo (sample fold height (deltas idx) (biases idx) (paths idx)) (Icc (-(caps idx)) 0)
      (solid slow fold height eta) := by
  have small := entrance.escape.biasSmall.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
  filter_upwards [entrance.solutions, entrance.boxes, entrance.depth_range entrance.escape.small,
    entrance.depth, entrance.escape.positive, small] with idx arc box narrow depth pos tiny
  intro level mem
  have short := (arc.above _ (depth_mem_of_level mem)).trans (wall_mono (depth_mem_of_level mem).2)
  rw [neg_neg] at short
  have drift := (box.drift _ short).1
  have inside : |deltas idx * paths idx level| ≤ -fold := by
    rw [abs_mul, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left short pos.le).trans narrow
  have physical : height + deltas idx ^ 2 * level ∈ Icc (height - eta) height :=
    ⟨by linarith only [depth, mul_le_mul_of_nonneg_left mem.1 (sq_nonneg (deltas idx))],
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) mem.2)⟩
  have lateral : fold + deltas idx * paths idx level ∈ Icc (2 * fold) 0 :=
    ⟨by linarith [(abs_le.mp inside).1], by linarith [(abs_le.mp inside).2]⟩
  exact ⟨⟨⟨tiny, physical⟩, lateral⟩, drift⟩

theorem Entrance.moving_level (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (tends : Tendsto points along (𝓝 clock)) :
    Tendsto (fun idx => height + deltas idx ^ 2 * localLevel (bases idx) (points idx)) along (𝓝 height) := by
  have short := tends.div_atTop (Real.tendsto_sqrt_atTop.comp entrance.escape.recedes)
  have result := (entrance.escape.shallow.neg.add ((entrance.escape.small.pow 2).mul short)).const_add height
  simp only [neg_zero, mul_zero, add_zero] at result
  exact result.congr fun idx => by simp only [Function.comp_apply, localLevel]; ring

theorem Entrance.moving_sample (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (tends : Tendsto points along (𝓝 clock)) :
    Tendsto (fun idx => sample fold height (deltas idx) (biases idx) (paths idx)
      (localLevel (bases idx) (points idx))) along (𝓝 ((0, height), fold)) :=
  (entrance.escape.biasSmall.prodMk_nhds (entrance.moving_level tends)).prodMk_nhds
    (entrance.moving_offset shape control units tends)

theorem Entrance.physical_test (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : RegularTest slow weight) : TestWeight along bases caps
      (fun idx level => weight (sample fold height (deltas idx) (biases idx) (paths idx) level))
      (weight ((0, height), fold)) := by
  have cont : ContinuousOn weight (solid slow fold height eta) := fun point mem =>
    (regular point ((by norm_num : (0 : ℝ) < 1/2).trans_le mem.2)).continuousWithinAt
  obtain ⟨size, bound⟩ := (solid_compact control height eta).exists_bound_of_continuousOn cont
  refine ⟨?_, ⟨|size| + 1, by positivity, ?_⟩, ?_⟩
  · filter_upwards [entrance.sample_inside, entrance.solutions] with idx inside arc
    exact cont.comp (sample_continuous _ _ _ _ (HasDerivAt.continuousOn arc.equation)) inside
  · filter_upwards [entrance.sample_inside] with idx inside
    intro level mem
    exact (bound _ (inside mem)).trans ((le_abs_self size).trans (lt_add_one _).le)
  · intro sub finer samples point tends
    have pos : 0 < 0 - slow fold := by rw [zero_sub, units.2]; exact zero_lt_one
    exact (regular ((0, height), fold) pos).tendsto.comp ((entrance.mono finer).moving_sample shape control units tends)

end LongestPeriod.Passage

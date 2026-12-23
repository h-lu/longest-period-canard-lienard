module

public import Canard.FoldHeight
public import Canard.FoldPassage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def integrand (slow weight : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (time : ℝ) :=
  weighted slow weight bias (fold + delta * path time)

def cost (slow weight : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (start stop : ℝ) :=
  delta ^ 2 * ∫ time in start..stop, integrand slow weight fold delta bias path time

variable {Index : Type*} {along : Filter Index} {fast slow weight path : ℝ → ℝ}
  {fold height lower upper eta delta bias cap base level : ℝ} {deltas biases bases caps : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem middle_negative (shape : H1 fast fold height) (mem : level ∈ Ioc 0 height) :
    middle fast fold level < 0 := by
  obtain ⟨inside, eq⟩ := shape.middle_spec (Ioc_subset_Icc_self mem)
  apply inside.2.lt_of_ne
  rintro equal
  rw [equal, shape.bottom] at eq
  exact mem.1.ne eq

theorem middle_drift (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Ioc 0 height) : 0 < 0 - slow (middle fast fold level) :=
  sub_pos.mpr ((control.sign control.zero_in control.zero _).1 (middle_negative shape mem))

theorem reference_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (regular : Continuous weight) : ContinuousOn (reference fast slow weight fold) (Ioc 0 height) := by
  have middleCont := shape.mid_continuous.mono Ioc_subset_Icc_self
  exact (regular.comp_continuousOn middleCont).mul
    ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn middleCont)).inv₀
      (fun _ mem => (middle_drift shape control mem).ne'))

theorem reference_integral (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (regular : Continuous weight) (inside : level ∈ Ioo 0 height) :
    (∫ value in level..height, reference fast slow weight fold value) =
      ∫ pos in fold..middle fast fold level, weight pos * clockRate fast slow pos := by
  have stop := (shape.interior inside).2.1
  have inv := (shape.middle_spec (Ioo_subset_Icc_self inside)).2
  have covers : fast '' uIcc fold (middle fast fold level) ⊆ Ioc 0 height := by
    rw [uIcc_of_le stop.1.le]
    rintro _ ⟨pos, mem, rfl⟩
    have sub : pos ∈ Icc fold 0 := ⟨mem.1, mem.2.trans stop.2.le⟩
    exact ⟨(inside.1.trans_eq inv.symm).trans_le
      (shape.mid_anti.antitoneOn sub (Ioo_subset_Icc_self stop) mem.2),
      (shape.mid_anti.antitoneOn (left_mem_Icc.mpr shape.negative.le) sub mem.1).trans_eq shape.top⟩
  have change := intervalIntegral.integral_comp_mul_deriv' (f := fast) (f' := deriv fast)
    (fun pos _ => (shape.diff pos).hasDerivAt) ((contDiff_infty_iff_deriv.mp shape.smooth).2.continuous.continuousOn)
    ((reference_continuous shape control regular).mono covers)
  rw [shape.top, inv] at change
  rw [intervalIntegral.integral_symm, ← change, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le stop.1.le]
  intro pos mem
  have neg := mem.2.trans_lt stop.2
  simp only [Function.comp_apply, reference, weighted, shape.mid_inverse ⟨mem.1, neg.le⟩,
    mul_assoc, density_mul_slope shape control neg.ne, mul_neg, neg_neg]

theorem pull_eq (slow weight path : ℝ → ℝ) (fold height bias : ℝ) (pos : 0 < delta) (depth : delta ^ 2 * cap = eta) :
    (∫ value in height - eta..height, pull slow weight fold height delta bias path value) =
      cost slow weight fold delta bias path (-cap) 0 := by
  let affine := fun time => height + delta ^ 2 * time
  have diff (time : ℝ) : HasDerivAt affine (delta ^ 2) time := by
    simpa only [mul_one] using ((hasDerivAt_id' time).const_mul (delta ^ 2)).const_add height
  have change := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := affine) (f' := fun _ => delta ^ 2)
    (g := pull slow weight fold height delta bias path) (a := -cap) (b := 0) (by unfold affine; fun_prop)
    (fun time _ => diff time) (fun _ _ => sq_nonneg _)
  rw [show affine (-cap) = height - eta by simp [affine, depth, sub_eq_add_neg],
    show affine 0 = height by simp [affine]] at change
  rw [← change, cost, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro time _
  have same : -((height - affine time) / delta ^ 2) = time := by unfold affine; field_simp; ring
  simp only [Function.comp_apply, pull, atHeight, same, integrand, mul_comm]

theorem Entrance.uniform_weight (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : Continuous weight) :
    TendstoUniformlyOn (fun idx => pull slow weight fold height (deltas idx) (biases idx) (paths idx))
      (reference fast slow weight fold) along (Icc (height - eta) height) := by
  have sub : Icc (height - eta) height ⊆ Ioc 0 height := Icc_subset_Ioc_left (sub_pos.mpr entrance.inside.2)
  apply uniform_of_selection isCompact_Icc ((reference_continuous shape control regular).mono sub)
  intro finer subset nontrivial levels inside point mem limit
  have main := (entrance.mono subset).coord_limit shape inside mem limit
  exact ((regular.tendsto _).comp main).mul (((entrance.escape.biasSmall.mono_left subset).sub
    ((control.smooth.continuous.tendsto _).comp main)).inv₀ (middle_drift shape control (sub mem)).ne')

theorem Entrance.pull_continuous (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (control : H2 slow fold lower upper) (regular : Continuous weight) :
    ∀ᶠ idx in along, ContinuousOn (pull slow weight fold height (deltas idx) (biases idx) (paths idx))
      (Icc (height - eta) height) := by
  filter_upwards [entrance.depths, entrance.boxes, entrance.solutions] with idx depths box sol
  let clock := fun level => -((height - level) / deltas idx ^ 2)
  have maps : MapsTo clock (Icc (height - eta) height) (Icc (-caps idx) 0) :=
    fun _ mem => ⟨neg_le_neg (depths _ mem).2, neg_nonpos.mpr (depths _ mem).1⟩
  have coords : ContinuousOn (atHeight fold height (deltas idx) (paths idx)) (Icc (height - eta) height) :=
    continuousOn_const.add (continuousOn_const.mul ((HasDerivAt.continuousOn sol.equation).comp
      (by fun_prop) maps))
  exact (regular.comp_continuousOn coords).mul
    ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn coords)).inv₀
      (fun _ mem => (sol.regular box (maps mem)).ne'))

theorem Entrance.integral_limit (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : Continuous weight) :
    Tendsto (fun idx => cost slow weight fold (deltas idx) (biases idx) (paths idx) (-caps idx) 0) along
      (𝓝 (∫ pos in fold..middle fast fold (height - eta), weight pos * clockRate fast slow pos)) := by
  have inside : height - eta ∈ Ioo 0 height := ⟨sub_pos.mpr entrance.inside.2, sub_lt_self _ entrance.inside.1⟩
  rw [← reference_integral shape control regular inside]
  refine (uniform_integral inside.2 ((reference_continuous shape control regular).mono (Icc_subset_Ioc_left inside.1))
    (entrance.pull_continuous control regular) (entrance.uniform_weight shape control regular)).congr' ?_
  filter_upwards [entrance.escape.positive, entrance.depth] with idx pos depth
  exact pull_eq _ _ _ _ _ _ pos depth

end LongestPeriod.Passage

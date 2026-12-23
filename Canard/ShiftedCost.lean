module

public import Canard.AlignedStation
public import Canard.BranchIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Branch

theorem cost_change {first last : ℝ → ℝ} {start stop error : ℝ}
    (one : ContinuousOn first (uIcc start stop)) (two : ContinuousOn last (uIcc start stop))
    (bound : ∀ clock ∈ uIcc start stop, |first clock - last clock| ≤ error) :
    |(∫ clock in start..stop, first clock) - (∫ clock in start..stop, last clock)| ≤ error * |stop - start| := by
  rw [← intervalIntegral.integral_sub one.intervalIntegrable two.intervalIntegrable, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ mem => bound _ (uIoc_subset_uIcc mem)

theorem shifted_cost {first last : ℝ → ℝ} {length pivot stop shift finish rate early edge late size offset : ℝ}
    (one : ContinuousOn first (Icc 0 length)) (two : ContinuousOn last (Icc 0 length)) (start : 0 ≤ pivot)
    (order : pivot ≤ stop) (short : stop ≤ length) (back : 0 ≤ pivot + shift) (room : stop + shift ≤ length)
    (ends : finish ∈ Icc 0 length) (span : |finish - (stop + shift)| ≤ offset)
    (beginning : ∀ clock ∈ Icc 0 pivot, |last clock - first clock| ≤ early)
    (slice : ∀ clock ∈ uIcc pivot (pivot + shift), |last clock - rate| ≤ edge)
    (common : ∀ clock ∈ Icc pivot stop, |last (clock + shift) - first clock| ≤ late)
    (bounded : ∀ clock ∈ Icc 0 length, |last clock| ≤ size) :
    |(∫ clock in (0 : ℝ)..finish, last clock) - (∫ clock in (0 : ℝ)..stop, first clock) - shift * rate| ≤
      early * pivot + edge * |shift| + late * length + size * offset := by
  have here : pivot ∈ Icc 0 length := ⟨start, order.trans short⟩
  have there : pivot + shift ∈ Icc 0 length := ⟨back, (add_le_add_left order _).trans room⟩
  have endAt : stop + shift ∈ Icc 0 length := ⟨back.trans (add_le_add_left order _), room⟩
  have zero := left_mem_Icc.mpr (start.trans here.2)
  have lastInt {left right : ℝ} (beginAt : left ∈ Icc 0 length) (endAt : right ∈ Icc 0 length) :
      IntervalIntegrable last volume left right := (two.mono (uIcc_subset_Icc beginAt endAt)).intervalIntegrable
  have headPart := cost_change (two.mono (uIcc_subset_Icc zero here)) (one.mono (uIcc_subset_Icc zero here))
    (by rw [uIcc_of_le start]; exact beginning : ∀ clock ∈ uIcc 0 pivot, |last clock - first clock| ≤ early)
  rw [sub_zero, abs_of_nonneg start] at headPart
  have slicePart := cost_change (two.mono (uIcc_subset_Icc here there)) (continuousOn_const (c := rate)) slice
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at slicePart
  have latePart : |(∫ clock in pivot + shift..stop + shift, last clock) - (∫ clock in pivot..stop, first clock)| ≤
      late * length := by
    have slide : ContinuousOn (fun clock => last (clock + shift)) (Icc pivot stop) :=
      two.comp (continuousOn_id.add continuousOn_const) (fun _ mem =>
        ⟨back.trans (add_le_add_left mem.1 _), (add_le_add_left mem.2 _).trans room⟩)
    have result := cost_change (slide.mono (uIcc_of_le order).subset)
      (one.mono ((uIcc_of_le order).subset.trans (Icc_subset_Icc start short)))
      (fun clock mem => common _ ((uIcc_of_le order).subset mem))
    rw [intervalIntegral.integral_comp_add_right, abs_of_nonneg (sub_nonneg.mpr order)] at result
    exact result.trans (mul_le_mul_of_nonneg_left (by linarith) ((abs_nonneg _).trans
      (common _ (left_mem_Icc.mpr order))))
  have tailPart : |∫ clock in stop + shift..finish, last clock| ≤ size * offset := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := size) (fun _ mem =>
      bounded _ (uIcc_subset_Icc endAt ends (uIoc_subset_uIcc mem)))).trans
      (mul_le_mul_of_nonneg_left span ((abs_nonneg _).trans (bounded _ ends)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (lastInt zero endAt) (lastInt endAt ends),
    ← intervalIntegral.integral_add_adjacent_intervals (lastInt zero there) (lastInt there endAt),
    ← intervalIntegral.integral_add_adjacent_intervals (lastInt zero here) (lastInt here there),
    ← intervalIntegral.integral_add_adjacent_intervals ((one.mono (Icc_subset_Icc_right here.2)).intervalIntegrable_of_Icc start)
      ((one.mono (Icc_subset_Icc start short)).intervalIntegrable_of_Icc order)]
  rw [abs_le] at headPart slicePart latePart tailPart ⊢
  constructor <;> linarith

variable {curve speed weight path other : ℝ → ℝ} {eps bias target entry next initial second stop finish : ℝ}
  {cut root level layer size lip : ℝ} {station : Station curve speed cut root level}

structure Fare (station : Station curve speed cut root level) (weight : ℝ → ℝ) (size lip : ℝ) : Prop where
  continuous : Continuous weight
  pos : 0 ≤ lip
  bound : ∀ bias, |bias| ≤ station.small → ∀ pos ∈ Icc station.lo station.hi,
    |integrand speed weight bias pos| ≤ size
  change : ∀ bias, |bias| ≤ station.small → ∀ target, |target| ≤ station.small →
    ∀ start ∈ Icc station.lo station.hi, ∀ stop ∈ Icc station.lo station.hi,
    |integrand speed weight target stop - integrand speed weight bias start| ≤ lip * (|target - bias| + |start - stop|)

theorem Station.fare (station : Station curve speed cut root level) (regular : ContDiff ℝ 1 weight) :
    ∃ size lip, Fare station weight size lip := by
  let domain := Icc (-station.small) station.small ×ˢ Icc station.lo station.hi
  let expr := fun pair : ℝ × ℝ => integrand speed weight pair.1 pair.2
  have smooth : ContDiffOn ℝ 1 expr domain := by
    have cont : ContDiff ℝ 1 speed := station.box.regular.of_le (by simp)
    unfold expr integrand
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) (fun _ mem =>
      (station.box.speed_pos (abs_le.mpr mem.1) mem.2).ne')
  have compact : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  obtain ⟨lip, bound⟩ := smooth.exists_lipschitzOnWith one_ne_zero ((convex_Icc ..).prod (convex_Icc ..)) compact
  obtain ⟨size, upper⟩ := compact.exists_bound_of_continuousOn smooth.continuousOn
  refine ⟨size, lip, regular.continuous, lip.coe_nonneg,
    fun bias tiny pos mem => upper (bias, pos) ⟨abs_le.mp tiny, mem⟩, ?_⟩
  intro bias tiny target near start first stop last
  have change := bound.dist_le_mul (target, stop) ⟨abs_le.mp near, last⟩ (bias, start) ⟨abs_le.mp tiny, first⟩
  simp only [Prod.dist_eq, Real.dist_eq, expr, abs_sub_comm stop start] at change
  exact change.trans (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)) lip.coe_nonneg)

end LongestPeriod.Branch

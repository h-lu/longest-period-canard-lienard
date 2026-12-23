module

public import Canard.GaugeFit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

variable {path rate source : ℝ → ℝ} {start stop center time error : ℝ}

theorem backward_error (order : start ≤ stop)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time)
    (grows : ∀ time ∈ Icc start stop, 0 ≤ rate time)
    (bound : ∀ time ∈ Icc start stop, |source time| ≤ error) (here : time ∈ Icc start stop) :
    |path time| ≤ |path stop| + error * (stop - time) := by
  have nonneg := (abs_nonneg _).trans (bound _ here)
  have upper (sign : ℝ) (unit : |sign| = 1) : sign * path time ≤ |path stop| + error * (stop - time) := by
    have limit := ((tendsto_id : Tendsto id (𝓝 error) (𝓝 error)).mul_const (stop - time)).const_add |path stop|
    apply ge_of_tendsto (limit.mono_left (nhdsWithin_le_nhds (s := Ioi error)))
    filter_upwards [self_mem_nhdsWithin] with size mem
    have large : error < size := mem
    let adjusted := fun point => sign * path point - size * (stop - point)
    have step (point : ℝ) (inside : point ∈ Icc start stop) : HasDerivAt adjusted
        (rate point * (sign * path point) + sign * source point + size) point := by
      apply (((diff point inside).const_mul sign).fun_sub
        (((hasDerivAt_id' point).const_sub stop).const_mul size)).congr_deriv
      ring
    have initial : adjusted stop ≤ |path stop| := by
      simp only [adjusted, sub_self, mul_zero, sub_zero]
      exact (le_abs_self _).trans_eq (by rw [abs_mul, unit, one_mul])
    have compare (point : ℝ) (inside : point ∈ Icc start stop) (high : |path stop| < adjusted point) :
        0 < rate point * (sign * path point) + sign * source point + size := by
      have pos := (abs_nonneg _).trans high.le
      have same : 0 ≤ sign * path point := (sub_nonneg.mp pos).trans' (mul_nonneg (nonneg.trans large.le)
        (sub_nonneg.mpr inside.2))
      have low : |sign * source point| ≤ error := by rw [abs_mul, unit, one_mul]; exact bound _ inside
      linarith only [mul_nonneg (grows _ inside) same, (abs_le.mp low).1, large]
    exact sub_le_iff_le_add.mp (backwards_barrier order step initial compare time here)
  exact abs_le.mpr ⟨neg_le.mp (by simpa using upper (-1) (by norm_num)), by simpa using upper 1 abs_one⟩

theorem outward_error (inside : center ∈ Icc start stop)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time * path time + source time) time)
    (grows : ∀ time ∈ Icc start center, 0 ≤ rate time) (falls : ∀ time ∈ Icc center stop, rate time ≤ 0)
    (bound : ∀ time ∈ Icc start stop, |source time| ≤ error) (here : time ∈ Icc start stop) :
    |path time| ≤ |path center| + error * (stop - start) := by
  have nonneg := (abs_nonneg _).trans (bound _ here)
  rcases le_total time center with left | right
  · have sub : Icc start center ⊆ Icc start stop := Icc_subset_Icc_right inside.2
    exact (backward_error inside.1 (fun _ mem => diff _ (sub mem)) grows (fun _ mem => bound _ (sub mem))
      ⟨here.1, left⟩).trans (by gcongr; exact inside.2; exact here.1)
  have reflects (point : ℝ) (mem : point ∈ Icc (-stop) (-center)) : -point ∈ Icc center stop :=
    ⟨by linarith [mem.2], by linarith [mem.1]⟩
  have full (point : ℝ) (mem : point ∈ Icc (-stop) (-center)) := Icc_subset_Icc_left inside.1 (reflects _ mem)
  have step (point : ℝ) (mem : point ∈ Icc (-stop) (-center)) : HasDerivAt (fun arg => path (-arg))
      (-rate (-point) * path (-point) + -source (-point)) point := by
    apply ((diff _ (full point mem)).comp point (hasDerivAt_neg point)).congr_deriv
    ring
  have result := backward_error (path := fun point => path (-point)) (rate := fun point => -rate (-point))
    (source := fun point => -source (-point)) (neg_le_neg inside.2) step
    (fun _ mem => neg_nonneg.mpr (falls _ (reflects _ mem)))
    (fun _ mem => (abs_neg _).trans_le (bound _ (full _ mem))) (time := -time)
    ⟨neg_le_neg here.2, neg_le_neg right⟩
  rw [neg_neg, neg_neg, neg_sub_neg] at result
  exact result.trans (by gcongr; exact here.2; exact inside.1)

end LongestPeriod.Passage

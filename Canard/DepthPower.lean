module

public import Canard.Crossing

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def depthPower (depth : ℝ) := depth * √depth

variable {base depth start stop : ℝ}

theorem depthPower_cont : Continuous depthPower := by unfold depthPower; fun_prop

theorem depthPower_deriv (pos : 0 < depth) : HasDerivAt depthPower (3 / 2 * √depth) depth := by
  apply ((hasDerivAt_id' depth).fun_mul (Real.hasDerivAt_sqrt pos.ne')).congr_deriv
  have root := Real.sqrt_pos_of_pos pos
  field_simp
  nlinarith only [Real.sq_sqrt pos.le]

theorem depthPower_mono (nonneg : 0 ≤ start) (le : start ≤ stop) : depthPower start ≤ depthPower stop :=
  mul_le_mul le (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg _) (nonneg.trans le)

theorem depthPower_lower (nonneg : 0 ≤ start) (le : start ≤ stop) :
    √stop * (stop - start) ≤ depthPower stop - depthPower start := by
  unfold depthPower
  linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) nonneg]

theorem depthPower_distance (first : 0 ≤ base) (last : 0 ≤ depth) :
    √base * |depth - base| ≤ |depthPower depth - depthPower base| := by
  rcases le_total depth base with le | le
  · rw [abs_sub_comm depth base, abs_of_nonneg (sub_nonneg.mpr le), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (depthPower_mono last le))]
    exact depthPower_lower last le
  rw [abs_of_nonneg (sub_nonneg.mpr le), abs_of_nonneg (sub_nonneg.mpr (depthPower_mono first le))]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (sub_nonneg.mpr le)).trans (depthPower_lower first le)

theorem depthPower_upper (nonneg : 0 ≤ start) (le : start ≤ stop) :
    depthPower stop - depthPower start ≤ (√start + √stop) * (stop - start) := by
  have pos := nonneg.trans le
  have lower := mul_nonneg (mul_nonneg (Real.sqrt_nonneg start) (Real.sqrt_nonneg stop))
    (sub_nonneg.mpr (Real.sqrt_le_sqrt le))
  unfold depthPower
  linarith only [lower, congrArg (fun num => num * √stop) (Real.sq_sqrt nonneg),
    congrArg (fun num => num * √start) (Real.sq_sqrt pos)]

theorem depthPower_far (nonneg : 0 ≤ base) (high : 2 ≤ depth)
    (away : 4 ≤ |depthPower depth - depthPower base|) : gap depth ≤ |depth - base| := by
  have pos : 0 < depth := by linarith
  have large := Real.one_le_sqrt.mpr (show 1 ≤ depth by linarith)
  have root := Real.sqrt_pos_of_pos pos
  by_contra! close
  rw [gap, lt_div_iff₀ (by positivity : 0 < 2 * √depth)] at close
  have short : |depth - base| < 1 := by
    nlinarith only [close, mul_le_mul_of_nonneg_left large (abs_nonneg (depth - base))]
  have near : √base ≤ 2 * √depth := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt pos.le]; linarith [(abs_lt.mp short).1]⟩
  have upper : |depthPower depth - depthPower base| ≤ (√base + √depth) * |depth - base| := by
    rcases le_total base depth with le | le
    · rw [abs_of_nonneg (sub_nonneg.mpr (depthPower_mono nonneg le)), abs_of_nonneg (sub_nonneg.mpr le)]
      exact depthPower_upper nonneg le
    · rw [abs_sub_comm, abs_sub_comm depth, add_comm, abs_of_nonneg (sub_nonneg.mpr (depthPower_mono pos.le le)),
        abs_of_nonneg (sub_nonneg.mpr le)]
      exact depthPower_upper pos.le le
  linarith only [away, upper, close, mul_le_mul_of_nonneg_right near (abs_nonneg (depth - base))]

theorem depthPower_large (nonneg : 0 ≤ depth) (high : 4 ≤ depthPower depth) : 2 ≤ depth := by
  by_contra! low
  have bound := depthPower_mono nonneg low.le
  unfold depthPower at bound high
  linarith [show √(2 : ℝ) < 2 by norm_num]

theorem depthPower_interior (nonneg : 0 ≤ start) (le : start ≤ stop) (basePos : 0 ≤ base)
    (side : stop ≤ base ∨ base ≤ start) (room : 8 ≤ depthPower stop - depthPower start) :
    ∃ first ∈ Icc start stop, ∃ last ∈ Icc first stop, depthPower last - depthPower first =
      depthPower stop - depthPower start - 8 ∧
      ∀ depth ∈ Icc first last, 2 ≤ depth ∧ gap depth ≤ |depth - base| := by
  obtain ⟨first, firstMem, firstEq⟩ := intermediate_value_Icc le depthPower_cont.continuousOn
    (show depthPower start + 4 ∈ Icc (depthPower start) (depthPower stop) from ⟨by linarith, by linarith⟩)
  obtain ⟨last, lastMem, lastEq⟩ := intermediate_value_Icc firstMem.2 depthPower_cont.continuousOn
    (show depthPower stop - 4 ∈ Icc (depthPower first) (depthPower stop) from ⟨by linarith, by linarith⟩)
  refine ⟨first, firstMem, last, lastMem, by linarith, ?_⟩
  intro depth mem
  have valid := nonneg.trans firstMem.1
  have lo := depthPower_mono valid mem.1
  have hi := depthPower_mono (valid.trans mem.1) mem.2
  have big := depthPower_large (valid.trans mem.1) (by
    linarith only [lo, firstEq, show 0 ≤ depthPower start by unfold depthPower; positivity])
  refine ⟨big, depthPower_far basePos big ?_⟩
  rcases side with before | after
  · linarith only [hi, lastEq, depthPower_mono (nonneg.trans le) before,
      neg_le_abs (depthPower depth - depthPower base)]
  · linarith only [lo, firstEq, depthPower_mono basePos after, le_abs_self (depthPower depth - depthPower base)]

end LongestPeriod.Passage

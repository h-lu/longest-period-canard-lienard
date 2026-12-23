module

public import Canard.VanDerPol

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}

theorem secant_limit {Index : Type*} {along : Filter Index} {west east : Index → ℝ}
    {func : ℝ → ℝ} {point : ℝ} (smooth : ContDiffAt ℝ 1 func point)
    (leftLim : Tendsto west along (𝓝 point)) (rightLim : Tendsto east along (𝓝 point))
    (ordered : ∀ᶠ idx in along, west idx < east idx) :
    Tendsto (fun idx => (func (east idx) - func (west idx)) / (east idx - west idx))
      along (𝓝 (deriv func point)) := by
  have continuous := (smooth.derivWithin (m := 0) (by simp)).continuousAt
  rw [tendsto_def]
  intro target near
  have localData := (smooth.eventually (by simp)).and (continuous.eventually (eventually_mem_set.mpr near))
  obtain ⟨lo, hi, between, contained⟩ := mem_nhds_iff_exists_Ioo_subset.mp localData
  filter_upwards [leftLim.eventually_const_lt between.1, rightLim.eventually_lt_const between.2,
    ordered] with idx leftIn rightIn increasing
  have regular : ∀ arg ∈ Icc (west idx) (east idx), ContDiffAt ℝ 1 func arg ∧ deriv func arg ∈ target :=
    fun _ inside => contained ⟨leftIn.trans_le inside.1, inside.2.trans_lt rightIn⟩
  obtain ⟨arg, inside, equal⟩ := exists_deriv_eq_slope func increasing
    (fun arg bound => (regular arg bound).1.continuousAt.continuousWithinAt)
    (fun arg bound => ((regular arg (Ioo_subset_Icc_self bound)).1.differentiableAt
      one_ne_zero).differentiableWithinAt)
  simp only [mem_preimage, ← equal]
  exact (regular arg (Ioo_subset_Icc_self inside)).2

theorem near_top (positive : 0 < height) :
    ∀ᶠ drop in 𝓝[>] (0 : ℝ), height - drop ∈ Ioo 0 height := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds]
    with drop nonzero small
  exact ⟨sub_pos.mpr small, sub_lt_self _ nonzero⟩

theorem H1.branch_limits (shape : H1 fast fold height) :
    Tendsto (fun drop => left fast fold (height - drop)) (𝓝[>] 0) (𝓝 fold) ∧
    Tendsto (fun drop => middle fast fold (height - drop)) (𝓝[>] 0) (𝓝 fold) := by
  have level : Tendsto (fun drop => height - drop) (𝓝[>] 0) (𝓝[Icc 0 height] height) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (near_top shape.positive).mono
      (fun _ inside => Ioo_subset_Icc_self inside)⟩
    simpa using (tendsto_const_nhds (x := height)).sub (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  have leftEnd : left fast fold height = fold := by
    rw [← shape.top, shape.left_inverse le_rfl]
  have midEnd : middle fast fold height = fold := by
    rw [← shape.top, shape.mid_inverse (left_mem_Icc.mpr shape.negative.le)]
  have member := right_mem_Icc.mpr shape.positive.le
  constructor
  · simpa only [leftEnd, Function.comp_def] using (shape.left_continuous height member).tendsto.comp level
  · simpa only [midEnd, Function.comp_def] using (shape.mid_continuous height member).tendsto.comp level

theorem divided_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Tendsto (divided fast slow fold height) (𝓝[>] 0) (𝓝 (deriv (density slow 0) fold)) := by
  have neg := (control.sign control.zero_in control.zero fold).1 shape.negative
  have regular : ContDiffAt ℝ 1 (density slow 0) fold :=
    (contDiffAt_const.sub (control.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt).inv
      (sub_pos.mpr neg).ne'
  obtain ⟨leftLim, rightLim⟩ := shape.branch_limits
  refine secant_limit regular leftLim rightLim ?_
  filter_upwards [near_top shape.positive] with drop inside
  exact (shape.interior inside).1.trans (shape.interior inside).2.1.1

theorem FiniteOrder.deriv_eq {order : ℕ} (finite : FiniteOrder fast slow fold height order coeff)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    deriv (density slow 0) fold = if order = 0 then coeff else 0 := by
  have zeroLim : Tendsto (fun drop => drop) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have error := finite.2.trans_tendsto (by simpa using zeroLim.pow (order + 1))
  have result := error.add ((tendsto_const_nhds (x := coeff)).mul (zeroLim.pow order))
  apply tendsto_nhds_unique (divided_limit shape control)
  by_cases zero : order = 0
  · simpa [zero] using result
  · simpa [zero, zero_pow] using result

end LongestPeriod

module

public import Canard.Secant
public import Canard.BiasSeries

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
open scoped ContDiff
namespace LongestPeriod

def foldBand := Ioo (1 / 4 : ℝ) (7 / 4)

def foldSecant (fast func : ℝ → ℝ) (fold height drop : ℝ) :=
  let inner := middle fast fold (height - drop)
  let outer := left fast fold (height - drop)
  (func inner - func outer) / (inner - outer)

def FoldOrder (fast func : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ) :=
  Tendsto (fun drop => foldSecant fast func fold height drop / drop ^ order) (𝓝[>] 0) (𝓝 coeff)

theorem smooth_reciprocal : ∃ safe : ℝ → ℝ, ContDiff ℝ ∞ safe ∧ ∀ arg ∈ foldBand, safe arg = arg⁻¹ := by
  let bump : ContDiffBump (1 : ℝ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  have smooth : ContDiff ℝ ∞ bump := bump.contDiff
  refine ⟨fun arg => (1 + bump arg * (arg - 1))⁻¹, (contDiff_const.add (smooth.mul (contDiff_id.sub contDiff_const))).fun_inv ?_, ?_⟩
  · intro arg
    by_cases out : bump.rOut ≤ dist arg 1
    · rw [bump.zero_of_le_dist out, zero_mul, add_zero]; exact one_ne_zero
    have value : |arg - 1| < 7/8 := by simpa [bump, Real.dist_eq] using lt_of_not_ge out
    have low : |bump arg * (arg - 1)| < 7/8 := by
      rw [abs_mul, abs_of_nonneg bump.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans_lt value
    rw [id_eq]
    exact ne_of_gt (by linarith [(abs_lt.mp low).1])
  intro arg mem
  have near : arg ∈ closedBall (1 : ℝ) bump.rIn := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [bump]
    constructor <;> linarith [mem.1, mem.2]
  simp only [bump.one_of_mem_closedBall near, one_mul, add_sub_cancel]

variable {fast slow func next : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

theorem FiniteOrder.fold_order (finite : FiniteOrder fast slow fold height order coeff) :
    FoldOrder fast (density slow 0) fold height order coeff := by
  have positive : ∀ᶠ drop : ℝ in 𝓝[>] 0, 0 < drop := self_mem_nhdsWithin
  have small : Tendsto (fun drop : ℝ => drop) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have remainder := finite.2.mul (isBigO_refl (fun drop => (drop ^ order)⁻¹) (𝓝[>] 0))
  have limit := remainder.trans_tendsto (small.congr' (positive.mono fun drop pos => by
    dsimp only
    rw [pow_succ, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero order pos.ne'), one_mul]))
  have total := limit.add_const coeff
  rw [zero_add] at total
  refine total.congr' ?_
  filter_upwards [positive] with drop pos
  change (divided fast slow fold height drop - coeff * drop ^ order) * (drop ^ order)⁻¹ + coeff =
    divided fast slow fold height drop / drop ^ order
  field_simp
  ring

theorem FoldOrder.congr (approx : FoldOrder fast func fold height order coeff) (shape : H1 fast fold height)
    (same : func =ᶠ[𝓝 fold] next) : FoldOrder fast next fold height order coeff := by
  refine Tendsto.congr' ?_ approx
  filter_upwards [shape.branch_limits.1.eventually same, shape.branch_limits.2.eventually same] with drop west east
  rw [foldSecant, foldSecant, west, east]

theorem FoldOrder.derivative (approx : FoldOrder fast func fold height order coeff) (shape : H1 fast fold height)
    (smooth : ContDiff ℝ ∞ func) : deriv func fold = coeff * (0 : ℝ) ^ order := by
  have limit := secant_limit (smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt shape.branch_limits.1
    shape.branch_limits.2 ((near_top shape.positive).mono fun _ mem =>
      (shape.interior mem).1.trans (shape.interior mem).2.1.1)
  have small : Tendsto (fun drop : ℝ => drop) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique limit ((Tendsto.mul approx (small.pow order)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with drop pos
  exact div_mul_cancel₀ _ (pow_ne_zero _ (show (0 : ℝ) < drop from pos).ne')

theorem fold_divide (shape : H1 fast fold height) (smooth : ContDiff ℝ ∞ func) (flat : deriv func fold = 0) :
    ∃ next : ℝ → ℝ, ContDiff ℝ ∞ next ∧ ∀ pos, phi fast fold (pos - fold) ∈ foldBand →
      func pos = func fold + (height - fast pos) * next pos := by
  obtain ⟨safe, regular, agrees⟩ := smooth_reciprocal
  refine ⟨fun pos => dslope (dslope func fold) fold pos * safe (phi fast fold (pos - fold)),
    (smooth_dslope (smooth_dslope smooth fold) fold).mul (regular.comp (shape.phi_smooth.comp
      (contDiff_id.sub contDiff_const))), ?_⟩
  intro pos mem
  have first := chord_mul func fold pos
  have second := chord_mul (dslope func fold) fold pos
  rw [dslope_same, flat, sub_zero] at second
  rw [← second] at first
  have exactDrop := shape.fold_expand (pos - fold)
  rw [add_sub_cancel] at exactDrop
  have nonzero := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) mem.1.le).ne'
  dsimp only
  rw [agrees _ mem, exactDrop, sub_sub_cancel, mul_mul_mul_comm, mul_inv_cancel₀ nonzero, mul_one]
  linarith only [first]

end LongestPeriod

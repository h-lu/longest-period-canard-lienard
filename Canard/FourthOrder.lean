module

public import Canard.Secant
public import Canard.StabilityIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Polynomial
namespace LongestPeriod.Example

variable {param pos drop : ℝ}

def wingError (param off : ℝ) :=
  (1/6 + off * (tail param off - 1/6 + 2 * off / 27 - off ^ 2 / 81)) / (1/2 - off/3) ^ 5

theorem wing_identity (param off : ℝ) (regular : 1/2 - off/3 ≠ 0)
    (level : drop = off ^ 2 * (1/2 - off/3)) :
    wing param off = off * drop ^ 4 + drop ^ 5 * wingError param off := by
  rw [wing, level, wingError, mul_pow _ _ 5, mul_assoc _ ((1/2 - off/3) ^ 5),
    mul_div_cancel₀ _ (pow_ne_zero 5 regular)]
  ring

def smoothPart (param drop : ℝ) := 1 + √param * drop - correction param * drop ^ 4

def productError (param arg rest drop : ℝ) :=
  √param * (param ^ 2 - 2 * arg) - rest + drop * (param * arg - √param * rest) -
    drop ^ 2 * (param * √param * arg) + drop ^ 3 * ((param ^ 2 - arg) * arg) - drop ^ 4 * rest * arg

theorem product_identity (nonneg : 0 ≤ param) (off rest drop : ℝ) :
    -(phi param drop + (off * drop ^ 4 + drop ^ 5 * rest)) *
      (smoothPart param drop + off * drop ^ 4) =
    1 + drop ^ 5 * productError param (off - correction param) rest drop := by
  unfold phi high smoothPart productError
  linear_combination -(drop ^ 2 + param * drop ^ 4) * Real.sq_sqrt nonneg

def upperError (param pos : ℝ) := productError param (pos + 1 - correction param)
  (wingError param (pos + 1)) (1/6 - cubic pos) / restoring param pos

theorem upper_regular (param : ℝ) : ContDiffAt ℝ 1 (upperError param) (-1) := by
  have rest : ContDiffAt ℝ 1 (fun pos => wingError param (pos + 1)) (-1) := by
    unfold wingError tail
    fun_prop (disch := norm_num)
  have denominator : ContDiffAt ℝ 1 (restoring param) (-1) :=
    ((smooth param).of_le (by simp)).contDiffAt
  unfold upperError productError cubic
  fun_prop (disch := norm_num [fold])

theorem density_expansion (valid : param ∈ Icc 3 4) (negativePos : pos < 0)
    (level : cubic pos = 1/6 - drop) :
    density (restoring param) 0 pos = smoothPart param drop + (pos + 1) * drop ^ 4 +
      drop ^ 5 * upperError param pos := by
  have regular : 1/2 - (pos + 1) / 3 ≠ 0 := by linarith
  have diff : drop = (pos + 1) ^ 2 * (1/2 - (pos + 1)/3) := by
    unfold cubic at level
    linarith
  have value : 1/6 - cubic pos = drop := by linarith
  have product : -restoring param pos * (smoothPart param drop + (pos + 1) * drop ^ 4) =
      1 + drop ^ 5 * productError param (pos + 1 - correction param) (wingError param (pos + 1)) drop := by
    rw [restoring, value, wing_identity param _ regular diff]
    exact product_identity (by linarith [valid.1]) _ _ _
  have nonzero := (negative valid negativePos).ne
  rw [density, zero_sub, inv_neg, upperError, value]
  field_simp
  linarith only [product]

theorem quotient_expansion (valid : param ∈ Icc 3 4) (inside : 1/6 - drop ∈ Ioo 0 (1/6 : ℝ)) :
    let mid := middle cubic (-1) (1/6 - drop)
    let outer := left cubic (-1) (1/6 - drop)
    divided cubic (restoring param) (-1) (1/6) drop - drop ^ 4 =
      (upperError param mid - upperError param outer) / (mid - outer) * drop ^ 5 := by
  obtain ⟨before, between, _⟩ := cubic_shape.interior inside
  have distinct := sub_ne_zero.mpr (before.trans between.1).ne'
  have closed := Ioo_subset_Icc_self inside
  simp only [divided, density_expansion valid between.2 (cubic_shape.middle_spec closed).2,
    density_expansion valid (before.trans cubic_shape.negative) (cubic_shape.left_spec closed).2]
  rw [sub_eq_iff_eq_add, div_mul_eq_mul_div, div_eq_iff distinct, add_mul (_ / _),
    div_mul_cancel₀ _ distinct]
  ring

theorem finite (valid : param ∈ Icc 3 4) : FiniteOrder cubic (restoring param) (-1) (1/6) 4 1 := by
  obtain ⟨leftLim, midLim⟩ := cubic_shape.branch_limits
  have bound := secant_limit (upper_regular param) leftLim midLim (by
    filter_upwards [near_top cubic_shape.positive] with drop inside
    exact (cubic_shape.interior inside).1.trans (cubic_shape.interior inside).2.1.1)
  refine ⟨one_ne_zero, isBigO_iff_exists_eq_mul.mpr ⟨_, bound.norm.isBoundedUnder_le, ?_⟩⟩
  filter_upwards [near_top cubic_shape.positive] with drop inside
  simp only [one_mul, Pi.mul_apply]
  exact quotient_expansion valid inside

theorem inputs (valid : param ∈ Icc 3 4) :
    (polynomial param).natDegree = 13 ∧ (∀ pos, (polynomial param).eval pos = restoring param pos) ∧
    ∃ lower upper, LocalData cubic (restoring param) (-1) (1/6) lower upper 4 1 ∧
      Gaps cubic (restoring param) (-1) (1/6) lower ∧
      weightedTime cubic (restoring param) (deriv cubic) (-1) (1/6) < 0 := by
  obtain ⟨lower, upper, control, tests⟩ := window valid
  exact ⟨degree_thirteen valid, eval_polynomial param, lower, upper,
    ⟨cubic_shape, control, units param, finite valid, one_pos⟩, tests, weight_negative valid control⟩

end LongestPeriod.Example

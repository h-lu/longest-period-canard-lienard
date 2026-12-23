module

public import Canard.CentralResponse

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Central

structure Pair (fast slow : ℝ → ℝ) (eps bias cap low high : ℝ) (left right : ℝ → ℝ) : Prop where
  minus : Graph fast slow eps bias (-1) 0 cap low high left
  plus : Graph fast slow eps bias 1 0 cap low high right

structure Approximation (fast slow : ℝ → ℝ) (eps target cap low high error : ℝ) (approx : ℝ → ℝ) : Prop where
  bounded : MapsTo approx (Icc (-cap) cap) (Icc low high)
  diff : ∀ pos ∈ Icc (-cap) cap, DifferentiableAt ℝ approx pos
  continuous : ContinuousOn (residual fast slow eps target approx) (Icc (-cap) cap)
  accuracy : ∀ pos ∈ Icc (-cap) cap, |residual fast slow eps target approx pos| ≤ error

def weight (eps cap low high scale : ℝ) := massFloor cap low high scale * √eps / high

def cost (eps cap low high scale : ℝ) := attenuation eps cap low high scale * eps / weight eps cap low high scale

variable {fast slow actual approx remainder left right otherLeft otherRight : ℝ → ℝ}
  {eps bias target side cap low high scale error sign edge : ℝ}

theorem Band.weight_pos (band : Band slow cap low high) (positive : 0 < eps) (scale : ℝ) :
    0 < weight eps cap low high scale :=
  div_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 positive)) (band.positive.trans_le band.ordered)

theorem Band.cost_pos (band : Band slow cap low high) (positive : 0 < eps) (scale : ℝ) :
    0 < cost eps cap low high scale :=
  div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) positive) (band.weight_pos positive scale)

theorem Approximation.trial (test : Approximation fast slow eps target cap low high error approx)
    (unit : |side| = 1) (pos : 0 < low) (positive : 0 < eps) :
    Trial fast slow eps target side 0 cap low high (wing approx side)
      (wing (residual fast slow eps target approx) side) := by
  refine ⟨fun _ inside => test.bounded (wing_mem unit inside),
    test.continuous.comp (continuousOn_const.mul (continuousOn_id' _)) (fun _ inside => wing_mem unit inside), ?_⟩
  intro time inside
  have mem := wing_mem unit inside
  have ne := (pos.trans_le (test.bounded mem).1).ne'
  apply (((test.diff _ mem).hasDerivAt).comp time ((hasDerivAt_id' time).const_mul side)).congr_deriv
  simp only [wing, outwardRate, vector, residual]
  field_simp
  ring

theorem Graph.sign_of_margin (graph : Graph fast slow eps bias side 0 cap low high actual)
    (trial : Trial fast slow eps target side 0 cap low high approx remainder)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (long : √eps ≤ cap) (bound : ∀ time ∈ Icc 0 cap, |remainder time| ≤ error)
    (direction : |sign| = 1) (margin : error + cost eps cap low high scale * |actual cap - approx cap| <
      sign * (bias - target)) : sign * signedGap eps side actual approx 0 < 0 := by
  have pos := band.weight_pos positive scale
  have order := (le_add_of_nonneg_right (mul_nonneg (band.cost_pos positive scale).le
    (abs_nonneg _))).trans margin.le
  apply (graph.origin trial band unit positive small long bound direction order).trans_lt
  apply sub_neg.mpr
  have strong := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt'.mpr margin) pos
  rw [← mul_assoc, cost, mul_div_cancel₀ _ pos.ne'] at strong
  rwa [weight, div_mul_eq_mul_div, mul_div_assoc (massFloor _ _ _ _ * _)] at strong

theorem band_difference {first second : ℝ} (pos : 0 < low) (one : first ∈ Icc low high)
    (two : second ∈ Icc low high) : |first - second| ≤ high := by
  rw [abs_le]
  constructor <;> linarith [one.1, one.2, two.1, two.2]

theorem Pair.sign_of_margin (pair : Pair fast slow eps bias cap low high left right)
    (test : Approximation fast slow eps target cap low high error approx)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (long : √eps ≤ cap) (direction : |sign| = 1)
    (margin : error + cost eps cap low high scale * high < sign * (bias - target)) :
    0 < sign * (left 0 - right 0) := by
  have edgeIn := right_mem_Icc.mpr band.length.le
  have result {side : ℝ} {actual : ℝ → ℝ} (unit : |side| = 1)
      (graph : Graph fast slow eps bias side 0 cap low high actual) :
      sign * signedGap eps side actual (wing approx side) 0 < 0 := by
    have trial := test.trial unit band.positive positive
    refine graph.sign_of_margin trial band unit positive small long
      (fun _ inside => test.accuracy _ (wing_mem unit inside)) direction ?_
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (band_difference band.positive
      (graph.bounded edgeIn) (trial.bounded edgeIn)) (band.cost_pos positive scale).le) _) margin
  have first := result (by norm_num) pair.minus
  have second := result (by norm_num) pair.plus
  simp only [signedGap, wing, mul_zero] at first second
  apply pos_of_mul_pos_right _ positive.le
  linarith only [first, second]

theorem choose_sign (value : ℝ) : ∃ sign : ℝ, |sign| = 1 ∧ sign * value = |value| := by
  rcases le_total value 0 with neg | pos
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos neg, neg_one_mul]⟩
  · exact ⟨1, abs_one, by rw [abs_of_nonneg pos, one_mul]⟩

theorem Pair.bias_bound (pair : Pair fast slow eps bias cap low high left right) (matched : left 0 = right 0)
    (test : Approximation fast slow eps target cap low high error approx)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps) (long : √eps ≤ cap) :
    |bias - target| ≤ error + cost eps cap low high scale * high := by
  obtain ⟨sign, direction, eq⟩ := choose_sign (bias - target)
  rw [← eq]
  by_contra! margin
  have result := pair.sign_of_margin test band positive small long direction margin
  simp [matched] at result

theorem Pair.compare (pair : Pair fast slow eps bias cap low high left right)
    (other : Pair fast slow eps target cap low high otherLeft otherRight)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps) (long : √eps ≤ cap)
    (one : |left cap - otherLeft cap| ≤ edge) (two : |right cap - otherRight cap| ≤ edge)
    (margin : cost eps cap low high scale * edge < bias - target) :
    otherLeft 0 - otherRight 0 < left 0 - right 0 := by
  have result {side : ℝ} {actual approx : ℝ → ℝ} (unit : |side| = 1)
      (graph : Graph fast slow eps bias side 0 cap low high actual)
      (second : Graph fast slow eps target side 0 cap low high approx) (bound : |actual cap - approx cap| ≤ edge) :
      1 * signedGap eps side actual approx 0 < 0 := by
    refine graph.sign_of_margin second.trial band unit positive small long (error := 0)
      (fun _ _ => (abs_zero).le) abs_one ?_
    rw [zero_add, one_mul]
    exact (mul_le_mul_of_nonneg_left bound (band.cost_pos positive scale).le).trans_lt margin
  have first := result (by norm_num) pair.minus other.minus one
  have second := result (by norm_num) pair.plus other.plus two
  unfold signedGap at first second
  apply lt_of_mul_lt_mul_left _ positive.le
  linarith only [first, second]

end LongestPeriod.Central

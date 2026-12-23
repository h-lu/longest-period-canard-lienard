module

public import Canard.EntranceCurvature

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

def bent (base step : ℝ) := base + (step + step ^ 2 / 2) / √(2 * base)

def bendJet (func : ℝ → ℝ) (base : ℝ) :=
  deriv (deriv func) base / (2 * base) + deriv func base / √(2 * base)

def secondStep (middle plus minus : ℝ) := plus + minus - 2 * middle

variable {func : ℝ → ℝ} {base accel : ℝ}

theorem centered_limit (reg : ∀ᶠ point in 𝓝 (0 : ℝ), DifferentiableAt ℝ func point)
    (second : HasDerivAt (deriv func) accel 0) :
    Tendsto (fun step => secondStep (func 0) (func step) (func (-step)) / step ^ 2) (𝓝[≠] 0) (𝓝 accel) := by
  let gap := fun step : ℝ => func step + func (-step) - accel * step ^ 2
  let rate := fun step : ℝ => deriv func step - deriv func (-step) - (2 * accel) * step
  have diff : HasDerivAt rate 0 0 := by
    have back := second.comp_of_eq 0 (hasDerivAt_neg 0) (by simp)
    exact ((second.fun_sub back).fun_sub ((hasDerivAt_id' _).const_mul (2 * accel))).congr_deriv (by ring)
  have flat : rate =o[𝓝 0] (fun point => (point - 0) ^ 1) := by
    have zero : rate 0 = 0 := by simp [rate]
    simpa only [zero, sub_zero, smul_zero, pow_one] using diff.isLittleO
  have near : Tendsto (fun step : ℝ => -step) (𝓝 0) (𝓝 0) := by simpa using (hasDerivAt_neg (0 : ℝ)).continuousAt.tendsto
  obtain ⟨bounds, inside, valid⟩ := (nhds_basis_Ioo (0 : ℝ)).eventually_iff.mp (reg.and (near.eventually reg))
  have eq := nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds inside.1 inside.2)
  have localDiff (point : ℝ) (mem : point ∈ Ioo bounds.1 bounds.2) : HasDerivAt gap (rate point) point := by
    obtain ⟨one, two⟩ := valid mem
    have back := two.hasDerivAt.comp point (hasDerivAt_neg point)
    apply ((one.hasDerivAt.fun_add back).fun_sub (((hasDerivAt_id' _).fun_pow 2).const_mul accel)).congr_deriv
    simp only [rate, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have bound := (convex_Ioo bounds.1 bounds.2).isLittleO_pow_succ_real (n := 1) inside
    (fun _ mem => (localDiff _ mem).hasDerivWithinAt) (flat.mono nhdsWithin_le_nhds)
  rw [eq] at bound
  have result := (bound.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const accel
  rw [zero_add] at result
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with step mem
  have ne : step ≠ 0 := mem
  simp only [gap, secondStep, sub_zero, neg_zero, Nat.reduceAdd, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  field_simp
  ring

theorem bent_zero (base : ℝ) : bent base 0 = base := by simp [bent]

theorem bent_diff (base point : ℝ) : HasDerivAt (bent base) ((1 + point) / √(2 * base)) point := by
  have step := hasDerivAt_id' point
  apply (((step.fun_add ((step.fun_pow 2).div_const 2)).div_const (√(2 * base))).const_add base).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem bent_near (base : ℝ) : Tendsto (bent base) (𝓝 0) (𝓝 base) := by
  simpa only [bent_zero] using (bent_diff base 0).continuousAt.tendsto

theorem bent_rate (diff : DifferentiableAt ℝ func base) :
    HasDerivAt (func ∘ bent base) (deriv func base / √(2 * base)) 0 := by
  apply (diff.hasDerivAt.comp_of_eq 0 (bent_diff base 0) (bent_zero _).symm).congr_deriv
  ring

theorem bent_second (reg : ∀ᶠ point in 𝓝 base, DifferentiableAt ℝ func point)
    (second : DifferentiableAt ℝ (deriv func) base) (positive : 0 < base) :
    HasDerivAt (deriv (func ∘ bent base)) (bendJet func base) 0 := by
  have diff := (bent_rate second).fun_mul (((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const (√(2 * base)))
  refine (diff.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Function.comp_apply, bent_zero, bendJet, add_zero, div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]
    ring
  filter_upwards [(bent_near base).eventually reg] with point here
  exact (here.hasDerivAt.comp point (bent_diff base point)).deriv

theorem bend_limit (reg : ∀ᶠ point in 𝓝 base, DifferentiableAt ℝ func point)
    (second : DifferentiableAt ℝ (deriv func) base) (positive : 0 < base) :
    Tendsto (fun step => secondStep (func base) (func (bent base step)) (func (bent base (-step))) / step ^ 2)
      (𝓝[≠] 0) (𝓝 (bendJet func base)) := by
  have regular := ((bent_near base).eventually reg).mono fun point here => here.comp point (bent_diff base point).differentiableAt
  simpa only [Function.comp_apply, bent_zero] using centered_limit regular (bent_second reg second positive)

end LongestPeriod.Passage

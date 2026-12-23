module

public import Canard.TailSignal

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage.Tail
open Driven

abbrev Args := Data ℝ Coeff Plane

def field (input : ℝ × Coeff × Plane) : Plane :=
  let denom := 1 + input.2.1.2.2 * input.2.2.1
  ((input.2.1.2.1 + input.1 * input.2.1.1) / denom, input.2.1.1 / denom)

def tube : Set (ℝ × Coeff × Plane) :=
  {input | 0 < input.2.2.1 ∧ 0 < 1 + input.2.1.2.2 * input.2.2.1}

theorem tube_open : IsOpen tube :=
  (isOpen_lt continuous_const continuous_snd.snd.fst).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_snd.fst.snd.snd.mul continuous_snd.snd.fst)))

theorem field_smooth : ContDiffOn ℝ ∞ field tube := by
  unfold field
  refine ContDiffOn.prodMk (ContDiffOn.fun_div ?_ ?_ ?_) (ContDiffOn.fun_div ?_ ?_ ?_)
  all_goals first | fun_prop | exact fun _ mem => mem.2.ne'

def rate (mark time level : ℝ) := (4 * (1 - time) / mark) / (1 + 2 * (1 - time) ^ 4 / mark ^ 2 * level)

variable {fast slow : ℝ → ℝ} {fold radius mark cut : ℝ} {drive : ℝ → Signal Coeff}

theorem rate_bound (high : 0 < mark) {time level : ℝ} (mem : time ∈ Window) (above : 0 ≤ level) :
    rate mark time level ∈ Icc 0 (4 / mark) := by
  have bound : 1 ≤ 1 + 2 * (1 - time) ^ 4 / mark ^ 2 * level := le_add_of_nonneg_right (by positivity)
  unfold rate
  have := sub_nonneg.mpr mem.2
  refine ⟨by positivity, (div_le_self (by positivity) bound).trans ?_⟩
  apply div_le_div_of_nonneg_right _ high.le
  linarith [mem.1]

theorem limit_curve (high : 0 < mark) (positive : 0 < cut) :
    ∃ path : ℝ → ℝ, path 0 = cut ∧ (∀ time ∈ Window, HasDerivAt path (rate mark time (path time)) time) ∧
      ∀ time ∈ Window, 0 < path time := by
  let guard := fun time => cut + 4 / mark * time
  have bounds : cut ≤ cut + 4 / mark := le_add_of_nonneg_right (by positivity)
  have regular : BoxRegular (rate mark) 0 1 cut (cut + 4 / mark) := by
    unfold BoxRegular Function.uncurry rate
    refine ContDiffOn.fun_div (by fun_prop) (by fun_prop) ?_
    intro point mem
    have := positive.trans_le mem.2.1
    positivity
  have guards : MapsTo guard Window (Icc cut (cut + 4 / mark)) := by
    intro time mem
    have pos : 0 < 4 / mark := by positivity
    exact ⟨le_add_of_nonneg_right (mul_nonneg pos.le mem.1),
      add_le_add_right (mul_le_of_le_one_right pos.le mem.2) _⟩
  have diff (time : ℝ) (_ : time ∈ Window) : HasDerivAt guard (4 / mark) time := by
    apply (((hasDerivAt_id' time).const_mul (4 / mark)).const_add cut).congr_deriv
    rw [mul_one]
  obtain ⟨path, first, deriv, inside⟩ := regular.trapped_solution (initial := cut) zero_le_one bounds
    (fun time _ => hasDerivAt_const time cut) diff (by simp [guard])
    (fun _ _ => ⟨le_rfl, bounds⟩) guards (fun _ mem => (rate_bound high mem positive.le).1)
    (fun _ mem => (rate_bound high mem (positive.le.trans (guards mem).1)).2)
  exact ⟨path, first, deriv, fun _ mem => positive.trans_le (inside _ mem).1⟩

theorem Encoding.reference (signal : Encoding fast slow fold radius mark drive)
    (high : 0 < mark) (positive : 0 < cut) :
    ∃ path, Curve field tube (0, drive 0, cut, cut) path := by
  obtain ⟨path, first, deriv, inside⟩ := limit_curve high positive
  refine ⟨fun time => (path time, path time), ⟨by simp [first], ?_, ?_⟩⟩
  · intro time mem
    have pos := inside time mem
    simp only [tube, mem_ofPred_eq, signal.zero, limiting, clamp_mem mem]
    exact ⟨pos, by positivity⟩
  · intro time mem
    simp only [signal.zero, field, limiting, zero_mul, add_zero, clamp_mem mem]
    exact (deriv time mem).prodMk (deriv time mem)

theorem Encoding.solver (signal : Encoding fast slow fold radius mark drive)
    (high : 0 < mark) (positive : 0 < cut) :
    ∃ terminal : Args → Plane, ContDiffAt ℝ ∞ terminal (0, drive 0, cut, cut) ∧
      ∀ᶠ other in 𝓝 ((0, drive 0, cut, cut) : Args), ∃ candidate,
        Curve field tube other candidate ∧ terminal other = candidate 1 := by
  obtain ⟨path, reference⟩ := signal.reference high positive
  obtain ⟨terminal, _, smooth, near⟩ := Driven.endpoint tube_open field_smooth reference
  exact ⟨terminal, smooth, near⟩

end LongestPeriod.Passage.Tail

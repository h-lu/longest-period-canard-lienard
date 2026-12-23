module

public import Canard.JetWeights

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def oddSample (fast slow core tail safe : ℝ → ℝ) (fold height delta bias : ℝ) (order : ℕ) (path : ℝ → ℝ)
    (level : ℝ) := (delta * path level) ^ (2 * order) * oddWeight fast slow core tail safe fold height order
      (sample fold height delta bias path level)

variable {fast slow core tail safe path : ℝ → ℝ} {fold height lower upper delta bias base cap coeff level : ℝ}
  {order : ℕ}

theorem transport_integral {price main correction boundary weight : ℝ → ℝ} (ordered : -cap ≤ 0)
    (cost : ContinuousOn price (Icc (-cap) 0)) (first : ContinuousOn main (Icc (-cap) 0))
    (second : ContinuousOn correction (Icc (-cap) 0)) (edge : ContinuousOn boundary (Icc (-cap) 0))
    (reg : ContinuousOn weight (Icc (-cap) 0))
    (diff : ∀ level ∈ Ioo (-cap) 0, HasDerivAt (fun arg => delta * weight arg * boundary arg)
      (price level * weight level - main level * weight level - delta ^ 3 * (correction level * weight level)) level) :
    (∫ arg in (-cap)..0, price arg * weight arg) = (∫ arg in (-cap)..0, main arg * weight arg) +
      delta ^ 3 * (∫ arg in (-cap)..0, correction arg * weight arg) +
      delta * weight 0 * boundary 0 - delta * weight (-cap) * boundary (-cap) := by
  have initial := (cost.fun_mul reg).intervalIntegrable_of_Icc (μ := volume) ordered
  have lead := (first.fun_mul reg).intervalIntegrable_of_Icc (μ := volume) ordered
  have adjust := ((second.fun_mul reg).intervalIntegrable_of_Icc (μ := volume) ordered).const_mul (delta ^ 3)
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    ((continuousOn_const.fun_mul reg).fun_mul edge) diff ((initial.sub lead).sub adjust)
  rw [intervalIntegral.integral_sub (initial.sub lead) adjust, intervalIntegral.integral_sub initial lead,
    intervalIntegral.integral_const_mul] at identity
  linarith only [identity]

namespace DensityJet
variable (jet : DensityJet fast slow fold height order coeff core tail safe) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (arc : Crossing fast slow fold delta bias cap base path)
  (box : FoldBox fast slow fold delta bias cap) (valid : base ∈ Ioo 0 cap)
  (range : jetRange fast slow core fold height delta bias cap path)
include jet shape control arc box valid range

theorem edge_diff (mem : level ∈ Ioo (-cap) 0) :
    HasDerivAt (fun arg => delta * sensitivity fast slow fold delta bias cap base arg *
      boundaryWeight fast slow core safe height (sample fold height delta bias path arg))
      (densityRate slow fold delta bias path level * sensitivity fast slow fold delta bias cap base level -
       oddSample fast slow core tail safe fold height delta bias order path level *
         sensitivity fast slow fold delta bias cap base level - delta ^ 3 *
         (chordWeight fast slow core safe height (sample fold height delta bias path level) *
           sensitivity fast slow fold delta bias cap base level)) level := by
  have same : (fun arg => delta * sensitivity fast slow fold delta bias cap base arg *
      boundaryWeight fast slow core safe height (sample fold height delta bias path arg)) =
      fun arg => delta * crossingFlux fast slow fold delta bias cap base path arg *
        dslope (evenDensity core safe bias) (instantDrop delta arg) (crossingDrop fast fold height delta path arg) := by
    funext arg
    simp only [boundaryWeight, sample, crossingFlux, lateral, crossingDrop, instantDrop, sub_add_cancel_left, neg_mul]
    ring
  rw [same, jet.on_strip shape control arc box range (Ioo_subset_Icc_self mem)]
  apply (arc.flux_transport box shape control valid (jet.fixed_even bias) mem).congr_deriv
  simp only [oddSample, chordWeight, sample, crossingFlux, lateral, crossingDrop, instantDrop, sub_add_cancel_left, neg_mul]
  ring

theorem exact_variation :
    responseIntegral fast slow fold delta bias cap base (densityRate slow fold delta bias path) (-cap) 0 =
      responseIntegral fast slow fold delta bias cap base
        (oddSample fast slow core tail safe fold height delta bias order path) (-cap) 0 +
      delta ^ 3 * responseIntegral fast slow fold delta bias cap base
        (chordWeight fast slow core safe height ∘ sample fold height delta bias path) (-cap) 0 +
      delta * sensitivity fast slow fold delta bias cap base 0 *
        boundaryWeight fast slow core safe height (sample fold height delta bias path 0) -
      delta * sensitivity fast slow fold delta bias cap base (-cap) *
        boundaryWeight fast slow core safe height (sample fold height delta bias path (-cap)) := by
  have cont := HasDerivAt.continuousOn arc.equation
  have sampled := sample_continuous fold height delta bias cont
  have price : ContinuousOn (densityRate slow fold delta bias path) (Icc (-cap) 0) := fun arg mem =>
    (price_regular control (sample fold height delta bias path arg) (arc.regular box mem)).comp_continuousWithinAt
      (sampled arg mem)
  have odd : ContinuousOn (oddSample fast slow core tail safe fold height delta bias order path) (Icc (-cap) 0) :=
    ((continuousOn_const.fun_mul cont).pow _).fun_mul ((jet.odd_continuous shape control).comp_continuousOn sampled)
  exact transport_integral (neg_nonpos.mpr box.nonneg) price odd
    ((jet.chord_continuous shape control).comp_continuousOn sampled)
    ((jet.boundary_continuous shape control).comp_continuousOn sampled)
    (arc.sensitivity_continuous box shape control valid) (fun _ mem => jet.edge_diff shape control arc box valid range mem)

end DensityJet
end LongestPeriod.Passage

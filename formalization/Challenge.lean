module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics Metric TopologicalSpace
open scoped ContDiff Classical

namespace LongestPeriod.Paper

abbrev Plane := ℝ × ℝ
abbrev Ray := ℝ × ℝ × ℝ
abbrev Space := ℝ × Ray
abbrev PairSpace := ℝ × NonemptyCompacts Plane

def compactTrace (orbit : Set Plane) : NonemptyCompacts Plane :=
  if good : IsCompact orbit ∧ orbit.Nonempty then ⟨⟨orbit, good.1⟩, good.2⟩
  else ⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty _⟩

def field (fast slow : ℝ → ℝ) (eps bias : ℝ) (point : Plane) : Plane :=
  (point.2 - fast point.1, eps * (bias - slow point.1))

def cubic (pos : ℝ) : ℝ := pos ^ 2 / 2 + pos ^ 3 / 3

def cubeRoot (eps : ℝ) : ℝ := eps ^ (3 : ℝ)⁻¹

def logWidth (delta : ℝ) : ℝ := Real.log delta⁻¹

def Solves (rhs : Plane → Plane) (path : ℝ → Plane) : Prop :=
  ∀ time, HasDerivAt path (rhs (path time)) time

def Follows (rhs : Plane → Plane) (path : ℝ → Plane) (window : Set ℝ) : Prop :=
  ∀ time ∈ window, HasDerivAt path (rhs (path time)) time

def periods (path : ℝ → Plane) : Set ℝ :=
  {duration | 0 < duration ∧ Function.Periodic path duration}

def Cycle (rhs : Plane → Plane) (trace : Set Plane) (duration : ℝ) : Prop :=
  ∃ path : ℝ → Plane, Solves rhs path ∧ range path = trace ∧
    (∃ time, path time ≠ path 0) ∧ IsLeast (periods path) duration

def H1 (fast : ℝ → ℝ) (fold height : ℝ) : Prop :=
  ContDiff ℝ ∞ fast ∧ fold < 0 ∧ 0 < height ∧ fast 0 = 0 ∧ fast fold = height ∧
  (∀ pos, deriv fast pos = 0 ↔ pos = fold ∨ pos = 0) ∧
  deriv (deriv fast) fold < 0 ∧ 0 < deriv (deriv fast) 0 ∧
  Tendsto fast atBot atBot ∧ Tendsto fast atTop atTop

def H2 (slow : ℝ → ℝ) (fold lower upper : ℝ) : Prop :=
  ContDiff ℝ ∞ slow ∧ lower < 0 ∧ 0 < upper ∧ slow 0 = 0 ∧
  ∀ bias ∈ Icc lower upper, ∃ center, fold < center ∧ 0 < deriv slow center ∧
    ∀ pos, slow pos = bias ↔ pos = center

def Normalized (fast slow : ℝ → ℝ) (fold : ℝ) : Prop :=
  -deriv (deriv fast) fold = 1 ∧ -slow fold = 1

def left (fast : ℝ → ℝ) (fold : ℝ) : ℝ → ℝ := Function.invFunOn fast (Iic fold)
def middle (fast : ℝ → ℝ) (fold : ℝ) : ℝ → ℝ := Function.invFunOn fast (Icc fold 0)
def right (fast : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn fast (Ici 0)

def gamma (fast : ℝ → ℝ) (fold height : ℝ) : Set Plane :=
  (fun pos => (pos, fast pos)) '' Icc fold (right fast height) ∪
    Icc fold (right fast height) ×ˢ {height}

def density (slow : ℝ → ℝ) (bias pos : ℝ) : ℝ := (bias - slow pos)⁻¹

def divided (fast slow : ℝ → ℝ) (fold height drop : ℝ) : ℝ :=
  let mid := middle fast fold (height - drop)
  let outer := left fast fold (height - drop)
  (density slow 0 mid - density slow 0 outer) / (mid - outer)

def FiniteOrder (fast slow : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ) : Prop :=
  coeff ≠ 0 ∧ (fun drop => divided fast slow fold height drop - coeff * drop ^ order)
    =O[𝓝[>] (0 : ℝ)] (fun drop => drop ^ (order + 1))

def slowTime (fast slow : ℝ → ℝ) (fold height : ℝ) : ℝ :=
  ∫ level in (0 : ℝ)..height,
    density slow 0 (middle fast fold level) - density slow 0 (right fast level)

def loss (fast slow : ℝ → ℝ) (fold height start : ℝ) : ℝ :=
  ∫ level in start..height,
    density slow 0 (middle fast fold level) - density slow 0 (left fast fold level)

def relaxation (fast slow : ℝ → ℝ) (fold height bias : ℝ) : ℝ :=
  ∫ level in (0 : ℝ)..height,
    density slow bias (left fast fold level) - density slow bias (right fast level)

def Gaps (fast slow : ℝ → ℝ) (fold height lower : ℝ) : Prop :=
  (∀ start ∈ Ico 0 height, 0 < loss fast slow fold height start) ∧
    relaxation fast slow fold height lower < slowTime fast slow fold height

def LocalData (fast slow : ℝ → ℝ) (fold height lower upper : ℝ)
    (order : ℕ) (coeff : ℝ) : Prop :=
  H1 fast fold height ∧ H2 slow fold lower upper ∧ Normalized fast slow fold ∧
    FiniteOrder fast slow fold height order coeff ∧ 0 < coeff

def jumpTime (fast slow : ℝ → ℝ) (fold height : ℝ) : ℝ :=
  density slow 0 fold - density slow 0 (right fast height)

def foldCorrection (fast slow : ℝ → ℝ) (fold : ℝ) : ℝ :=
  2 * (deriv (deriv (deriv fast)) fold / 3 - deriv slow fold)

def separation (fast : ℝ → ℝ) (fold height bias : ℝ) (trace : Set Plane) : ℝ :=
  max |bias| (hausdorffDist trace (gamma fast fold height))

def Defeats (period bias : ℝ) (orbit : Set Plane) (other target : ℝ) (trace : Set Plane) : Prop :=
  other < period ∨ bias = target ∧ orbit = trace ∧ period = other

def Marked (fold height delta base : ℝ) (trace : Set Plane) : Prop :=
  (fold, height - delta ^ 2 * base) ∈ trace ∧
    ∀ level < height, (fold, level) ∈ trace → level = height - delta ^ 2 * base

def crossingSpeed (fast : ℝ → ℝ) (point : Plane) : ℝ := point.2 - fast point.1

def ReturnMap (fast slow : ℝ → ℝ) (eps bias : ℝ) (point : Plane) (duration : ℝ)
    (clock target : Plane → ℝ) : Prop :=
  crossingSpeed fast point ≠ 0 ∧ clock (bias, point.2) = duration ∧ target (bias, point.2) = point.2 ∧
  (∀ᶠ data in 𝓝 (bias, point.2), ContDiffAt ℝ ∞ clock data ∧ ContDiffAt ℝ ∞ target data) ∧
  ∃ window ∈ 𝓝 point.2, ∀ᶠ data in 𝓝 (bias, point.2), ∃ path : ℝ → Plane,
    0 < clock data ∧ Follows (field fast slow eps data.1) path (Icc 0 (clock data)) ∧
    path 0 = (point.1, data.2) ∧ path (clock data) = (point.1, target data) ∧
    ∀ time ∈ Ioo 0 (clock data), ∀ level ∈ window, path time ≠ (point.1, level)

def IsMultiplier (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane)
    (duration value : ℝ) : Prop :=
  ∃ point ∈ trace, ∃ clock target, ReturnMap fast slow eps bias point duration clock target ∧
    HasDerivAt (fun level => target (bias, level)) value point.2

def Hyperbolic (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) : Prop :=
  ∃ value, IsMultiplier fast slow eps bias trace duration value ∧ value ≠ 1

def Attracting (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) : Prop :=
  ∃ value, IsMultiplier fast slow eps bias trace duration value ∧ value ∈ Ioo 0 1

def Repelling (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane) (duration : ℝ) : Prop :=
  ∃ value, IsMultiplier fast slow eps bias trace duration value ∧ 1 < value

def closedTrip (rhs : Plane → Plane) (point : Plane) (length : ℝ) : Prop :=
  0 < length ∧ ∃ path, Follows rhs path (Icc 0 length) ∧ path 0 = point ∧ path length = point

def BiasContinuation (fast slow : ℝ → ℝ) (eps bias : ℝ) (trace : Set Plane)
    (duration : ℝ) (point : Plane) (levels lengths : ℝ → ℝ) (paths : ℝ → ℝ → Plane) : Prop :=
  crossingSpeed fast point ≠ 0 ∧ levels bias = point.2 ∧ lengths bias = duration ∧
  paths bias '' Icc 0 duration = trace ∧
  (∀ᶠ param in 𝓝 bias, let full := paths param; let period := lengths param
    ContDiffAt ℝ ∞ levels param ∧ ContDiffAt ℝ ∞ lengths param ∧
    Follows (field fast slow eps param) full (Icc 0 period) ∧ full 0 = (point.1, levels param) ∧
    full period = full 0 ∧ Cycle (field fast slow eps param) (full '' Icc 0 period) period ∧
    ∀ time ∈ Icc 0 period, ContDiffAt ℝ ∞ (fun pair : Plane => paths pair.1 pair.2) (param, time)) ∧
  ∀ᶠ pair in 𝓝 ((bias, point.2), duration), let data := pair.1
    closedTrip (field fast slow eps data.1) (point.1, data.2) pair.2 ↔
      levels data.1 = data.2 ∧ lengths data.1 = pair.2

def PeriodChange (period coord curve : ℝ → ℝ) (point : ℝ) : Prop :=
  (∀ᶠ value in 𝓝 (coord point), ContDiffAt ℝ ∞ period value) ∧
  (∀ᶠ value in 𝓝 point, ContDiffAt ℝ ∞ coord value) ∧
  deriv coord point ≠ 0 ∧ curve =ᶠ[𝓝 point] period ∘ coord

def StationaryThrough (period : ℝ → ℝ) (point : ℝ) (order : ℕ) : Prop :=
  ∀ degree < order, iteratedDeriv degree (deriv period) point = 0

def CriticalOrder (period : ℝ → ℝ) (point : ℝ) (order : ℕ) : Prop :=
  0 < order ∧ StationaryThrough period point order ∧ iteratedDeriv order (deriv period) point ≠ 0

def RegularAt (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ)
    (pos base : ℝ) (data : ℝ → Plane) (periods : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop :=
  (data base).1 = bias ∧ traces base = orbit ∧ periods base = duration ∧
  crossingSpeed fast (pos, (data base).2) ≠ 0 ∧ deriv data base ≠ 0 ∧
  ∀ᶠ param in 𝓝 base, ContDiffAt ℝ ∞ data param ∧ ContDiffAt ℝ ∞ periods param ∧
    Cycle (field fast slow eps (data param).1) (traces param) (periods param) ∧
    (pos, (data param).2) ∈ traces param

def SectionChart (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ)
    (pos base : ℝ) (data : ℝ → Plane) (periods : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop :=
  RegularAt fast slow eps bias orbit duration pos base data periods traces ∧
  ∃ read : Plane → ℝ, read (data base) = base ∧
    ∀ᶠ p in 𝓝 (data base), ContDiffAt ℝ ∞ read p ∧ ∀ trace period,
      Cycle (field fast slow eps p.1) trace period → (pos, p.2) ∈ trace →
      data (read p) = p ∧ traces (read p) = trace ∧ periods (read p) = period

def Critical (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) : Prop :=
  ∃ pos base data periods traces,
    RegularAt fast slow eps bias orbit duration pos base data periods traces ∧
    deriv periods base = 0

def Multiplicity (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane)
    (duration : ℝ) (order : ℕ) : Prop :=
  ∃ pos base data periods traces,
    RegularAt fast slow eps bias orbit duration pos base data periods traces ∧
    CriticalOrder periods base order

def LocalMaxPair (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) : Prop :=
  ∃ pos base data periods traces,
    RegularAt fast slow eps bias orbit duration pos base data periods traces ∧
    IsLocalMax periods base

def NondegBiasMax (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) : Prop :=
  Hyperbolic fast slow eps bias orbit duration ∧
  ∃ point ∈ orbit, ∃ levels lengths paths,
    BiasContinuation fast slow eps bias orbit duration point levels lengths paths ∧
    IsLocalMax lengths bias ∧ deriv lengths bias = 0 ∧ deriv (deriv lengths) bias < 0

def regularPairs (fast slow : ℝ → ℝ) (lower upper eps : ℝ) : Set PairSpace :=
  {pair | pair.1 ∈ Ioo lower upper ∧ ∃ duration pos base data periods traces,
    SectionChart fast slow eps pair.1 pair.2 duration pos base data periods traces}

def SmoothStrand (fast slow : ℝ → ℝ) (lower upper eps : ℝ) (strand : Set PairSpace) : Prop :=
  IsConnected strand ∧ strand ⊆ regularPairs fast slow lower upper eps ∧
  ∀ pair ∈ strand, ∀ duration pos base data periods traces,
    SectionChart fast slow eps pair.1 pair.2 duration pos base data periods traces →
    ∃ left right, base ∈ Ioo left right ∧
      InjOn (fun p => ((data p).1, compactTrace (traces p))) (Ioo left right) ∧
      ContinuousOn (fun p => ((data p).1, compactTrace (traces p))) (Ioo left right) ∧
      MapsTo (fun p => ((data p).1, compactTrace (traces p))) (Ioo left right) strand ∧
      ∀ param ∈ Ioo left right,
        SectionChart fast slow eps (data param).1 (compactTrace (traces param)) (periods param)
          pos param data periods traces ∧
        ∀ region ∈ 𝓝 param, ∀ᶠ other in 𝓝 ((data param).1, compactTrace (traces param)), ∀ time,
          Cycle (field fast slow eps other.1) other.2 time →
          ∃ value ∈ region ∩ Ioo left right,
            ((data value).1, compactTrace (traces value)) = other ∧ periods value = time

def AiryBlowup (ai : ℝ → ℝ) (alpha : ℝ) (gain : Ray → ℝ) : Prop :=
  (∀ arg, HasDerivAt ai (deriv ai arg) arg) ∧
  (∀ arg, HasDerivAt (deriv ai) (arg * ai arg) arg) ∧
  ai 0 = 1 / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) ∧ Tendsto ai atTop (𝓝 0) ∧
  IsGreatest {arg | ai arg = 0} alpha ∧ alpha < 0 ∧ gain 0 = 0 ∧
  ∀ vec, vec ≠ 0 → 0 < gain vec ∧
    vec.1 ^ 2 * gain vec ^ 2 + vec.2.1 ^ 2 * gain vec ^ 4 + vec.2.2 ^ 2 * gain vec ^ 6 = 1

def liftSet (gain : Ray → ℝ) (fold height eps : ℝ) (trace : Set Plane) : Set Space :=
  (fun point : Plane =>
    let vec : Ray := (point.1 - fold, point.2 - height, eps)
    let g := gain vec
    (g⁻¹, (g * vec.1, g ^ 2 * vec.2.1, g ^ 3 * vec.2.2))) '' trace

def liftedLimit (ai : ℝ → ℝ) (alpha : ℝ) (gain : Ray → ℝ)
    (fast : ℝ → ℝ) (fold height : ℝ) : Set Space :=
  let pole := -(2 ^ (1 / 3 : ℝ)) * alpha
  let profile := fun h : ℝ => 2 ^ (2 / 3 : ℝ) * deriv ai (-(2 ^ (-(1 / 3) : ℝ)) * h) /
    ai (-(2 ^ (-(1 / 3) : ℝ)) * h)
  let dir := fun vec : Ray =>
    let g := gain vec; (g * vec.1, g ^ 2 * vec.2.1, g ^ 3 * vec.2.2)
  liftSet gain fold height 0 (gamma fast fold height \ {(fold, height)}) ∪
    ((fun coord => ((0 : ℝ), dir (coord, -1, 0))) '' Icc (-√2) (√2) ∪
      closure ((fun h => ((0 : ℝ), dir (profile h, h, 1))) '' Iio pole))

def periodModel (alpha : ℝ) (fast slow : ℝ → ℝ) (fold height delta : ℝ) : ℝ :=
  slowTime fast slow fold height / delta ^ 3 +
    jumpTime fast slow fold height * (-(2 ^ (1 / 3 : ℝ)) * alpha) / delta +
    (jumpTime fast slow fold height * foldCorrection fast slow fold - deriv (density slow 0) fold) *
      logWidth delta

/-- **Theorem 1** (`paper/results.tex`, `\label{th:main}`). -/
theorem theorem_one {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (ai : ℝ → ℝ) (alpha : ℝ) (gain : Ray → ℝ), AiryBlowup ai alpha gain ∧
      ∃ radius > 0, ∃ cost > 0,
        ∃ (biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
          (∀ᶠ eps in 𝓝[>] (0 : ℝ),
            separation fast fold height (biases eps) (traces eps) < radius ∧
            Cycle (field fast slow eps (biases eps)) (traces eps) (periods eps) ∧
            IsLeast (Prod.fst '' traces eps) (minima eps) ∧
            NondegBiasMax fast slow eps (biases eps) (traces eps) (periods eps) ∧
            Multiplicity fast slow eps (biases eps) (traces eps) (periods eps) 1 ∧
            (∃ strand, SmoothStrand fast slow lower upper eps strand ∧
              ∀ pair : PairSpace, dist pair (0, compactTrace (gamma fast fold height)) < radius →
                ∀ duration, Cycle (field fast slow eps pair.1) pair.2 duration → pair ∈ strand) ∧
            (∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
              separation fast fold height bias orbit < radius →
              ∃ pos base data pds trs,
                SectionChart fast slow eps bias orbit duration pos base data pds trs) ∧
            (∃ L : List ((ℝ × Set Plane × ℝ) × ℕ),
              (∀ bias orbit duration,
                (Critical fast slow eps bias orbit duration ∧
                  separation fast fold height bias orbit < radius) ↔
                ∃ m, ((bias, orbit, duration), m) ∈ L) ∧
              (∀ p ∈ L, p.2 = 1 ∨ p.2 = 2) ∧
              (∀ p ∈ L, Multiplicity fast slow eps p.1.1 p.1.2.1 p.1.2.2 p.2) ∧
              L.Nodup ∧ (L.map Prod.snd).sum ≤ 3) ∧
            (∃ M : List (ℝ × Set Plane × ℝ),
              (∀ bias orbit duration,
                (LocalMaxPair fast slow eps bias orbit duration ∧
                  separation fast fold height bias orbit < radius) ↔
                (bias, orbit, duration) ∈ M) ∧
              M.Nodup ∧ 1 ≤ M.length ∧ M.length ≤ 2 ∧
              (∀ p ∈ M, NondegBiasMax fast slow eps p.1 p.2.1 p.2.2 ∧
                Multiplicity fast slow eps p.1 p.2.1 p.2.2 1)) ∧
            (∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
              separation fast fold height bias orbit < radius →
              Defeats (periods eps) (biases eps) (traces eps) duration bias orbit) ∧
            (∀ bias orbit duration, Critical fast slow eps bias orbit duration →
              separation fast fold height bias orbit < radius →
              |duration - periodModel alpha fast slow fold height (cubeRoot eps)| ≤ cost)) ∧
          (Gaps fast slow fold height lower →
            ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ orbit duration,
              Cycle (field fast slow eps bias) orbit duration →
              Defeats (periods eps) (biases eps) (traces eps) duration bias orbit) ∧
          (∀ tol > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
            Critical fast slow eps bias orbit duration →
            separation fast fold height bias orbit < radius →
            separation fast fold height bias orbit < tol ∧
            hausdorffDist (liftSet gain fold height eps orbit)
              (liftedLimit ai alpha gain fast fold height) < tol) ∧
          (order = 0 →
            (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
              Cycle (field fast slow eps bias) orbit duration →
              separation fast fold height bias orbit < radius →
              (Critical fast slow eps bias orbit duration ↔
                bias = biases eps ∧ orbit = traces eps ∧ duration = periods eps)) ∧
            (fun eps => (fold - minima eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps))) := by
  sorry

/-- **Theorem 2** (`paper/results.tex`, `\label{th:examples}`). -/
theorem theorem_two :
    ∃ family : ℝ → Polynomial ℝ, ∀ {b : ℝ}, b ∈ Icc (3 : ℝ) 4 →
      (family b).natDegree = 13 ∧
      let slow := fun x : ℝ => (family b).eval x
      ∃ lower upper,
        LocalData cubic slow (-1) (1 / 6) lower upper 4 1 ∧
        Gaps cubic slow (-1) (1 / 6) lower ∧
        ∃ radius > 0,
          ∃ (biasLog periodLog dLog biasDeep periodDeep dDeep : ℝ → ℝ)
            (traceLog traceDeep : ℝ → Set Plane),
            (∀ᶠ eps in 𝓝[>] (0 : ℝ),
              separation cubic (-1) (1 / 6) (biasLog eps) (traceLog eps) < radius ∧
              separation cubic (-1) (1 / 6) (biasDeep eps) (traceDeep eps) < radius ∧
              (biasLog eps, traceLog eps, periodLog eps) ≠
                (biasDeep eps, traceDeep eps, periodDeep eps) ∧
              NondegBiasMax cubic slow eps (biasLog eps) (traceLog eps) (periodLog eps) ∧
              Multiplicity cubic slow eps (biasLog eps) (traceLog eps) (periodLog eps) 1 ∧
              NondegBiasMax cubic slow eps (biasDeep eps) (traceDeep eps) (periodDeep eps) ∧
              Multiplicity cubic slow eps (biasDeep eps) (traceDeep eps) (periodDeep eps) 1 ∧
              (∀ bias orbit duration,
                (LocalMaxPair cubic slow eps bias orbit duration ∧
                  separation cubic (-1) (1 / 6) bias orbit < radius) ↔
                (bias, orbit, duration) = (biasLog eps, traceLog eps, periodLog eps) ∨
                (bias, orbit, duration) = (biasDeep eps, traceDeep eps, periodDeep eps)) ∧
              (∃ strand, SmoothStrand cubic slow lower upper eps strand ∧
                ∃ (biasAtS periodAtS : ℝ → ℝ) (traceAtS : ℝ → Set Plane) (s1 s2 : ℝ),
                  s1 < s2 ∧
                  biasAtS s1 = biasLog eps ∧ traceAtS s1 = traceLog eps ∧
                  periodAtS s1 = periodLog eps ∧
                  biasAtS s2 = biasDeep eps ∧ traceAtS s2 = traceDeep eps ∧
                  periodAtS s2 = periodDeep eps ∧
                  InjOn biasAtS (Icc s1 s2) ∧
                  ∀ t ∈ Icc s1 s2,
                    (biasAtS t, compactTrace (traceAtS t)) ∈ strand ∧
                    Cycle (field cubic slow eps (biasAtS t)) (traceAtS t) (periodAtS t) ∧
                    Repelling cubic slow eps (biasAtS t) (traceAtS t) (periodAtS t) ∧
                    deriv biasAtS t ≠ 0 ∧
                    ∃ levels lengths paths,
                      BiasContinuation cubic slow eps (biasAtS t) (traceAtS t) (periodAtS t)
                        (-1, 1 / 6 - cubeRoot eps ^ 2 * t) levels lengths paths ∧
                      PeriodChange lengths biasAtS periodAtS t) ∧
              0 < dLog eps ∧ dLog eps < dDeep eps ∧
              Marked (-1) (1 / 6) (cubeRoot eps) (dLog eps / cubeRoot eps ^ 2) (traceLog eps) ∧
              Marked (-1) (1 / 6) (cubeRoot eps) (dDeep eps / cubeRoot eps ^ 2) (traceDeep eps) ∧
              (field cubic slow eps (biasLog eps) (-1, 1 / 6 - dLog eps)).1 < 0 ∧
              (field cubic slow eps (biasDeep eps) (-1, 1 / 6 - dDeep eps)).1 < 0) ∧
            Tendsto (fun eps => dLog eps / (eps * Real.log (1 / eps)) ^ (2 / 3 : ℝ))
              (𝓝[>] (0 : ℝ)) (𝓝 ((7 / (2 * √2)) ^ (2 / 3 : ℝ))) ∧
            dDeep ~[𝓝[>] 0] (fun eps => √(b * eps)) ∧
            (b < 11 / 3 → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
              periodDeep eps < periodLog eps ∧
              ∀ bias ∈ Icc lower upper, ∀ orbit duration,
                Cycle (field cubic slow eps bias) orbit duration →
                Defeats (periodLog eps) (biasLog eps) (traceLog eps) duration bias orbit) ∧
            (11 / 3 ≤ b → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
              periodLog eps < periodDeep eps ∧
              ∀ bias ∈ Icc lower upper, ∀ orbit duration,
                Cycle (field cubic slow eps bias) orbit duration →
                Defeats (periodDeep eps) (biasDeep eps) (traceDeep eps) duration bias orbit) := by
  sorry

/-- **Theorem 3** (`paper/results.tex`, `\label{th:lift}`). -/
theorem theorem_three {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
    (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (ai : ℝ → ℝ) (alpha : ℝ) (gain : Ray → ℝ), AiryBlowup ai alpha gain ∧
      ∃ radius > 0, ∃ cost > 0,
        (∀ᶠ eps in 𝓝[>] (0 : ℝ),
          (∃ bias orbit duration, Critical fast slow eps bias orbit duration ∧
            separation fast fold height bias orbit < radius) ∧
          ∀ bias orbit duration, Cycle (field fast slow eps bias) orbit duration →
            separation fast fold height bias orbit < radius →
            (∃ pos base data pds trs,
              SectionChart fast slow eps bias orbit duration pos base data pds trs) ∧
            (Critical fast slow eps bias orbit duration →
              Hyperbolic fast slow eps bias orbit duration ∧
              |duration - periodModel alpha fast slow fold height (cubeRoot eps)| ≤ cost)) ∧
        ∀ tol > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
          Critical fast slow eps bias orbit duration →
          separation fast fold height bias orbit < radius →
          separation fast fold height bias orbit < tol ∧
          hausdorffDist (liftSet gain fold height eps orbit)
            (liftedLimit ai alpha gain fast fold height) < tol := by
  sorry

/-- **Corollary 4** (`paper/results.tex`, `\label{cor:vdp}`). -/
theorem corollary_four :
    ∃ (ai : ℝ → ℝ) (alpha : ℝ) (gain : Ray → ℝ), AiryBlowup ai alpha gain ∧
      let pole := -(2 ^ (1 / 3 : ℝ)) * alpha
      ∃ (biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
        (∀ᶠ eps : ℝ in 𝓝[>] 0,
          let bias := biases eps
          let period := periods eps
          (-1 / 2 ≤ bias ∧ Cycle (field cubic id eps bias) (traces eps) period ∧
            ∀ a ≥ -1 / 2, ∀ orbit time, Cycle (field cubic id eps a) orbit time → time ≤ period) ∧
          (∀ pair : ℝ × Set Plane, ∀ time,
            (-1 / 2 ≤ pair.1 ∧ Cycle (field cubic id eps pair.1) pair.2 time ∧
              ∀ a ≥ -1 / 2, ∀ orbit t, Cycle (field cubic id eps a) orbit t → t ≤ time) →
            pair = (bias, traces eps) ∧ time = period) ∧
          Hyperbolic cubic id eps bias (traces eps) period ∧
          Attracting cubic id eps bias (traces eps) period ∧
          IsLeast (Prod.fst '' traces eps) (minima eps) ∧
          ∃ point ∈ traces eps, ∃ levels lengths paths,
            BiasContinuation cubic id eps bias (traces eps) period point levels lengths paths ∧
            IsLocalMax lengths bias ∧ deriv lengths bias = 0 ∧ deriv (deriv lengths) bias < 0) ∧
        (fun eps => (-1 - minima eps) ^ 3) ~[𝓝[>] 0] (fun eps => eps * Real.log (1 / eps)) ∧
        Tendsto (fun eps => hausdorffDist (liftSet gain (-1) (1 / 6) eps (traces eps))
          (liftedLimit ai alpha gain cubic (-1) (1 / 6))) (𝓝[>] 0) (𝓝 0) ∧
        (fun eps => biases eps - (-eps - 12 * eps ^ 2)) =O[𝓝[>] 0] (fun eps => eps ^ 3) ∧
        (fun eps => periods eps -
          (9 / (8 * eps) + 3 * pole * eps ^ (-(1 : ℝ) / 3) - Real.log (1 / eps)))
          =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  sorry

end LongestPeriod.Paper

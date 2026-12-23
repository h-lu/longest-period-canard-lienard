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

public import Canard.Riccati
public import Canard.PeakIntegral
public import Canard.PeakPeriod
public import Canard.LabeledPeriods
public import Canard.UniqueCritical
public import Canard.SingleStrand
public import Canard.ClosingHigher
public import Canard.PeriodPrecision
public import Canard.TheoremTwo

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

/-! ### Private bridge lemmas to `LongestPeriod.*` -/

private theorem compactTrace_bridge (orbit : Set Plane) :
    compactTrace orbit = LongestPeriod.compactTrace orbit := by
  unfold compactTrace LongestPeriod.compactTrace
  split_ifs <;> rfl

private theorem H1_iff {fast : ℝ → ℝ} {fold height : ℝ} :
    H1 fast fold height ↔ LongestPeriod.H1 fast fold height := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j⟩; exact ⟨a, b, c, d, e, f, g, h, i, j⟩
  · intro h; exact ⟨h.smooth, h.negative, h.positive, h.bottom, h.top, h.stationary,
      h.concave, h.convex, h.leftEnd, h.rightEnd⟩

private theorem H2_iff {slow : ℝ → ℝ} {fold lower upper : ℝ} :
    H2 slow fold lower upper ↔ LongestPeriod.H2 slow fold lower upper := by
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, c, d, e⟩
  · intro h; exact ⟨h.smooth, h.lowerNeg, h.upperPos, h.zero, h.root⟩

private theorem LocalData_iff {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ} :
    LocalData fast slow fold height lower upper order coeff ↔
      LongestPeriod.LocalData fast slow fold height lower upper order coeff := by
  constructor
  · rintro ⟨h1, h2, hu, hf, hp⟩; exact ⟨H1_iff.mp h1, H2_iff.mp h2, hu, hf, hp⟩
  · intro h; exact ⟨H1_iff.mpr h.shape, H2_iff.mpr h.bias, h.units, h.finite, h.positive⟩

private theorem ReturnMap_iff {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {point : Plane}
    {clock target : Plane → ℝ} :
    ReturnMap fast slow eps bias point duration clock target ↔
      LongestPeriod.ReturnMap fast slow eps bias point duration clock target := by
  constructor
  · rintro ⟨a, b, c, d, w, hw, he⟩
    refine ⟨a, b, c, d, w, hw, he.mono fun _ ⟨path, p1, p2, p3, p4, p5⟩ => ⟨path, p1, p2, p3, p4, p5⟩⟩
  · intro h
    obtain ⟨w, hw, he⟩ := h.first
    refine ⟨h.transverse, h.hit, h.fixed, h.smooth, w, hw,
      he.mono fun _ ⟨path, arc⟩ => ⟨path, arc.positive, arc.sol, arc.begins, arc.ends, arc.avoids⟩⟩

private theorem IsMultiplier_iff {fast slow : ℝ → ℝ} {eps bias duration value : ℝ}
    {trace : Set Plane} :
    IsMultiplier fast slow eps bias trace duration value ↔
      LongestPeriod.IsMultiplier fast slow eps bias trace duration value := by
  constructor
  · rintro ⟨pt, hpt, cl, tg, rm, hd⟩; exact ⟨pt, hpt, cl, tg, ReturnMap_iff.mp rm, hd⟩
  · rintro ⟨pt, hpt, cl, tg, rm, hd⟩; exact ⟨pt, hpt, cl, tg, ReturnMap_iff.mpr rm, hd⟩

private theorem Hyperbolic_of {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
    {trace : Set Plane} (h1 : LongestPeriod.H1 fast fold height)
    (h2 : LongestPeriod.H2 slow fold lower upper)
    (cyc : LongestPeriod.Cycle (LongestPeriod.field fast slow eps bias) trace duration)
    (hyp : LongestPeriod.Hyperbolic fast slow eps bias trace duration) :
    Hyperbolic fast slow eps bias trace duration :=
  ⟨_, IsMultiplier_iff.mpr (cyc.multiplier_spec h1 h2), hyp⟩

private theorem Attracting_of {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
    {trace : Set Plane} (h1 : LongestPeriod.H1 fast fold height)
    (h2 : LongestPeriod.H2 slow fold lower upper)
    (cyc : LongestPeriod.Cycle (LongestPeriod.field fast slow eps bias) trace duration)
    (att : LongestPeriod.Attracting fast slow eps bias trace duration) :
    Attracting fast slow eps bias trace duration :=
  ⟨_, IsMultiplier_iff.mpr (cyc.multiplier_spec h1 h2), att⟩

private theorem Repelling_of {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
    {trace : Set Plane} (h1 : LongestPeriod.H1 fast fold height)
    (h2 : LongestPeriod.H2 slow fold lower upper)
    (cyc : LongestPeriod.Cycle (LongestPeriod.field fast slow eps bias) trace duration)
    (rep : LongestPeriod.Repelling fast slow eps bias trace duration) :
    Repelling fast slow eps bias trace duration :=
  ⟨_, IsMultiplier_iff.mpr (cyc.multiplier_spec h1 h2), rep⟩

private theorem BiasContinuation_iff {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {trace : Set Plane}
    {point : Plane} {levels lengths : ℝ → ℝ} {paths : ℝ → ℝ → Plane} :
    BiasContinuation fast slow eps bias trace duration point levels lengths paths ↔
      LongestPeriod.BiasContinuation fast slow eps bias trace duration point levels lengths paths := by
  constructor
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, e, f⟩
  · intro h; exact ⟨h.transverse, h.initial, h.period, h.image, h.family, h.complete⟩

private theorem PeriodChange_iff {period coord curve : ℝ → ℝ} {point : ℝ} :
    PeriodChange period coord curve point ↔ LongestPeriod.PeriodChange period coord curve point := by
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, d⟩
  · intro h; exact ⟨h.smooth, h.regular, h.nonzero, h.same⟩

private theorem RegularAt_iff {fast slow : ℝ → ℝ} {eps bias duration pos base : ℝ}
    {orbit : Set Plane} {data : ℝ → Plane} {periods : ℝ → ℝ} {traces : ℝ → Set Plane} :
    RegularAt fast slow eps bias orbit duration pos base data periods traces ↔
      LongestPeriod.RegularAt fast slow eps bias orbit duration ⟨pos, base, data, periods, traces⟩ := by
  constructor
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, e, f⟩
  · intro h; exact ⟨h.start, h.trace, h.period, h.transverse, h.moving, h.nearby⟩

private theorem SectionChart_iff {fast slow : ℝ → ℝ} {eps bias duration pos base : ℝ}
    {orbit : Set Plane} {data : ℝ → Plane} {periods : ℝ → ℝ} {traces : ℝ → Set Plane} :
    SectionChart fast slow eps bias orbit duration pos base data periods traces ↔
      LongestPeriod.SectionChart fast slow eps bias orbit duration ⟨pos, base, data, periods, traces⟩ := by
  constructor
  · rintro ⟨hr, r⟩; exact ⟨RegularAt_iff.mp hr, r⟩
  · intro h; exact ⟨RegularAt_iff.mpr h.toRegularAt, h.recovers⟩

private theorem Critical_iff {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {orbit : Set Plane} :
    Critical fast slow eps bias orbit duration ↔ LongestPeriod.Critical fast slow eps bias orbit duration := by
  constructor
  · rintro ⟨pos, base, data, pds, trs, hr, hz⟩; exact ⟨⟨pos, base, data, pds, trs⟩, RegularAt_iff.mp hr, hz⟩
  · rintro ⟨⟨pos, base, data, pds, trs⟩, hr, hz⟩; exact ⟨pos, base, data, pds, trs, RegularAt_iff.mpr hr, hz⟩

private theorem Multiplicity_iff {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {orbit : Set Plane}
    {order : ℕ} :
    Multiplicity fast slow eps bias orbit duration order ↔
      LongestPeriod.Multiplicity fast slow eps bias orbit duration order := by
  constructor
  · rintro ⟨pos, base, data, pds, trs, hr, ho⟩; exact ⟨⟨pos, base, data, pds, trs⟩, RegularAt_iff.mp hr, ho⟩
  · rintro ⟨⟨pos, base, data, pds, trs⟩, hr, ho⟩; exact ⟨pos, base, data, pds, trs, RegularAt_iff.mpr hr, ho⟩

private theorem LocalMaxPair_iff {fast slow : ℝ → ℝ} {eps bias duration : ℝ} {orbit : Set Plane} :
    LocalMaxPair fast slow eps bias orbit duration ↔
      LongestPeriod.LocalMaxPair fast slow eps bias orbit duration := by
  constructor
  · rintro ⟨pos, base, data, pds, trs, hr, hm⟩; exact ⟨⟨pos, base, data, pds, trs⟩, RegularAt_iff.mp hr, hm⟩
  · rintro ⟨⟨pos, base, data, pds, trs⟩, hr, hm⟩; exact ⟨pos, base, data, pds, trs, RegularAt_iff.mpr hr, hm⟩

private theorem NondegBiasMax_of {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
    {orbit : Set Plane} (h1 : LongestPeriod.H1 fast fold height)
    (h2 : LongestPeriod.H2 slow fold lower upper)
    (cyc : LongestPeriod.Cycle (LongestPeriod.field fast slow eps bias) orbit duration)
    (nd : LongestPeriod.Passage.NondegBiasMax fast slow eps bias orbit duration) :
    NondegBiasMax fast slow eps bias orbit duration := by
  obtain ⟨hyp, pt, hpt, lv, ln, pa, br, hmx, hd1, hd2⟩ := nd
  exact ⟨Hyperbolic_of h1 h2 cyc hyp, pt, hpt, lv, ln, pa, BiasContinuation_iff.mpr br, hmx, hd1, hd2⟩

private theorem regularPairs_eq {fast slow : ℝ → ℝ} {lower upper eps : ℝ} :
    regularPairs fast slow lower upper eps = LongestPeriod.regularPairs fast slow lower upper eps := by
  ext pair
  constructor
  · rintro ⟨hi, d, pos, base, data, pds, trs, hc⟩
    exact ⟨hi, d, ⟨pos, base, data, pds, trs⟩, SectionChart_iff.mp hc⟩
  · rintro ⟨hi, d, ⟨pos, base, data, pds, trs⟩, hc⟩
    exact ⟨hi, d, pos, base, data, pds, trs, SectionChart_iff.mpr hc⟩

private theorem SmoothStrand_of {fast slow : ℝ → ℝ} {lower upper eps : ℝ} {strand : Set PairSpace}
    (hs : LongestPeriod.SmoothStrand fast slow lower upper eps strand) :
    SmoothStrand fast slow lower upper eps strand := by
  refine ⟨hs.connected, by rw [regularPairs_eq]; exact hs.regular, ?_⟩
  intro pair hp duration pos base data pds trs hc
  obtain ⟨l, r, hb, hinj, hcont, hmap, hrest⟩ :=
    hs.slices pair hp duration ⟨pos, base, data, pds, trs⟩ (SectionChart_iff.mp hc)
  have hpe : (fun p => ((data p).1, compactTrace (trs p))) =
      LongestPeriod.Variation.pair ⟨pos, base, data, pds, trs⟩ :=
    funext fun p => Prod.ext rfl (compactTrace_bridge (trs p))
  refine ⟨l, r, hb, ?_, ?_, ?_, ?_⟩
  · rw [hpe]; exact hinj
  · rw [hpe]; exact hcont
  · rw [hpe]; exact hmap
  · intro param hpar
    have ⟨hc', hall⟩ := hrest param hpar
    have hpt : ((data param).1, compactTrace (trs param)) =
        LongestPeriod.Variation.pair ⟨pos, base, data, pds, trs⟩ param := congrFun hpe param
    refine ⟨?_, ?_⟩
    · rw [compactTrace_bridge]; exact SectionChart_iff.mpr hc'
    · intro region hreg
      rw [hpt]
      filter_upwards [hall region hreg] with other hoth time hcyc
      obtain ⟨v, hv, hveq, hpt_eq⟩ := hoth time hcyc
      exact ⟨v, hv, (congrFun hpe v).trans hveq, hpt_eq⟩

private theorem cubic_eq : cubic = LongestPeriod.cubic := rfl

private theorem separation_eq (fast : ℝ → ℝ) (fold height bias : ℝ) (trace : Set Plane) :
    separation fast fold height bias trace = Competitor.separation fast fold height bias trace := rfl

private theorem transition_eq {fast : ℝ → ℝ} {fold height : ℝ} (h1 : LongestPeriod.H1 fast fold height) :
    (0, compactTrace (gamma fast fold height)) = Competitor.transition h1 := by
  unfold Competitor.transition
  refine Prod.ext rfl ?_
  dsimp only
  rw [compactTrace_bridge]
  apply SetLike.coe_injective
  exact LongestPeriod.compactTrace_eq h1.gamma_compact h1.gamma_nonempty

private theorem airyBlowup_witness : AiryBlowup Airy.ai Airy.alphaOne Blowup.gain :=
  ⟨Airy.ai_equation.first, Airy.ai_equation.second, Airy.ai_zero, Airy.ai_decay,
    Airy.first_zero.1, Airy.first_zero.2, by simp [Blowup.gain],
    fun _ regular => Blowup.gain_spec regular⟩

private theorem liftSet_eq (fold height eps : ℝ) (trace : Set Plane) :
    liftSet Blowup.gain fold height eps trace = Blowup.liftSet fold height eps trace := rfl

private theorem liftedLimit_eq (fast : ℝ → ℝ) (fold height : ℝ) :
    liftedLimit Airy.ai Airy.alphaOne Blowup.gain fast fold height =
      Blowup.liftedLimit fast fold height := by
  unfold liftedLimit Blowup.liftedLimit Blowup.equatorArc Blowup.airyArc Blowup.equatorPoint
    Blowup.innerPoint Blowup.lowerChart Blowup.innerChart Blowup.direction Blowup.dilate
  simp only [Airy.pole_formula, Airy.airy_formula]
  rfl

private theorem periodModel_eq (fast slow : ℝ → ℝ) (fold height delta : ℝ) :
    periodModel Airy.alphaOne fast slow fold height delta =
      Passage.periodModel fast slow fold height delta := by
  unfold periodModel Passage.periodModel
  rw [Airy.pole_formula]
  rfl

/-! ### Proofs of the four main paper theorems -/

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
  have inp := LocalData_iff.mp inputs
  obtain ⟨radius, hrad, cost, hcost, biases, periods, minima, traces, hev, hglob, hlim, hzero⟩ :=
    LongestPeriod.theorem_one inp
  refine ⟨Airy.ai, Airy.alphaOne, Blowup.gain, airyBlowup_witness,
    radius, hrad, cost, hcost, biases, periods, minima, traces, ?_, hglob, ?_, ?_⟩
  · filter_upwards [hev] with eps
      ⟨hsep, hcyc, hmin, hnd, hmult, ⟨strand, hsm, hsub⟩, hch, ⟨L, hLcov, hL12, hLm, hLnd, hLsum⟩,
       ⟨M, hMcov, hMnd, hM1, hM2, hMval⟩, hdef, hper⟩
    refine ⟨hsep, hcyc, hmin, NondegBiasMax_of inp.shape inp.bias hcyc hnd,
      Multiplicity_iff.mpr hmult,
      ⟨strand, SmoothStrand_of hsm, fun pair hd dur cyc => hsub pair (by
        rwa [← transition_eq inp.shape]) dur cyc⟩,
      fun b o d cyc hs => by
        obtain ⟨⟨pos, base, data, pds, trs⟩, hc⟩ := hch b o d cyc hs
        exact ⟨pos, base, data, pds, trs, SectionChart_iff.mpr hc⟩,
      ⟨L, fun b o d => by simpa only [Critical_iff, separation_eq] using hLcov b o d, hL12,
        fun p hp => Multiplicity_iff.mpr (hLm p hp), hLnd, hLsum⟩,
      ⟨M, fun b o d => by simpa only [LocalMaxPair_iff, separation_eq] using hMcov b o d, hMnd, hM1, hM2,
        fun p hp => by
          have ⟨hnd_p, hm_p⟩ := hMval p hp
          obtain ⟨hmp, _⟩ := (hMcov p.1 p.2.1 p.2.2).mpr hp
          exact ⟨NondegBiasMax_of inp.shape inp.bias hmp.critical.cycle hnd_p,
            Multiplicity_iff.mpr hm_p⟩⟩,
      hdef, fun b o d hcr hs => by
        rw [periodModel_eq]; exact hper b o d (Critical_iff.mp hcr) hs⟩
  · intro tol htol
    filter_upwards [hlim tol htol] with eps h
    intro b o d hcr hs
    rw [liftSet_eq, liftedLimit_eq]
    exact h b o d (Critical_iff.mp hcr) hs
  · intro h0
    obtain ⟨huniq, hlaw⟩ := hzero h0
    refine ⟨?_, hlaw⟩
    filter_upwards [huniq] with eps h
    intro b o d cyc hs
    simpa only [Critical_iff] using h b o d cyc hs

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
  refine ⟨LongestPeriod.Example.polynomial, fun {b} valid => ?_⟩
  obtain ⟨hdeg, heval, lower, upper, inp, gaps, radius, hrad,
    biasLog, periodLog, dLog, biasDeep, periodDeep, dDeep, traceLog, traceDeep,
    hev, hdLog_lim, hdDeep_asymp, hlt, hge⟩ := LongestPeriod.theorem_two valid
  have hslow : (fun x : ℝ => (LongestPeriod.Example.polynomial b).eval x) =
      LongestPeriod.Example.restoring b := funext heval
  dsimp only
  rw [hslow]
  refine ⟨hdeg, lower, upper, LocalData_iff.mpr inp, gaps, radius, hrad,
    biasLog, periodLog, dLog, biasDeep, periodDeep, dDeep, traceLog, traceDeep,
    ?_, ?_, hdDeep_asymp, hlt, hge⟩
  · filter_upwards [hev] with eps
      ⟨hsepL, hsepD, hne, hndL, hmL, hndD, hmD, hexact,
       ⟨strand, hsm, bS, pS, tS, s1, s2, hs12, hb1, ht1, hp1, hb2, ht2, hp2, hinj, hall⟩,
       hdLp, hdLD, hmLog, hmDeep, hvL, hvD⟩
    have hcycL : LongestPeriod.Cycle (LongestPeriod.field LongestPeriod.cubic
        (LongestPeriod.Example.restoring b) eps (biasLog eps)) (traceLog eps) (periodLog eps) := by
      have h1 := (hall s1 (left_mem_Icc.mpr hs12.le)).2.1
      rwa [hb1, ht1, hp1] at h1
    have hcycD : LongestPeriod.Cycle (LongestPeriod.field LongestPeriod.cubic
        (LongestPeriod.Example.restoring b) eps (biasDeep eps)) (traceDeep eps) (periodDeep eps) := by
      have h2 := (hall s2 (right_mem_Icc.mpr hs12.le)).2.1
      rwa [hb2, ht2, hp2] at h2
    refine ⟨hsepL, hsepD, hne,
      NondegBiasMax_of inp.shape inp.bias hcycL hndL, Multiplicity_iff.mpr hmL,
      NondegBiasMax_of inp.shape inp.bias hcycD hndD, Multiplicity_iff.mpr hmD,
      fun b' o d => by simpa only [LocalMaxPair_iff, separation_eq, cubic_eq] using hexact b' o d,
      ⟨strand, SmoothStrand_of hsm, bS, pS, tS, s1, s2, hs12, hb1, ht1, hp1, hb2, ht2, hp2, hinj,
        fun t ht => by
          obtain ⟨hmem, hcyc, hrep, hdne, lv, ln, pa, hbr, hch⟩ := hall t ht
          exact ⟨by rwa [compactTrace_bridge], hcyc,
            Repelling_of inp.shape inp.bias hcyc hrep, hdne,
            lv, ln, pa, BiasContinuation_iff.mpr hbr, PeriodChange_iff.mpr hch⟩⟩,
      hdLp, hdLD, hmLog, hmDeep, hvL, hvD⟩
  · have hk : 3 * Passage.kappa = 2 * √2 := by unfold Passage.kappa; ring
    rwa [hk] at hdLog_lim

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
  have inp := LocalData_iff.mp inputs
  obtain ⟨radius, hrad, cost, hcost, hev, hlim⟩ := LongestPeriod.Passage.theorem_three inp
  refine ⟨Airy.ai, Airy.alphaOne, Blowup.gain, airyBlowup_witness, radius, hrad, cost, hcost, ?_, ?_⟩
  · filter_upwards [hev] with eps ⟨⟨b0, o0, d0, hcr0, hs0⟩, hall⟩
    refine ⟨⟨b0, o0, d0, Critical_iff.mpr hcr0, hs0⟩, fun b o d cyc hs => ?_⟩
    obtain ⟨⟨⟨pos, base, data, pds, trs⟩, hch⟩, hrest⟩ := hall b o d cyc hs
    refine ⟨⟨pos, base, data, pds, trs, SectionChart_iff.mpr hch⟩, fun hcr => ?_⟩
    have ⟨hhyp, hper⟩ := hrest (Critical_iff.mp hcr)
    exact ⟨Hyperbolic_of inp.shape inp.bias cyc hhyp, by rw [periodModel_eq]; exact hper⟩
  · intro tol htol
    filter_upwards [hlim tol htol] with eps h
    intro b o d hcr hs
    rw [liftSet_eq, liftedLimit_eq]
    exact h b o d (Critical_iff.mp hcr) hs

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
  obtain ⟨biases, periods, minima, traces, actual, excursion, lifted, biasExp, perExp⟩ :=
    LongestPeriod.vdp_longest
  refine ⟨Airy.ai, Airy.alphaOne, Blowup.gain, airyBlowup_witness,
    biases, periods, minima, traces, ?_, excursion, ?_, biasExp, ?_⟩
  · filter_upwards [actual] with eps
      ⟨best, only, hyp, att, least, pt, hpt, lv, ln, pa, br, hmx, hd1, hd2⟩
    exact ⟨best, only,
      Hyperbolic_of LongestPeriod.cubic_shape LongestPeriod.vdp_bias best.2.1 hyp,
      Attracting_of LongestPeriod.cubic_shape LongestPeriod.vdp_bias best.2.1 att,
      least, pt, hpt, lv, ln, pa, BiasContinuation_iff.mpr br, hmx, hd1, hd2⟩
  · have h1 := lifted
    simp only [liftSet_eq, liftedLimit_eq]
    exact h1
  · rwa [Airy.pole_formula] at perExp

end LongestPeriod.Paper

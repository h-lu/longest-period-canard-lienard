module

public import Canard.ExitHead
public import Canard.UniformExit

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev ExitBase := ℝ × Driven.Signal Tail.Coeff

def exitPair (slow : ℝ → ℝ) (fold delta bias stop : ℝ) (path : ℝ → ℝ) : Plane :=
  (stop, elapsed slow fold delta bias path 0 stop)

def ExitMatches (fast slow : ℝ → ℝ) (fold radius : ℝ) (input : ExitInput) (value : Plane) : Prop :=
  0 < input.1 → ExitBox fast slow fold input.1 input.2.2 (radius / input.1) →
    ∀ stop path, Departure fast slow fold input.1 input.2.2 (radius / input.1) input.2.1 stop path →
      value = exitPair slow fold input.1 input.2.2 stop path

structure ExitChart (fast slow : ℝ → ℝ) (fold radius initial : ℝ)
    (signal : ℝ → ExitBase) (readout : ExitBase × Plane → Plane) : Prop where
  continuous : Continuous signal
  smooth : ContDiffAt ℝ ∞ readout (signal 0, initial, 0)
  represents : ∀ᶠ input in 𝓝 ((0, initial, 0) : ExitInput),
    ExitMatches fast slow fold radius input (readout (signal input.1, input.2))

variable {fast slow reference : ℝ → ℝ} {fold height lower upper radius initial pole mark size : ℝ}
  {drive : ℝ → Driven.Signal Tail.Coeff} {input : ExitInput} {result : ℝ × Head.State}

theorem Head.paste (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (positive : 0 < radius) (high : 0 < mark) (encoding : Tail.Encoding fast slow fold radius mark drive)
    (hit : Hit (field fast slow fold) (tube slow fold) markMap mark size (launch input) result)
    (small : input.1 * mark < radius) (short : input.1 * size < radius)
    {candidate : ℝ → Plane}
    (curve : Driven.Curve Tail.field Tail.tube (input.2.2, drive input.1, observe result) candidate) :
    ExitMatches fast slow fold radius input (candidate 1) := by
  intro width box stop path departure
  obtain ⟨coord, first, last, diff, bounded, cost⟩ := read_hit hit control
  have bound : size < radius / input.1 := (lt_div_iff₀' width).mpr short
  obtain ⟨before, same⟩ := departure.matches box shape control hit.positive.le diff
    (fun _ mem => (bounded _ mem).trans_lt bound) first
  have data : Tail.ScaleData fast slow fold radius mark input.1 input.2.2 :=
    ⟨positive, high, width, small, box⟩
  have start : (candidate 0).1 = result.1 := congrArg Prod.fst curve.start
  have spent : (candidate 0).2 = result.2.2.2 := by rw [curve.start]; rfl
  have connected : Tail.abscissa radius mark input.1 0 = path (candidate 0).1 := by
    rw [Tail.at_zero, start, same (right_mem_Icc.mpr hit.positive.le), last]
  have counted : (candidate 0).2 = elapsed slow fold input.1 input.2.2 path 0 (candidate 0).1 := by
    rw [spent, start, cost]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hit.positive.le]
    intro time mem
    simp only [same mem]
  obtain ⟨time, total⟩ := (data.lift encoding curve).total shape control box departure
    (start.trans_le before.le) connected counted
  exact Prod.ext time total

theorem RegularPole.chart (model : RegularPole reference pole) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (positive : 0 < radius) (regular : ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift) :
    ∃ signal readout, ExitChart fast slow fold radius (reference 0) signal readout := by
  obtain ⟨cut, inside, high⟩ := model.high (max 0 (reference 0))
  obtain ⟨posMark, above⟩ := max_lt_iff.mp high
  have pos : 0 < cut := inside.1.lt_of_ne (fun same => above.ne (congrArg reference same))
  obtain ⟨size, head, center, smooth, hits⟩ := Head.from_pole shape control units model ⟨pos, inside.2⟩
  obtain ⟨drive, enc⟩ := Tail.encode shape control units positive posMark regular
  obtain ⟨terminal, depends, solves⟩ := enc.solver posMark pos
  let signal := fun delta => (delta, drive delta)
  let base : ExitInput := (0, reference 0, 0)
  let point : ExitBase × Plane := (signal 0, reference 0, 0)
  let input := fun arg : ExitBase × Plane => (arg.1.1, arg.2)
  let tail := fun arg : ExitBase × Plane => (arg.2.2, arg.1.2, Head.observe (head (input arg)))
  have select : ContDiffAt ℝ ∞ input point := by unfold input; fun_prop
  have headSmooth : ContDiffAt ℝ ∞ (head ∘ input) point := smooth.comp (f := input) point select
  have joint : ContDiffAt ℝ ∞ tail point := by
    exact contDiffAt_snd.snd.prodMk (contDiffAt_fst.snd.prodMk
      (headSmooth.fst.prodMk headSmooth.snd.snd.snd))
  have first : tail point = (0, drive 0, cut, cut) := by
    change ((0 : ℝ), drive 0, Head.observe (head (0, reference 0, 0))) = _
    rw [center]; rfl
  rw [← first] at depends solves
  have continuous : Continuous signal := continuous_id.prodMk enc.continuous
  refine ⟨signal, terminal ∘ tail, continuous, depends.comp point joint, ?_⟩
  have approach : Tendsto (fun data : ExitInput => (signal data.1, data.2)) (𝓝 base) (𝓝 point) :=
    ((continuous.comp continuous_fst).prodMk continuous_snd).tendsto base
  have tiny (value : ℝ) : ∀ᶠ data in 𝓝 base, data.1 * value < radius :=
    (continuous_fst.mul continuous_const |>.tendsto base).eventually_lt_const (by simpa [base] using positive)
  filter_upwards [hits, tiny (reference cut), tiny size, approach.eventually (joint.continuousAt.tendsto.eventually solves)]
    with data hit small short sol
  obtain ⟨candidate, curve, eq⟩ := sol
  change ExitMatches fast slow fold radius data (terminal (tail (signal data.1, data.2)))
  rw [eq]
  exact Head.paste shape control positive posMark enc hit small short curve

theorem exit_chart (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) (positive : 0 < radius)
    (regular : ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift) (initial : ℝ) :
    ∃ signal readout, ExitChart fast slow fold radius initial signal readout := by
  simpa only [basis.trajectory_initial] using
    (trajectory_pole basis initial).chart shape control units positive regular

end LongestPeriod.Passage

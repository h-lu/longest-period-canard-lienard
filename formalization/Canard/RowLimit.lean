module

public import Canard.TurnScale

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal ContDiff
namespace LongestPeriod.Passage
open BentProbe

def rowGap (laps : Plane → Lap) (test : Probe) :=
  mismatch (rowBias (markAt laps test.1) (markAt laps (shift 1 test)) (markAt laps (shift (-1) test)))
    (radius test) (tolerance test)

def rowAmount (laps : Plane → Lap) (lip size eta : ℝ) (test : Probe) :=
  rowPosBound lip size test.1.1 (eta / test.1.1 ^ 2) (radius test) (tolerance test) (rowGap laps test)

def foldError (laps : Plane → Lap) (eta : ℝ) (func : Observable) (test : Probe) :=
  rowError func test.1.1 (eta / test.1.1 ^ 2) (markAt laps test.1) (markAt laps (shift 1 test))
    (markAt laps (shift (-1) test))

def alongLap (read : Plane → ℝ) (test : Probe) := difference (fun data label => read (data.1, label)) test

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff eta : ℝ} {route : Route fast slow fold height}
  {laps : Plane → Lap} {order : ℕ} {func : Observable} {read other : Plane → ℝ}

theorem alongLap_congr (same : read =ᶠ[escaping] other) : alongLap read =ᶠ[atTurns route laps] alongLap other := by
  filter_upwards [turn_center.eventually same, (turn_side 1).eventually same, (turn_side (-1)).eventually same]
    with test middle plus minus
  change secondStep (read test.1) (read (shift 1 test)) (read (shift (-1) test)) =
    secondStep (other test.1) (other (shift 1 test)) (other (shift (-1) test))
  rw [middle, plus, minus]

theorem radius_product : TinyTurn route laps 29 (fun test => radius test * tolerance test) := by
  apply TinyTurn.of_bound (more := 34) (bound := 2) (by decide)
  filter_upwards [turn_pos] with test pos
  have prod : radius test * tolerance test = 2 * (test.2 ^ 2 * test.1.1 ^ 34) := by
    rw [radius, tolerance, show test.1.1 ^ 36 = test.1.1 ^ 2 * test.1.1 ^ 34 from pow_add _ 2 34]
    field_simp
    nlinarith [sq_abs test.2]
  rw [prod, abs_of_nonneg (by positivity), budget]
  gcongr
  exact load_le laps test

theorem row_gap : TinyTurn route laps 29 (rowGap laps) := by
  have small := (TinyTurn.bias (route := route) (laps := laps) (order := 29) (by decide)).abs.add radius_product
  apply small.congr
  exact Eventually.of_forall fun test => by rw [rowGap, mismatch, rowBias, Stencil.total_centered]; rfl

theorem row_amount (lip size eta : ℝ) : TinyTurn route laps 26 (rowAmount laps lip size eta) := by
  have gap := row_gap (route := route) (laps := laps)
  have tiny := radius_product (route := route) (laps := laps)
  have first := (((tiny.const_mul lip).div_delta).const_mul 2).down (show 26 ≤ 28 by decide)
  have last := ((((gap.const_mul size).const_mul (1 + size)).div_delta).div_pow
    (order := 26) (more := 2)).const_mul eta
  have total := ((first.add last).add ((gap.const_mul size).down (by decide))).const_mul size
  apply total.congr
  exact Eventually.of_forall fun test => by simp only [rowAmount, rowPosBound, rowChargeBound]; ring

theorem alongLap_eq (laps : Plane → Lap) (eta : ℝ) (func : Observable) (test : Probe) :
    alongLap (fun data => onBranch laps eta func data.1 data.2) test =
      difference (atFixed laps eta func) test + foldError laps eta func test := by
  simp only [alongLap, difference, onBranch, atFixed, foldError, rowError, secondStep, markAt, biasAt,
    shift, Prod.mk.eta]
  ring

theorem TinyTurn.on_lap (change : TinyTurn route laps order (foldError laps eta func))
    (fixed : Tendsto (fun test => difference (atFixed laps eta func) test / secondScale order test)
      (atTurns route laps) (𝓝 0)) :
    TinyTurn route laps order (alongLap (fun data => onBranch laps eta func data.1 data.2)) :=
  ((TinyTurn.of_second fixed).add change).congr (Eventually.of_forall fun test => (alongLap_eq laps eta func test).symm)

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (localData : LocalData fast slow fold height lower upper 0 coeff)
include built

theorem row_transfer (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    TinyTurn route laps 26 (foldError laps route.eta (entryShot fast slow fold)) ∧
    TinyTurn route laps 25 (foldError laps route.eta (exitDatum fast slow fold)) ∧
    TinyTurn route laps 26 (foldError laps route.eta (entranceCost fast slow fold)) := by
  obtain ⟨width, size, gauge⟩ := drift_gauge shape control
  obtain ⟨lip, bound⟩ := (shape.smooth.contDiffOn (s := Icc (2 * fold) 0)).exists_lipschitzOnWith
    (by simp) (convex_Icc ..) isCompact_Icc
  have pairs := built.fold_pair shape control units gauge.curve.wide
  have amount := row_amount (route := route) (laps := laps) lip size route.eta
  refine ⟨amount.dominated ?_, amount.div_delta.dominated ?_,
    (((amount.add (row_gap.down (by decide))).const_mul size).const_mul route.eta).dominated ?_⟩
  · exact pairs.mono fun _ pair => pair.entry_error shape control gauge bound
  · exact pairs.mono fun _ pair => pair.exit_error shape control gauge bound
  · exact pairs.mono fun _ pair => pair.price_error shape control gauge bound

include localData

theorem entry_turn : TinyTurn route laps 26 (alongLap (fun data =>
    onBranch laps route.eta (entryShot fast slow fold) data.1 data.2)) :=
  (built.row_transfer localData.shape localData.bias localData.units).1.on_lap (built.fixed_entry_test localData 26)

theorem datum_turn : TinyTurn route laps 1 (alongLap (fun data =>
    onBranch laps route.eta (exitDatum fast slow fold) data.1 data.2)) :=
  ((built.row_transfer localData.shape localData.bias localData.units).2.1.down (by decide)).on_lap
    (built.fixed_datum_test localData)

end Assembled
end LongestPeriod.Passage

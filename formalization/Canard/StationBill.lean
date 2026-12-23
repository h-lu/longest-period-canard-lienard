module

public import Canard.TurnEndpoint

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod
open Passage Passage.BentProbe

variable {curve speed path : ℝ → ℝ} {cut root level eps bias entry length lo hi small large start stop : ℝ}
  {station : Branch.Station curve speed cut root level}

theorem Branch.Track.late_travel (track : Branch.Track curve speed eps bias entry length lo hi path)
    (box : Branch.Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (left : start ∈ Icc 0 length) (right : stop ∈ Icc 0 length)
    (bound : ∀ time ∈ uIcc start stop, |Branch.slope curve eps entry path time| ≤ Branch.ceiling small large) :
    |path stop - path start| ≤ Branch.ceiling small large / small * |stop - start| := by
  have sub := uIcc_subset_Icc left right
  apply (convex_uIcc start stop).norm_image_sub_le_of_norm_deriv_le
    (fun _ mem => (track.equation _ (sub mem)).differentiableAt) _ left_mem_uIcc right_mem_uIcc
  intro time mem
  rw [(track.equation _ (sub mem)).deriv, Real.norm_eq_abs, Branch.velocity_eq, abs_neg, abs_div,
    abs_of_pos (box.speed_pos tiny (track.bounded (sub mem)))]
  exact div_le_div₀ box.ceiling_pos.le (bound _ mem) box.positive (box.rates _ tiny _ (track.bounded (sub mem))).1

namespace Passage

def bill (speed : ℝ → ℝ) (line : Branch.Sample Plane) (data : Plane) (clock : ℝ) :=
  Branch.integrand speed (fun _ => 1) (line.bias data) (line.path data clock)

def commonBill (speed : ℝ → ℝ) (line : Branch.Sample Plane) (test : Probe) :=
  (turnSample (fun data => ∫ time in (0 : ℝ)..line.stop test.1, bill speed line data time) test).total

def tailBill (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (sign : ℝ) (test : Probe) :=
  let stop := line.stop test.1
  let next := line.stop (shift sign test)
  (∫ time in (0 : ℝ)..next, bill speed line (shift sign test) time) -
    (∫ time in (0 : ℝ)..stop, bill speed line (shift sign test) time) -
    (next - stop) * Branch.integrand speed (fun _ => 1) (line.bias test.1) cut

def billRate (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (test : Probe) :=
  alongLap line.stop test * Branch.integrand speed (fun _ => 1) (line.bias test.1) cut

theorem total_bill (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (test : Probe) :
    alongLap (line.pay speed (fun _ => 1)) test = commonBill speed line test + billRate speed cut line test +
      tailBill speed cut line 1 test + tailBill speed cut line (-1) test := by
  simp only [alongLap, difference, secondStep, commonBill, billRate, tailBill, turnSample, Stencil.centered,
    Stencil.total, Branch.Sample.pay, Branch.integral, bill, shift, Prod.mk.eta]
  ring

variable {line : Branch.Sample Plane} {test : Probe} {sign width size factor cost lip radius : ℝ}

theorem StationFork.common_bound (fork : StationFork station line test width (factor * stride 3 test))
    (gauge : PotentialGauge curve speed cut station.zone width size)
    (fare : Branch.Fare station (fun _ => 1) cost lip) :
    |commonBill speed line test| ≤ station.length * priceCap station line size factor test := by
  have first := (fork.both 1 abs_one).matched
  have last := (fork.both (-1) (by norm_num)).matched
  have pos := station.window.long.le.trans first.first.inside.1.le
  have short := first.first.inside.2.le
  have sub : Icc 0 (line.stop test.1) ⊆ Icc 0 station.length := Icc_subset_Icc_right short
  have cont := (fare.along first.tiny first.first).mono sub
  have major (time : ℝ) (mem : time ∈ Icc 0 (line.stop test.1)) :
      |(bill speed line (shift 1 test) time - bill speed line test.1 time) +
        (bill speed line (shift (-1) test) time - bill speed line test.1 time)| ≤ priceCap station line size factor test := by
    have eq (bias pos : ℝ) : Branch.integrand speed (fun _ => 1) bias pos = -density speed bias pos := by
      simp only [Branch.integrand, density, one_div, ← inv_neg, neg_sub]
    apply le_trans _ (fork.broad_price gauge (sub mem))
    simp only [bill, eq, fareTotal, turnSample, stationPos, clockAt, Bool.false_eq_true, ite_false, add_zero,
      Stencil.map, Stencil.pair, Stencil.centered, Stencil.total]
    rw [← abs_neg ((-_ - _) + _)]
    exact le_of_eq (congrArg abs (by ring))
  have bound := integral_pair_error pos ((fare.along first.near first.last).mono sub)
    ((fare.along last.near last.last).mono sub) cont cont major
  rw [sub_zero, mul_comm (priceCap _ _ _ _ _)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right short ((abs_nonneg _).trans (major _ (left_mem_Icc.mpr pos))))

def travelFactor (station : Branch.Station curve speed cut root level) :=
  Branch.ceiling station.small station.large / station.small

theorem StationSweep.stop_change (side : StationSweep station line sign test radius)
    (good : stride 16 test ≤ radius) : |line.stop (shift sign test) - line.stop test.1| ≤ 2 * radius := by
  rw [two_mul, show line.stop (shift sign test) - line.stop test.1 = residualAt line sign test +
    offsetAt line sign test by unfold residualAt; ring]
  exact (abs_add_le _ _).trans (add_le_add (side.stop.trans good) side.entry)

theorem StationSweep.tail_bound (side : StationSweep station line sign test radius) (good : stride 16 test ≤ radius)
    (fare : Branch.Fare station (fun _ => 1) cost lip)
    (late : ∀ time ∈ Icc station.delay station.length,
      |pathSlope curve line (shift sign test) time| ≤ Branch.ceiling station.small station.large) :
    |tailBill speed cut line sign test| ≤ 2 * lip * (1 + travelFactor station * 2) * radius ^ 2 := by
  let start := line.stop test.1
  let finish := line.stop (shift sign test)
  have pair := side.matched
  have valid : uIcc start finish ⊆ Icc station.delay station.length := uIcc_subset_Icc
    (Ioo_subset_Icc_self pair.first.inside) (Ioo_subset_Icc_self pair.last.inside)
  have room := valid.trans (Icc_subset_Icc_left station.window.long.le)
  have size := side.stop_change good
  have rate := div_pos station.box.ceiling_pos station.box.positive
  have bound (time : ℝ) (mem : time ∈ uIcc start finish) :
      |bill speed line (shift sign test) time - Branch.integrand speed (fun _ => 1) (line.bias test.1) cut| ≤
        lip * (radius + travelFactor station * (2 * radius)) := by
    have around : uIcc time finish ⊆ uIcc start finish := uIcc_subset_uIcc mem right_mem_uIcc
    have travel := pair.last.track.late_travel station.box pair.near (room mem) (room right_mem_uIcc)
      (fun _ here => late _ (valid (around here)))
    rw [pair.last.hit] at travel
    have inside := pair.first.track.bounded (room left_mem_uIcc)
    rw [pair.first.hit] at inside
    apply (fare.change _ pair.tiny _ pair.near _ inside _ (pair.last.track.bounded (room mem))).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (side.bias.trans good)
      (travel.trans (mul_le_mul_of_nonneg_left ((abs_sub_right_of_mem_uIcc mem).trans size) rate.le))) fare.pos
  have cont := fare.along pair.near pair.last
  have result := Branch.cost_change (cont.mono room) continuousOn_const bound
  rw [intervalIntegral.integral_const, smul_eq_mul] at result
  have first := (cont.mono (Icc_subset_Icc_right (room left_mem_uIcc).2)).intervalIntegrable_of_Icc
    (μ := volume) (room left_mem_uIcc).1
  simp only [tailBill, bill]
  rw [← intervalIntegral.integral_add_adjacent_intervals first (cont.mono room).intervalIntegrable,
    add_sub_cancel_left]
  exact result.trans ((mul_le_mul_of_nonneg_left size ((abs_nonneg _).trans (bound _ left_mem_uIcc))).trans_eq (by ring))

end Passage
end LongestPeriod

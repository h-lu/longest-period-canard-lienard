module

public import Canard.FoldBridge

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure Route (fast slow : ℝ → ℝ) (fold height : ℝ) where
  eta : ℝ
  radius : ℝ
  cut : ℝ
  port : ℝ
  low : ℝ
  high : ℝ
  room : ℝ
  scale : ℝ
  positive : 0 < scale
  departure : fold + radius ∈ Ioo fold 0
  above : fast (fold + radius) < height - eta
  sections : Branch.Sections fast slow fold height cut (height - eta) port
  channel : Jump.Channel fast slow height (fold + radius) port
  corridor : Central.Corridor fast slow cut low high room

structure Lap where
  bias : ℝ
  stop : ℝ
  first : ℝ
  last : ℝ
  foldPath : ℝ → ℝ
  jump : ℝ → ℝ
  center : ℝ → ℝ
  before : ℝ → ℝ
  after : ℝ → ℝ
  deriving Inhabited

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper delta : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {lap : Lap} {laps : Index → Lap}

def Route.arc (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  upperArc fold height route.eta delta lap.bias lap.stop route.radius route.port lap.foldPath lap.jump

def Route.elapsed (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  upperTime fast slow fold route.eta delta lap.bias lap.stop route.radius route.port lap.foldPath lap.jump

def Route.orbit (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  Central.trace fast (delta ^ 3) route.cut lap.center ∪ Branch.outerArc (height - route.eta) (lap.jump route.port)
    lap.first lap.last lap.before lap.after (route.arc delta lap)

def Route.period (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  Central.time (delta ^ 3) route.cut lap.center + Branch.outerTime slow (delta ^ 3) lap.bias lap.first lap.last
    lap.before lap.after (route.elapsed delta lap)

def Route.leftmost (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) :=
  fold + delta * leastCoord (route.eta / delta ^ 2) lap.foldPath

structure Route.Run (route : Route fast slow fold height) (delta : ℝ) (lap : Lap) : Prop where
  tiny : |lap.bias| < route.scale * delta ^ 3
  bounded : |lap.bias| ≤ 1
  jump : route.channel.Run (delta ^ 3) lap.bias (exitAt height delta lap.stop) lap.jump
  circuit : route.sections.Circuit route.low route.high (delta ^ 3) lap.bias
    (startAt fold route.eta delta lap.foldPath) (lap.jump route.port) lap.first lap.last lap.center
    lap.before lap.after (route.arc delta lap) (route.elapsed delta lap)

theorem Route.Run.cycle (run : route.Run delta lap) :
    Cycle (field fast slow (delta ^ 3) lap.bias) (route.orbit delta lap) (route.period delta lap) :=
  run.circuit.closed.cycle

theorem Route.Run.matches (run : route.Run delta lap) :
    Central.Matches fast slow (delta ^ 3) lap.bias route.cut route.low route.high :=
  ((Central.matched_iff route.sections.positive).mpr ⟨lap.center, run.circuit.closed.segment,
    run.circuit.closed.firstAt, run.circuit.closed.lastAt⟩).matches

structure Assembled (along : Filter Index) (deltas bases : Index → ℝ) (route : Route fast slow fold height)
    (laps : Index → Lap) : Prop where
  passage : Full along fast slow fold height route.eta route.radius deltas (fun idx => (laps idx).bias) bases
    (fun idx => (laps idx).stop) (fun idx => (laps idx).foldPath)
  runs : ∀ᶠ idx in along, route.Run (deltas idx) (laps idx)

theorem assemble_with_scale (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (data : Scale along deltas bases) (minimum : ℝ) :
    ∃ (route : Route fast slow fold height) (laps : Index → Lap), minimum ≤ route.scale ∧
      (∃ stops paths, Wide along fast slow fold height route.eta route.radius deltas bases stops paths) ∧
      Assembled along deltas bases route laps := by
  obtain ⟨margin, pos, size, width, available⟩ := wide_family shape control units data
  obtain ⟨radius, positive, small⟩ := exists_between (lt_min width (neg_pos.mpr shape.negative))
  have departure : fold + radius ∈ Ioo fold 0 := ⟨by linarith, by linarith [(lt_min_iff.mp small).2]⟩
  have less := (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) (Ioo_subset_Icc_self departure)
    departure.1).trans_eq shape.top
  obtain ⟨eta, deep, narrow⟩ := exists_between (lt_min pos (lt_min shape.positive (sub_pos.mpr less)))
  obtain ⟨fits, rest⟩ := lt_min_iff.mp narrow
  obtain ⟨high, short⟩ := lt_min_iff.mp rest
  obtain ⟨port, leftOf, rightOf⟩ := exists_between shape.right_pos
  have portIn : port ∈ Ioo 0 (right fast height) := ⟨leftOf, rightOf⟩
  obtain ⟨channel⟩ := Jump.channel_exists shape control departure portIn
  obtain ⟨cut, ⟨sections⟩⟩ := Branch.sections_exist shape control
    (show height - eta ∈ Ioo 0 height from ⟨sub_pos.mpr high, sub_lt_self _ deep⟩) portIn
  obtain ⟨low, ceiling, room, threshold, corridor, positiveScale, closing⟩ := sections.close shape control
  let scale := max minimum threshold
  have good : 0 < scale := lt_max_of_lt_right positiveScale
  let route : Route fast slow fold height := ⟨eta, radius, cut, port, low, ceiling, room, scale, good,
    departure, by linarith, sections, channel, corridor⟩
  obtain ⟨stops, paths, wide⟩ := available eta ⟨deep, fits.le⟩ radius ⟨positive, (lt_min_iff.mp small).1.le⟩
  have ready := wide.prepare shape control units data sections channel scale
  have build : ∀ᶠ idx in along, ∃ lap : Lap, route.Run (deltas idx) lap ∧
      lap.stop = stops (idx, lap.bias) ∧ lap.foldPath = paths (idx, lap.bias) := by
    filter_upwards [ready, data.cube.eventually (closing scale (le_max_right _ _))] with idx given close
    obtain ⟨jumps, jump, input⟩ := given
    obtain ⟨bias, tiny, first, last, center, before, after, closed⟩ := close _ _ _ _ input
    obtain ⟨bound, fastPart⟩ := jump bias (abs_le.mp tiny.le)
    exact ⟨⟨bias, stops (idx, bias), first, last, paths (idx, bias), jumps bias, center, before, after⟩,
      ⟨tiny, bound, fastPart, closed⟩, rfl, rfl⟩
  obtain ⟨laps, run⟩ := eventually_select build
  have passage := wide.comp (data.graph (biases := fun idx => (laps idx).bias)
    (scale := route.scale) (run.mono fun _ proof => proof.1.tiny))
  refine ⟨route, laps, le_max_left _ _, ⟨stops, paths, wide⟩, ?_, run.mono fun _ proof => proof.1⟩
  have enter := passage.entrance
  have out := passage.departure
  refine ⟨⟨enter.inside, enter.narrow, enter.depth, enter.escape, enter.boxes, ?_⟩,
    ⟨out.positive, out.small, out.biasSmall, out.large, out.boxes, ?_⟩, passage.fixed⟩
  · filter_upwards [run, enter.solutions] with idx same sol
    rw [same.2.2]
    exact sol
  · filter_upwards [run, out.solutions] with idx same sol
    rw [same.2.1, same.2.2]
    exact sol

theorem assemble (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (data : Scale along deltas bases) :
    ∃ (route : Route fast slow fold height) (laps : Index → Lap), Assembled along deltas bases route laps := by
  obtain ⟨route, laps, _, _, built⟩ := assemble_with_scale shape control units data 0
  exact ⟨route, laps, built⟩

end LongestPeriod.Passage

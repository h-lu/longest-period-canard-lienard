module

public import Canard.OutletPieces

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta exit bias : ℝ}
  {route : Route fast slow fold height} {arc : Map}

structure Access (route : Route fast slow fold height) (delta start exit bias : ℝ) : Prop where
  tiny : |bias| < route.scale * delta ^ 3
  bounded : |bias| < 1
  close : |exit - height| < route.channel.margin / 2
  fits : delta ^ 3 * route.channel.cost + |exit - height| < route.sections.rightPart.radius
  arrives : -start ∈ Ioo route.cut route.sections.middlePart.hi

def Available (route : Route fast slow fold height) (delta : ℝ) :=
  ∀ (arc : Map) (data : Plane), Valid fast slow (height - route.eta) (fold + route.radius) delta arc data →
    Access route delta (inlet route arc data) data.1 data.2 → ∃ part, Raw route delta arc data part

theorem available (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (route : Route fast slow fold height) : ∀ᶠ delta : ℝ in 𝓝[>] 0, Available route delta := by
  obtain ⟨radius, good, transport⟩ := route.corridor.transport shape control (route.sections.short shape) route.scale
  have beginEq := Branch.middle_principal shape control route.sections.positive (route.sections.short shape)
  have endEq := Branch.right_principal shape control route.sections.positive
  have tiny : Tendsto (fun delta : ℝ => delta ^ 3) (𝓝[>] 0) (𝓝[>] 0) := Branch.cube_pos_limit tendsto_id
  have short : Tendsto (fun delta : ℝ => delta ^ 3 * route.channel.cost) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tiny.mono_right nhdsWithin_le_nhds).mul_const route.channel.cost
  filter_upwards [tiny.eventually self_mem_nhdsWithin, tiny.eventually transport,
    tiny.eventually (route.sections.middlePart.transfer (by simp) beginEq route.scale good),
    tiny.eventually (route.sections.rightPart.transfer (by simp) endEq route.scale good),
    short.eventually_le_const (half_pos route.channel.positive)]
    with delta pos solves middleData rightData small arc data valid access
  have width : 0 < delta ^ 3 := pos
  obtain ⟨jump, run⟩ := route.channel.run width access.bounded.le small access.close.le
  have bound := run.estimate width access.bounded.le _ (right_mem_Icc.mpr route.channel.order.le)
  have first : route.sections.middlePart.Accepts (height - route.eta) (-(inlet route arc data)) :=
    ⟨by rw [sub_self, abs_zero]; exact route.sections.middlePart.window.positive.le, Ioo_subset_Ioc_self access.arrives⟩
  have last : route.sections.rightPart.Accepts (jump route.port) route.port :=
    ⟨(abs_sub_le _ data.1 _).trans ((add_le_add_left bound _).trans access.fits.le),
      route.sections.beyond.1, (route.sections.beyond.2.trans route.sections.rightPart.inner.2).le⟩
  obtain ⟨before, stops, beginData, left⟩ := middleData.2 (fun _ => height - route.eta)
    (fun _ => -(inlet route arc data)) continuousOn_const continuousOn_const (fun _ _ => first)
  obtain ⟨after, finishes, endData, right⟩ := rightData.2 (fun _ => jump route.port) (fun _ => route.port)
    continuousOn_const continuousOn_const (fun _ _ => last)
  have inside : data.2 ∈ Central.window route.scale (delta ^ 3) := abs_le.mp access.tiny.le
  obtain ⟨minus, one, atLeft, _⟩ := solves (-1) (by norm_num) _ access.tiny.le _ (beginData.close _ inside)
  obtain ⟨plus, two, atRight, _⟩ := solves 1 abs_one _ access.tiny.le _ (endData.close _ inside)
  exact ⟨⟨jump, stops data.2, finishes data.2, before data.2, after data.2, minus, plus⟩,
    access.tiny.le, access.bounded.le, valid, run, ⟨by simpa using left _ inside, by simpa using right _ inside⟩,
    ⟨one, two⟩, atLeft, atRight⟩

theorem Access.family (access : Access route delta (path (height - route.eta)) exit bias)
    (chart : Chart fast slow (height - route.eta) (fold + route.radius) delta bias exit path arc)
    (prepared : Available route delta) : ∃ parts : Plane → Pieces,
      ∀ᶠ data in 𝓝 (exit, bias), Raw route delta arc data (parts data) := by
  have left := chart.nearby.self_of_nhds.1.order
  have approach : Tendsto (fun data => -(inlet route arc data)) (𝓝 (exit, bias)) (𝓝 (-path (height - route.eta))) := by
    rw [← chart.center _ (left_mem_Icc.mpr left.le)]
    exact chart.smooth.self_of_nhds.1.continuousAt.neg
  have heightDiff : Continuous (fun data : Plane => |data.1 - height|) := by fun_prop
  have drift : Continuous (fun data : Plane => |data.2|) := by fun_prop
  apply eventually_select
  filter_upwards [chart.nearby, (drift.tendsto (exit, bias)).eventually_lt_const access.tiny,
    (drift.tendsto (exit, bias)).eventually_lt_const access.bounded,
    (heightDiff.tendsto (exit, bias)).eventually_lt_const access.close,
    ((heightDiff.tendsto (exit, bias)).const_add (delta ^ 3 * route.channel.cost)).eventually_lt_const access.fits,
    approach.eventually (Ioo_mem_nhds access.arrives.1 access.arrives.2)] with data sol tiny small close fits arrives
  exact prepared arc data sol.1 ⟨tiny, small, close, fits, arrives⟩

end LongestPeriod.Outlet

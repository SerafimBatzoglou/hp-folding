import CubicHP
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Coverage and transitive dependency checks adapted from HP3D/Lean/Audit.lean. -/
open Lean Elab Command

def allowed (n : Name) := [``propext,``Classical.choice,``Quot.sound].contains n

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut localNames : List Name := []
  let mut modules : NameSet := {}
  for (n, _) in env.constants do
    let some k := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[k.toNat]!
    if (`CubicHP).isPrefixOf m then
      modules := modules.insert m
      localNames := n :: localNames
      for ax in ← Lean.collectAxioms n do
        unless allowed ax do throwError m!"Unapproved axiom {ax} in {m}, declaration {n}"
  for e in ← (System.FilePath.mk "CubicHP").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing stem"
      unless modules.contains (.str `CubicHP stem) do
        throwError m!"Missing module {e.path} in audit"
  for e in ← (System.FilePath.mk "CubicHP/Trials").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing batch name"
      unless modules.contains (.str `CubicHP.Trials stem) do
        throwError m!"Missing batch {e.path} in audit"
  for e in ← (System.FilePath.mk "CubicHP/Extra").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing route batch name"
      unless modules.contains (.str `CubicHP.Extra stem) do
        throwError m!"Missing route batch {e.path} in audit"
  for e in ← (System.FilePath.mk "CubicHP/Frontiers").readDir do
    if e.path.extension == some "lean" then
      let some stem := e.path.fileStem | throwError "Missing graph module name"
      unless modules.contains (.str `CubicHP.Frontiers stem) do
        throwError m!"Missing graph module {e.path} in audit"
  logInfo m!"Audited {localNames.length} declarations in {modules.toList.length} local modules"
  let kernel := env.toKernelEnv
  -- The closed small-case result and the main reduction must each
  -- actually depend on the routing and complexity proofs.
  for root in [``CubicHP.Ratio.exact_fixed,``CubicHP.Ratio.layouts_suffice,
      ``CubicHP.Ratio.constructions_suffice,``CubicHP.Ratio.remaining_suffices,
      ``CubicHP.Ratio.certificate_suffices,``CubicHP.Ratio.chains_suffice,
      ``CubicHP.Ratio.physical_suffices,``CubicHP.Ratio.walks_suffice,
      ``CubicHP.Ratio.drawings_suffice,``CubicHP.Ratio.inputs_suffice,
      ``CubicHP.Ratio.branches_suffice,``CubicHP.Ratio.templates_suffice,
      ``CubicHP.Ratio.geometry_suffices,``CubicHP.Ratio.families_suffice,
      ``CubicHP.Ratio.five_suffice,``CubicHP.Ratio.four_suffice,
      ``CubicHP.Ratio.two_suffice,``CubicHP.Ratio.one_suffices,
      ``CubicHP.Ratio.doubles_and_circular,``CubicHP.Ratio.strip_and_circular,
      ``CubicHP.Ratio.turns_and_circular,``CubicHP.Ratio.circular_suffices,
      ``CubicHP.Ratio.cuts_suffice,``CubicHP.Ratio.segments_suffice,
      ``CubicHP.Ratio.runs_suffice,``CubicHP.Ratio.intervals_suffice,
      ``CubicHP.Ratio.plans_suffice,``CubicHP.Ratio.Frontier.Interval.Opt.optimize_time,
      ``CubicHP.Ratio.edits_suffice,``CubicHP.Ratio.chosen_suffices,``CubicHP.Ratio.tracks_suffice,``CubicHP.Ratio.canonical_suffices,``CubicHP.Ratio.blocks_suffice,``CubicHP.Ratio.routes_suffice,``CubicHP.Ratio.local_routes_suffice,``CubicHP.Ratio.fragments_suffice,``CubicHP.Ratio.other_routes_suffice,``CubicHP.Ratio.core_routes_suffice,``CubicHP.Ratio.multi_routes_suffice,``CubicHP.Ratio.route_families_suffice,``CubicHP.Ratio.after_front_suffice,``CubicHP.Ratio.after_pads_suffice,``CubicHP.Ratio.after_delay_suffice,``CubicHP.Ratio.fixed_tiles_suffice,``CubicHP.Ratio.tile_cases_suffice,``CubicHP.Ratio.after_box_suffice,``CubicHP.Ratio.after_exchange_suffice,``CubicHP.Ratio.after_pairs_suffice,``CubicHP.Ratio.after_returns_suffice,``CubicHP.Ratio.after_notch_suffice,``CubicHP.Ratio.after_direct_suffice,``CubicHP.Ratio.after_hooks_suffice,``CubicHP.Ratio.after_bridge_suffice,``CubicHP.Ratio.after_ribbon_suffice,``CubicHP.Ratio.after_bends_suffice,``CubicHP.Ratio.triples_suffice,``CubicHP.Ratio.cubic_199_500,``CubicHP.Ratio.cubic_199_500_optimum] do
    let mut seen : NameSet := {}
    let mut queue := [root]
    while !queue.isEmpty do
      let n := queue.head!
      queue := queue.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some d := kernel.find? n | throwError m!"Missing kernel dependency {n}"
      for c in d.getUsedConstantsAsSet do
        unless seen.contains c do queue := c :: queue
    if root == ``CubicHP.Ratio.Frontier.Interval.Opt.optimize_time then
      for dep in [``CubicHP.Ratio.Frontier.Interval.Opt.row_time,``CubicHP.Ratio.Frontier.Interval.Opt.atom_time,
          ``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.plan_time,``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.cursor_time,
          ``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.cache,``CubicHP.Ratio.Frontier.Interval.Opt.pack_read,
          ``CubicHP.Ratio.Frontier.Interval.Opt.pack_table,``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.wait,
          ``CubicHP.Ratio.Cost.Num.winner,``CubicHP.Ratio.Cost.Input.stamp,
          ``CubicHP.Machine.Stack.Fast.fold] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
      logInfo m!"Dependency checks passed for {root}"
      continue
    for dep in [``CubicHP.Ratio.Grid.Outlet.shell_wire,
        ``CubicHP.Ratio.Grid.Layout.place_parity,``CubicHP.Ratio.Grid.Layout.long_wire,
        ``CubicHP.Ratio.bounded_turns,``CubicHP.Ratio.small_support,
        ``CubicHP.Ratio.Search.complete,``CubicHP.Ratio.Search.maximizes,
        ``CubicHP.Ratio.Cost.Input.choose,``CubicHP.Machine.Stack.Fast.poly] do
      unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.layouts_suffice then
      for dep in [``CubicHP.Ratio.Bands.endpoints,``CubicHP.Ratio.Bands.balance,
          ``CubicHP.Ratio.Bands.last_interval,``CubicHP.Ratio.Mixed.charge,
          ``CubicHP.Ratio.Bands.row_tables,``CubicHP.Ratio.Cost.Program.certify,
          ``CubicHP.Ratio.certified_score] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.constructions_suffice then
      for dep in [``CubicHP.Ratio.layouts_suffice,``CubicHP.Ratio.Retain.pairs,
          ``CubicHP.Ratio.Retain.balance,``CubicHP.Ratio.Circle.cut,
          ``CubicHP.Ratio.Cost.Input.stamp,``CubicHP.Ratio.Cost.Input.pivot,
          ``CubicHP.Ratio.Cost.Offer.state,``CubicHP.Ratio.Cost.Num.meeting,
          ``CubicHP.Ratio.Suffix.Piece.run_eq,``CubicHP.Ratio.Suffix.Scan.grows,
          ``CubicHP.Ratio.Meeting.near,``CubicHP.Ratio.Meeting.budget,
          ``CubicHP.Ratio.Mixed.Policy.chain,``CubicHP.Ratio.Mixed.Plans.drawn] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.remaining_suffices then
      for dep in [``CubicHP.Ratio.constructions_suffice,``CubicHP.Ratio.Double.whole,
          ``CubicHP.Ratio.Double.good_large,``CubicHP.Ratio.Cost.Query.large] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.certificate_suffices then
      for dep in [``CubicHP.Ratio.remaining_suffices,``CubicHP.Ratio.LocalPlan.search_best,
          ``CubicHP.Ratio.LocalPlan.search_ok,``CubicHP.Ratio.LocalPlan.Small.spare,
          ``CubicHP.Ratio.LocalPlan.Small.long_bound,``CubicHP.Ratio.LocalPlan.zero_due,
          ``CubicHP.Ratio.LocalPlan.lends,``CubicHP.Ratio.LocalPlan.Small.fees_exact,
          ``CubicHP.Ratio.Cost.Reads.lookup,``CubicHP.Ratio.Cost.Query.decision,
          ``CubicHP.Ratio.LocalPlan.Failure.mark_limit,``CubicHP.Ratio.LocalPlan.last_checks,
          ``CubicHP.Ratio.LocalPlan.Failure.limits] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.chains_suffice then
      for dep in [``CubicHP.Ratio.certificate_suffices,``CubicHP.Ratio.LocalPlan.Chain.rules,
          ``CubicHP.Ratio.LocalPlan.Rect.exists_bid,``CubicHP.Ratio.LocalPlan.Rect.fit_spread,
          ``CubicHP.Ratio.LocalPlan.Rect.rule,``CubicHP.Ratio.LocalPlan.continuation,
          ``CubicHP.Ratio.LocalPlan.couple,``CubicHP.Ratio.LocalPlan.three_marks,
          ``CubicHP.Ratio.LocalPlan.Short.capacity_marks,``CubicHP.Ratio.LocalPlan.Short.pool_price] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.physical_suffices then
      for dep in [``CubicHP.Ratio.LocalPlan.no_failure,``CubicHP.Ratio.LocalPlan.Chain.rules,
          ``CubicHP.Ratio.LocalPlan.Chain.of_exclusions,``CubicHP.Ratio.LocalPlan.Chain.Cases.all_cases,
          ``CubicHP.Ratio.LocalPlan.Chain.Trial.poolV,``CubicHP.Ratio.LocalPlan.Chain.Trial.closeR,
          ``CubicHP.Ratio.LocalPlan.Chain.Trial.poolG] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
      if seen.contains ``CubicHP.Ratio.LocalPlan.Chain.Trial.threeR then
        throwError "Unexpected use of the extra phase restriction by the numerical replay"
    if root == ``CubicHP.Ratio.cubic_199_500_optimum || root == ``CubicHP.Ratio.physical_suffices then
      let mut count : Nat := 0
      for n in [1:12] do
        for s in [1:CubicHP.Ratio.LocalPlan.ceiling n + 1] do
          let dep := Name.str `CubicHP.Ratio.LocalPlan.Chain.Cases s!"c{n}_{s}"
          unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
          count := count+1
      unless count == 646 do throwError m!"Unexpected number of cases {count}"
      logInfo m!"All {count} trial proofs reached from {root}"
    if root == ``CubicHP.Ratio.walks_suffice then
      for dep in [``CubicHP.Ratio.physical_suffices,``CubicHP.Ratio.LocalPlan.earned,
          ``CubicHP.Ratio.LocalPlan.scan_yield,``CubicHP.Ratio.LocalPlan.Maximal.bound,
          ``CubicHP.Ratio.LocalPlan.Kind.cost,``CubicHP.Ratio.Arm.Clip.Safe.selection,
          ``CubicHP.Ratio.Arm.Clip.Safe.breaks,``CubicHP.Ratio.Arm.Clip.Safe.clipped,
          ``CubicHP.Ratio.Arm.Shift.paid,``CubicHP.Ratio.Arm.Shift.distinct] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.drawings_suffice then
      for dep in [``CubicHP.Ratio.walks_suffice,``CubicHP.Ratio.Weave.Belt.Paid.guarantee,
          ``CubicHP.Ratio.Weave.Belt.OK.circuit,``CubicHP.Ratio.Weave.Belt.OK.bridge_count,
          ``CubicHP.Ratio.Weave.near_touch,``CubicHP.Ratio.Weave.Wins.append,
          ``CubicHP.Ratio.Weave.unroll_score,``CubicHP.Ratio.Weave.Rail.seek_count,
          ``CubicHP.Ratio.Weave.ac_run,``CubicHP.Ratio.Weave.bd_run,``CubicHP.Ratio.Weave.link_run,
          ``CubicHP.Ratio.Arm.Shift.same,``CubicHP.Ratio.Arm.Shift.opposite] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.inputs_suffice then
      for dep in [``CubicHP.Ratio.drawings_suffice,``CubicHP.Ratio.Cost.Plots.bits,
          ``CubicHP.Ratio.Cost.Plots.value,``CubicHP.Ratio.Cost.RailTime.seek,
          ``CubicHP.Ratio.Cost.Num.turn,``CubicHP.Ratio.Cost.Num.link,
          ``CubicHP.Ratio.Cost.BeltTime.linear] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.branches_suffice then
      for dep in [``CubicHP.Ratio.inputs_suffice,``CubicHP.Ratio.LocalPlan.assemble_paid,
          ``CubicHP.Ratio.LocalPlan.scan_frame,``CubicHP.Ratio.LocalPlan.long_supply,
          ``CubicHP.Ratio.LocalPlan.Small.head_frame,``CubicHP.Ratio.LocalPlan.Frame.lend_one,
          ``CubicHP.Ratio.LocalPlan.Timing.Good.turn_width,``CubicHP.Ratio.LocalPlan.Timing.Good.slack,
          ``CubicHP.Ratio.LocalPlan.closure,``CubicHP.Ratio.LocalPlan.belt_marked,
          ``CubicHP.Ratio.LocalPlan.Timing.Good.budget,``CubicHP.Ratio.LocalPlan.Timing.Good.request,
          ``CubicHP.Ratio.LocalPlan.Timing.Pool.samples,``CubicHP.Ratio.LocalPlan.Timing.Slice.eight,
          ``CubicHP.Ratio.Weave.ordinary_leg,``CubicHP.Ratio.Weave.Wins.direct] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.templates_suffice then
      for dep in [``CubicHP.Ratio.branches_suffice,``CubicHP.Ratio.Weave.clearance,
          ``CubicHP.Ratio.Weave.sums,``CubicHP.Ratio.Weave.Leg.of_local,
          ``CubicHP.Ratio.Weave.Wins.place,``CubicHP.Ratio.Cost.timed_assembly,
          ``CubicHP.Ratio.Cost.Num.ordinary,``CubicHP.Ratio.Cost.ScheduleTime.rail] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.geometry_suffices then
      for dep in [``CubicHP.Ratio.templates_suffice,``CubicHP.Ratio.mixed_timing,
          ``CubicHP.Ratio.Cost.frontProfile,``CubicHP.Ratio.Cost.backProfile,
          ``CubicHP.Ratio.LocalPlan.writer_correct,``CubicHP.Ratio.Cost.Query.writer,
          ``CubicHP.Ratio.Cost.Query.fragment,``CubicHP.Ratio.Cost.Query.spans,
          ``CubicHP.Ratio.Cost.RawTime.ordinal,``CubicHP.Ratio.Cost.TagsTime.clip,
          ``CubicHP.Ratio.Cost.TagsTime.dropAt,``CubicHP.Ratio.Cost.Profile.advance,
          ``CubicHP.Ratio.Cost.Profile.dummyTime,``CubicHP.Ratio.Cost.Profile.clock] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.families_suffice then
      for dep in [``CubicHP.Ratio.geometry_suffices,``CubicHP.Ratio.family_templates,
          ``CubicHP.Ratio.Single.chosen,``CubicHP.Ratio.Single.complete,
          ``CubicHP.Ratio.Single.timed_draw,``CubicHP.Ratio.Cost.Profile.accept,
          ``CubicHP.Ratio.Cost.Profile.octet,``CubicHP.Ratio.Cost.Profile.pool,
          ``CubicHP.Ratio.Single.oriented,``CubicHP.Ratio.Single.mirror_adj,
          ``CubicHP.Ratio.Single.unmoved,``CubicHP.Ratio.Double.timed,
          ``CubicHP.Ratio.Cost.Profile.early,``CubicHP.Ratio.Cost.Profile.late,
          ``CubicHP.Ratio.LocalPlan.Timing.paint_fits,``CubicHP.Ratio.LocalPlan.Timing.paint_time] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.five_suffice then
      for dep in [``CubicHP.Ratio.families_suffice,``CubicHP.Ratio.Single.plain_solved,
          ``CubicHP.Ratio.Single.coupled_solved,``CubicHP.Ratio.Single.basic_ok,
          ``CubicHP.Ratio.Single.Rhythm.step,``CubicHP.Ratio.Single.ray_unique,
          ``CubicHP.Ratio.Single.Ordered.raised,``CubicHP.Ratio.Single.Ordered.joins,
          ``CubicHP.Ratio.Single.Ordered.edge_unique,``CubicHP.Ratio.Single.Links.paid,
          ``CubicHP.Ratio.Single.Raised.corner,``CubicHP.Ratio.Single.Raised.paid,
          ``CubicHP.Ratio.LocalPlan.Timing.Pool.bend,``CubicHP.Ratio.Single.Batch.of_bend,
          ``CubicHP.Ratio.Cost.Times.level,``CubicHP.Ratio.Cost.Times.pair,
          ``CubicHP.Ratio.Cost.Times.insertHead,``CubicHP.Ratio.Cost.Num.finish] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.four_suffice then
      for dep in [``CubicHP.Ratio.five_suffice,``CubicHP.Ratio.Single.tip_solved,
          ``CubicHP.Ratio.Single.tipped_ok,``CubicHP.Ratio.Single.Batch.shortExit,
          ``CubicHP.Ratio.Single.Batch.spareExit,``CubicHP.Ratio.Single.Ordered.skipFirst,
          ``CubicHP.Ratio.Single.Batch.shallow_ok,``CubicHP.Ratio.Single.Spare.raised,
          ``CubicHP.Ratio.Single.Spare.launch_extra,``CubicHP.Ratio.Single.Spare.payment,
          ``CubicHP.Ratio.Single.insert_extra,``CubicHP.Ratio.Cost.Times.tipped,
          ``CubicHP.Ratio.Cost.Times.wrist,``CubicHP.Ratio.Cost.Times.bonus] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.two_suffice then
      for dep in [``CubicHP.Ratio.four_suffice,``CubicHP.Ratio.Single.boost_solved,
          ``CubicHP.Ratio.Single.unit_solved,``CubicHP.Ratio.Single.wide_ok,
          ``CubicHP.Ratio.Single.Batch.shortExit,``CubicHP.Ratio.Elastic.long_ok,
          ``CubicHP.Ratio.Elastic.verified,``CubicHP.Ratio.Elastic.reached,
          ``CubicHP.Ratio.Elastic.valid,``CubicHP.Ratio.Elastic.Arc.distinct,
          ``CubicHP.Ratio.Elastic.Box.ne,``CubicHP.Ratio.Cost.Times.wide,
          ``CubicHP.Ratio.Cost.elastic,``CubicHP.Ratio.Cost.Num.strand] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
      for q in [1:4] do
        for i in [:6] do
          let dep := Name.str `CubicHP.Ratio.Elastic s!"wide{q}{i}_ok"
          unless seen.contains dep do throwError m!"Missing long-exit proof {dep}"
    if root == ``CubicHP.Ratio.one_suffices then
      for dep in [``CubicHP.Ratio.two_suffice,``CubicHP.Ratio.Single.eight_solved,
          ``CubicHP.Ratio.Octet.path_ok,``CubicHP.Ratio.LocalPlan.Timing.Triple.block,
          ``CubicHP.Ratio.Octet.Block.tail,``CubicHP.Ratio.Octet.Block.sep,
          ``CubicHP.Ratio.Elastic.oct0_ok,``CubicHP.Ratio.Elastic.oct1_ok,
          ``CubicHP.Ratio.Elastic.oct2_ok,``CubicHP.Ratio.Elastic.oct3_ok,
          ``CubicHP.Ratio.Cost.Profile.eight,``CubicHP.Ratio.Cost.Profile.stamp] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.doubles_and_circular then
      for dep in [``CubicHP.Ratio.one_suffices,``CubicHP.Ratio.Single.extra_solved,
          ``CubicHP.Ratio.Single.extra_ok,``CubicHP.Ratio.Single.Batch.extraOne,
          ``CubicHP.Ratio.Single.Batch.extraThree,``CubicHP.Ratio.Single.Batch.extraLate,
          ``CubicHP.Ratio.Single.Raised.cornerTwo,``CubicHP.Ratio.Single.Spare.rest,
          ``CubicHP.Ratio.Elastic.Extra.book_ok,``CubicHP.Ratio.Elastic.Extra.long_ok,
          ``CubicHP.Ratio.Elastic.Extra.scanned,``CubicHP.Ratio.Elastic.Extra.Long.stamps,
          ``CubicHP.Ratio.Cost.Num.lookupLoc,``CubicHP.Ratio.Cost.Times.scan,
          ``CubicHP.Ratio.Cost.Times.extraPath] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.cubic_199_500_optimum || root == ``CubicHP.Ratio.doubles_and_circular then
      let mut routes : Nat := 0
      for q in [2:29] do
        for i in [:max 3 q] do
          let dep := Name.str `CubicHP.Ratio.Elastic.Extra s!"r{q}_{i}_ok"
          unless seen.contains dep do throwError m!"Missing extra certificate {dep}"
          routes := routes + 1
      unless routes == 406 do throwError m!"Unexpected extra certificate count {routes}"
      logInfo m!"All {routes} extra certificates reached from {root}"
    if root == ``CubicHP.Ratio.strip_and_circular then
      for dep in [``CubicHP.Ratio.doubles_and_circular,``CubicHP.Ratio.Double.Interior.solved,
          ``CubicHP.Ratio.Double.prepare,``CubicHP.Ratio.Double.Paid.template,
          ``CubicHP.Ratio.Double.Strip.credit,``CubicHP.Ratio.Double.Strip.run,
          ``CubicHP.Ratio.Double.Zone.outside,``CubicHP.Ratio.Double.Zone.leave,
          ``CubicHP.Ratio.Double.enter_trail,``CubicHP.Ratio.Double.leave_trail,
          ``CubicHP.Ratio.Double.Timed.wrap,``CubicHP.Ratio.Cost.Times.doubleRear,
          ``CubicHP.Ratio.Cost.Location.embed] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.turns_and_circular then
      for dep in [``CubicHP.Ratio.strip_and_circular,``CubicHP.Ratio.Double.CapsSolved.interior,
          ``CubicHP.Ratio.Double.Turns.paid,``CubicHP.Ratio.Double.Tips.geometry,
          ``CubicHP.Ratio.Double.OddLink.trail,``CubicHP.Ratio.Double.entry_inj,
          ``CubicHP.Ratio.Double.Bonus.fresh,``CubicHP.Ratio.Double.pay_card,
          ``CubicHP.Ratio.Double.Timed.strip,``CubicHP.Ratio.Cost.Times.side,
          ``CubicHP.Ratio.Cost.Times.climb,``CubicHP.Ratio.Cost.Num.bottom] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.circular_suffices then
      for dep in [``CubicHP.Ratio.walks_suffice,``CubicHP.Ratio.mixed_solved,
          ``CubicHP.Ratio.family_templates,``CubicHP.Ratio.mixed_timing,
          ``CubicHP.Ratio.singles_solved,``CubicHP.Ratio.doubles_solved,
          ``CubicHP.Ratio.Double.Tip.solved,``CubicHP.Ratio.Double.Tip.solve_fast,
          ``CubicHP.Ratio.Double.Tip.solve_good,``CubicHP.Ratio.Double.Tip.Row.works,
          ``CubicHP.Ratio.Double.Tip.valid,``CubicHP.Ratio.Double.Tip.reached,
          ``CubicHP.Ratio.Double.Tip.arc_run,``CubicHP.Ratio.Double.Tip.Tube.ne,
          ``CubicHP.Ratio.Double.Tip.Pair.turns,``CubicHP.Ratio.Double.Tip.Path.turn,
          ``CubicHP.Ratio.Double.Tip.Window.regular,``CubicHP.Ratio.Double.Tip.Fast.actual,
          ``CubicHP.Ratio.Cost.tipTrace,``CubicHP.Ratio.Double.Turns.paid,
          ``CubicHP.Ratio.Double.Timed.strip,``CubicHP.Ratio.Double.Paid.template] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
      for i in [1:8] do
        let dep := Name.str `CubicHP.Ratio.Double.Tip s!"row{i}_ok"
        unless seen.contains dep do throwError m!"Missing double turn certificate {dep}"
    if root == ``CubicHP.Ratio.cuts_suffice then
      for dep in [``CubicHP.Ratio.circular_suffices,``CubicHP.Ratio.Slide.Program.walk,
          ``CubicHP.Ratio.Slide.Comparison.circular,``CubicHP.Ratio.Slide.Roll.Correct.score,
          ``CubicHP.Ratio.Slide.Roll.Correct.loss,``CubicHP.Ratio.Slide.Roll.Correct.bonus_le,
          ``CubicHP.Ratio.Slide.Edit.markers,``CubicHP.Ratio.Slide.Edit.total,
          ``CubicHP.Ratio.Slide.Roll.Correct.value,``CubicHP.Ratio.Slide.Counts.some_cut,
          ``CubicHP.Ratio.Slide.Counts.average,``CubicHP.Ratio.Slide.balanced,
          ``CubicHP.Ratio.Slide.arc_size,``CubicHP.Ratio.Slide.starts_size] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.segments_suffice then
      for dep in [``CubicHP.Ratio.cuts_suffice,``CubicHP.Ratio.Frontier.Construction.program,
          ``CubicHP.Ratio.Frontier.graph,``CubicHP.Ratio.Frontier.Sections.division,
          ``CubicHP.Ratio.Frontier.Readings.sections,``CubicHP.Ratio.Frontier.Widths.pay,
          ``CubicHP.Ratio.Frontier.Sequence.covers,``CubicHP.Ratio.Frontier.ends_card,
          ``CubicHP.Ratio.Frontier.retained_bound,``CubicHP.Ratio.Frontier.zone_sum,
          ``CubicHP.Ratio.Frontier.linear_bound,``CubicHP.Ratio.Frontier.actual_price,
          ``CubicHP.Ratio.Frontier.per_switch,``CubicHP.Ratio.Frontier.reverse_menu,
          ``CubicHP.Ratio.Frontier.Fit.earn,``CubicHP.Ratio.Frontier.Supports.graph,
          ``CubicHP.Ratio.Frontier.Six.many,``CubicHP.Ratio.Frontier.six,
          ``CubicHP.Ratio.Frontier.Closed.bound,``CubicHP.Ratio.Frontier.Packed.closed,
          ``CubicHP.Ratio.Frontier.Packed.passed,``CubicHP.Ratio.Frontier.Packed.Prepared.move,
          ``CubicHP.Ratio.Frontier.Packed.Program.prepared,``CubicHP.Ratio.Frontier.Packed.checked] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.cubic_199_500_optimum || root == ``CubicHP.Ratio.segments_suffice then
      let mut parts : Nat := 0
      let mut cards : Nat := 0
      for (s,n) in [("20",40),("21",126),("10",700),("11",995),("00",1013),("01",1001)] do
        let ns := `CubicHP.Ratio.Frontier.Packed.Data
        unless seen.contains (ns.str s!"bound{s}") do throwError m!"Missing graph {s}"
        for i in [0:n:4] do
          let dep := ns.str s!"p{s}_{i}"
          unless seen.contains dep do throwError m!"Missing graph certificate {dep}"
          parts := parts + 1
        cards := cards + n
      logInfo m!"All {parts} graph batches ({cards} states) reached from {root}"
    if root == ``CubicHP.Ratio.runs_suffice then
      for dep in [``CubicHP.Ratio.segments_suffice,``CubicHP.Ratio.Frontier.Run.readings,
          ``CubicHP.Ratio.Frontier.Run.placed,``CubicHP.Ratio.Frontier.Run.made,
          ``CubicHP.Ratio.Frontier.Run.join,``CubicHP.Ratio.Frontier.Run.visit_chain,
          ``CubicHP.Ratio.Frontier.Run.follow,``CubicHP.Ratio.Frontier.Run.Cell.reverse,
          ``CubicHP.Ratio.Frontier.Run.touching,``CubicHP.Ratio.Frontier.Run.shape,
          ``CubicHP.Ratio.Frontier.Run.front_history,``CubicHP.Ratio.Frontier.Run.back_history,
          ``CubicHP.Ratio.Frontier.Run.Span.widths,``CubicHP.Ratio.Frontier.Run.at_switch,
          ``CubicHP.Ratio.Frontier.Run.final_odd,``CubicHP.Ratio.Frontier.same_side,
          ``CubicHP.Ratio.Frontier.consecutive,``CubicHP.Ratio.Frontier.inner_sites] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.intervals_suffice then
      for dep in [``CubicHP.Ratio.runs_suffice,``CubicHP.Ratio.Frontier.Interval.Construction.build,
          ``CubicHP.Ratio.Frontier.Interval.Supplies.expands,``CubicHP.Ratio.Frontier.Interval.expansion,
          ``CubicHP.Ratio.Frontier.Interval.physical,``CubicHP.Ratio.Frontier.Interval.reverse_line,
          ``CubicHP.Ratio.Frontier.Interval.front_span,``CubicHP.Ratio.Frontier.Interval.rear_span,
          ``CubicHP.Ratio.Frontier.Interval.empty_stretch,``CubicHP.Ratio.Frontier.Interval.cross_span,
          ``CubicHP.Ratio.Frontier.Interval.Edge.word,``CubicHP.Ratio.Frontier.Interval.Unpack.earns,
          ``CubicHP.Ratio.Frontier.Interval.verified_all,``CubicHP.Ratio.Frontier.Interval.Opened.middle,
          ``CubicHP.Ratio.Frontier.Interval.two_rule,``CubicHP.Ratio.Frontier.Interval.seven_five,
          ``CubicHP.Ratio.Frontier.Interval.seven_three,``CubicHP.Ratio.Frontier.Interval.spaced_three,
          ``CubicHP.Ratio.Frontier.Interval.find_reset,``CubicHP.Ratio.Frontier.Interval.delay_rule,
          ``CubicHP.Ratio.Frontier.Interval.lead_rule,``CubicHP.Ratio.Frontier.Interval.join_rule] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.plans_suffice then
      for dep in [``CubicHP.Ratio.intervals_suffice,``CubicHP.Ratio.Frontier.Interval.Opt.supplies_iff,
          ``CubicHP.Ratio.Frontier.Interval.Opt.exact_price,``CubicHP.Ratio.Frontier.Interval.Opt.continuation,
          ``CubicHP.Ratio.Frontier.Interval.Opt.complete,``CubicHP.Ratio.Frontier.Interval.Opt.sound,
          ``CubicHP.Ratio.Frontier.Interval.Opt.traced,``CubicHP.Ratio.Frontier.Interval.Opt.lookup,
          ``CubicHP.Ratio.Frontier.Interval.Opt.extend,``CubicHP.Ratio.Search.wins] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.edits_suffice then
      for dep in [``CubicHP.Ratio.plans_suffice,``CubicHP.Ratio.Frontier.Interval.Edit.correct,
          ``CubicHP.Ratio.Frontier.Interval.Edit.combined,``CubicHP.Ratio.Frontier.Interval.Edit.merged_max,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Action.OK.credit_sum,``CubicHP.Ratio.Frontier.Interval.Edit.accounting,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Action.OK.budget,``CubicHP.Ratio.Frontier.Interval.Edit.account,
          ``CubicHP.Ratio.Frontier.Interval.Edit.safe,``CubicHP.Ratio.Frontier.Interval.Edit.verified,
          ``CubicHP.Ratio.Slide.Edit.add] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.chosen_suffices then
      for dep in [``CubicHP.Ratio.edits_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendar_perm,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Drawings.pair,
          ``CubicHP.Ratio.Frontier.Interval.Edit.chosen_ok,
          ``CubicHP.Ratio.Frontier.Interval.Edit.clock_lt,
          ``CubicHP.Ratio.Frontier.Interval.Edit.clock_at,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendar_strict,
          ``CubicHP.Ratio.Frontier.Interval.Edit.chronological,
          ``CubicHP.Ratio.Frontier.Interval.Edit.no_ties,
          ``CubicHP.Ratio.Frontier.Interval.Edit.placed,
          ``CubicHP.Ratio.Frontier.Interval.Edit.short_gap,
          ``CubicHP.Ratio.Frontier.Interval.Edit.atom_short,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Good.earlier,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Good.hydrophobic,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Good.room,
          ``CubicHP.Ratio.Frontier.Interval.Edit.combine,
          ``CubicHP.Ratio.Slide.Scene.OK.score,
          ``CubicHP.Ratio.Slide.Scene.OK.count_links,
          ``CubicHP.Ratio.Slide.Scene.OK.contact,
          ``CubicHP.Ratio.Slide.Scene.OK.real,
          ``CubicHP.Ratio.Slide.Grid.surviving,
          ``CubicHP.Ratio.Slide.Grid.adjacent,
          ``CubicHP.Ratio.Slide.Schedule.OK.paid,
          ``CubicHP.Ratio.Slide.Schedule.OK.inner_count,
          ``CubicHP.Ratio.Slide.Schedule.OK.dummy_le,
          ``CubicHP.Ratio.Weave.unroll_score,
          ``CubicHP.Ratio.Cost.Plots.program,
          ``CubicHP.Ratio.Cost.Program.better] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.tracks_suffice then
      for dep in [``CubicHP.Ratio.chosen_suffices,
          ``CubicHP.Ratio.Slide.Scene.Fits.circuit,
          ``CubicHP.Ratio.Slide.Scene.Fits.earns,
          ``CubicHP.Ratio.Slide.Piece.join,
          ``CubicHP.Ratio.Slide.Piece.seal,
          ``CubicHP.Ratio.Weave.turn_run,
          ``CubicHP.Ratio.Weave.link_run,
          ``CubicHP.Ratio.Weave.Wins.append,
          ``CubicHP.Ratio.Slide.Scene.OK.turn_space,
          ``CubicHP.Ratio.Slide.Scene.OK.odd_gaps] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.canonical_suffices then
      for dep in [``CubicHP.Ratio.tracks_suffice,
          ``CubicHP.Ratio.Slide.Scene.required_eq,
          ``CubicHP.Ratio.Slide.Scene.fits_install,
          ``CubicHP.Ratio.Slide.reflected_wins,
          ``CubicHP.Ratio.Slide.Scene.clear_place] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.blocks_suffice then
      for dep in [``CubicHP.Ratio.canonical_suffices,
          ``CubicHP.Ratio.Slide.Board.OK.assemble,
          ``CubicHP.Ratio.Slide.Board.OK.plain,
          ``CubicHP.Ratio.Slide.Board.Draw.append,
          ``CubicHP.Ratio.Slide.Scene.OK.board_ok,
          ``CubicHP.Ratio.Slide.Scene.OK.canonical,
          ``CubicHP.Ratio.Weave.Wins.append] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.routes_suffice then
      for dep in [``CubicHP.Ratio.blocks_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.CalendarTime.program,
          ``CubicHP.Ratio.Frontier.Interval.Edit.CalendarTime.bestCut,
          ``CubicHP.Ratio.Cost.WindowTime.value,
          ``CubicHP.Ratio.Cost.BoardTime.fill,
          ``CubicHP.Ratio.Cost.BoardTime.seek,
          ``CubicHP.Ratio.Cost.BoardTime.nextAt,
          ``CubicHP.Ratio.Cost.SceneTime.path,
          ``CubicHP.Ratio.Cost.SceneTime.install,
          ``CubicHP.Ratio.Cost.Num.winner] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.local_routes_suffice then
      for dep in [``CubicHP.Ratio.routes_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendars,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendar_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.slot_fields,
          ``CubicHP.Ratio.Frontier.Interval.Edit.lookup_sum,
          ``CubicHP.Ratio.Frontier.Interval.Edit.earlier_eq,
          ``CubicHP.Ratio.Frontier.Interval.Edit.key_strict,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendar_fold,
          ``CubicHP.Ratio.Frontier.Interval.Edit.issue_fold,
          ``CubicHP.Ratio.Frontier.Interval.Edit.action_sum,
          ``CubicHP.Ratio.Frontier.Interval.Edit.generate_sum,
          ``CubicHP.Ratio.Frontier.Interval.Edit.cap_recipe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.cap_deleted,
          ``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.plan_time] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.fragments_suffice then
      for dep in [``CubicHP.Ratio.local_routes_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.useCut.successor,
          ``CubicHP.Ratio.Frontier.Interval.Edit.batch_valid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.fragment,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.pattern,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.hydro,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.charge,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.known] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.other_routes_suffice then
      for dep in [``CubicHP.Ratio.fragments_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.fixed_match,
          ``CubicHP.Ratio.Frontier.Interval.Edit.outgoing_H,
          ``CubicHP.Ratio.Frontier.Interval.Edit.outgoing_long,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.plain_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.plain_routes,
          ``CubicHP.Ratio.Frontier.Interval.Edit.test_code,
          ``CubicHP.Ratio.Frontier.Interval.Edit.ForRoutes.casesOn] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.core_routes_suffice then
      for dep in [``CubicHP.Ratio.other_routes_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.direct_recipe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Action.OK.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.primary,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.final_clock,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.clipped_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.test_main,
          ``CubicHP.Ratio.Frontier.Interval.Edit.clipped_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.multi_routes_suffice then
      for dep in [``CubicHP.Ratio.core_routes_suffice,
          ``CubicHP.Ratio.Slide.Board.OK.incoming,
          ``CubicHP.Ratio.Slide.Board.OK.reverse_slab,
          ``CubicHP.Ratio.Cost.BoardTime.reversePlain,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.lead_atoms,
          ``CubicHP.Ratio.Frontier.Interval.Edit.incoming_H,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.lead,
          ``CubicHP.Ratio.Frontier.Interval.Edit.lead_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.route_families_suffice then
      for dep in [``CubicHP.Ratio.multi_routes_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.compact_catalogue,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.compact,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.uncut,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.gross,
          ``CubicHP.Ratio.Frontier.Interval.Edit.test_long,
          ``CubicHP.Ratio.Frontier.Interval.Edit.families] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_front_suffice then
      for dep in [``CubicHP.Ratio.route_families_suffice,
          ``CubicHP.Ratio.Slide.Board.Detour.run,
          ``CubicHP.Ratio.Slide.Board.Detour.wins,
          ``CubicHP.Ratio.Slide.Board.Pad.paid,
          ``CubicHP.Ratio.Cost.BoardTime.pad,
          ``CubicHP.Ratio.Frontier.Interval.Edge.bulk,
          ``CubicHP.Ratio.Frontier.Interval.Edit.bulk_probe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.front_atoms,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.reset_clock,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.front_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.base_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.front_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_pads_suffice then
      for dep in [``CubicHP.Ratio.after_front_suffice,
          ``CubicHP.Ratio.Slide.Board.Under.run,
          ``CubicHP.Ratio.Slide.Board.Under.wins,
          ``CubicHP.Ratio.Slide.Board.Draw.splice,
          ``CubicHP.Ratio.Slide.Board.Below.paid,
          ``CubicHP.Ratio.Cost.BoardTime.subway,
          ``CubicHP.Ratio.Frontier.Interval.Edge.inner,
          ``CubicHP.Ratio.Frontier.Interval.Edit.inner_delay,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.rear_atoms,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.rear_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.rear_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_delay_suffice then
      for dep in [``CubicHP.Ratio.after_pads_suffice,
          ``CubicHP.Ratio.Slide.Board.Detour.left_zone,
          ``CubicHP.Ratio.Slide.Board.LeftTurn.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edge.second,
          ``CubicHP.Ratio.Frontier.Interval.Edit.second_probe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_facts,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.short_delay,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_paid,
          ``CubicHP.Ratio.Cost.BoardTime.delay,
          ``CubicHP.Ratio.Frontier.Interval.Edit.delay_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.fixed_tiles_suffice then
      for dep in [``CubicHP.Ratio.after_delay_suffice,
          ``CubicHP.Ratio.Slide.Board.Crossing.run,
          ``CubicHP.Ratio.Slide.Board.Crossing.wins,
          ``CubicHP.Ratio.Slide.Board.Joined.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.pins,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.reset,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_facts,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_paid,
          ``CubicHP.Ratio.Cost.BoardTime.joinWalk,
          ``CubicHP.Ratio.Frontier.Interval.Edit.join_routes,
          ``CubicHP.Ratio.Frontier.Interval.Edit.delay_routes,
          ``CubicHP.Ratio.after_pads_suffice] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.tile_cases_suffice then
      for dep in [``CubicHP.Ratio.fixed_tiles_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.catalogue_shape,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.tile,
          ``CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.dispatch,
          ``CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.all] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_box_suffice then
      for dep in [``CubicHP.Ratio.tile_cases_suffice,
          ``CubicHP.Ratio.Slide.Board.box_run,
          ``CubicHP.Ratio.Slide.Board.box_wins,
          ``CubicHP.Ratio.Slide.Board.box_draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.original_H,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.pin_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.immediate_H,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.box_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.elapsed_time,
          ``CubicHP.Ratio.Cost.Num.boxPath,
          ``CubicHP.Ratio.Frontier.Interval.Edit.box_route] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_exchange_suffice then
      for dep in [``CubicHP.Ratio.after_box_suffice,
          ``CubicHP.Ratio.Slide.Board.Arc.chain,
          ``CubicHP.Ratio.Slide.Board.arch_arc,
          ``CubicHP.Ratio.Slide.Board.zig_arc,
          ``CubicHP.Ratio.Slide.Board.Turn.paid,
          ``CubicHP.Ratio.Slide.Board.Exchange.wins,
          ``CubicHP.Ratio.Cost.Num.exchange,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.reset_two,
          ``CubicHP.Ratio.Frontier.Interval.Edit.two_probe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.exchange_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.exchange_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_pairs_suffice then
      for dep in [``CubicHP.Ratio.after_exchange_suffice,
          ``CubicHP.Ratio.Slide.Board.Adjacent.wins,
          ``CubicHP.Ratio.Frontier.Interval.Edit.pair_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.pair_paid,
          ``CubicHP.Ratio.Cost.Num.adjacent,
          ``CubicHP.Ratio.Frontier.Interval.Edit.letterAt_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.hitAt_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.pair_routes,
          ``CubicHP.Ratio.Frontier.Interval.Edit.padded_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_returns_suffice then
      for dep in [``CubicHP.Ratio.after_pairs_suffice,
          ``CubicHP.Ratio.Weave.Witnesses.optional,
          ``CubicHP.Ratio.Slide.Board.Arc.via,
          ``CubicHP.Ratio.Slide.Board.Returning.arc,
          ``CubicHP.Ratio.Slide.Board.Returning.wins,
          ``CubicHP.Ratio.Slide.Board.Returning.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.prior_H,
          ``CubicHP.Ratio.Frontier.Interval.Edit.return_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.return_paid,
          ``CubicHP.Ratio.Cost.Num.returning,
          ``CubicHP.Ratio.Frontier.Interval.Edit.return_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_notch_suffice then
      for dep in [``CubicHP.Ratio.after_returns_suffice,
          ``CubicHP.Ratio.Slide.Board.Notch.arc,
          ``CubicHP.Ratio.Slide.Board.Notch.wins,
          ``CubicHP.Ratio.Slide.Board.Notch.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.notch_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.notch_paid,
          ``CubicHP.Ratio.Cost.Num.notch,
          ``CubicHP.Ratio.Frontier.Interval.Edit.notch_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_direct_suffice then
      for dep in [``CubicHP.Ratio.after_notch_suffice,
          ``CubicHP.Ratio.Slide.Board.Direct.arc,
          ``CubicHP.Ratio.Slide.Board.Direct.wins,
          ``CubicHP.Ratio.Slide.Board.Direct.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.direct_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.two_probe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_three,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_four,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_paid,
          ``CubicHP.Ratio.Cost.Num.directPath,
          ``CubicHP.Ratio.Frontier.Interval.Edit.direct_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_hooks_suffice then
      for dep in [``CubicHP.Ratio.after_direct_suffice,
          ``CubicHP.Ratio.Slide.Board.hook_exit_arc,
          ``CubicHP.Ratio.Slide.Board.Hooked.arc,
          ``CubicHP.Ratio.Slide.Board.Hooked.wins,
          ``CubicHP.Ratio.Frontier.Interval.Edit.hook_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.hook_paid,
          ``CubicHP.Ratio.Cost.Num.hookPath,
          ``CubicHP.Ratio.Frontier.Interval.Edit.hook_routes,
          ``CubicHP.Ratio.Slide.Board.Higher.arc,
          ``CubicHP.Ratio.Slide.Board.Higher.wins,
          ``CubicHP.Ratio.Frontier.Interval.Edit.higher_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.higher_paid,
          ``CubicHP.Ratio.Cost.Num.higher,
          ``CubicHP.Ratio.Frontier.Interval.Edit.higher_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_bridge_suffice then
      for dep in [``CubicHP.Ratio.after_hooks_suffice,
          ``CubicHP.Ratio.Slide.Board.span_arc,
          ``CubicHP.Ratio.Slide.Board.ShortBridge.arc,
          ``CubicHP.Ratio.Slide.Board.ShortBridge.wins,
          ``CubicHP.Ratio.Slide.Board.ShortBridge.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.bridge_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bridge_paid,
          ``CubicHP.Ratio.Cost.Num.bridgePath,
          ``CubicHP.Ratio.Frontier.Interval.Edit.bridge_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_ribbon_suffice then
      for dep in [``CubicHP.Ratio.after_bridge_suffice,
          ``CubicHP.Ratio.Slide.Ribbon.good,
          ``CubicHP.Ratio.Slide.Ribbon.arc_run,
          ``CubicHP.Ratio.Slide.Ribbon.wins,
          ``CubicHP.Ratio.Slide.Ribbon.verified,
          ``CubicHP.Ratio.Slide.Ribbon.timed_cons,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.rich_clock,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.split_clock,
          ``CubicHP.Ratio.Slide.Ribbon.check92,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid92,
          ``CubicHP.Ratio.Slide.Ribbon.time92,
          ``CubicHP.Ratio.Slide.Ribbon.check94,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid94,
          ``CubicHP.Ratio.Slide.Ribbon.time94,
          ``CubicHP.Ratio.Slide.Ribbon.check95,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid95,
          ``CubicHP.Ratio.Slide.Ribbon.time95,
          ``CubicHP.Ratio.Slide.Ribbon.check96,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid96,
          ``CubicHP.Ratio.Slide.Ribbon.time96,
          ``CubicHP.Ratio.Slide.Ribbon.check97,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid97,
          ``CubicHP.Ratio.Slide.Ribbon.time97,
          ``CubicHP.Ratio.Slide.Ribbon.check152,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid152,
          ``CubicHP.Ratio.Slide.Ribbon.time152,
          ``CubicHP.Ratio.Slide.Ribbon.check154,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid154,
          ``CubicHP.Ratio.Slide.Ribbon.time154,
          ``CubicHP.Ratio.Frontier.Interval.Edit.ribbon_pairs,
          ``CubicHP.Ratio.Frontier.Interval.Edit.ribbon_triples] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.after_bends_suffice then
      for dep in [``CubicHP.Ratio.after_ribbon_suffice,
          ``CubicHP.Ratio.Slide.Board.Stem.complete,
          ``CubicHP.Ratio.Slide.Board.Stem.paid,
          ``CubicHP.Ratio.Slide.Board.Stem.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.ladder_two,
          ``CubicHP.Ratio.Single.OneBend.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.bend_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bend_paid,
          ``CubicHP.Ratio.Cost.Num.singleBend,
          ``CubicHP.Ratio.Frontier.Interval.Edit.bend_routes,
          ``CubicHP.Ratio.Single.TwoBend.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.double_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.double_paid,
          ``CubicHP.Ratio.Cost.Num.doubleBend,
          ``CubicHP.Ratio.Frontier.Interval.Edit.double_routes] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.triples_suffice then
      for dep in [``CubicHP.Ratio.after_bends_suffice,
          ``CubicHP.Ratio.Elastic.narrow0_ok,
          ``CubicHP.Ratio.Elastic.narrow1_ok,
          ``CubicHP.Ratio.Elastic.narrow2_ok,
          ``CubicHP.Ratio.Elastic.narrow3_ok,
          ``CubicHP.Ratio.Elastic.narrow4_ok,
          ``CubicHP.Ratio.Elastic.narrow5_ok,
          ``CubicHP.Ratio.Elastic.narrow6_ok,
          ``CubicHP.Ratio.Elastic.narrow7_ok,
          ``CubicHP.Ratio.Elastic.narrow8_ok,
          ``CubicHP.Ratio.Elastic.Narrow.paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.third_probe,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.third_hit,
          ``CubicHP.Ratio.Frontier.Interval.Edit.narrow_masks,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.narrow_paid,
          ``CubicHP.Ratio.Cost.Num.narrow,
          ``CubicHP.Ratio.Frontier.Interval.Edit.narrow_routes,
          ``CubicHP.Ratio.Frontier.Interval.Edit.no_pairs_left,
          ``CubicHP.Ratio.Frontier.Interval.Edit.last_pairs] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.cubic_199_500 then
      for dep in [``CubicHP.Ratio.triples_suffice,
          ``CubicHP.Ratio.Slide.Ribbon.Request.draw,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.request,
          ``CubicHP.Ratio.Slide.Ribbon.paidTwice,
          ``CubicHP.Ratio.Slide.Ribbon.timeTwice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.twice_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.twice_routes,
          ``CubicHP.Ratio.Slide.Ribbon.paidShort,
          ``CubicHP.Ratio.Slide.Ribbon.timeShort,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.short_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.short_routes,
          ``CubicHP.Ratio.Slide.Ribbon.paidAcross,
          ``CubicHP.Ratio.Slide.Ribbon.timeAcross,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.across_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.across_routes,
          ``CubicHP.Ratio.Slide.Ribbon.paidRich,
          ``CubicHP.Ratio.Slide.Ribbon.timeRich,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.rich_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.rich_routes,
          ``CubicHP.Ratio.Slide.Ribbon.paidTrio,
          ``CubicHP.Ratio.Slide.Ribbon.timeTrio,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.trio_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.trio_routes,
          ``CubicHP.Ratio.Slide.Ribbon.paidSpaced,
          ``CubicHP.Ratio.Slide.Ribbon.timeSpaced,
          ``CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.spaced_paid,
          ``CubicHP.Ratio.Frontier.Interval.Edit.spaced_routes,
          ``CubicHP.Ratio.Frontier.Interval.Edit.final_triples] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    if root == ``CubicHP.Ratio.cubic_199_500_optimum then
      logInfo m!"Closed optimum theorem uses {seen.toList.length} kernel declarations"
      for dep in [``CubicHP.Ratio.cubic_199_500,
          ``CubicHP.Ratio.against_optimum,
          ``CubicHP.Ratio.small_program,
          ``CubicHP.Ratio.exact_of_marked,
          ``CubicHP.Ratio.pick_program,
          ``CubicHP.Ratio.certified_score,
          ``CubicHP.Ratio.Frontier.Interval.Opt.RowInput.plan_time,
          ``CubicHP.Ratio.Frontier.Interval.Edit.calendar_time,
          ``CubicHP.Ratio.physical_suffices,
          ``CubicHP.Ratio.mixed_solved,
          ``CubicHP.Ratio.circular_suffices,
          ``CubicHP.Ratio.Frontier.Packed.checked,
          ``CubicHP.Ratio.triples_suffice,
          ``CubicHP.Ratio.Frontier.Interval.Edit.final_triples] do
        unless seen.contains dep do throwError m!"Proof {root} does not use {dep}"
    logInfo m!"Dependency checks passed for {root}"
  let mut queue := localNames
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := kernel.find? n | throwError m!"Missing kernel dependency {n}"
    if let .axiomInfo _ := d then
      unless allowed n do throwError m!"Unapproved kernel axiom {n}"
      axioms := axioms.insert n
    for c in d.getUsedConstantsAsSet do
      unless seen.contains c do queue := c :: queue
  logInfo m!"Kernel traversal reached {seen.toList.length} declarations. Axioms {axioms.toList}."

#print CubicHP.Ratio.Target
#check CubicHP.Ratio.reduction
#print axioms CubicHP.Fold.minority_bound
#print axioms CubicHP.Ratio.output_score
#print axioms CubicHP.Ratio.exact_of_marked
#print axioms CubicHP.Ratio.reduction
#print axioms CubicHP.Ratio.Search.maximizes
#print axioms CubicHP.Ratio.pick_timed
#print axioms CubicHP.Ratio.Cost.Program.certify
#check CubicHP.Ratio.combined
#print axioms CubicHP.Ratio.combined
#print axioms CubicHP.Ratio.Grid.Outlet.shell_wire
#print axioms CubicHP.Ratio.Grid.Layout.place_parity
#print axioms CubicHP.Ratio.Grid.Layout.long_wire
#print axioms CubicHP.Ratio.bounded_turns
#check CubicHP.Ratio.exact_fixed
#print axioms CubicHP.Ratio.exact_fixed
#print axioms CubicHP.Ratio.exact_fallback
#check CubicHP.Ratio.large_suffices
#print axioms CubicHP.Ratio.large_suffices
#print axioms CubicHP.Ratio.Bands.endpoints
#print axioms CubicHP.Ratio.Bands.balance
#print axioms CubicHP.Ratio.Bands.prices
#check CubicHP.Ratio.layouts_suffice
#print axioms CubicHP.Ratio.layouts_suffice
#check CubicHP.Ratio.constructions_suffice
#print axioms CubicHP.Ratio.constructions_suffice
#print axioms CubicHP.Ratio.Mixed.Plans.discrepancy
#check CubicHP.Ratio.remaining_suffices
#print axioms CubicHP.Ratio.remaining_suffices
#print axioms CubicHP.Ratio.Double.final_offer
#check CubicHP.Ratio.certificate_suffices
#print axioms CubicHP.Ratio.certificate_suffices
#print axioms CubicHP.Ratio.LocalPlan.scans
#print axioms CubicHP.Ratio.LocalPlan.Failure.mark_limit
#check CubicHP.Ratio.chains_suffice
#print axioms CubicHP.Ratio.chains_suffice
#print axioms CubicHP.Ratio.LocalPlan.Chain.rules
#check CubicHP.Ratio.LocalPlan.no_failure
#print axioms CubicHP.Ratio.LocalPlan.no_failure
#check CubicHP.Ratio.physical_suffices
#print axioms CubicHP.Ratio.physical_suffices
#check CubicHP.Ratio.LocalPlan.earned
#print axioms CubicHP.Ratio.LocalPlan.earned
#print axioms CubicHP.Ratio.Arm.Shift.same
#print axioms CubicHP.Ratio.Arm.Shift.opposite
#check CubicHP.Ratio.walks_suffice
#print axioms CubicHP.Ratio.walks_suffice
#print axioms CubicHP.Ratio.Weave.ordinary_leg
#print axioms CubicHP.Ratio.Weave.Wins.direct
#check CubicHP.Ratio.Weave.Belt.Paid.guarantee
#print axioms CubicHP.Ratio.Weave.Belt.Paid.guarantee
#check CubicHP.Ratio.drawings_suffice
#print axioms CubicHP.Ratio.drawings_suffice
#check CubicHP.Ratio.Cost.Plots.program
#print axioms CubicHP.Ratio.Cost.Num.ordinary
#check CubicHP.Ratio.inputs_suffice
#print axioms CubicHP.Ratio.inputs_suffice
#check CubicHP.Ratio.LocalPlan.Timing.Good.budget
#print axioms CubicHP.Ratio.LocalPlan.Timing.Good.request
#print axioms CubicHP.Ratio.LocalPlan.assemble_paid
#check CubicHP.Ratio.branches_suffice
#print axioms CubicHP.Ratio.branches_suffice
#check CubicHP.Ratio.templates_suffice
#print axioms CubicHP.Ratio.templates_suffice
#check CubicHP.Ratio.mixed_timing
#print axioms CubicHP.Ratio.mixed_timing
#check CubicHP.Ratio.geometry_suffices
#print axioms CubicHP.Ratio.geometry_suffices
#check CubicHP.Ratio.families_suffice
#print axioms CubicHP.Ratio.families_suffice
#print axioms CubicHP.Ratio.Single.Accept.alternative
#print axioms CubicHP.Ratio.Single.Raised.paid
#print axioms CubicHP.Ratio.Single.Raised.corner
#print axioms CubicHP.Ratio.Single.Raised.thirdLast
#print axioms CubicHP.Ratio.Cost.Num.finish
#check CubicHP.Ratio.Single.plain_solved
#print axioms CubicHP.Ratio.Single.plain_solved
#check CubicHP.Ratio.Single.coupled_solved
#print axioms CubicHP.Ratio.Single.coupled_solved
#check CubicHP.Ratio.five_suffice
#print axioms CubicHP.Ratio.five_suffice
#check CubicHP.Ratio.Single.tip_solved
#print axioms CubicHP.Ratio.Single.tip_solved
#check CubicHP.Ratio.four_suffice
#print axioms CubicHP.Ratio.four_suffice
#check CubicHP.Ratio.Elastic.verified
#print axioms CubicHP.Ratio.Elastic.verified
#check CubicHP.Ratio.Single.boost_solved
#print axioms CubicHP.Ratio.Single.boost_solved
#check CubicHP.Ratio.Single.unit_solved
#print axioms CubicHP.Ratio.Single.unit_solved
#check CubicHP.Ratio.two_suffice
#print axioms CubicHP.Ratio.two_suffice
#check CubicHP.Ratio.Single.eight_solved
#print axioms CubicHP.Ratio.Single.eight_solved
#check CubicHP.Ratio.one_suffices
#print axioms CubicHP.Ratio.one_suffices
#check CubicHP.Ratio.Single.extra_solved
#print axioms CubicHP.Ratio.Single.extra_solved
#check CubicHP.Ratio.singles_solved
#print axioms CubicHP.Ratio.singles_solved
#check CubicHP.Ratio.doubles_and_circular
#print axioms CubicHP.Ratio.doubles_and_circular
#check CubicHP.Ratio.Double.Interior.solved
#print axioms CubicHP.Ratio.Double.Interior.solved
#check CubicHP.Ratio.strip_and_circular
#print axioms CubicHP.Ratio.strip_and_circular
#check CubicHP.Ratio.turns_and_circular
#print axioms CubicHP.Ratio.turns_and_circular
#check CubicHP.Ratio.doubles_solved
#print axioms CubicHP.Ratio.doubles_solved
#check CubicHP.Ratio.mixed_solved
#print axioms CubicHP.Ratio.mixed_solved
#check CubicHP.Ratio.circular_suffices
#print axioms CubicHP.Ratio.circular_suffices
#check CubicHP.Ratio.cuts_suffice
#print axioms CubicHP.Ratio.cuts_suffice
#check CubicHP.Ratio.Frontier.advance
#print axioms CubicHP.Ratio.Frontier.advance
#check CubicHP.Ratio.Frontier.Move.adjust
#print axioms CubicHP.Ratio.Frontier.Move.adjust
#check CubicHP.Ratio.Frontier.Closed.bound
#print axioms CubicHP.Ratio.Frontier.Closed.bound
#check CubicHP.Ratio.Frontier.Packed.finish
#print axioms CubicHP.Ratio.Frontier.Packed.finish
#print axioms CubicHP.Ratio.Frontier.Packed.Data.bound20
#print axioms CubicHP.Ratio.Frontier.Packed.Data.bound21
#check CubicHP.Ratio.Frontier.six
#print axioms CubicHP.Ratio.Frontier.six
#check CubicHP.Ratio.Frontier.retained_bound
#print axioms CubicHP.Ratio.Frontier.retained_bound
#check CubicHP.Ratio.Frontier.graph
#print axioms CubicHP.Ratio.Frontier.graph
#check CubicHP.Ratio.segments_suffice
#print axioms CubicHP.Ratio.segments_suffice
#check CubicHP.Ratio.Frontier.Run.readings
#print axioms CubicHP.Ratio.Frontier.Run.readings
#check CubicHP.Ratio.Frontier.Run.price_graph
#print axioms CubicHP.Ratio.Frontier.Run.price_graph
#check CubicHP.Ratio.runs_suffice
#print axioms CubicHP.Ratio.runs_suffice
#check CubicHP.Ratio.Frontier.Interval.expansion
#print axioms CubicHP.Ratio.Frontier.Interval.expansion
#check CubicHP.Ratio.Frontier.Interval.Supplies.graph
#print axioms CubicHP.Ratio.Frontier.Interval.Supplies.graph
#check CubicHP.Ratio.intervals_suffice
#print axioms CubicHP.Ratio.intervals_suffice
#check CubicHP.Ratio.Frontier.Interval.Opt.exact_price
#print axioms CubicHP.Ratio.Frontier.Interval.Opt.exact_price
#check CubicHP.Ratio.Frontier.Interval.Opt.follows
#print axioms CubicHP.Ratio.Frontier.Interval.Opt.follows
#check CubicHP.Ratio.Frontier.Interval.Opt.optimize_time
#print axioms CubicHP.Ratio.Frontier.Interval.Opt.optimize_time
#check CubicHP.Ratio.plans_suffice
#print axioms CubicHP.Ratio.plans_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.selected
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.selected
#check CubicHP.Ratio.Frontier.Interval.Edit.correct
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.correct
#check CubicHP.Ratio.Frontier.Interval.Edit.earns
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.earns
#check CubicHP.Ratio.edits_suffice
#print axioms CubicHP.Ratio.edits_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.projected
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.projected
#check CubicHP.Ratio.Frontier.Interval.Edit.clock_at
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.clock_at
#check CubicHP.Ratio.Slide.Scene.OK.turn_space
#print axioms CubicHP.Ratio.Slide.Scene.OK.turn_space
#check CubicHP.Ratio.Slide.Scene.OK.odd_gaps
#print axioms CubicHP.Ratio.Slide.Scene.OK.odd_gaps
#check CubicHP.Ratio.Slide.Scene.OK.score
#print axioms CubicHP.Ratio.Slide.Scene.OK.score
#check CubicHP.Ratio.Frontier.Interval.Edit.chosen_ok
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.chosen_ok
#check CubicHP.Ratio.chosen_suffices
#print axioms CubicHP.Ratio.chosen_suffices
#check CubicHP.Ratio.Slide.Scene.Fits.drawn
#print axioms CubicHP.Ratio.Slide.Scene.Fits.drawn
#check CubicHP.Ratio.tracks_suffice
#print axioms CubicHP.Ratio.tracks_suffice
#check CubicHP.Ratio.Slide.Scene.required_eq
#print axioms CubicHP.Ratio.Slide.Scene.required_eq
#check CubicHP.Ratio.Slide.Scene.fits_install
#print axioms CubicHP.Ratio.Slide.Scene.fits_install
#check CubicHP.Ratio.canonical_suffices
#print axioms CubicHP.Ratio.canonical_suffices
#check CubicHP.Ratio.Frontier.Interval.Edit.anchor
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.anchor
#check CubicHP.Ratio.Slide.Board.OK.direct
#print axioms CubicHP.Ratio.Slide.Board.OK.direct
#check CubicHP.Ratio.Slide.Board.OK.assemble
#print axioms CubicHP.Ratio.Slide.Board.OK.assemble
#check CubicHP.Ratio.blocks_suffice
#print axioms CubicHP.Ratio.blocks_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.CalendarTime.program
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.CalendarTime.program
#check CubicHP.Ratio.routes_suffice
#print axioms CubicHP.Ratio.routes_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.calendar_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.calendar_time
#check CubicHP.Ratio.Frontier.Interval.Edit.material_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.material_time
#check CubicHP.Ratio.Frontier.Interval.Edit.calendars
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.calendars
#check CubicHP.Ratio.local_routes_suffice
#print axioms CubicHP.Ratio.local_routes_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.useCut.successor
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.useCut.successor
#check CubicHP.Ratio.Frontier.Interval.Edit.batch_valid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.batch_valid
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.fragment
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.fragment
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.pattern
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.pattern
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.time
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.hydro
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.hydro
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.charge
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.charge
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.known
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Live.known
#check CubicHP.Ratio.fragments_suffice
#print axioms CubicHP.Ratio.fragments_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.fixed_match
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.fixed_match
#check CubicHP.Ratio.Frontier.Interval.Edit.outgoing_H
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.outgoing_H
#check CubicHP.Ratio.Frontier.Interval.Edit.outgoing_long
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.outgoing_long
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.plain_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.plain_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.plain_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.plain_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.test_code
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.test_code
#check CubicHP.Ratio.Frontier.Interval.Edit.ForRoutes.casesOn
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.ForRoutes.casesOn
#check CubicHP.Ratio.other_routes_suffice
#print axioms CubicHP.Ratio.other_routes_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.direct_recipe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.direct_recipe
#check CubicHP.Ratio.Frontier.Interval.Edit.Action.OK.paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Action.OK.paid
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.primary
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.primary
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.final_clock
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.final_clock
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.clipped_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.clipped_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.test_main
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.test_main
#check CubicHP.Ratio.Frontier.Interval.Edit.clipped_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.clipped_routes
#check CubicHP.Ratio.core_routes_suffice
#print axioms CubicHP.Ratio.core_routes_suffice
#check CubicHP.Ratio.Slide.Board.OK.incoming
#print axioms CubicHP.Ratio.Slide.Board.OK.incoming
#check CubicHP.Ratio.Slide.Board.OK.reverse_slab
#print axioms CubicHP.Ratio.Slide.Board.OK.reverse_slab
#check CubicHP.Ratio.Cost.BoardTime.reversePlain
#print axioms CubicHP.Ratio.Cost.BoardTime.reversePlain
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.lead_atoms
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.lead_atoms
#check CubicHP.Ratio.Frontier.Interval.Edit.incoming_H
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.incoming_H
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.lead
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.lead
#check CubicHP.Ratio.Frontier.Interval.Edit.lead_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.lead_routes
#check CubicHP.Ratio.multi_routes_suffice
#print axioms CubicHP.Ratio.multi_routes_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.compact_catalogue
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.compact_catalogue
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.compact
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.compact
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.uncut
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.uncut
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.gross
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.gross
#check CubicHP.Ratio.Frontier.Interval.Edit.test_long
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.test_long
#check CubicHP.Ratio.Frontier.Interval.Edit.families
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.families
#check CubicHP.Ratio.route_families_suffice
#print axioms CubicHP.Ratio.route_families_suffice
#check CubicHP.Ratio.Slide.Board.Detour.run
#print axioms CubicHP.Ratio.Slide.Board.Detour.run
#check CubicHP.Ratio.Slide.Board.Detour.wins
#print axioms CubicHP.Ratio.Slide.Board.Detour.wins
#check CubicHP.Ratio.Slide.Board.Pad.paid
#print axioms CubicHP.Ratio.Slide.Board.Pad.paid
#check CubicHP.Ratio.Cost.BoardTime.pad
#print axioms CubicHP.Ratio.Cost.BoardTime.pad
#check CubicHP.Ratio.Frontier.Interval.Edge.bulk
#print axioms CubicHP.Ratio.Frontier.Interval.Edge.bulk
#check CubicHP.Ratio.Frontier.Interval.Edit.bulk_probe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bulk_probe
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.front_atoms
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.front_atoms
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.reset_clock
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.reset_clock
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.front_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.front_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.base_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.base_time
#check CubicHP.Ratio.Frontier.Interval.Edit.front_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.front_routes
#check CubicHP.Ratio.after_front_suffice
#print axioms CubicHP.Ratio.after_front_suffice
#check CubicHP.Ratio.Slide.Board.Under.run
#print axioms CubicHP.Ratio.Slide.Board.Under.run
#check CubicHP.Ratio.Slide.Board.Under.wins
#print axioms CubicHP.Ratio.Slide.Board.Under.wins
#check CubicHP.Ratio.Slide.Board.Draw.splice
#print axioms CubicHP.Ratio.Slide.Board.Draw.splice
#check CubicHP.Ratio.Slide.Board.Below.paid
#print axioms CubicHP.Ratio.Slide.Board.Below.paid
#check CubicHP.Ratio.Cost.BoardTime.subway
#print axioms CubicHP.Ratio.Cost.BoardTime.subway
#check CubicHP.Ratio.Frontier.Interval.Edge.inner
#print axioms CubicHP.Ratio.Frontier.Interval.Edge.inner
#check CubicHP.Ratio.Frontier.Interval.Edit.inner_delay
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.inner_delay
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.rear_atoms
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Known.rear_atoms
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.rear_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.rear_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.rear_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.rear_routes
#check CubicHP.Ratio.after_pads_suffice
#print axioms CubicHP.Ratio.after_pads_suffice
#check CubicHP.Ratio.Slide.Board.Detour.left_zone
#print axioms CubicHP.Ratio.Slide.Board.Detour.left_zone
#check CubicHP.Ratio.Slide.Board.LeftTurn.paid
#print axioms CubicHP.Ratio.Slide.Board.LeftTurn.paid
#check CubicHP.Ratio.Frontier.Interval.Edge.second
#print axioms CubicHP.Ratio.Frontier.Interval.Edge.second
#check CubicHP.Ratio.Frontier.Interval.Edit.second_probe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.second_probe
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_facts
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_facts
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.short_delay
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.short_delay
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.delay_paid
#check CubicHP.Ratio.Cost.BoardTime.delay
#print axioms CubicHP.Ratio.Cost.BoardTime.delay
#check CubicHP.Ratio.Frontier.Interval.Edit.delay_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.delay_routes
#check CubicHP.Ratio.after_delay_suffice
#print axioms CubicHP.Ratio.after_delay_suffice
#check CubicHP.Ratio.Slide.Board.Crossing.run
#print axioms CubicHP.Ratio.Slide.Board.Crossing.run
#check CubicHP.Ratio.Slide.Board.Crossing.wins
#print axioms CubicHP.Ratio.Slide.Board.Crossing.wins
#check CubicHP.Ratio.Slide.Board.Joined.paid
#print axioms CubicHP.Ratio.Slide.Board.Joined.paid
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.pins
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.pins
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.reset
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Skip.reset
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_facts
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_facts
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.join_paid
#check CubicHP.Ratio.Cost.BoardTime.joinWalk
#print axioms CubicHP.Ratio.Cost.BoardTime.joinWalk
#check CubicHP.Ratio.Frontier.Interval.Edit.join_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.join_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.delay_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.delay_routes
#check CubicHP.Ratio.after_pads_suffice
#print axioms CubicHP.Ratio.after_pads_suffice
#check CubicHP.Ratio.fixed_tiles_suffice
#print axioms CubicHP.Ratio.fixed_tiles_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.counts
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.counts
#check CubicHP.Ratio.Frontier.Interval.Edit.catalogue_shape
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.catalogue_shape
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.tile
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.tile
#check CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.dispatch
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.dispatch
#check CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.all
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.TileRoutes.all
#check CubicHP.Ratio.tile_cases_suffice
#print axioms CubicHP.Ratio.tile_cases_suffice
#check CubicHP.Ratio.Slide.Board.box_run
#print axioms CubicHP.Ratio.Slide.Board.box_run
#check CubicHP.Ratio.Slide.Board.box_wins
#print axioms CubicHP.Ratio.Slide.Board.box_wins
#check CubicHP.Ratio.Slide.Board.box_draw
#print axioms CubicHP.Ratio.Slide.Board.box_draw
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.original_H
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.original_H
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.pin_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.pin_time
#check CubicHP.Ratio.Frontier.Interval.Edit.immediate_H
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.immediate_H
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.box_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Core.box_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.elapsed_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.elapsed_time
#check CubicHP.Ratio.Cost.Num.boxPath
#print axioms CubicHP.Ratio.Cost.Num.boxPath
#check CubicHP.Ratio.Frontier.Interval.Edit.box_route
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.box_route
#check CubicHP.Ratio.after_box_suffice
#print axioms CubicHP.Ratio.after_box_suffice
#check CubicHP.Ratio.Slide.Board.Arc.chain
#print axioms CubicHP.Ratio.Slide.Board.Arc.chain
#check CubicHP.Ratio.Slide.Board.arch_arc
#print axioms CubicHP.Ratio.Slide.Board.arch_arc
#check CubicHP.Ratio.Slide.Board.zig_arc
#print axioms CubicHP.Ratio.Slide.Board.zig_arc
#check CubicHP.Ratio.Slide.Board.Turn.paid
#print axioms CubicHP.Ratio.Slide.Board.Turn.paid
#check CubicHP.Ratio.Slide.Board.Exchange.wins
#print axioms CubicHP.Ratio.Slide.Board.Exchange.wins
#check CubicHP.Ratio.Cost.Num.exchange
#print axioms CubicHP.Ratio.Cost.Num.exchange
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.reset_two
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.reset_two
#check CubicHP.Ratio.Frontier.Interval.Edit.two_probe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.two_probe
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.exchange_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.exchange_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.exchange_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.exchange_routes
#check CubicHP.Ratio.after_exchange_suffice
#print axioms CubicHP.Ratio.after_exchange_suffice
#check CubicHP.Ratio.Slide.Board.Adjacent.wins
#print axioms CubicHP.Ratio.Slide.Board.Adjacent.wins
#check CubicHP.Ratio.Frontier.Interval.Edit.pair_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.pair_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.pair_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.pair_paid
#check CubicHP.Ratio.Cost.Num.adjacent
#print axioms CubicHP.Ratio.Cost.Num.adjacent
#check CubicHP.Ratio.Frontier.Interval.Edit.letterAt_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.letterAt_time
#check CubicHP.Ratio.Frontier.Interval.Edit.hitAt_time
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.hitAt_time
#check CubicHP.Ratio.Frontier.Interval.Edit.pair_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.pair_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.padded_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.padded_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.remaining_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.remaining_count
#check CubicHP.Ratio.after_pairs_suffice
#print axioms CubicHP.Ratio.after_pairs_suffice
#check CubicHP.Ratio.Weave.Witnesses.optional
#print axioms CubicHP.Ratio.Weave.Witnesses.optional
#check CubicHP.Ratio.Slide.Board.Arc.via
#print axioms CubicHP.Ratio.Slide.Board.Arc.via
#check CubicHP.Ratio.Slide.Board.Returning.arc
#print axioms CubicHP.Ratio.Slide.Board.Returning.arc
#check CubicHP.Ratio.Slide.Board.Returning.wins
#print axioms CubicHP.Ratio.Slide.Board.Returning.wins
#check CubicHP.Ratio.Slide.Board.Returning.draw
#print axioms CubicHP.Ratio.Slide.Board.Returning.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.prior_H
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.prior_H
#check CubicHP.Ratio.Frontier.Interval.Edit.return_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.return_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.return_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.return_paid
#check CubicHP.Ratio.Cost.Num.returning
#print axioms CubicHP.Ratio.Cost.Num.returning
#check CubicHP.Ratio.Frontier.Interval.Edit.return_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.return_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.return_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.return_count
#check CubicHP.Ratio.after_returns_suffice
#print axioms CubicHP.Ratio.after_returns_suffice
#check CubicHP.Ratio.Slide.Board.Notch.arc
#print axioms CubicHP.Ratio.Slide.Board.Notch.arc
#check CubicHP.Ratio.Slide.Board.Notch.wins
#print axioms CubicHP.Ratio.Slide.Board.Notch.wins
#check CubicHP.Ratio.Slide.Board.Notch.draw
#print axioms CubicHP.Ratio.Slide.Board.Notch.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.notch_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.notch_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.notch_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.notch_paid
#check CubicHP.Ratio.Cost.Num.notch
#print axioms CubicHP.Ratio.Cost.Num.notch
#check CubicHP.Ratio.Frontier.Interval.Edit.notch_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.notch_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.notch_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.notch_count
#check CubicHP.Ratio.after_notch_suffice
#print axioms CubicHP.Ratio.after_notch_suffice
#check CubicHP.Ratio.Slide.Board.Direct.arc
#print axioms CubicHP.Ratio.Slide.Board.Direct.arc
#check CubicHP.Ratio.Slide.Board.Direct.wins
#print axioms CubicHP.Ratio.Slide.Board.Direct.wins
#check CubicHP.Ratio.Slide.Board.Direct.draw
#print axioms CubicHP.Ratio.Slide.Board.Direct.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.direct_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.direct_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.two_probe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.two_probe
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_three
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_three
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_four
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_four
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.direct_paid
#check CubicHP.Ratio.Cost.Num.directPath
#print axioms CubicHP.Ratio.Cost.Num.directPath
#check CubicHP.Ratio.Frontier.Interval.Edit.direct_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.direct_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.direct_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.direct_count
#check CubicHP.Ratio.after_direct_suffice
#print axioms CubicHP.Ratio.after_direct_suffice
#check CubicHP.Ratio.Slide.Board.hook_exit_arc
#print axioms CubicHP.Ratio.Slide.Board.hook_exit_arc
#check CubicHP.Ratio.Slide.Board.Hooked.arc
#print axioms CubicHP.Ratio.Slide.Board.Hooked.arc
#check CubicHP.Ratio.Slide.Board.Hooked.wins
#print axioms CubicHP.Ratio.Slide.Board.Hooked.wins
#check CubicHP.Ratio.Frontier.Interval.Edit.hook_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.hook_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.hook_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.hook_paid
#check CubicHP.Ratio.Cost.Num.hookPath
#print axioms CubicHP.Ratio.Cost.Num.hookPath
#check CubicHP.Ratio.Frontier.Interval.Edit.hook_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.hook_routes
#check CubicHP.Ratio.Slide.Board.Higher.arc
#print axioms CubicHP.Ratio.Slide.Board.Higher.arc
#check CubicHP.Ratio.Slide.Board.Higher.wins
#print axioms CubicHP.Ratio.Slide.Board.Higher.wins
#check CubicHP.Ratio.Frontier.Interval.Edit.higher_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.higher_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.higher_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.higher_paid
#check CubicHP.Ratio.Cost.Num.higher
#print axioms CubicHP.Ratio.Cost.Num.higher
#check CubicHP.Ratio.Frontier.Interval.Edit.higher_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.higher_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.hook_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.hook_count
#check CubicHP.Ratio.after_hooks_suffice
#print axioms CubicHP.Ratio.after_hooks_suffice
#check CubicHP.Ratio.Slide.Board.span_arc
#print axioms CubicHP.Ratio.Slide.Board.span_arc
#check CubicHP.Ratio.Slide.Board.ShortBridge.arc
#print axioms CubicHP.Ratio.Slide.Board.ShortBridge.arc
#check CubicHP.Ratio.Slide.Board.ShortBridge.wins
#print axioms CubicHP.Ratio.Slide.Board.ShortBridge.wins
#check CubicHP.Ratio.Slide.Board.ShortBridge.draw
#print axioms CubicHP.Ratio.Slide.Board.ShortBridge.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.bridge_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bridge_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bridge_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bridge_paid
#check CubicHP.Ratio.Cost.Num.bridgePath
#print axioms CubicHP.Ratio.Cost.Num.bridgePath
#check CubicHP.Ratio.Frontier.Interval.Edit.bridge_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bridge_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.bridge_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bridge_count
#check CubicHP.Ratio.after_bridge_suffice
#print axioms CubicHP.Ratio.after_bridge_suffice
#check CubicHP.Ratio.Slide.Ribbon.good
#print axioms CubicHP.Ratio.Slide.Ribbon.good
#check CubicHP.Ratio.Slide.Ribbon.arc_run
#print axioms CubicHP.Ratio.Slide.Ribbon.arc_run
#check CubicHP.Ratio.Slide.Ribbon.wins
#print axioms CubicHP.Ratio.Slide.Ribbon.wins
#check CubicHP.Ratio.Slide.Ribbon.verified
#print axioms CubicHP.Ratio.Slide.Ribbon.verified
#check CubicHP.Ratio.Slide.Ribbon.timed_cons
#print axioms CubicHP.Ratio.Slide.Ribbon.timed_cons
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.rich_clock
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.rich_clock
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.split_clock
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.split_clock
#check CubicHP.Ratio.Slide.Ribbon.check92
#print axioms CubicHP.Ratio.Slide.Ribbon.check92
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid92
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid92
#check CubicHP.Ratio.Slide.Ribbon.time92
#print axioms CubicHP.Ratio.Slide.Ribbon.time92
#check CubicHP.Ratio.Slide.Ribbon.check94
#print axioms CubicHP.Ratio.Slide.Ribbon.check94
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid94
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid94
#check CubicHP.Ratio.Slide.Ribbon.time94
#print axioms CubicHP.Ratio.Slide.Ribbon.time94
#check CubicHP.Ratio.Slide.Ribbon.check95
#print axioms CubicHP.Ratio.Slide.Ribbon.check95
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid95
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid95
#check CubicHP.Ratio.Slide.Ribbon.time95
#print axioms CubicHP.Ratio.Slide.Ribbon.time95
#check CubicHP.Ratio.Slide.Ribbon.check96
#print axioms CubicHP.Ratio.Slide.Ribbon.check96
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid96
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid96
#check CubicHP.Ratio.Slide.Ribbon.time96
#print axioms CubicHP.Ratio.Slide.Ribbon.time96
#check CubicHP.Ratio.Slide.Ribbon.check97
#print axioms CubicHP.Ratio.Slide.Ribbon.check97
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid97
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid97
#check CubicHP.Ratio.Slide.Ribbon.time97
#print axioms CubicHP.Ratio.Slide.Ribbon.time97
#check CubicHP.Ratio.Slide.Ribbon.check152
#print axioms CubicHP.Ratio.Slide.Ribbon.check152
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid152
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid152
#check CubicHP.Ratio.Slide.Ribbon.time152
#print axioms CubicHP.Ratio.Slide.Ribbon.time152
#check CubicHP.Ratio.Slide.Ribbon.check154
#print axioms CubicHP.Ratio.Slide.Ribbon.check154
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid154
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.paid154
#check CubicHP.Ratio.Slide.Ribbon.time154
#print axioms CubicHP.Ratio.Slide.Ribbon.time154
#check CubicHP.Ratio.Frontier.Interval.Edit.ribbon_pairs
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.ribbon_pairs
#check CubicHP.Ratio.Frontier.Interval.Edit.ribbon_triples
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.ribbon_triples
#check CubicHP.Ratio.Frontier.Interval.Edit.ribbon_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.ribbon_count
#check CubicHP.Ratio.after_ribbon_suffice
#print axioms CubicHP.Ratio.after_ribbon_suffice
#check CubicHP.Ratio.Slide.Board.Stem.complete
#print axioms CubicHP.Ratio.Slide.Board.Stem.complete
#check CubicHP.Ratio.Slide.Board.Stem.paid
#print axioms CubicHP.Ratio.Slide.Board.Stem.paid
#check CubicHP.Ratio.Slide.Board.Stem.draw
#print axioms CubicHP.Ratio.Slide.Board.Stem.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.ladder_two
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.ladder_two
#check CubicHP.Ratio.Single.OneBend.paid
#print axioms CubicHP.Ratio.Single.OneBend.paid
#check CubicHP.Ratio.Frontier.Interval.Edit.bend_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bend_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bend_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.bend_paid
#check CubicHP.Ratio.Cost.Num.singleBend
#print axioms CubicHP.Ratio.Cost.Num.singleBend
#check CubicHP.Ratio.Frontier.Interval.Edit.bend_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bend_routes
#check CubicHP.Ratio.Single.TwoBend.paid
#print axioms CubicHP.Ratio.Single.TwoBend.paid
#check CubicHP.Ratio.Frontier.Interval.Edit.double_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.double_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.double_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.double_paid
#check CubicHP.Ratio.Cost.Num.doubleBend
#print axioms CubicHP.Ratio.Cost.Num.doubleBend
#check CubicHP.Ratio.Frontier.Interval.Edit.double_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.double_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.bend_count
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.bend_count
#check CubicHP.Ratio.after_bends_suffice
#print axioms CubicHP.Ratio.after_bends_suffice
#check CubicHP.Ratio.Elastic.narrow0_ok
#print axioms CubicHP.Ratio.Elastic.narrow0_ok
#check CubicHP.Ratio.Elastic.narrow1_ok
#print axioms CubicHP.Ratio.Elastic.narrow1_ok
#check CubicHP.Ratio.Elastic.narrow2_ok
#print axioms CubicHP.Ratio.Elastic.narrow2_ok
#check CubicHP.Ratio.Elastic.narrow3_ok
#print axioms CubicHP.Ratio.Elastic.narrow3_ok
#check CubicHP.Ratio.Elastic.narrow4_ok
#print axioms CubicHP.Ratio.Elastic.narrow4_ok
#check CubicHP.Ratio.Elastic.narrow5_ok
#print axioms CubicHP.Ratio.Elastic.narrow5_ok
#check CubicHP.Ratio.Elastic.narrow6_ok
#print axioms CubicHP.Ratio.Elastic.narrow6_ok
#check CubicHP.Ratio.Elastic.narrow7_ok
#print axioms CubicHP.Ratio.Elastic.narrow7_ok
#check CubicHP.Ratio.Elastic.narrow8_ok
#print axioms CubicHP.Ratio.Elastic.narrow8_ok
#check CubicHP.Ratio.Elastic.Narrow.paid
#print axioms CubicHP.Ratio.Elastic.Narrow.paid
#check CubicHP.Ratio.Frontier.Interval.Edit.third_probe
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.third_probe
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.third_hit
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Compact.third_hit
#check CubicHP.Ratio.Frontier.Interval.Edit.narrow_masks
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.narrow_masks
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.narrow_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.narrow_paid
#check CubicHP.Ratio.Cost.Num.narrow
#print axioms CubicHP.Ratio.Cost.Num.narrow
#check CubicHP.Ratio.Frontier.Interval.Edit.narrow_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.narrow_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.no_pairs_left
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.no_pairs_left
#check CubicHP.Ratio.Frontier.Interval.Edit.last_pairs
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.last_pairs
#check CubicHP.Ratio.triples_suffice
#print axioms CubicHP.Ratio.triples_suffice
#check CubicHP.Ratio.Slide.Ribbon.Request.draw
#print axioms CubicHP.Ratio.Slide.Ribbon.Request.draw
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.request
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.request
#check CubicHP.Ratio.Slide.Ribbon.paidTwice
#print axioms CubicHP.Ratio.Slide.Ribbon.paidTwice
#check CubicHP.Ratio.Slide.Ribbon.timeTwice
#print axioms CubicHP.Ratio.Slide.Ribbon.timeTwice
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.twice_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.twice_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.twice_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.twice_routes
#check CubicHP.Ratio.Slide.Ribbon.paidShort
#print axioms CubicHP.Ratio.Slide.Ribbon.paidShort
#check CubicHP.Ratio.Slide.Ribbon.timeShort
#print axioms CubicHP.Ratio.Slide.Ribbon.timeShort
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.short_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.short_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.short_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.short_routes
#check CubicHP.Ratio.Slide.Ribbon.paidAcross
#print axioms CubicHP.Ratio.Slide.Ribbon.paidAcross
#check CubicHP.Ratio.Slide.Ribbon.timeAcross
#print axioms CubicHP.Ratio.Slide.Ribbon.timeAcross
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.across_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.across_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.across_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.across_routes
#check CubicHP.Ratio.Slide.Ribbon.paidRich
#print axioms CubicHP.Ratio.Slide.Ribbon.paidRich
#check CubicHP.Ratio.Slide.Ribbon.timeRich
#print axioms CubicHP.Ratio.Slide.Ribbon.timeRich
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.rich_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.rich_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.rich_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.rich_routes
#check CubicHP.Ratio.Slide.Ribbon.paidTrio
#print axioms CubicHP.Ratio.Slide.Ribbon.paidTrio
#check CubicHP.Ratio.Slide.Ribbon.timeTrio
#print axioms CubicHP.Ratio.Slide.Ribbon.timeTrio
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.trio_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.trio_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.trio_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.trio_routes
#check CubicHP.Ratio.Slide.Ribbon.paidSpaced
#print axioms CubicHP.Ratio.Slide.Ribbon.paidSpaced
#check CubicHP.Ratio.Slide.Ribbon.timeSpaced
#print axioms CubicHP.Ratio.Slide.Ribbon.timeSpaced
#check CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.spaced_paid
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.Job.Tile.spaced_paid
#check CubicHP.Ratio.Frontier.Interval.Edit.spaced_routes
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.spaced_routes
#check CubicHP.Ratio.Frontier.Interval.Edit.final_triples
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.final_triples
#check CubicHP.Ratio.cubic_199_500
#print axioms CubicHP.Ratio.cubic_199_500
#check CubicHP.Ratio.against_optimum
#print axioms CubicHP.Ratio.against_optimum
#check CubicHP.Ratio.exact_fixed
#print axioms CubicHP.Ratio.exact_fixed
#check CubicHP.Ratio.certified_score
#print axioms CubicHP.Ratio.certified_score
#check CubicHP.Ratio.Frontier.Interval.Opt.optimize_time
#print axioms CubicHP.Ratio.Frontier.Interval.Opt.optimize_time
#check CubicHP.Ratio.physical_suffices
#print axioms CubicHP.Ratio.physical_suffices
#check CubicHP.Ratio.doubles_and_circular
#print axioms CubicHP.Ratio.doubles_and_circular
#check CubicHP.Ratio.Frontier.Packed.checked
#print axioms CubicHP.Ratio.Frontier.Packed.checked
#check CubicHP.Ratio.triples_suffice
#print axioms CubicHP.Ratio.triples_suffice
#check CubicHP.Ratio.Frontier.Interval.Edit.final_triples
#print axioms CubicHP.Ratio.Frontier.Interval.Edit.final_triples
#check CubicHP.Ratio.cubic_199_500_optimum
#print axioms CubicHP.Ratio.cubic_199_500_optimum

open CubicHP CubicHP.Ratio NPComplete.CookLevin

-- Recheck the quantifiers against arbitrary competitors, spelling
-- out the time condition and the two possible minority parities.
example (K : ℕ) :
    ∃ f : (w : Word) → Fold w,
      Nonempty (TM0ComputableInPolyTime letters id (fun w => output (f w))) ∧
      ∀ w, ((color w 0).card ≤ K ∨ (color w 1).card ≤ K) →
        ∀ g : Fold w, g.score ≤ (f w).score := by
  obtain ⟨f,t,h⟩ := exact_fixed K
  refine ⟨f,t,?_⟩
  intro w minorityBound g
  rw [h w (by unfold minority; omega)]
  exact g.le_optimum

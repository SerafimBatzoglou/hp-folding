import TriAPX
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit the axiom closure of every local and imported CubicHP declaration, including generated
    and private helpers. Count explicit theorems separately in the handoff. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut other : Nat := 0
  let mut otherMods := NameSet.empty
  let mut modules := NameSet.empty
  let mut used := NameSet.empty
  for (name, _) in env.constants do
    let some ix := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[ix.toNat]!
    if (`TriAPX).isPrefixOf modName || (`CubicHP).isPrefixOf modName then
      if (`TriAPX).isPrefixOf modName then
        modules := modules.insert modName
        total := total + 1
      else
        otherMods := otherMods.insert modName
        other := other + 1
      for ax in ← Lean.collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError m!"Unapproved dependency {ax} in {modName}, declaration {name}"
        used := used.insert ax
  if other == 0 then throwError "CubicHP imports missing"
  logInfo m!"Checked {other} imported declarations from {otherMods.toList.length} CubicHP modules."
  if total == 0 then throwError "TriAPX modules missing"
  -- A missing root import would otherwise silently omit that file.
  for entry in ← (System.FilePath.mk "TriAPX").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Missing module stem"
      let modName := Name.str `TriAPX stem
      unless modules.contains modName do
        throwError m!"No audited declarations from {entry.path}. Check the root import."
  logInfo m!"Checked {total} declarations in {modules.toList}. Axioms {used.toList}."

#print axioms TriAPX.link_counts
#print axioms TriAPX.Joined.tight
#print axioms TriAPX.External.budget
#print axioms TriAPX.Joined.rigid_counts
#print axioms TriAPX.Fold.score_blocks
#print axioms TriAPX.optimum_blocks
#print axioms TriAPX.Approx.budget
#check TriAPX.Fold.score_blocks
#print axioms TriAPX.External.select
#print axioms TriAPX.Fold.loss_eq_deficit
#print axioms TriAPX.Fold.retain
#check TriAPX.Fold.retain
#print axioms TriAPX.Sharp.strict
#print axioms TriAPX.Fold.diamond
#print axioms TriAPX.Sharp.hull
#print axioms TriAPX.Sharp.rows
#check TriAPX.Sharp.rows
#print axioms TriAPX.Colours.separate
#print axioms TriAPX.Fold.paired
#print axioms TriAPX.Fold.extract
#check TriAPX.Fold.extract
#print axioms TriAPX.Flow.jump
#print axioms TriAPX.Flow.Turn.separate
#print axioms TriAPX.Arc.opposite
#print axioms TriAPX.Fold.two_pages
#print axioms TriAPX.Fold.marker_pages
#check TriAPX.Fold.two_pages
#check TriAPX.Fold.marker_pages
#print axioms TriAPX.Nested.count
#print axioms TriAPX.Bank.covered
#print axioms TriAPX.Bank.guard
#print axioms TriAPX.Alignment.deletion
#check TriAPX.Bank.guard
#check TriAPX.Alignment.deletion
#print axioms TriAPX.Code.grow
#print axioms TriAPX.Code.exists_sync
#print axioms TriAPX.Code.short_spec
#print axioms TriAPX.Code.book_spec
#check TriAPX.Code.short_spec
#check TriAPX.Code.book_spec
#print axioms TriAPX.Code.string_spec
#print axioms TriAPX.Code.spaces
#print axioms TriAPX.Code.label_sync
#print axioms TriAPX.Code.label_accuracy
#check TriAPX.Code.label_sync
#check TriAPX.Code.spaces
#check TriAPX.Code.label_accuracy
#print axioms TriAPX.Circuit.perimeter
#print axioms TriAPX.Hex.Valid.identity
#print axioms TriAPX.Scale.of_size
#print axioms TriAPX.Circuit.stability
#print axioms TriAPX.Circuit.corner
#check TriAPX.Circuit.stability
#check TriAPX.Circuit.corner
#print axioms TriAPX.Witness.detour
#print axioms TriAPX.Stops.oriented
#print axioms TriAPX.Sealed.uniform
#print axioms TriAPX.Circuit.shape
#check TriAPX.Circuit.shape
#print axioms TriAPX.Stops.track
#print axioms TriAPX.Stops.discrepancy
#print axioms TriAPX.Stops.time_clock
#print axioms TriAPX.Circuit.traverse
#check TriAPX.Circuit.traverse
#print axioms TriAPX.Arm.aim
#print axioms TriAPX.Attached.far
#print axioms TriAPX.Attached.three
#check TriAPX.Attached.three
#print axioms TriAPX.Projection.telescope
#print axioms TriAPX.Stops.support_sum
#print axioms TriAPX.Circuit.at_step
#print axioms TriAPX.Stops.bracketed
#print axioms TriAPX.Stops.subarcs
#check TriAPX.Stops.subarcs
#print axioms TriAPX.Window.width
#print axioms TriAPX.Stops.bands_disjoint
#print axioms TriAPX.Stops.best_end
#print axioms TriAPX.Stops.band_time
#print axioms TriAPX.Stops.brackets
#print axioms TriAPX.Stops.sharp_projection
#print axioms TriAPX.Circuit.central_arcs
#check TriAPX.Stops.sharp_projection
#check TriAPX.Circuit.central_arcs
#print axioms TriAPX.Hex.Dense.joint
#print axioms TriAPX.Stops.central_price
#print axioms TriAPX.Stops.wrong_count
#print axioms TriAPX.Stops.register
#check TriAPX.Stops.central_price
#check TriAPX.Stops.wrong_count
#check TriAPX.Stops.register
#print axioms TriAPX.Flow.enclose_difference
#print axioms TriAPX.Arc.trapped
#print axioms TriAPX.ContactPair.circuit
#print axioms TriAPX.ContactPair.guarded
#print axioms TriAPX.ContactPair.alternating
#print axioms TriAPX.ContactPair.separate
#check TriAPX.ContactPair.guarded
#check TriAPX.ContactPair.alternating
#check TriAPX.ContactPair.separate
#print axioms TriAPX.GuardPair.order_pages
#print axioms TriAPX.Frame.capture
#print axioms TriAPX.Approx.guard_budget
#print axioms TriAPX.Frame.forced_disk
#print axioms TriAPX.Roof.reached
#print axioms TriAPX.Roof.pin
#check TriAPX.Approx.guard_budget
#check TriAPX.Frame.forced_disk
#check TriAPX.Roof.pin
#print axioms TriAPX.Stops.incident
#print axioms TriAPX.Stops.corner_shift
#print axioms TriAPX.Stops.Shift.roof
#print axioms TriAPX.Stops.Shift.reverse_roof
#print axioms TriAPX.ContactPair.to_return
#print axioms TriAPX.ContactPair.to_front
#print axioms TriAPX.Roof.phase
#print axioms TriAPX.Roof.fine
#check TriAPX.Roof.phase
#check TriAPX.Roof.fine
#print axioms TriAPX.Stops.Shift.read_exact
#print axioms TriAPX.axesMap.norm
#print axioms TriAPX.Stops.Shift.on_roof
#print axioms TriAPX.Stops.Shift.ceiling_bound
#print axioms TriAPX.Roof.registered
#print axioms TriAPX.Roof.extract
#check TriAPX.Roof.registered
#check TriAPX.Roof.extract
#print axioms TriAPX.pickEdge_spec
#print axioms TriAPX.GuardPair.least
#print axioms TriAPX.Frame.picked
#print axioms TriAPX.Roof.none_iff
#print axioms TriAPX.Roof.approximate
#print axioms TriAPX.RoofData.cannot_touch
#check TriAPX.Roof.recover
#check TriAPX.Roof.approximate
#check TriAPX.RoofData.mate_location
#print axioms TriAPX.Wall.Fits.covers
#print axioms TriAPX.Wall.Fits.same
#print axioms TriAPX.Wall.Fits.alignment
#print axioms TriAPX.Wall.damage
#print axioms TriAPX.Wall.ordered
#print axioms TriAPX.Wall.survives
#print axioms TriAPX.Roof.anchors
#check TriAPX.Wall.Fits.alignment
#check TriAPX.Roof.anchors
#print axioms TriAPX.enclose_field
#print axioms TriAPX.Enclosed.trans
#print axioms TriAPX.Chord.flat
#print axioms TriAPX.Chord.earlier
#print axioms TriAPX.Chord.later
#print axioms TriAPX.Chord.earlier_unit
#print axioms TriAPX.ContactPair.contains_unit
#print axioms TriAPX.Wall.chord
#print axioms TriAPX.Roof.floor_contacts
#check TriAPX.Chord.earlier_unit
#check TriAPX.ContactPair.contains_unit
#check TriAPX.Roof.floor_contacts
#print axioms TriAPX.floor_excess
#print axioms TriAPX.Placed.roof_bound
#print axioms TriAPX.Placed.floor_bound
#print axioms TriAPX.Placed.disk_band
#print axioms TriAPX.FloorScale.margin
#print axioms TriAPX.Floor.protect
#check TriAPX.Placed.disk_band
#check TriAPX.Floor.protect
#print axioms TriAPX.LocalUnit.decoded
#print axioms TriAPX.Arches.starts
#print axioms TriAPX.Arches.finishes
#print axioms TriAPX.Level.arches
#print axioms TriAPX.Level.damage
#print axioms TriAPX.Level.small_level
#print axioms TriAPX.Level.clause_budget
#print axioms TriAPX.Incidence.transfer
#check TriAPX.LocalUnit.decoded
#check TriAPX.Level.clause_budget
#check TriAPX.Incidence.transfer
#print axioms TriAPX.Circuit.read_center
#print axioms TriAPX.LocalUnit.Captured.shape
#print axioms TriAPX.LocalUnit.Captured.near_terminal
#print axioms TriAPX.Circuit.Registered.ball_image
#print axioms TriAPX.LocalUnit.Captured.column
#print axioms TriAPX.LocalUnit.Captured.test
#print axioms TriAPX.LocalUnit.Captured.avoids
#print axioms TriAPX.Placed.passage
#check TriAPX.LocalUnit.Captured.column
#check TriAPX.LocalUnit.Captured.test
#check TriAPX.Placed.passage
#print axioms TriAPX.Transit.grow
#print axioms TriAPX.Gate.hit
#print axioms TriAPX.Trial.force
#print axioms TriAPX.Trial.reliable
#print axioms TriAPX.Trial.literal
#print axioms TriAPX.Bridge.cross
#print axioms TriAPX.ClauseRow.satisfied
#print axioms TriAPX.Incidence.decode_budget
#check TriAPX.ClauseRow.satisfied
#check TriAPX.Roof.assignment
#check TriAPX.Incidence.decode_budget
#print axioms TriAPX.Skips.unit
#print axioms TriAPX.Skips.duration
#print axioms TriAPX.Chord.speed
#print axioms TriAPX.Journey.row
#print axioms TriAPX.RowTests.short
#print axioms TriAPX.Working.from_supply
#print axioms TriAPX.Journey.trial
#check TriAPX.Skips.duration
#check TriAPX.RowTests.short
#check TriAPX.Journey.trial
#print axioms TriAPX.RowTests.discrepancy
#print axioms TriAPX.RowTests.error
#print axioms TriAPX.RowScale.budget
#print axioms TriAPX.Timetable.journey
#print axioms TriAPX.Timetable.scheduled
#print axioms TriAPX.same_index
#print axioms TriAPX.RowScale.entry
#print axioms TriAPX.RowScale.total
#print axioms TriAPX.variable_clear
#print axioms TriAPX.advancing_clear
#print axioms TriAPX.separate_cells
#check TriAPX.RowTests.error
#check TriAPX.Timetable.scheduled
#check TriAPX.same_index
#print axioms TriAPX.Plan.scene
#print axioms TriAPX.Stripe.activate
#print axioms TriAPX.Column.read_eq
#print axioms TriAPX.Station.observe
#print axioms TriAPX.ShortCheck.checked
#print axioms TriAPX.Run.bridge
#print axioms TriAPX.ClausePlan.realize
#print axioms TriAPX.Incidence.met
#print axioms TriAPX.Plan.decode
#print axioms TriAPX.Plan.sound
#print axioms TriAPX.Plan.simultaneous
#check TriAPX.ShortCheck.checked
#check TriAPX.ClausePlan.realize
#check TriAPX.Plan.sound
#check TriAPX.Plan.simultaneous
#print axioms TriAPX.Formula.live_bound
#print axioms TriAPX.Formula.columns
#print axioms TriAPX.Formula.disks
#print axioms TriAPX.Formula.users_bound
#print axioms TriAPX.Formula.Rows.turn_bound
#print axioms TriAPX.Roster.incidence
#print axioms TriAPX.Roster.density
#print axioms TriAPX.Roster.Allocated.uses
#print axioms TriAPX.Roster.layout
#print axioms TriAPX.Roster.sound
#print axioms TriAPX.Formula.rowsAt_range
#print axioms TriAPX.Formula.shared_turn
#check TriAPX.Formula.disk_count
#check TriAPX.Roster.sound
#check TriAPX.Formula.shared_turn
#print axioms TriAPX.Spelling.hit
#print axioms TriAPX.Spelling.tailed
#print axioms TriAPX.Spelling.isolated
#print axioms TriAPX.Spelling.block_iff
#print axioms TriAPX.Spelling.odd
#print axioms TriAPX.Spelling.marker_iff
#print axioms TriAPX.Spelling.hydrophobic
#print axioms TriAPX.Triples.matching
#print axioms TriAPX.Triples.h_count
#print axioms TriAPX.Triples.upper
#print axioms TriAPX.Triples.loss
#print axioms TriAPX.tripleCount_bound
#check TriAPX.Spelling.block_iff
#check TriAPX.Triples.matching
#check TriAPX.Triples.loss
#check TriAPX.Triples.upper
#print axioms TriAPX.gap_arithmetic
#print axioms TriAPX.Below.strict
#print axioms TriAPX.Triples.Inventory.sound
#print axioms TriAPX.Triples.Inventory.below
#print axioms TriAPX.Strip.identify
#print axioms TriAPX.Strips.lower
#print axioms TriAPX.Triples.full_value
#print axioms TriAPX.Triples.saturated
#print axioms TriAPX.Triples.released
#print axioms TriAPX.Triples.approx_loss
#print axioms TriAPX.high_of_saturation
#print axioms TriAPX.Triples.Inventory.gap
#print axioms TriAPX.Triples.Inventory.distinguish
#check TriAPX.Strips.lower
#check TriAPX.Triples.released
#check TriAPX.Triples.Inventory.below
#check TriAPX.Triples.Inventory.distinguish
#print axioms TriAPX.Strip.sockets
#print axioms TriAPX.Strip.next
#print axioms TriAPX.Strip.simple
#print axioms TriAPX.Triples.socket_h
#print axioms TriAPX.Strip.edge
#print axioms TriAPX.Strip.apart
#print axioms TriAPX.Strip.self_avoid
#print axioms TriAPX.Strip.cover
#print axioms TriAPX.Triples.Visits.strips
#print axioms TriAPX.Triples.Visits.score
#print axioms TriAPX.Strip.whole_simple
#print axioms TriAPX.Strip.solution
#print axioms TriAPX.Strip.exact_score
#check TriAPX.Triples.socket_h
#check TriAPX.Triples.Visits.score
#check TriAPX.Strip.exact_score
#print axioms TriAPX.Slots.spans
#print axioms TriAPX.Slots.arm_inj
#print axioms TriAPX.Slots.permutation
#print axioms TriAPX.Slots.Short.kind
#print axioms TriAPX.Slots.Short.nest
#print axioms TriAPX.Slots.Short.clear
#print axioms TriAPX.Route.append
#print axioms TriAPX.Route.fold
#print axioms TriAPX.Slots.Short.direction
#print axioms TriAPX.Slots.Short.separate
#print axioms TriAPX.Slots.Short.free
#print axioms TriAPX.Slots.Short.budget
#print axioms TriAPX.Slots.Short.inside
#print axioms TriAPX.Slots.gaps
#check TriAPX.Slots.permutation
#check TriAPX.Slots.Short.nest
#check TriAPX.Slots.Short.separate
#check TriAPX.Slots.Short.budget
#check TriAPX.Slots.gaps
#print axioms TriAPX.Exit.separated
#print axioms TriAPX.Exit.leaves
#print axioms TriAPX.Exit.length
#print axioms TriAPX.Exit.sorted
#print axioms TriAPX.Exit.socket
#print axioms TriAPX.Exit.trace
#print axioms TriAPX.Exit.ends_at
#print axioms TriAPX.Exit.disjoint
#print axioms TriAPX.Exit.rectangle
#print axioms TriAPX.Exit.cost
#check TriAPX.Exit.sorted
#check TriAPX.Exit.trace
#check TriAPX.Exit.disjoint
#check TriAPX.Exit.rectangle
#check TriAPX.Exit.cost
#print axioms TriAPX.Fan.disjoint
#print axioms TriAPX.Slots.Mount.fan_clear
#print axioms TriAPX.Slots.Mount.disjoint
#print axioms TriAPX.Slots.Mount.separate
#print axioms TriAPX.Slots.Mount.trace
#print axioms TriAPX.Slots.Mount.budget
#print axioms TriAPX.Slots.Rack.different_visits
#print axioms TriAPX.Slots.Rack.intersection
#print axioms TriAPX.Slots.Rack.linked
#print axioms TriAPX.Slots.Rack.gap_bounds
#print axioms TriAPX.Slots.Rack.timing
#check TriAPX.Slots.Mount.trace
#check TriAPX.Slots.Rack.different_visits
#check TriAPX.Slots.Rack.intersection
#check TriAPX.Slots.Rack.gap_bounds
#check TriAPX.Slots.Rack.timing
#print axioms TriAPX.Hex.rim_step
#print axioms TriAPX.Hex.rim_simple
#print axioms TriAPX.Hex.rim_shape
#print axioms TriAPX.Hex.Shell.length
#print axioms TriAPX.Hex.Shell.clear
#print axioms TriAPX.Slots.Outer.avoid
#print axioms TriAPX.Slots.Outer.touch
#print axioms TriAPX.Slots.Outer.joined
#print axioms TriAPX.Slots.Outer.invariant
#print axioms TriAPX.Slots.Outer.bounds
#check TriAPX.Hex.Shell.clear
#check TriAPX.Slots.Outer.invariant
#check TriAPX.Slots.Outer.bounds
#print axioms TriAPX.Route.connect
#print axioms TriAPX.Sweep.descent
#print axioms TriAPX.Sweep.change_count
#print axioms TriAPX.Sweep.build
#print axioms TriAPX.Sweep.down_length
#print axioms TriAPX.Sweep.up_sites
#print axioms TriAPX.Sweep.turn
#print axioms TriAPX.Sweep.path_ends
#print axioms TriAPX.Sweep.length
#print axioms TriAPX.Sweep.fill
#print axioms TriAPX.Sweep.shift_length
#check TriAPX.Sweep.path_ends
#check TriAPX.Sweep.length
#check TriAPX.Sweep.fill
#check TriAPX.Sweep.shift_length
#print axioms TriAPX.Hex.Inset.path_ends
#print axioms TriAPX.Hex.Inset.length
#print axioms TriAPX.Hex.Inset.separate
#print axioms TriAPX.Slots.Outer.inner_mass
#print axioms TriAPX.Slots.Outer.cuts_disjoint
#print axioms TriAPX.Slots.Outer.cut_visit
#print axioms TriAPX.Spine.order
#print axioms TriAPX.Spine.build
#print axioms TriAPX.Slots.Outer.core
#print axioms TriAPX.Slots.Outer.core_length
#print axioms TriAPX.Slots.Outer.socket_shift
#print axioms TriAPX.Slots.Outer.trace
#print axioms TriAPX.Slots.Outer.apart
#print axioms TriAPX.Slots.Outer.socket_bounds
#print axioms TriAPX.Slots.Outer.short_time
#print axioms TriAPX.Slots.Outer.long_time
#print axioms TriAPX.Slots.Outer.filling_time
#check TriAPX.Hex.Inset.length
#check TriAPX.Slots.Outer.core_ends
#check TriAPX.Slots.Outer.socket_shift
#check TriAPX.Slots.Outer.trace
#check TriAPX.Slots.Outer.apart
#check TriAPX.Slots.Outer.short_time
#check TriAPX.Slots.Outer.long_time
#check TriAPX.Slots.Outer.filling_time
#print axioms TriAPX.Slots.Lead.sites
#print axioms TriAPX.Slots.Outer.region
#print axioms TriAPX.Slots.Outer.leads_clear
#print axioms TriAPX.Slots.Outer.unitPath
#print axioms TriAPX.Slots.Outer.ports
#print axioms TriAPX.Slots.Outer.same_offset
#print axioms TriAPX.Slots.Outer.draw_bounds
#print axioms TriAPX.Slots.Outer.draw_trace
#print axioms TriAPX.Slots.Outer.zones
#print axioms TriAPX.Slots.Outer.slide_clear
#print axioms TriAPX.Slots.Outer.slide_box
#print axioms TriAPX.Slots.Outer.sector
#print axioms TriAPX.Slots.Outer.net
#print axioms TriAPX.Slots.Outer.core_net
#print axioms TriAPX.Slots.Outer.frame_budget
#print axioms TriAPX.Slots.Outer.slide_length
#print axioms TriAPX.Slots.Outer.slide_net
#print axioms TriAPX.Slots.Outer.slide_size
#check TriAPX.Slots.Outer.draw_trace
#check TriAPX.Slots.Outer.slide_clear
#check TriAPX.Slots.Outer.sector
#check TriAPX.Slots.Outer.frame_budget
#check TriAPX.Slots.Outer.slide_size
#print axioms TriAPX.Slots.index_inj
#print axioms TriAPX.Slots.index_owner
#print axioms TriAPX.Slots.Rack.index_data
#print axioms TriAPX.Slots.Outer.tick_order
#print axioms TriAPX.Slots.Outer.text
#print axioms TriAPX.Slots.Outer.slide_same
#print axioms TriAPX.Slots.Outer.slide_word
#print axioms TriAPX.Triples.Traces.visits
#print axioms TriAPX.Triples.Traces.optimal
#print axioms TriAPX.Slots.Outer.traces
#print axioms TriAPX.Slots.Outer.displaced
#print axioms TriAPX.Route.Access.step
#print axioms TriAPX.Route.Access.simple
#print axioms TriAPX.Slots.Outer.realized
#print axioms TriAPX.Slots.Outer.slide_optimal
#print axioms TriAPX.Slots.Outer.slide_value
#check TriAPX.Slots.Outer.slide_word
#check TriAPX.Slots.Outer.traces
#check TriAPX.Slots.Outer.realized
#check TriAPX.Slots.Outer.slide_value
#print axioms TriAPX.Triples.Insert.extent
#print axioms TriAPX.Slots.Outer.visit_order
#print axioms TriAPX.Slots.Outer.cut_six
#print axioms TriAPX.Slots.Outer.cut_seven
#print axioms TriAPX.Slots.Outer.boundary_budget
#print axioms TriAPX.Slots.Outer.volume_budget
#print axioms TriAPX.Slots.Eight.chain
#print axioms TriAPX.Slots.Outer.item
#print axioms TriAPX.Slots.Outer.sized
#print axioms TriAPX.Triples.mirror_word
#print axioms TriAPX.Triples.perfect
#print axioms TriAPX.LocalPair.required
#print axioms TriAPX.Slots.Outer.perfect_links
#print axioms TriAPX.Slots.Outer.disk_of_links
#print axioms TriAPX.Slots.Outer.forced_unit
#check TriAPX.Slots.Outer.item_duration
#check TriAPX.Slots.Outer.sized
#check TriAPX.Triples.mirror_word
#check TriAPX.Slots.Outer.disk_of_links
#check TriAPX.Slots.Outer.forced_unit
#print axioms TriAPX.DiskLabels.limits
#print axioms TriAPX.DiskLabels.collision
#print axioms TriAPX.DiskLabels.multiple
#print axioms TriAPX.DiskLabels.distinct
#print axioms TriAPX.Slots.Outer.root_iff
#print axioms TriAPX.Slots.Outer.own_pair
#print axioms TriAPX.DiskLabels.same
#print axioms TriAPX.DiskLabels.displaced
#print axioms TriAPX.DiskLabels.Series.tags
#print axioms TriAPX.DiskLabels.Series.reserved
#print axioms TriAPX.DiskLabels.Series.period
#print axioms TriAPX.DiskLabels.Series.level
#print axioms TriAPX.DiskLabels.Series.sized
#print axioms TriAPX.DiskLabels.Series.mass
#print axioms TriAPX.DiskLabels.Series.all_disks
#print axioms TriAPX.DiskLabels.Series.disjoint
#check TriAPX.DiskLabels.collision
#check TriAPX.DiskLabels.displaced
#check TriAPX.DiskLabels.Series.tags
#check TriAPX.DiskLabels.Series.mass
#check TriAPX.DiskLabels.Series.all_disks
#check TriAPX.DiskLabels.Series.disjoint
#print axioms TriAPX.Triples.Buffered.facing
#print axioms TriAPX.Triples.Inlay.separate
#print axioms TriAPX.Triples.Inlay.internal
#print axioms TriAPX.Triples.Inlay.host
#print axioms TriAPX.Triples.Inlay.insert
#print axioms TriAPX.Triples.Inlay.paired
#print axioms TriAPX.Slots.Outer.buffered
#print axioms TriAPX.DiskLabels.Catalog.length
#print axioms TriAPX.DiskLabels.Layout.series
#print axioms TriAPX.DiskLabels.Layout.sized
#print axioms TriAPX.DiskLabels.Layout.inventory
#print axioms TriAPX.DiskLabels.Layout.damage
#print axioms TriAPX.DiskLabels.Layout.linear
#check TriAPX.Triples.Inlay.insert
#check TriAPX.DiskLabels.Catalog.length
#check TriAPX.DiskLabels.Layout.sized
#check TriAPX.DiskLabels.Layout.damage
#check TriAPX.DiskLabels.Layout.linear
#print axioms TriAPX.Strip.flip_clock
#print axioms TriAPX.Triples.Traces.reverse
#print axioms TriAPX.Triples.Traces.placed
#print axioms TriAPX.Triples.Inlay.omitted
#print axioms TriAPX.Triples.Inlay.Scene.traces
#print axioms TriAPX.DiskLabels.Catalog.Placement.visits
#print axioms TriAPX.DiskLabels.Catalog.Placement.traces
#print axioms TriAPX.DiskLabels.Layout.Drawing.scene
#print axioms TriAPX.DiskLabels.Layout.Drawing.loss
#print axioms TriAPX.DiskLabels.Layout.Drawing.optimal
#print axioms TriAPX.DiskLabels.Layout.Drawing.approximation
#check TriAPX.Triples.Traces.reverse
#check TriAPX.Triples.Inlay.Scene.traces
#check TriAPX.DiskLabels.Layout.Drawing.loss
#check TriAPX.DiskLabels.Layout.Drawing.optimal
#check TriAPX.DiskLabels.Layout.Drawing.approximation
#print axioms TriAPX.Thin.pair_sites
#print axioms TriAPX.Thin.approach_sites
#print axioms TriAPX.Thin.Tail.build
#print axioms TriAPX.Thin.exactLength
#print axioms TriAPX.Thin.capacity
#print axioms TriAPX.Thin.disk
#print axioms TriAPX.Thin.Fit.below
#print axioms TriAPX.DiskLabels.Catalog.Placement.replace_ends
#print axioms TriAPX.DiskLabels.Catalog.Placement.replace_sites
#check TriAPX.Thin.exactLength
#check TriAPX.Thin.capacity
#check TriAPX.Thin.disk
#check TriAPX.DiskLabels.Catalog.Placement.replace_ends
#check TriAPX.DiskLabels.Catalog.Placement.replace_sites
#print axioms TriAPX.Turn.ray
#print axioms TriAPX.Turn.unit
#print axioms TriAPX.Turn.norm₂
#print axioms TriAPX.Hub.Wing.first_sites
#print axioms TriAPX.Hub.Wing.second_sites
#print axioms TriAPX.Hub.north_sites
#print axioms TriAPX.Hub.south_sites
#print axioms TriAPX.Hub.Wing.join_wings
#print axioms TriAPX.Hub.Wing.duration
#print axioms TriAPX.Hub.Wing.open_ends
#print axioms TriAPX.Hub.Open.simple
#print axioms TriAPX.Hub.Open.agrees
#print axioms TriAPX.Slots.Outer.wing
#print axioms TriAPX.Slots.Outer.first_traces
#print axioms TriAPX.Slots.Outer.second_traces
#print axioms TriAPX.DiskLabels.Layout.Drawing.attained
#print axioms TriAPX.DiskLabels.Layout.Drawing.full
#check TriAPX.Turn.ray
#check TriAPX.Hub.Wing.duration
#check TriAPX.Hub.Wing.open_ends
#check TriAPX.Hub.Open.agrees
#check TriAPX.Slots.Outer.first_traces
#check TriAPX.DiskLabels.Layout.Drawing.full
#print axioms TriAPX.Triples.Run.bank
#print axioms TriAPX.Triples.Run.pair
#print axioms TriAPX.Slots.Family.decode
#print axioms TriAPX.Slots.Family.exhaustive
#print axioms TriAPX.Slots.Family.tagged
#print axioms TriAPX.Slots.Ordinary.only
#print axioms TriAPX.Slots.Ordinary.compare
#print axioms TriAPX.Slots.Ordinary.difference
#print axioms TriAPX.Slots.Ordinary.inside
#print axioms TriAPX.Slots.Ordinary.order
#print axioms TriAPX.Slots.Ordinary.capture
#check TriAPX.Slots.Family.tagged
#check TriAPX.Slots.Ordinary.capture
#print axioms TriAPX.Slots.Ordinary.mass
#print axioms TriAPX.Slots.Ordinary.perimeter
#print axioms TriAPX.Slots.Ordinary.bypass
#print axioms TriAPX.Slots.GuardScale.ample
#print axioms TriAPX.Slots.GuardScale.Occurrence.sized
#print axioms TriAPX.Slots.GuardScale.Occurrence.forced
#print axioms TriAPX.Slots.GuardScale.Front.sized
#check TriAPX.Slots.GuardScale.Occurrence.forced
#check TriAPX.Slots.GuardScale.Front.sized
#print axioms TriAPX.Slots.GuardScale.paired
#print axioms TriAPX.Slots.GuardScale.front
#print axioms TriAPX.DiskLabels.Layout.addFrames
#print axioms TriAPX.DiskLabels.Layout.suffixOnly
#print axioms TriAPX.DiskLabels.Layout.suffixGap
#print axioms TriAPX.Slots.GuardScale.traces
#print axioms TriAPX.DiskLabels.Layout.Drawing.extend
#print axioms TriAPX.DiskLabels.Layout.Drawing.extended_loss
#print axioms TriAPX.DiskLabels.Layout.Drawing.extended_full
#print axioms TriAPX.DiskLabels.Layout.disks
#print axioms TriAPX.DiskLabels.Layout.assembled
#print axioms TriAPX.Slots.Two.both
#check TriAPX.DiskLabels.Layout.Drawing.extended_loss
#check TriAPX.DiskLabels.Layout.disks
#check TriAPX.DiskLabels.Layout.assembled
#check TriAPX.Slots.Two.both
#print axioms TriAPX.Raster.all
#print axioms TriAPX.Pocket.deep_length
#print axioms TriAPX.Pocket.ends
#print axioms TriAPX.Pocket.fill
#print axioms TriAPX.Pocket.length
#print axioms TriAPX.Pocket.mass
#print axioms TriAPX.Pocket.Insert.bounded
#print axioms TriAPX.Pocket.Insert.read
#print axioms TriAPX.Slots.GuardScale.Window.payload
#print axioms TriAPX.Slots.GuardScale.Window.filled
#check TriAPX.Pocket.fill
#check TriAPX.Pocket.length
#check TriAPX.Slots.GuardScale.Window.payload
#check TriAPX.Slots.GuardScale.Window.filled
#print axioms TriAPX.Strip.Line.strip_sites
#print axioms TriAPX.Strip.Line.build
#print axioms TriAPX.Strip.Line.trace
#print axioms TriAPX.Patch.budget
#print axioms TriAPX.Patch.separate
#print axioms TriAPX.Patch.Bank.pair
#print axioms TriAPX.Patch.Three.perimeter
#print axioms TriAPX.Patch.Three.volume
#print axioms TriAPX.Patch.Three.roof
#check TriAPX.Strip.Line.trace
#check TriAPX.Patch.Three.roof
#print axioms TriAPX.Patch.Schedule.separate
#print axioms TriAPX.Patch.Schedule.table
#print axioms TriAPX.Patch.Schedule.insert
#print axioms TriAPX.Patch.Schedule.Placed.three
#print axioms TriAPX.Patch.Schedule.Placed.gaps
#print axioms TriAPX.Triples.Overlay.mix
#print axioms TriAPX.Patch.Schedule.Space.layout
#print axioms TriAPX.Patch.Schedule.Space.placed
#print axioms TriAPX.Patch.Schedule.Space.sized
#print axioms TriAPX.Patch.Schedule.Space.inventory
#print axioms TriAPX.Patch.Schedule.Scene.traces
#print axioms TriAPX.Patch.Schedule.Space.loss
#check TriAPX.Patch.Schedule.Space.sized
#check TriAPX.Patch.Schedule.Space.inventory
#check TriAPX.Patch.Schedule.Space.loss
#print axioms TriAPX.Patch.Gaps.read
#print axioms TriAPX.Patch.Timing.sum
#print axioms TriAPX.Patch.Timing.swept
#print axioms TriAPX.Patch.Timing.rim
#print axioms TriAPX.Patch.Timing.internal
#print axioms TriAPX.Patch.Timing.Fits.sized
#print axioms TriAPX.Patch.Timing.Fits.registered
#print axioms TriAPX.Patch.Timing.straight_length
#print axioms TriAPX.Patch.recover
#check TriAPX.Patch.Timing.Fits.registered
#check TriAPX.Patch.recover
#print axioms TriAPX.Patch.Anchors.privateSide
#print axioms TriAPX.Patch.Anchors.sum
#print axioms TriAPX.Patch.Anchors.apart
#print axioms TriAPX.Patch.Anchors.Insert.text
#print axioms TriAPX.Patch.Anchors.Insert.Disks.valid
#print axioms TriAPX.Patch.Anchors.Insert.Disks.anchors
#print axioms TriAPX.Patch.Anchors.Insert.Located.wall
#print axioms TriAPX.Patch.Anchors.front_time
#print axioms TriAPX.Patch.Anchors.rear_time
#print axioms TriAPX.Patch.Anchors.Insert.Disks.located
#print axioms TriAPX.Patch.Anchors.Insert.Disks.registered
#print axioms TriAPX.Patch.Anchors.Insert.Disks.inventory
#check TriAPX.Patch.Anchors.Insert.Disks.located
#check TriAPX.Patch.Anchors.Insert.Disks.registered
#check TriAPX.Patch.Anchors.Insert.Disks.inventory
#print axioms TriAPX.Patch.Anchors.Insert.Located.read
#print axioms TriAPX.Patch.Anchors.Turns.limits
#print axioms TriAPX.Patch.Anchors.Turns.short
#print axioms TriAPX.Patch.Anchors.Turns.cost
#print axioms TriAPX.Patch.Anchors.Insert.Run.travel
#print axioms TriAPX.Patch.Anchors.Insert.Run.floor
#print axioms TriAPX.Patch.Anchors.Insert.Disks.clock
#print axioms TriAPX.Patch.Anchors.Insert.Disks.beforeSlit
#print axioms TriAPX.Patch.Anchors.Insert.Disks.FloorData.plan
#print axioms TriAPX.Patch.Anchors.Insert.Disks.FloorData.band
#print axioms TriAPX.DiskLabels.Layout.apart
#print axioms TriAPX.Patch.Anchors.Insert.Disks.apart
#print axioms TriAPX.Patch.Anchors.Insert.Disks.FloorData.simultaneous
#check TriAPX.Patch.Anchors.Insert.Run.travel
#check TriAPX.Patch.Anchors.Insert.Disks.FloorData.simultaneous
#print axioms TriAPX.Patch.Dimensions.counts
#print axioms TriAPX.Patch.Dimensions.hBound
#print axioms TriAPX.Patch.Dimensions.conversion
#print axioms TriAPX.Patch.Dimensions.divisible
#print axioms TriAPX.Patch.Dimensions.sizes
#print axioms TriAPX.Patch.Dimensions.root
#print axioms TriAPX.Patch.Dimensions.window
#print axioms TriAPX.Patch.Dimensions.floorScale
#print axioms TriAPX.Patch.Dimensions.cellCount
#print axioms TriAPX.Patch.Dimensions.timing
#print axioms TriAPX.Patch.Dimensions.inside
#print axioms TriAPX.Patch.Dimensions.releaseRoom
#print axioms TriAPX.Patch.Dimensions.phaseRoom
#print axioms TriAPX.Patch.Dimensions.detourRoom
#print axioms TriAPX.Patch.Dimensions.catalog
#print axioms TriAPX.Patch.Dimensions.releaseFits
#print axioms TriAPX.Patch.Dimensions.floorData
#check TriAPX.Patch.Dimensions.spacing
#check TriAPX.Patch.Dimensions.radius
#check TriAPX.Patch.Dimensions.releaseFits
#print axioms TriAPX.Patch.maxLabel
#print axioms TriAPX.Patch.Dimensions.anchorsTotal
#print axioms TriAPX.Patch.Dimensions.capacity
#print axioms TriAPX.Patch.Dimensions.index
#print axioms TriAPX.Patch.Dimensions.cover
#print axioms TriAPX.Patch.Dimensions.spread
#print axioms TriAPX.Patch.Dimensions.supplyGap
#print axioms TriAPX.Patch.Dimensions.bounds
#print axioms TriAPX.Patch.Dimensions.spaced
#print axioms TriAPX.Patch.Dimensions.anchors
#print axioms TriAPX.Patch.Dimensions.supplySocket
#print axioms TriAPX.Patch.Dimensions.turnSocket
#print axioms TriAPX.Patch.Dimensions.turns
#print axioms TriAPX.Patch.Dimensions.book
#print axioms TriAPX.Patch.Dimensions.hydrophobic
#print axioms TriAPX.Patch.Dimensions.lastGap
#print axioms TriAPX.Patch.Dimensions.approach
#print axioms TriAPX.Patch.Dimensions.supplyColumn
#print axioms TriAPX.Patch.Dimensions.Supply.precedes
#print axioms TriAPX.Patch.Dimensions.Supply.station
#check TriAPX.Patch.Dimensions.index
#check TriAPX.Patch.Dimensions.turnSocket
#check TriAPX.Patch.Dimensions.approach
#check TriAPX.Patch.Dimensions.Supply.station
#print axioms TriAPX.RowClock.crossing
#print axioms TriAPX.RowClock.entry
#print axioms TriAPX.RowClock.disk
#print axioms TriAPX.RowClock.Balance.exactTotal
#print axioms TriAPX.RowClock.Balance.exactEntry
#print axioms TriAPX.Patch.Dimensions.Lane.sides
#print axioms TriAPX.Patch.Dimensions.Lane.range
#print axioms TriAPX.Patch.Dimensions.Lane.feet
#print axioms TriAPX.Patch.Dimensions.Lane.before
#print axioms TriAPX.Patch.Dimensions.Lane.after
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.balance
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.stripe
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.short
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.due
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.scheduled
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.literal
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.advance
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.brief
#print axioms TriAPX.Patch.Dimensions.Lane.Schedule.check
#print axioms TriAPX.Patch.Dimensions.testRange
#print axioms TriAPX.Patch.Dimensions.testOrder
#print axioms TriAPX.Patch.Dimensions.advanceValue
#check TriAPX.Patch.Dimensions.Lane.Schedule.stripe
#check TriAPX.Patch.Dimensions.Lane.Schedule.due
#check TriAPX.Patch.Dimensions.Lane.Schedule.check
#print axioms TriAPX.FiniteRank.enumeration
#print axioms TriAPX.Formula.distinct
#print axioms TriAPX.Formula.earlier
#print axioms TriAPX.Formula.advance_before
#print axioms TriAPX.Formula.testUnique
#print axioms TriAPX.Patch.Dimensions.Part.reads
#print axioms TriAPX.Patch.Dimensions.Part.turns
#print axioms TriAPX.Patch.Dimensions.Part.rowAt
#print axioms TriAPX.Patch.Dimensions.Part.listing
#print axioms TriAPX.Patch.Dimensions.Part.unique
#print axioms TriAPX.Patch.Dimensions.simultaneous
#print axioms TriAPX.Patch.Dimensions.Listing.Times.verify
#print axioms TriAPX.Patch.Dimensions.Listing.Times.run
#print axioms TriAPX.Patch.Dimensions.Listing.Times.clause
#print axioms TriAPX.Patch.Dimensions.Listing.Times.allocated
#print axioms TriAPX.Patch.Dimensions.Listing.Times.layout
#print axioms TriAPX.Patch.Dimensions.Listing.Times.sound
#print axioms TriAPX.Patch.Single.count
#print axioms TriAPX.Patch.Single.large
#print axioms TriAPX.Patch.Single.small
#print axioms TriAPX.Patch.Single.testSlot
#print axioms TriAPX.Patch.Single.timing
#print axioms TriAPX.Patch.Single.Clock.layout
#print axioms TriAPX.Patch.Single.Clock.sound
#print axioms TriAPX.Patch.Single.Clock.below
#print axioms TriAPX.Patch.Single.Clock.reject
#check TriAPX.Patch.Dimensions.simultaneous
#check TriAPX.Patch.Single.Clock.sound
#check TriAPX.Patch.Single.Clock.below
#print axioms TriAPX.Patch.Dimensions.Rail.beforeBase
#print axioms TriAPX.Patch.Dimensions.Rail.crossing
#print axioms TriAPX.Patch.Dimensions.Rail.ordered
#print axioms TriAPX.Patch.Dimensions.Rail.across
#print axioms TriAPX.Patch.Dimensions.Rail.triples
#print axioms TriAPX.Patch.Dimensions.Rail.J
#print axioms TriAPX.Patch.Dimensions.Rail.floor
#print axioms TriAPX.Patch.Dimensions.Rail.atSocket
#print axioms TriAPX.Patch.Dimensions.Rail.clear
#print axioms TriAPX.Patch.Dimensions.Rail.Located.U
#print axioms TriAPX.Patch.Dimensions.Rail.Located.early
#print axioms TriAPX.Patch.Dimensions.Rail.Located.link
#print axioms TriAPX.Patch.Dimensions.Rail.Located.precedes
#print axioms TriAPX.Patch.Dimensions.Rail.endpoints
#print axioms TriAPX.Patch.Dimensions.Rail.elapsed
#check TriAPX.Patch.Dimensions.Rail.floor
#check TriAPX.Patch.Dimensions.Rail.Located.U
#print axioms TriAPX.Patch.Dimensions.Lane.cellFits
#print axioms TriAPX.Patch.Dimensions.Lane.cellGap
#print axioms TriAPX.Patch.Dimensions.Program.reverse
#print axioms TriAPX.Patch.Dimensions.Program.lengths
#print axioms TriAPX.Patch.Dimensions.Program.atCell
#print axioms TriAPX.Patch.Dimensions.Listing.longRow
#print axioms TriAPX.Patch.Dimensions.Listing.shortRow
#print axioms TriAPX.Patch.Single.table
#print axioms TriAPX.Patch.Single.rowLen
#print axioms TriAPX.Patch.Single.covers
#print axioms TriAPX.Patch.Single.rowOrder
#print axioms TriAPX.Patch.Single.installed
#print axioms TriAPX.Patch.Single.gateTimes
#print axioms TriAPX.Patch.Single.rowTimes
#print axioms TriAPX.Patch.Single.clock
#print axioms TriAPX.Patch.Single.word
#print axioms TriAPX.Patch.Single.isolated
#print axioms TriAPX.Patch.Single.sound
#print axioms TriAPX.Patch.Single.below
#print axioms TriAPX.Patch.Single.decoded
#print axioms TriAPX.Patch.GapParameters.word
#print axioms TriAPX.Patch.GapParameters.shape
#print axioms TriAPX.Patch.GapParameters.no
#print axioms TriAPX.Patch.GapParameters.transfer
#check TriAPX.Patch.Single.clock
#check TriAPX.Patch.Single.sound
#check TriAPX.Patch.GapParameters.no
#check TriAPX.Patch.GapParameters.transfer
#print axioms TriAPX.Clause.chosen
#print axioms TriAPX.Formula.full
#print axioms TriAPX.Formula.omitted
#print axioms TriAPX.Patch.Dimensions.bottomBand
#print axioms TriAPX.Patch.Dimensions.box
#print axioms TriAPX.Patch.Single.highClear
#print axioms TriAPX.Patch.Single.high_iff
#print axioms TriAPX.Patch.Single.releaseCount
#print axioms TriAPX.Patch.Single.retained
#print axioms TriAPX.Patch.Single.gatePose
#print axioms TriAPX.Patch.Single.testPose
#print axioms TriAPX.Patch.Single.testFacing
#print axioms TriAPX.Patch.Single.supplyEnds
#print axioms TriAPX.Patch.Single.testSame
#print axioms TriAPX.Patch.Single.testBox
#print axioms TriAPX.Patch.Single.clearHigh
#print axioms TriAPX.Patch.Single.avoidsTest
#print axioms TriAPX.Patch.Single.testDisjoint
#print axioms TriAPX.Patch.Single.runLength
#print axioms TriAPX.Patch.Single.runAt
#print axioms TriAPX.Patch.Single.disjoint
#check TriAPX.Patch.Single.high_iff
#check TriAPX.Patch.Single.releaseCount
#check TriAPX.Patch.Single.disjoint
#print axioms TriAPX.Patch.Detours.run
#print axioms TriAPX.Patch.Detours.sites
#print axioms TriAPX.Patch.Dimensions.Lane.Choice.compensation
#print axioms TriAPX.Patch.Dimensions.Cell.armLen
#print axioms TriAPX.Patch.Dimensions.Cell.Plug.run
#print axioms TriAPX.Patch.Dimensions.Cell.Plug.middle
#print axioms TriAPX.Patch.Dimensions.Cell.Plug.zone
#print axioms TriAPX.Patch.Dimensions.Cell.lower
#print axioms TriAPX.Patch.Single.plug
#print axioms TriAPX.Patch.Single.charge
#print axioms TriAPX.Patch.Single.crossLength
#print axioms TriAPX.Patch.Single.crossAt
#print axioms TriAPX.Patch.Single.crossSupply
#print axioms TriAPX.Patch.Single.crossDisjoint
#check TriAPX.Patch.Single.crossAt
#check TriAPX.Patch.Single.crossDisjoint
#print axioms TriAPX.Patch.Grid.totalAt
#print axioms TriAPX.Patch.Grid.totalSites
#print axioms TriAPX.Patch.Single.stripAbove
#print axioms TriAPX.Patch.Single.stripTest
#print axioms TriAPX.Patch.Single.assignment
#print axioms TriAPX.Patch.Single.Assigned.total
#print axioms TriAPX.Patch.Single.Assigned.prefixFee
#print axioms TriAPX.Patch.Single.Assigned.shifted
#print axioms TriAPX.Patch.Single.Assigned.walkTime
#print axioms TriAPX.Patch.Single.Assigned.readTest
#print axioms TriAPX.Patch.Dimensions.Lane.fartherLeft
#print axioms TriAPX.Patch.Dimensions.Lane.fartherRight
#print axioms TriAPX.Patch.Single.rowTime
#print axioms TriAPX.Patch.Single.rowDisjoint
#print axioms TriAPX.Patch.Single.rowSupply
#print axioms TriAPX.Patch.Single.rowTest
#print axioms TriAPX.Patch.Single.readRetained
#print axioms TriAPX.Patch.Single.endpoints
#print axioms TriAPX.Patch.Single.rowBoundsAt
#check TriAPX.Patch.Single.rowTime
#check TriAPX.Patch.Single.rowDisjoint
#check TriAPX.Patch.Single.readRetained
#check TriAPX.Patch.Single.rowBoundsAt
#print axioms TriAPX.Patch.Dimensions.floorLen
#print axioms TriAPX.Patch.Single.floorRow
#print axioms TriAPX.Patch.Single.floorSupply
#print axioms TriAPX.Patch.Dimensions.Rail.legStep
#print axioms TriAPX.Patch.Dimensions.Rail.exitTime
#print axioms TriAPX.Patch.Single.legEnds
#print axioms TriAPX.Patch.Single.legDisjoint
#print axioms TriAPX.Patch.Single.legTest
#check TriAPX.Patch.Single.legInside
#check TriAPX.Patch.Single.legLength
#check TriAPX.Patch.Single.legSupply
#print axioms TriAPX.Strip.Line.paddedSites
#print axioms TriAPX.Patch.panelAt
#print axioms TriAPX.Patch.Dimensions.Group.pathTrace
#print axioms TriAPX.Patch.Dimensions.repeatedSize
#print axioms TriAPX.Patch.Dimensions.turnEnds
#print axioms TriAPX.Patch.Dimensions.Rail.turnRead
#print axioms TriAPX.Patch.Dimensions.supplySites
#print axioms TriAPX.Patch.Dimensions.roofRead
#print axioms TriAPX.Patch.Dimensions.Rail.pairedRead
#check TriAPX.Patch.Dimensions.turnBox
#check TriAPX.Patch.Dimensions.Rail.afterTurn
#check TriAPX.Patch.Dimensions.Rail.afterLeg
#check TriAPX.Patch.Dimensions.supplyEnds
#check TriAPX.Patch.Dimensions.supplyLength
#check TriAPX.Patch.Dimensions.roofLen
#print axioms TriAPX.Patch.Single.legHigh
#print axioms TriAPX.Patch.Dimensions.turnsApart
#print axioms TriAPX.Patch.Single.meetTurn
#print axioms TriAPX.Spine.traceCut
#print axioms TriAPX.Patch.Single.serpentEnds
#print axioms TriAPX.Patch.Single.serpentLen
#print axioms TriAPX.Patch.Single.serpentTest
#print axioms TriAPX.Patch.Single.backInside
#print axioms TriAPX.Patch.Single.backHigh
#print axioms TriAPX.Patch.Single.backSupply
#print axioms TriAPX.Patch.Single.backLen
#print axioms TriAPX.Patch.Single.backTest
#print axioms TriAPX.Patch.Single.backMarker
#check TriAPX.Patch.Single.backEnds
#check TriAPX.Patch.Single.serpStart
#check TriAPX.Patch.Single.serpentParts
#print axioms TriAPX.Patch.Dimensions.Ascent.archRead
#print axioms TriAPX.Patch.Dimensions.Rail.gateMark
#print axioms TriAPX.Patch.Single.Prefix.more
#print axioms TriAPX.Patch.Single.supplyPathLen
#print axioms TriAPX.Patch.Single.meetsBack
#print axioms TriAPX.Patch.Single.insertSize
#print axioms TriAPX.Patch.Single.insertMark
#print axioms TriAPX.Patch.Single.insertDisk
#print axioms TriAPX.Patch.Single.insertRetained
#check TriAPX.Patch.Single.insertEnds
#check TriAPX.Patch.Single.insertSites
#check TriAPX.Patch.Single.supplyPathDisk
#check TriAPX.Patch.Single.insertLen
#print axioms TriAPX.Patch.Single.sweptLen
#print axioms TriAPX.Patch.Single.sweepEnd
#print axioms TriAPX.Patch.Single.sweptRead
#print axioms TriAPX.Patch.Single.sweptDisk
#print axioms TriAPX.Patch.Dimensions.wallMark
#print axioms TriAPX.Patch.Single.sweptMark
#print axioms TriAPX.Patch.Single.middleLen
#print axioms TriAPX.Patch.Single.middleSites
#print axioms TriAPX.Patch.Single.middleMark
#print axioms TriAPX.Patch.Single.middleDisk
#check TriAPX.Patch.Single.middleEnds
#check TriAPX.Patch.Single.middleClock
#check TriAPX.Patch.Single.sweptInside
#print axioms TriAPX.Patch.Dimensions.wallRoom
#print axioms TriAPX.Patch.Dimensions.wallRead
#print axioms TriAPX.Patch.Dimensions.returnSites
#print axioms TriAPX.Patch.Dimensions.returnLen
#print axioms TriAPX.Patch.Dimensions.returnRead
#print axioms TriAPX.Patch.Dimensions.outwardSites
#print axioms TriAPX.Patch.Dimensions.outwardLen
#print axioms TriAPX.Patch.Dimensions.outwardRead
#check TriAPX.Patch.Dimensions.outwardEnds
#check TriAPX.Patch.Dimensions.returnEnds
#check TriAPX.Patch.Dimensions.eastClock
#check TriAPX.Patch.Dimensions.westClock
#print axioms TriAPX.Patch.Dimensions.farLen
#print axioms TriAPX.Patch.Dimensions.farSites
#print axioms TriAPX.Patch.Dimensions.incomingClock
#print axioms TriAPX.Patch.Dimensions.outgoingClock
#print axioms TriAPX.Patch.Dimensions.overheadClock
#print axioms TriAPX.Patch.Dimensions.guardRead
#print axioms TriAPX.Patch.Dimensions.guardLen
#print axioms TriAPX.Patch.Dimensions.northEnds
#print axioms TriAPX.Patch.Dimensions.southEnds
#print axioms TriAPX.Patch.Dimensions.northInner
#print axioms TriAPX.Patch.Dimensions.southInner
#print axioms TriAPX.Patch.Dimensions.northOuter
#print axioms TriAPX.Patch.Dimensions.southOuter
#check TriAPX.Patch.Dimensions.farClock
#check TriAPX.Patch.Dimensions.guardOne
#check TriAPX.Patch.Dimensions.guardEdge
#print axioms TriAPX.Patch.Outline.beforeExit
#print axioms TriAPX.Patch.Outline.initialJoint
#print axioms TriAPX.Patch.Outline.allJoint
#print axioms TriAPX.Patch.Outline.clearance
#print axioms TriAPX.Patch.Tour.length
#print axioms TriAPX.Patch.Tour.readGuard
#print axioms TriAPX.Patch.Dimensions.fill
#print axioms TriAPX.Patch.Dimensions.scene
#print axioms TriAPX.Patch.Dimensions.filledUpper
#print axioms TriAPX.Patch.Single.tourMark
#print axioms TriAPX.Patch.Single.tourTraces
#print axioms TriAPX.Patch.Single.tourDisk
#print axioms TriAPX.Patch.Single.tourDrawing
#check TriAPX.Patch.Single.tourScene
#check TriAPX.Patch.Anchors.Insert.margin
#print axioms TriAPX.Patch.Tour.placedBounds
#print axioms TriAPX.Patch.Tour.crown
#print axioms TriAPX.Patch.Schedule.Space.cost
#print axioms TriAPX.Patch.Single.realize
#print axioms TriAPX.Patch.Single.releasedCost
#print axioms TriAPX.Patch.Single.cost
#print axioms TriAPX.Patch.Single.perfect
#print axioms TriAPX.Patch.Single.completeness
#print axioms TriAPX.Patch.GapParameters.yes
#print axioms TriAPX.Patch.GapParameters.separation
#print axioms TriAPX.Patch.GapParameters.distinguish
#print axioms TriAPX.Patch.GapParameters.recover
#check TriAPX.Patch.Single.cost
#check TriAPX.Patch.GapParameters.separation
#check TriAPX.Patch.GapParameters.recover
#print axioms TriAPX.Incidence.hits
#print axioms TriAPX.Plan.Layout.localized
#print axioms TriAPX.Formula.demanded
#print axioms TriAPX.Formula.sameLevel
#print axioms TriAPX.Formula.diskCount
#print axioms TriAPX.Formula.includeDisk
#print axioms TriAPX.Coloring.rankIndex
#print axioms TriAPX.Coloring.equal
#print axioms TriAPX.Coloring.repeatAt
#print axioms TriAPX.Level.slice
#print axioms TriAPX.Plan.Layout.colored
#check TriAPX.Plan.Layout.colored
#print axioms TriAPX.DiskLabels.splitColor
#print axioms TriAPX.DiskLabels.Series.painted
#print axioms TriAPX.Patch.Single.perLevel
#print axioms TriAPX.Patch.Single.unchanged
#print axioms TriAPX.Patch.Single.paletteEq
#print axioms TriAPX.Patch.GapParameters.tagBound
#print axioms TriAPX.Patch.GapParameters.inventory
#print axioms TriAPX.Patch.GapParameters.cost
#print axioms TriAPX.Patch.GapParameters.simultaneous
#print axioms TriAPX.Weights.tailBound
#print axioms TriAPX.Weights.smallLoss
#print axioms TriAPX.Weights.fromFold
#print axioms TriAPX.Weights.population
#print axioms TriAPX.CopyIndex.ordered
#print axioms TriAPX.CopyIndex.fiber
#print axioms TriAPX.FormulaCopies.disjoint
#print axioms TriAPX.FormulaCopies.bounded
#print axioms TriAPX.FormulaCopies.prefixSat
#print axioms TriAPX.FormulaCopies.sumBound
#print axioms TriAPX.FormulaCopies.goodCopy
#print axioms TriAPX.Batch.balanced
#print axioms TriAPX.Batch.populated
#print axioms TriAPX.Patch.GapParameters.weightedLoss
#print axioms TriAPX.Patch.GapParameters.weighted
#print axioms TriAPX.Patch.GapParameters.batchWord
#print axioms TriAPX.Patch.GapParameters.batchShape
#print axioms TriAPX.Patch.GapParameters.candidate
#print axioms TriAPX.Patch.GapParameters.good
#check TriAPX.Patch.GapParameters.cost
#check TriAPX.Patch.GapParameters.simultaneous
#check TriAPX.Patch.GapParameters.good
#print axioms TriAPX.Source.Ratio.exceeds
#print axioms TriAPX.Source.Ratio.earlier
#print axioms TriAPX.Source.Ratio.sufficient
#print axioms TriAPX.Source.Task.compareSpec
#print axioms TriAPX.Source.Task.selected
#print axioms TriAPX.Source.Task.guarantee
#print axioms TriAPX.Source.Task.included
#print axioms TriAPX.Source.Task.feasibleOutput
#print axioms TriAPX.Source.Task.transfer
#check TriAPX.Source.Task.transfer
#print axioms TriAPX.Source.contracts
#print axioms TriAPX.Source.exactRecovery
#print axioms TriAPX.Source.amplifyGap
#print axioms TriAPX.Source.Packet.degree
#print axioms TriAPX.Source.Packet.complete
#print axioms TriAPX.Source.Packet.loss
#print axioms TriAPX.Source.Rows.loss
#print axioms TriAPX.Source.Ternary.separation
#print axioms TriAPX.Source.Ternary.solution
#print axioms TriAPX.Source.Decision.gapAtCeiling
#print axioms TriAPX.Source.Decision.witness
#print axioms TriAPX.Source.Decision.test
#check TriAPX.Source.Decision.gapAtCeiling
#check TriAPX.Source.Decision.witness
#check TriAPX.Source.Decision.test
#print axioms TriAPX.Source.Family.found
#print axioms TriAPX.Source.Family.conversion
#print axioms TriAPX.Patch.GapParameters.fits
#print axioms TriAPX.Transfer.machines
#print axioms TriAPX.Transfer.transfer
#print axioms TriAPX.Binary.recovers
#print axioms TriAPX.Binary.performance
#print axioms TriAPX.Binary.bits_word
#print axioms TriAPX.Binary.size_bound
#print axioms TriAPX.Binary.correct
#print axioms TriAPX.Binary.mathematical
#check TriAPX.Transfer.transfer
#check TriAPX.Binary.performance
#check TriAPX.Binary.mathematical
#print axioms TriAPX.Decision.verifier
#print axioms TriAPX.Decision.Verifier.algorithm
#print axioms TriAPX.Decision.Verifier.threshold
#print axioms TriAPX.Decision.Verifier.equivalent
#print axioms TriAPX.Decision.Verifier.generate
#print axioms TriAPX.Decision.Verifier.amplify
#print axioms TriAPX.Decision.Verifier.limited
#print axioms TriAPX.Source.Packet.write
#print axioms TriAPX.Decision.Verifier.write
#print axioms TriAPX.Decision.sortedHard
#print axioms TriAPX.Patch.Single.exactCeiling
#print axioms TriAPX.Decision.source
#print axioms TriAPX.Decision.of_word_time
#check TriAPX.Decision.sortedHard
#check TriAPX.Decision.source
#check TriAPX.Decision.of_word_time
#print axioms TriAPX.Program.Check.some
#print axioms TriAPX.Program.Scan.indexed
#print axioms TriAPX.Program.hit
#print axioms TriAPX.Program.Scan.write
#print axioms TriAPX.Program.Scan.inlay
#print axioms TriAPX.Program.Scan.Frames.joint
#print axioms TriAPX.Program.Scan.host
#print axioms TriAPX.Program.Clock.write
#print axioms TriAPX.Program.decision
#check TriAPX.Program.Scan.write
#check TriAPX.Program.Clock.write
#check TriAPX.Program.decision
#print axioms TriAPX.Program.Signed.mul
#print axioms TriAPX.Program.Signed.half
#print axioms TriAPX.Program.Ready.active
#print axioms TriAPX.Program.Ready.columns
#print axioms TriAPX.Program.decisionSizes
#print axioms TriAPX.Program.Sizes.radius
#print axioms TriAPX.Program.Signed.sum
#print axioms TriAPX.Program.Rows.horizontal
#print axioms TriAPX.Program.Rows.Times.scan
#print axioms TriAPX.Program.Sizes.sweep
#print axioms TriAPX.Program.Sizes.schedule
#check TriAPX.Program.decisionSizes
#check TriAPX.Program.Sizes.schedule
#check TriAPX.Program.Rows.Times.scan
#print axioms TriAPX.Spine.clock_sum
#print axioms TriAPX.Program.RackData.text
#print axioms TriAPX.Program.Sizes.frames
#print axioms TriAPX.Program.decisionFrames
#print axioms TriAPX.Program.diskScan
#print axioms TriAPX.Program.decisionCatalog
#check TriAPX.Program.decisionFrames
#check TriAPX.Program.decisionCatalog
#print axioms TriAPX.Code.first_iff
#print axioms TriAPX.Program.ShortLength.pass
#print axioms TriAPX.Program.ShortLength.apart
#print axioms TriAPX.Program.ShortLength.table
#print axioms TriAPX.Program.labelTime
#print axioms TriAPX.Program.Sizes.total
#print axioms TriAPX.Program.patch
#check TriAPX.Program.labelTime
#check TriAPX.Program.patch
#print axioms TriAPX.Program.rowProfile
#print axioms TriAPX.Program.RailTime.finish
#print axioms TriAPX.Program.assembleClock
#print axioms TriAPX.Program.Inventory.rail
#print axioms TriAPX.Program.decisionRail
#print axioms TriAPX.Program.decisionPatch
#print axioms TriAPX.Program.decisionAnchors
#check TriAPX.Program.decisionPatch
#check TriAPX.Program.decisionAnchors
#print axioms TriAPX.Program.keysBefore
#print axioms TriAPX.Program.Ready.core
#print axioms TriAPX.Program.RunTime.start
#print axioms TriAPX.Program.Drawing.query
#print axioms TriAPX.Program.Drawing.clock
#print axioms TriAPX.Program.Drawing.write
#print axioms TriAPX.Program.decisionWord
#print axioms TriAPX.Decision.fixedGap
#check TriAPX.Program.Drawing.write
#check TriAPX.Program.decisionWord
#check TriAPX.Decision.fixedGap
#print axioms TriAPX.Program.ParameterBound.power
#print axioms TriAPX.Program.Counts.product
#print axioms TriAPX.Program.BatchTime.copies
#print axioms TriAPX.Program.CopyTime.number
#print axioms TriAPX.Program.CopyTime.extract
#print axioms TriAPX.Program.BatchTime.ready
#print axioms TriAPX.Transfer.familyTime
#print axioms TriAPX.Transfer.packed
#check TriAPX.Transfer.familyTime
#check TriAPX.Transfer.packed
#print axioms TriAPX.Program.sameUser
#print axioms TriAPX.Program.levelTime
#print axioms TriAPX.Program.rankColor
#print axioms TriAPX.Program.BatchTime.drawing
#print axioms TriAPX.Binary.targetFast
#print axioms TriAPX.Binary.targetPoly
#print axioms TriAPX.Binary.targetUniform
#print axioms TriAPX.Binary.effective
#print axioms TriAPX.Binary.of_solution_time
#check TriAPX.Binary.targetUniform
#check TriAPX.Binary.targetPoly
#check TriAPX.Binary.of_solution_time
#print axioms TriAPX.Program.Reading.original
#print axioms TriAPX.Program.Reading.copy
#print axioms TriAPX.Program.nested
#print axioms TriAPX.Transfer.restore_eq
#print axioms TriAPX.Transfer.answerTime
#print axioms TriAPX.Transfer.choicesTime
#print axioms TriAPX.Transfer.readTime
#print axioms TriAPX.Binary.parseRows
#print axioms TriAPX.Binary.pathTime
#print axioms TriAPX.Binary.accepts
#print axioms TriAPX.Binary.decodeTime
#print axioms TriAPX.Binary.coordsTime
#print axioms TriAPX.Binary.validTime
#print axioms TriAPX.Binary.solution_of_decoder
#print axioms TriAPX.Binary.of_decoder
#check TriAPX.Transfer.readTime
#check TriAPX.Binary.decodeTime
#check TriAPX.Binary.solution_of_decoder
#check TriAPX.Binary.of_decoder
#print axioms TriAPX.Program.endRewind
#print axioms TriAPX.Program.Letters.rootTime
#print axioms TriAPX.Program.Pool.pick
#print axioms TriAPX.Program.Observation.loss
#print axioms TriAPX.Program.Observation.scan
#print axioms TriAPX.Program.Spliced.rim
#print axioms TriAPX.Program.RimTime.center
#print axioms TriAPX.Program.RimTime.chart
#print axioms TriAPX.Program.Reference.bit
#print axioms TriAPX.Program.Drawing.varIndex
#print axioms TriAPX.Program.decode_of_times
#print axioms TriAPX.Program.of_times
#check TriAPX.Program.Reference.bit
#check TriAPX.Program.decode_of_times
#check TriAPX.Program.of_times
#print axioms TriAPX.Program.frameTimes
#print axioms TriAPX.Program.Visits.locate
#print axioms TriAPX.Program.InsertTime.gate
#print axioms TriAPX.Program.gateTimes
#print axioms TriAPX.Program.decoderTime
#print axioms TriAPX.Binary.solutionFast
#print axioms TriAPX.Binary.machines
#print axioms TriAPX.Binary.compare
#print axioms TriAPX.Binary.unrestricted
#print axioms TriAPX.Binary.apxHard
#print axioms TriAPX.Decision.fixedGap
#print axioms TriAPX.hardness
#check TriAPX.Program.decoderTime
#check TriAPX.Binary.solutionFast
#check TriAPX.Binary.machines
#check TriAPX.Binary.compare
#check TriAPX.Binary.unrestricted
#check TriAPX.Binary.apxHard
#check TriAPX.Decision.fixedGap
#check TriAPX.hardness

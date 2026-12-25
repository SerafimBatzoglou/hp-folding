import FccHP
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit the axiom closure of every local declaration, including generated
    and private helpers. Count explicit theorems separately in the handoff. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules := NameSet.empty
  let mut used := NameSet.empty
  for (name, _) in env.constants do
    let some ix := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[ix.toNat]!
    if (`FccHP).isPrefixOf modName then
      modules := modules.insert modName
      total := total + 1
      for ax in ← Lean.collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError m!"Unapproved dependency {ax} in {modName}, declaration {name}"
        used := used.insert ax
  if total == 0 then throwError "FccHP modules missing"
  -- A missing root import would otherwise silently omit that file.
  for entry in ← (System.FilePath.mk "FccHP").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Missing module stem"
      let modName := Name.str `FccHP stem
      unless modules.contains modName do
        throwError m!"No audited declarations from {entry.path}. Check the root import."
  logInfo m!"Checked {total} declarations in {modules.toList}. Axioms {used.toList}."

#print axioms FccHP.Fold.sum_mates
#print axioms FccHP.best_exists
#print axioms FccHP.shared_bound
#print axioms FccHP.Fold.Good.covers
#print axioms FccHP.Fold.Good.double
#print axioms FccHP.Fold.budget
#print axioms FccHP.Fold.bad_score
#print axioms FccHP.Approx.budget
#check FccHP.Fold.budget
#check FccHP.Fold.bad_score
#check FccHP.Approx.budget
#print axioms FccHP.Fold.no_two_marks
#print axioms FccHP.Fold.no_balanced
#print axioms FccHP.Fold.Clear.types
#print axioms FccHP.Fold.Clear.bend
#check FccHP.Fold.no_balanced
#check FccHP.Fold.Clear.types
#check FccHP.Fold.Clear.bend
#print axioms FccHP.Frame.exists_frame
#print axioms FccHP.Fold.bend_step
#print axioms FccHP.Fold.Row.advance
#print axioms FccHP.Fold.zone_bound
#print axioms FccHP.Fold.outside_zone_patch
#check FccHP.Fold.outside_zone_patch
#print axioms FccHP.Fold.Row.interior
#print axioms FccHP.Fold.Half.project
#print axioms FccHP.Fold.Patch.contains
#print axioms FccHP.Fold.bend_component
#print axioms FccHP.Fold.interface
#check FccHP.Fold.interface
#print axioms FccHP.Fold.Paired.center
#print axioms FccHP.Fold.axial_reach
#print axioms FccHP.Fold.anchor
#print axioms FccHP.Fold.chart_at
#check FccHP.Fold.chart_at
#print axioms FccHP.Fold.BendAt.fixed
#print axioms FccHP.Fold.hop_back
#print axioms FccHP.Fold.hop_flip
#print axioms FccHP.Fold.rank_unique
#print axioms FccHP.Fold.sparse_bound
#print axioms FccHP.Frame.basis
#print axioms FccHP.Fold.Rich.cross
#print axioms FccHP.Fold.Join.connect
#print axioms FccHP.Fold.frontExceptions_bound
#print axioms FccHP.Fold.alignment
#print FccHP.Fold.BendAt
#print FccHP.Fold.Aligned
#check FccHP.Fold.frontExceptions_bound
#check FccHP.Fold.alignment
#print axioms FccHP.Fold.BendSite.edge
#print axioms FccHP.Fold.Aligned.charts
#print axioms FccHP.Fold.fronts
#print FccHP.Fold.BendSite
#check FccHP.Fold.fronts
#print axioms FccHP.Fold.stripZone_bound
#print axioms FccHP.Fold.stripZone_clean
#print axioms FccHP.Fold.nearby_parallel
#check FccHP.Fold.stripZone_bound
#check FccHP.Fold.nearby_parallel
#print axioms FccHP.Fold.Clean.degree_le_three
#print axioms FccHP.Fold.Flat.plane
#print axioms FccHP.Fold.Flat.parallel
#print axioms FccHP.Fold.Interior.plane
#print axioms FccHP.segment_count
#print axioms FccHP.Fold.prefix_path
#print axioms FccHP.Fold.prefix_levels
#print axioms FccHP.Fold.flat_capacity
#print axioms FccHP.Fold.bend_near
#print axioms FccHP.Fold.center_parallel
#print FccHP.Center
#print FccHP.Prefix
#print FccHP.prefixSeeds
#check FccHP.Fold.bend_near
#check FccHP.Fold.center_parallel
#print axioms FccHP.Fold.Uniform.project
#print axioms FccHP.Fold.Parallel.run
#print axioms FccHP.Fold.center_run
#print axioms FccHP.Fold.width
#print FccHP.Fold.Interior
#print FccHP.Fold.Exit
#print FccHP.Fold.RunAt
#print FccHP.Fold.Parallel
#check FccHP.Fold.width
#print axioms FccHP.Fold.stripDiscard_bound
#print axioms FccHP.Fold.Region.fill
#print axioms FccHP.Frame.grid_eq
#print axioms FccHP.Fold.Uniform.sweep
#print axioms FccHP.Fold.Region.assemble
#print axioms FccHP.Fold.local_slab
#print FccHP.Fold.Slab
#print FccHP.Fold.Column
#check FccHP.Fold.local_slab
#print axioms FccHP.Fold.Slab.bottom
#print axioms FccHP.Fold.Panel.unique
#print axioms FccHP.Fold.Panel.step
#print axioms FccHP.Fold.Panel.peak_mark
#print axioms FccHP.Fold.Panel.valley_mark
#check FccHP.Fold.Panel.step
#print axioms FccHP.congestion
#print axioms FccHP.Fold.Panel.uses
#print axioms FccHP.Fold.capacity
#print axioms FccHP.Fold.Slab.neighbor
#print axioms FccHP.LongTip.touching
#print axioms FccHP.Fold.tip_capacity
#print axioms FccHP.Fold.Slab.h_rows
#print axioms FccHP.Fold.Slab.peak_row
#print axioms FccHP.Fold.Slab.isolate
#print axioms FccHP.Fold.Strip.peaks
#print axioms FccHP.Fold.marker_patch
#print FccHP.LongTip
#print FccHP.Regular
#print FccHP.rowSeeds
#print FccHP.Fold.Marker
#print FccHP.Fold.InRows
#check FccHP.Fold.marker_patch
#print axioms FccHP.Fold.Panel.barrier
#print axioms FccHP.Fold.Panel.no_three
#print axioms FccHP.Fold.Strip.orientation
#print axioms FccHP.Fold.Oriented.valley_near
#print axioms FccHP.Fold.Oriented.common
#print axioms FccHP.Fold.Oriented.normalize
#print axioms FccHP.Fold.Rising.pattern
#print axioms FccHP.Fold.Rising.launches
#print axioms FccHP.Fold.oriented_patch
#print FccHP.Attached
#print FccHP.faceSeeds
#check FccHP.Fold.Rising.launches
#check FccHP.Fold.oriented_patch
#print axioms FccHP.Fold.Strip.locate_center
#print axioms FccHP.Fold.Rising.top_two
#print axioms FccHP.Fold.Rising.bottom_two
#print axioms FccHP.Fold.Rising.mandatory_in
#print axioms FccHP.Fold.Rising.segment
#print FccHP.Fold.Rising.mandatory
#check FccHP.Fold.Rising.segment
#print axioms FccHP.Fold.Panel.travel
#print axioms FccHP.Fold.Panel.clock_step
#print axioms FccHP.Fold.Rising.strip_clocks
#print axioms FccHP.Fold.Rising.top_span
#print axioms FccHP.Fold.Rising.bottom_span
#print axioms FccHP.Fold.Rising.top_confined
#print axioms FccHP.Fold.Rising.bottom_confined
#print axioms FccHP.Fold.Rising.top_exact
#print axioms FccHP.Fold.Rising.bottom_exact
#print FccHP.Fold.Panel.ByPairs
#check FccHP.Fold.Rising.top_exact
#check FccHP.Fold.Rising.bottom_span
#print axioms FccHP.Piece.unique
#print axioms FccHP.Fold.center_bounded
#print axioms FccHP.Fold.Panel.to_finish
#print axioms FccHP.Fold.Bounded.finish_center
#print axioms FccHP.Fold.Bounded.density
#print axioms FccHP.Fold.bounded_patch
#print FccHP.Piece
#print FccHP.Complete
#check FccHP.Fold.bounded_patch
#print axioms FccHP.Fold.Panel.band_card
#print axioms FccHP.Fold.Panel.capacity_bound
#print axioms FccHP.Fold.Bounded.stray_bound
#print axioms FccHP.Fold.Bounded.top_crossing
#print axioms FccHP.Fold.Bounded.bottom_crossing
#print axioms FccHP.Piece.excess
#print axioms FccHP.Fold.Bounded.top_census
#print axioms FccHP.Fold.Bounded.bottom_census
#print axioms FccHP.Fold.Panel.Census.width
#print FccHP.Fold.Corridor
#print FccHP.Fold.Panel.Census
#check FccHP.Fold.Bounded.top_census
#check FccHP.Fold.Bounded.bottom_census
#print axioms FccHP.Fold.Panel.Census.missing_bound
#print axioms FccHP.Fold.Bounded.tip_count
#print axioms FccHP.Fold.Bounded.center_count
#print axioms FccHP.Fold.Bounded.alternatives
#print axioms FccHP.Fold.Bounded.two_faces
#print axioms FccHP.Fold.Bounded.local_clock
#print axioms FccHP.Fold.receives_few
#print axioms FccHP.Fold.strip_length
#print axioms FccHP.Fold.length_theorem
#print FccHP.Unequal
#print FccHP.Fold.Panel.Traverses
#print FccHP.Fold.Bounded.Correct
#print FccHP.Fold.Bounded.Both
#print FccHP.Fold.Clocked
#check FccHP.Fold.strip_length
#check FccHP.Fold.length_theorem
#print axioms FccHP.Fold.Rising.compare
#print axioms FccHP.Fold.Ray.forward
#print axioms FccHP.Fold.Ray.width_eq
#print axioms FccHP.Fold.Rising.upper_ray
#print axioms FccHP.Fold.Rising.lower_ray
#print axioms FccHP.Fold.Panel.Coordinates.equiv
#print axioms FccHP.Fold.View.transfer
#print axioms FccHP.Fold.Bounded.shared_clock
#print axioms FccHP.Fold.Clocked.observed
#print axioms FccHP.Fold.Bounded.sees
#print axioms FccHP.Fold.common_length
#print FccHP.Fold.Sight
#print FccHP.Fold.CommonClock
#check FccHP.Fold.common_length
#print axioms FccHP.Fold.strip_length_at
#print axioms FccHP.Fold.Sole.parallel
#print axioms FccHP.Fold.Sole.opposite
#print axioms FccHP.Fold.Panel.pp_join
#print axioms FccHP.Fold.Bounded.present
#print axioms FccHP.Fold.Gate.offsets
#print axioms FccHP.Fold.Ready.join
#print axioms FccHP.Fold.pp_length
#print FccHP.Fold.Gate
#print FccHP.Fold.Panel.Offset
#print FccHP.Fold.Ready
#check FccHP.Fold.Ready.join
#check FccHP.Fold.pp_length
#print axioms FccHP.Fold.Bounded.invert
#print axioms FccHP.Fold.Crest.separation
#print axioms FccHP.Fold.Contact.align
#print axioms FccHP.Fold.Facing.order
#print axioms FccHP.Fold.Facing.adjacent
#print axioms FccHP.Fold.Facing.receive
#print axioms FccHP.Fold.Dock.join
#print axioms FccHP.Fold.Dock.second
#print axioms FccHP.Fold.Dock.consecutive
#print axioms FccHP.Fold.run_order
#print axioms FccHP.Fold.Dock.physical_join
#print FccHP.Fold.Dock
#print FccHP.Fold.Dock.Cross
#print FccHP.Fold.Dock.Landing
#check FccHP.Fold.Facing.adjacent
#check FccHP.Fold.Dock.consecutive
#check FccHP.Fold.run_order
#check FccHP.Fold.Dock.physical_join
#print axioms FccHP.Fold.Dock.predecessor
#print axioms FccHP.Fold.Dock.source_row
#print axioms FccHP.Fold.Dock.same_row
#print axioms FccHP.Fold.Dock.consecutive_sources
#print axioms FccHP.Tag.labels_unique
#print axioms FccHP.Tag.Guard.no_flip
#print axioms FccHP.Tag.Guard.orientation
#print axioms FccHP.Tag.Guard.phase
#print axioms FccHP.Tag.Guard.crossing
#print axioms FccHP.Alphabet.seven
#print axioms FccHP.Alphabet.Leg.unequal
#print axioms FccHP.Alphabet.Leg.join
#print FccHP.Tag.Correspond
#print FccHP.Alphabet.Programmed
#check FccHP.Fold.Dock.consecutive_sources
#check FccHP.Tag.Guard.no_flip
#check FccHP.Tag.Guard.crossing
#check FccHP.Alphabet.Leg.join
#print axioms FccHP.Tag.Guard.comparison_iff
#print axioms FccHP.Fold.Dock.Then.observe
#print axioms FccHP.Fold.Post.read
#print axioms FccHP.Fold.Post.prev_unique
#print axioms FccHP.Fold.Post.Link.order
#print axioms FccHP.Fold.Active.post
#print axioms FccHP.Fold.Post.before
#print axioms FccHP.Fold.Post.forced
#print axioms FccHP.Fold.Post.orientation
#print axioms FccHP.Fold.Post.reversal_iff
#print axioms FccHP.Fold.Post.classify
#print axioms FccHP.Fold.sync
#print axioms FccHP.Fold.Post.axial
#print axioms FccHP.Fold.Post.advance_wide
#print axioms FccHP.Fold.Post.Link.interval
#print axioms FccHP.Fold.Post.Link.translate
#print FccHP.Fold.Post
#print FccHP.Fold.Dock.Then
#print FccHP.Fold.Active
#print FccHP.Fold.Local
#print FccHP.Fold.Synchronized
#check FccHP.Fold.Post.Link.order
#check FccHP.Fold.Post.orientation
#check FccHP.Fold.Post.reversal_iff
#check FccHP.Fold.sync
#check FccHP.Fold.Post.Link.translate
#print axioms FccHP.Fold.Contact.unique_row
#print axioms FccHP.Fold.PPBond.unique
#print axioms FccHP.Fold.Local.pp
#print axioms FccHP.Fold.AtGate.candidates
#print axioms FccHP.Fold.Matched.options
#print axioms FccHP.Fold.tile
#print axioms FccHP.Fold.Cut.order
#print axioms FccHP.Fold.Cut.count
#print axioms FccHP.Fold.Post.facing_line
#print axioms FccHP.Fold.Post.cut
#print axioms FccHP.Fold.Cut.skew
#print axioms FccHP.Fold.Cut.straight_match
#print axioms FccHP.Fold.Cut.straight_inverse
#print axioms FccHP.Fold.AlignedPair.order
#print axioms FccHP.Fold.PairedTurn.order
#print axioms FccHP.Fold.row_windows
#print FccHP.Fold.PPBond
#print FccHP.Fold.Cut
#print FccHP.Fold.Tiled
#print FccHP.Fold.Window
#check FccHP.Fold.Cut.skew
#check FccHP.Fold.Cut.straight_match
#check FccHP.Fold.Cut.straight_inverse
#check FccHP.Fold.Cut.count
#check FccHP.Fold.row_windows
#print axioms FccHP.Fold.Post.sample_order
#print axioms FccHP.Fold.Post.translation
#print axioms FccHP.Fold.Post.aligned_iff
#print axioms FccHP.Fold.Cut.rigid
#print axioms FccHP.Fold.Post.facing_post
#print axioms FccHP.Alphabet.Connects.unique
#print axioms FccHP.Fold.Section.transfer
#print axioms FccHP.Fold.Transition.count
#print axioms FccHP.Fold.Transition.advance
#print axioms FccHP.Fold.Post.next_section
#print axioms FccHP.Fold.Post.channel
#print axioms FccHP.Fold.channels
#print axioms FccHP.Fold.Channel.phase
#print axioms FccHP.Fold.Channel.interior
#print axioms FccHP.Fold.packet_channels
#print FccHP.Fold.Transition
#print FccHP.Fold.Channel
#check FccHP.Fold.Post.aligned_iff
#check FccHP.Fold.Transition.count
#check FccHP.Fold.packet_channels
#print axioms FccHP.Fold.Cut.read_step
#print axioms FccHP.Fold.Channel.entry
#print axioms FccHP.Fold.Channel.separation
#print axioms FccHP.Fold.Channel.excursion
#print axioms FccHP.Fold.Channel.recover_block
#print axioms FccHP.Fold.Channel.solid
#print axioms FccHP.Fold.Channel.track
#print axioms FccHP.Fold.Channel.persists
#print axioms FccHP.Fold.Channel.one_right
#print axioms FccHP.Fold.Channel.one_left
#print axioms FccHP.Fold.Packet.neighbor
#print axioms FccHP.Fold.Packet.reference
#print axioms FccHP.Fold.ChannelsAt.packet
#print FccHP.Alphabet.Pass
#print FccHP.Alphabet.Excursion
#print FccHP.Alphabet.Strand
#print FccHP.Fold.Contiguous
#print FccHP.Fold.Packet
#check FccHP.Fold.Channel.excursion
#check FccHP.Fold.Channel.persists
#check FccHP.Fold.Packet.reference
#check FccHP.Fold.ChannelsAt.packet
#print axioms FccHP.Fold.Cut.anchored
#print axioms FccHP.Fold.TurnProbe.unique
#print axioms FccHP.Fold.Cut.probe
#print axioms FccHP.Fold.Channel.reverse_probe
#print axioms FccHP.Fold.Packet.donation
#print axioms FccHP.Seven.compare_bits
#print axioms FccHP.Seven.recover_bits
#print axioms FccHP.Fold.Packet.two
#print axioms FccHP.Fold.Packet.comparison
#print axioms FccHP.Fold.Schedule.no_reuse
#print axioms FccHP.Fold.compare_packets
#print FccHP.Fold.TurnProbe
#print FccHP.Fold.DonorsAt
#print FccHP.Fold.Schedule
#print FccHP.Seven.Comparison
#print FccHP.Fold.Compares
#check FccHP.Fold.Packet.donation
#check FccHP.Fold.Schedule.no_reuse
#check FccHP.Fold.compare_packets
#print axioms FccHP.Alphabet.visit_flip
#print axioms FccHP.VisitAt.legs
#print axioms FccHP.VisitAt.edge_iff
#print axioms FccHP.VisitAt.programmed
#print axioms FccHP.VisitAt.inspect
#print axioms FccHP.Alphabet.Legal.cost
#print axioms FccHP.Alphabet.assemble_seeds
#print axioms FccHP.Alphabet.visit_h
#print axioms FccHP.Seven.statistics
#print FccHP.Alphabet.visit
#print FccHP.Alphabet.Legal
#print FccHP.Seven.write
#check FccHP.VisitAt.edge_iff
#check FccHP.Alphabet.assemble_seeds
#check FccHP.Seven.statistics
#print axioms FccHP.Seven.clock_wrap
#print axioms FccHP.Alphabet.Block.triple
#print axioms FccHP.Seven.test_span
#print axioms FccHP.Seven.Outer.gives
#print axioms FccHP.Seven.ac_asks
#print axioms FccHP.Seven.packet_span
#print axioms FccHP.Seven.stream_legal
#print axioms FccHP.Seven.stream_size
#print axioms FccHP.Seven.Family.bounds
#print axioms FccHP.Seven.Family.comparisons
#print FccHP.Seven.testWord
#print FccHP.Seven.Family.lists
#print FccHP.Seven.Family.word
#check FccHP.Seven.Family.bounds
#check FccHP.Seven.Family.comparisons
#print axioms FccHP.HasArm.clock
#print axioms FccHP.Alphabet.render_both
#print axioms FccHP.Seven.Scan.append
#print axioms FccHP.Seven.Loop.excursion
#print axioms FccHP.Seven.decode_packet
#print axioms FccHP.Seven.test_cut
#print axioms FccHP.Seven.packet_cut
#print axioms FccHP.Seven.read_packet
#print axioms FccHP.Seven.Record.strand
#print FccHP.Seven.Scan
#print FccHP.Seven.TestData
#print FccHP.Seven.Record
#check FccHP.Seven.read_packet
#check FccHP.Seven.Record.reference
#check FccHP.Seven.Record.distinct
#print axioms FccHP.divide_group
#print axioms FccHP.Seven.Family.idle_suffix
#print axioms FccHP.Seven.first_row
#print axioms FccHP.Seven.Family.layout
#print axioms FccHP.Seven.Family.Book.donor
#print axioms FccHP.Seven.Family.Book.schedule
#print axioms FccHP.Seven.Family.exceptions
#print axioms FccHP.Seven.Family.matching
#print FccHP.Seven.Family.Match
#print FccHP.Seven.Family.Loss
#print FccHP.Seven.Family.Layout.Close
#check FccHP.Seven.Family.Book.schedule
#check FccHP.Seven.Family.Layout.Close.between
#check FccHP.Seven.Family.matching
#print axioms FccHP.Enclosed.ports
#print axioms FccHP.Enclosed.port_three
#print axioms FccHP.Fold.TurnProbe.predict
#print axioms FccHP.Seven.EdgeGroup.startAt_eq
#print axioms FccHP.Seven.Family.centerStart_eq
#print axioms FccHP.Seven.Placed.find_tip
#print axioms FccHP.Seven.Family.Book.lookup_paid
#print axioms FccHP.Seven.Family.Book.candidate_paid
#print axioms FccHP.Seven.Family.recovery
#print FccHP.Seven.Family.lookup
#print FccHP.Seven.Family.candidate
#print FccHP.Seven.Family.Recovered
#check FccHP.Seven.Family.recovery
#print axioms FccHP.Thin.spoiled_le
#print axioms FccHP.Thin.loss
#print axioms FccHP.Tripartite.verified_iff
#print axioms FccHP.Tripartite.phase_packing
#print axioms FccHP.Tripartite.best_packing
#print axioms FccHP.Tripartite.loss
#print axioms FccHP.Tripartite.charge
#print axioms FccHP.Tripartite.compare_names
#print axioms FccHP.Tripartite.valid
#print axioms FccHP.Tripartite.deficit_to_packing
#print axioms FccHP.Tripartite.site_bound
#print axioms FccHP.Tripartite.parents
#print FccHP.Tripartite.Forms
#print FccHP.Tripartite.Packing
#print FccHP.Tripartite.Consistent
#print FccHP.Tripartite.decode
#check FccHP.Tripartite.deficit_to_packing
#check FccHP.Tripartite.stream_count
#check FccHP.Tripartite.site_bound
#check FccHP.Tripartite.parents
#print axioms FccHP.Coding.charge_windows
#print axioms FccHP.Coding.repeat_cost
#print axioms FccHP.Coding.Expands.of_loss
#print axioms FccHP.Coding.clash_count
#print axioms FccHP.Coding.level_bound
#print axioms FccHP.Coding.Large.volume
#print axioms FccHP.Coding.Large.fit
#print axioms FccHP.Coding.Large.code_loss
#print axioms FccHP.Coding.Large.inclusion
#print axioms FccHP.Coding.Budget.step
#print axioms FccHP.Coding.tree
#print axioms FccHP.Tripartite.flags_consistent
#print axioms FccHP.Tripartite.coding_bound
#print axioms FccHP.Tripartite.coded_packing
#print FccHP.Coding.Expands
#print FccHP.Coding.Expansive
#print FccHP.Coding.Large
#print FccHP.Coding.Copies
#print FccHP.Tripartite.Named
#check FccHP.Coding.level_bound
#check FccHP.Coding.tree
#check FccHP.Tripartite.coding_bound
#check FccHP.Tripartite.coded_packing
#print axioms FccHP.Coding.polynomial_matrix_injective
#print axioms FccHP.Coding.recover_array
#print axioms FccHP.Coding.output_count
#print axioms FccHP.Coding.mask_power
#print axioms FccHP.Coding.pv_count
#print axioms FccHP.Coding.powerRep_mod
#print axioms FccHP.Coding.pv_image
#print axioms FccHP.Coding.pv_expands
#print axioms FccHP.Coding.fieldBits_inj
#print axioms FccHP.Coding.Stage.expands
#print axioms FccHP.Coding.stage_exists
#print axioms FccHP.Coding.rules_expand
#print axioms FccHP.Coding.packet_upper
#print axioms FccHP.Coding.height_bound
#print axioms FccHP.Coding.width_upper
#print axioms FccHP.Tripartite.graph_packing
#print axioms FccHP.Tripartite.numbered_length
#print FccHP.Coding.Stage
#print FccHP.Coding.Stage.rule
#check FccHP.Coding.pv_image
#check FccHP.Coding.stages_exist
#check FccHP.Tripartite.numbered_packing
#check FccHP.Tripartite.graph_packing
#check FccHP.Tripartite.numbered_length
#print axioms FccHP.Route.cart_inj
#print axioms FccHP.Route.lattice
#print axioms FccHP.Route.corner
#print axioms FccHP.Route.Connect.join
#print axioms FccHP.Route.roof
#print axioms FccHP.Route.approach
#print axioms FccHP.Route.ranked
#print axioms FccHP.Route.span
#print axioms FccHP.Route.Ready.separate
#print axioms FccHP.Route.Ready.connect
#print axioms FccHP.Route.Leads.disjoint
#print axioms FccHP.Route.Leads.connect
#print axioms FccHP.Route.Valid.realize
#print axioms FccHP.Route.Leads.spacers
#print FccHP.Route.Ready
#print FccHP.Route.Lead
#print FccHP.Route.Leads
#print FccHP.Route.Bridge
#check FccHP.Route.Ready.exterior
#check FccHP.Route.Leads.spacers
#print axioms FccHP.Fold.touched_count
#print axioms FccHP.Fold.degree_budget
#print axioms FccHP.Fold.interior_loss
#print axioms FccHP.Stack.valid_directions
#print axioms FccHP.Stack.Full.degree
#print axioms FccHP.Stack.Full.point
#print axioms FccHP.Stack.target_sum
#print axioms FccHP.Stack.Full.total
#print axioms FccHP.Stack.pairs_card
#print axioms FccHP.Stack.Paired.sub
#print axioms FccHP.Stack.Full.cover
#print axioms FccHP.Stack.stripe_loss
#print FccHP.Stack.Full
#print FccHP.Stack.Paired
#check FccHP.Fold.degree_budget
#check FccHP.Stack.Full.total
#check FccHP.Stack.stripe_loss
#print axioms FccHP.Stack.Grid.key_eq
#print axioms FccHP.Stack.Grid.start_mem
#print axioms FccHP.Stack.Grid.finish_mem
#print axioms FccHP.Stack.Grid.through
#print axioms FccHP.Stack.Grid.turn_start
#print axioms FccHP.Stack.Grid.turn_finish
#print axioms FccHP.Stack.Grid.FilledAround.full
#print axioms FccHP.Stack.Grid.separated
#print axioms FccHP.Stack.Grid.loss
#print axioms FccHP.Stack.Grid.cost
#print FccHP.Stack.Grid
#print FccHP.Stack.Grid.Kept
#print FccHP.Stack.Grid.FilledAround
#check FccHP.Stack.Grid.separated
#check FccHP.Stack.Grid.cost
#print axioms FccHP.Fold.reversed
#print axioms FccHP.Fold.combine
#print axioms FccHP.Stack.Visit.injective
#print axioms FccHP.Stack.Visit.move
#print axioms FccHP.Stack.Visit.Fits.ends
#print axioms FccHP.Stack.Visit.Fits.present
#print axioms FccHP.Stack.Visit.Fits.sites_eq
#print axioms FccHP.Stack.Visit.Fits.black_eq
#print axioms FccHP.Stack.Grid.tiles_disjoint
#print axioms FccHP.Stack.Grid.Traced.one
#print axioms FccHP.Stack.Grid.Traced.negative
#print axioms FccHP.Stack.Grid.Traced.join
#print FccHP.Stack.Grid.Traced
#print FccHP.Stack.Visit.Present
#check FccHP.Stack.Grid.Traced.one
#check FccHP.Stack.Grid.Traced.negative
#check FccHP.Stack.Grid.Traced.join
#print axioms FccHP.Stack.fits_tick
#print axioms FccHP.Stack.Run.append
#print axioms FccHP.Stack.run_forward
#print axioms FccHP.Stack.run_three
#print axioms FccHP.Stack.donate_run
#print axioms FccHP.Stack.borrow_run
#print axioms FccHP.Stack.test_trio
#print axioms FccHP.Stack.trio_packet
#print axioms FccHP.Stack.trio_stream
#print axioms FccHP.Stack.idle_line
#print axioms FccHP.Stack.triangle
#print axioms FccHP.Stack.Trio.split
#print FccHP.Stack.Run
#print FccHP.Stack.Trio
#print FccHP.Stack.Rectangle
#check FccHP.Stack.triangle
#check FccHP.Stack.Trio.split
#print axioms FccHP.Stack.Grid.clear_start
#print axioms FccHP.Stack.Grid.clear_finish
#print axioms FccHP.Route.Spread.leads
#print axioms FccHP.Route.Valid.interior
#print axioms FccHP.Route.Spread.gaps
#print axioms FccHP.Route.Whole.prepend
#print axioms FccHP.Route.assemble_walk
#print axioms FccHP.Route.Spread.assemble
#print axioms FccHP.Stack.board_room
#print axioms FccHP.Stack.Main.low
#print axioms FccHP.Stack.Main.high
#print axioms FccHP.Stack.short_enough
#print axioms FccHP.Stack.Placed.spread
#print axioms FccHP.Stack.Plan.realize
#print axioms FccHP.Stack.Plan.loss
#print FccHP.Stack.Plan
#check FccHP.Stack.Plan.loss
#print axioms FccHP.Stack.entry_exact
#print axioms FccHP.Stack.align_order
#print axioms FccHP.Stack.permute
#print axioms FccHP.Stack.make_even
#print axioms FccHP.Stack.make_tile
#print axioms FccHP.Stack.loc_unique
#print axioms FccHP.Stack.make_array
#print axioms FccHP.Stack.Arrayed.plan
#print axioms FccHP.Stack.Arrayed.spare_count
#print axioms FccHP.Stack.Arrayed.volume
#print axioms FccHP.Stack.InBox.boundary
#print axioms FccHP.Stack.hole_count
#print axioms FccHP.Stack.cost_total
#print axioms FccHP.Tripartite.realization
#print axioms FccHP.Tripartite.reduction_word
#check FccHP.Tripartite.realization
#check FccHP.Tripartite.reduction_word
#print axioms FccHP.Graded.h_bound
#print axioms FccHP.Graded.scaled_allowance
#print axioms FccHP.Graded.scaled_deficit
#print axioms FccHP.Graded.power_budget
#print axioms FccHP.Graded.front
#print axioms FccHP.Graded.tips
#print axioms FccHP.Graded.packets
#print axioms FccHP.Graded.transfer
#print axioms FccHP.Tripartite.graded_word
#print axioms FccHP.Graded.parameter_ok
#print axioms FccHP.Graded.parameter_strict
#print axioms FccHP.Graded.strict_mass
#print axioms FccHP.Tripartite.recoverable_word
#print axioms FccHP.Graded.tail_bound
#print axioms FccHP.Graded.mass_interval
#print axioms FccHP.Graded.total_linear
#print axioms FccHP.Graded.weights
#print axioms FccHP.Tripartite.threshold_word
#check FccHP.Tripartite.graded_word
#check FccHP.Tripartite.threshold_word
#print axioms FccHP.Tripartite.batch_forms
#print axioms FccHP.Tripartite.same_block
#print axioms FccHP.Tripartite.restrict_packing
#print axioms FccHP.Tripartite.merge_packing
#print axioms FccHP.Tripartite.missing_batch
#print axioms FccHP.Tripartite.batch_copies
#print axioms FccHP.Tripartite.listNumber
#print axioms FccHP.Tripartite.edgeNumber
#print axioms FccHP.Tripartite.repeated
#print axioms FccHP.Tripartite.repeated_copies
#print axioms FccHP.Tripartite.pack_prefix
#print axioms FccHP.Tripartite.local_packing
#print axioms FccHP.Tripartite.extract_copy
#print axioms FccHP.Tripartite.prefix_word
#print axioms FccHP.Tripartite.population_poly
#print axioms FccHP.Tripartite.graph_family
#print FccHP.Tripartite.PrefixGuarantee
#check FccHP.Tripartite.graph_family
#print axioms FccHP.Torus.adj_alive
#print axioms FccHP.Torus.propagation
#print axioms FccHP.Torus.exact_phase
#print axioms FccHP.Torus.rim_diagonal
#print axioms FccHP.Torus.rim_vertical
#print axioms FccHP.Torus.rim_horizontal
#print axioms FccHP.Torus.up_count
#print axioms FccHP.Torus.down_count
#print axioms FccHP.Torus.switch
#print axioms FccHP.Torus.rim_value
#print FccHP.Torus.InternalCover
#print FccHP.Torus.Uniform
#check FccHP.Torus.switch
#print axioms FccHP.Torus.dart_inj
#print axioms FccHP.Torus.one_diagonal
#print axioms FccHP.Torus.third
#print axioms FccHP.Torus.shared_iff
#print axioms FccHP.Torus.triangle_iff
#print axioms FccHP.Torus.lower_unique
#print axioms FccHP.Torus.upper_unique
#print axioms FccHP.Torus.different
#print axioms FccHP.Torus.internal_faces
#print axioms FccHP.Torus.boundary_faces
#print axioms FccHP.Torus.slot_facts
#print axioms FccHP.Torus.slot_exists
#print axioms FccHP.Torus.number
#print axioms FccHP.Torus.anchors_size
#print axioms FccHP.Torus.row_inj
#print axioms FccHP.Torus.row_iff
#print axioms FccHP.Torus.graph
#print axioms FccHP.Torus.simple
#print axioms FccHP.Torus.forms_tri
#print axioms FccHP.Torus.Triangle.indices
#print axioms FccHP.Torus.degree
#check FccHP.Torus.internal_faces
#check FccHP.Torus.boundary_faces
#print FccHP.Torus.graph
#check FccHP.Torus.degree
#print axioms FccHP.Torus.packed
#print axioms FccHP.Torus.hole_count
#print axioms FccHP.Torus.broken_count
#print axioms FccHP.Torus.Packed.intact
#print axioms FccHP.Torus.extract_matching
#print axioms FccHP.Torus.missed_bound
#print axioms FccHP.Torus.extract_bound
#print axioms FccHP.Torus.recovery
#print axioms FccHP.Torus.cover_all
#print axioms FccHP.Torus.perfect_packing
#print axioms FccHP.Torus.relative_loss
#print axioms FccHP.Torus.project
#print axioms FccHP.Torus.matching_family
#check FccHP.Torus.recovery
#check FccHP.Torus.perfect_packing
#print FccHP.Torus.Projections
#check FccHP.Torus.matching_family
#print axioms FccHP.Torus.recoverScan_eq
#check FccHP.Torus.recoverScan_eq
#print axioms FccHP.Clause.cycle
#print axioms FccHP.Clause.full
#print axioms FccHP.Clause.bounded
#print axioms FccHP.Clause.perfect
#print axioms FccHP.Clause.consistent
#print axioms FccHP.Clause.recovery
#print axioms FccHP.Clause.relative_loss
#print axioms FccHP.Clause.pick_bound
#print axioms FccHP.Clause.formula_family
#check FccHP.Clause.recovery
#check FccHP.Clause.perfect
#print FccHP.Clause.Guarantee
#check FccHP.Clause.formula_family
#print axioms FccHP.Clause.Split.satisfiable
#print axioms FccHP.Clause.Split.bounded
#print axioms FccHP.Clause.Split.recovery
#print axioms FccHP.Clause.Split.word_bound
#print axioms FccHP.Clause.Split.with_expansion
#print axioms FccHP.Clause.Split.wire_expands
#print axioms FccHP.Clause.Split.from_library
#print axioms FccHP.Expander.pad_cuts
#print axioms FccHP.Expander.all_cuts
#print axioms FccHP.Clause.Split.from_powers
#check FccHP.Clause.Split.recovery
#print FccHP.Clause.Split.Guarantee
#print FccHP.Expander.Cuts
#check FccHP.Clause.Split.from_powers
#print axioms FccHP.Expander.Projections.count
#print axioms FccHP.Expander.moment_rigid
#print axioms FccHP.Expander.small_contracts
#print axioms FccHP.Expander.expansion
#print axioms FccHP.Expander.zig_contracts
#print axioms FccHP.Expander.tower_contracts
#print axioms FccHP.Expander.prime449
#print axioms FccHP.Expander.sequence_cuts
#print axioms FccHP.Clause.Split.cuts
#print axioms FccHP.Clause.Split.unrestricted_family
#check FccHP.Expander.small_rate
#check FccHP.Expander.zig_contracts
#check FccHP.Expander.sequence_cuts
#check FccHP.Clause.Split.cuts
#check FccHP.Clause.Split.unrestricted_family
#print axioms FccHP.Test.perfect
#print axioms FccHP.Test.recovery
#print axioms FccHP.Test.exact_loss
#print axioms FccHP.Test.optimal_flags
#print axioms FccHP.Test.system_family
#print axioms FccHP.Test.Symbols.same_failures
#print axioms FccHP.Test.Symbols.solvable
#print axioms FccHP.Test.Symbols.symbol_family
#check FccHP.Test.recovery
#check FccHP.Test.exact_loss
#check FccHP.Test.system_family
#print FccHP.Test.Symbols.Guarantee
#check FccHP.Test.Symbols.symbol_family
#print axioms FccHP.Protect.distance
#print axioms FccHP.Protect.read_bound
#print axioms FccHP.Protect.Linear.solve_ok
#print axioms FccHP.Protect.feasible
#print axioms FccHP.Protect.identity
#print axioms FccHP.Protect.correct_eq
#print axioms FccHP.Protect.recover
#print axioms FccHP.Protect.prime_info
#print axioms FccHP.Protect.length_bound
#print axioms FccHP.Protect.receive_send
#print axioms FccHP.Protect.recognized
#print axioms FccHP.Protect.recover_valid
#print axioms FccHP.Protect.Tester.recovery
#print axioms FccHP.Protect.from_testers
#check FccHP.Protect.correct_eq
#check FccHP.Protect.recover
#check FccHP.Protect.receive_send
#check FccHP.Protect.recover_valid
#print FccHP.Protect.Tester
#print FccHP.Protect.Guarantee
#check FccHP.Protect.from_testers
#print axioms FccHP.Protect.receive_eq
#check FccHP.Protect.receive_eq
#print axioms FccHP.Table.correction
#print axioms FccHP.Table.additive
#print axioms FccHP.Table.correct_one
#print axioms FccHP.Table.mul_exact
#print axioms FccHP.Table.unique_near
#print axioms FccHP.Table.projects
#print axioms FccHP.Table.penalty
#print axioms FccHP.Table.count
#print axioms FccHP.Table.Locations.exact_loss
#print axioms FccHP.Table.Locations.satisfied
#print axioms FccHP.Table.Locations.violated
#check FccHP.Table.unique_near
#check FccHP.Table.count
#check FccHP.Table.Locations.satisfied
#check FccHP.Table.Locations.violated
#print axioms FccHP.Table.Network.issue_cost
#print axioms FccHP.Table.Network.issue_complete
#print axioms FccHP.Table.Tuple.loss
#print axioms FccHP.Table.Network.reduce_complete
#print axioms FccHP.Table.Network.reduce_sound
#print axioms FccHP.Table.Network.visible_forward
#print axioms FccHP.Table.Network.visible_backward
#print axioms FccHP.Table.Network.linear
#check FccHP.Table.Network.reduce_complete
#check FccHP.Table.Network.reduce_sound
#check FccHP.Table.Network.visible_backward
#check FccHP.Table.Network.linear
#print axioms FccHP.Mix.padded
#print axioms FccHP.Mix.orders
#print axioms FccHP.Mix.gap_turn
#print axioms FccHP.Mix.regular_inv
#print axioms FccHP.Mix.mixing
#print axioms FccHP.Mix.first_mean
#print axioms FccHP.Mix.fluctuation
#print axioms FccHP.Mix.count_moment
#print axioms FccHP.Mix.full_energy
#print axioms FccHP.Mix.from_first
#check FccHP.Mix.mixing
#check FccHP.Mix.count_moment
#check FccHP.Mix.full_energy
#check FccHP.Mix.from_first
#print axioms FccHP.Power.undo
#print axioms FccHP.Power.cut_avg
#print axioms FccHP.Power.decode_truth
#print axioms FccHP.Power.dominated
#print axioms FccHP.Power.identity
#print axioms FccHP.Power.first_bound
#print axioms FccHP.Power.truthful
#print axioms FccHP.Power.support
#print axioms FccHP.Power.size
#print axioms FccHP.Power.amplify
#print axioms FccHP.Power.extends_assignment
#check FccHP.Power.identity
#check FccHP.Power.amplify
#check FccHP.Power.extends_assignment
#print axioms FccHP.Normalize.uniform
#print axioms FccHP.Normalize.rounding
#print axioms FccHP.Normalize.size_count
#print axioms FccHP.Normalize.complete
#print axioms FccHP.Normalize.source_cost
#print axioms FccHP.Normalize.edit_cost
#print axioms FccHP.Normalize.rate_cost
#print axioms FccHP.Normalize.marker_cost
#check FccHP.Normalize.complete
#check FccHP.Normalize.rate_cost
#check FccHP.Normalize.marker_cost
#print axioms FccHP.Compare.vote_mass
#print axioms FccHP.Compare.mismatch
#print axioms FccHP.Compare.extend
#print axioms FccHP.Compare.raw_error
#print axioms FccHP.Compare.weights
#print axioms FccHP.Compare.gain
#print axioms FccHP.Compare.improve
#print axioms FccHP.Compare.transfer
#print axioms FccHP.Compare.lift_ok
#print axioms FccHP.Compare.read_lift
#print axioms FccHP.Compare.visible_bits
#print axioms FccHP.Compare.round
#check FccHP.Compare.read_lift
#check FccHP.Compare.lift_ok
#check FccHP.Compare.round
#print axioms FccHP.Iterate.Number.card
#print axioms FccHP.Iterate.indexed_error
#print axioms FccHP.Iterate.System.raise_ok
#print axioms FccHP.Iterate.System.raise_bits
#print axioms FccHP.Iterate.System.lower_bound
#print axioms FccHP.Iterate.size_step
#print axioms FccHP.Iterate.Exact.start
#print axioms FccHP.Iterate.Good.step
#print axioms FccHP.Iterate.cap_reached
#print axioms FccHP.Iterate.amplified_size
#print axioms FccHP.Iterate.amplify
#print axioms FccHP.Iterate.System.failures
#print axioms FccHP.Iterate.Exact.tester
#print axioms FccHP.Iterate.family
#print axioms FccHP.Iterate.fixed
#check FccHP.Iterate.amplify
#check FccHP.Iterate.Exact.tester
#check FccHP.Iterate.fixed
#print axioms FccHP.Verifier.Net.complete
#print axioms FccHP.Verifier.Net.sound
#print axioms FccHP.Verifier.Net.present
#print axioms FccHP.Verifier.Circuit.state_correct
#print axioms FccHP.Verifier.Circuit.forced
#print axioms FccHP.Verifier.Circuit.constraints
#print axioms FccHP.Verifier.rows_iff
#print axioms FccHP.Verifier.send_eq
#print axioms FccHP.Verifier.output_iff
#print axioms FccHP.Verifier.separate
#print axioms FccHP.Verifier.Circuit.image
#print axioms FccHP.Verifier.Circuit.exact_source
#print axioms FccHP.Verifier.Circuit.tester
#print axioms FccHP.Verifier.Circuit.size
#print axioms FccHP.Verifier.Circuit.tests_size
#print axioms FccHP.Verifier.output
#print axioms FccHP.Verifier.word_cost
#print axioms FccHP.Verifier.recovery
#print axioms FccHP.Verifier.circuit_word
#check FccHP.Verifier.Circuit.tester
#check FccHP.Verifier.Circuit.tests_size
#check FccHP.Verifier.output
#check FccHP.Verifier.circuit_word
#print FccHP.Verifier.Recovery
#print axioms FccHP.Threshold.Mode.guarantee
#print axioms FccHP.Threshold.Problem.scan
#print axioms FccHP.Threshold.Problem.Plan.transfer
#print axioms FccHP.Threshold.Problem.Plan.reduce
#print axioms FccHP.Threshold.Ladder.locate
#print axioms FccHP.Threshold.Ladder.strict
#print axioms FccHP.Threshold.increasing
#print axioms FccHP.Threshold.forward_back
#print axioms FccHP.Threshold.back_forward
#print axioms FccHP.Threshold.limits
#print axioms FccHP.Threshold.integral
#print axioms FccHP.Threshold.Problem.easy
#print axioms FccHP.Threshold.Problem.Plan.ratio
#print axioms FccHP.Threshold.Problem.Plan.all
#check FccHP.Threshold.forward_back
#check FccHP.Threshold.back_forward
#check FccHP.Threshold.Problem.Plan.all
#print FccHP.Threshold.Problem.Transfer
#print axioms FccHP.Tower.Seed.no_root
#print axioms FccHP.Tower.Seed.step
#print axioms FccHP.Tower.degree_info
#print axioms FccHP.Tower.descend
#print axioms FccHP.Tower.irreducible
#print axioms FccHP.Tower.expansion
#print axioms FccHP.Tape.poly_mul
#print axioms FccHP.Tape.trim_eq
#print axioms FccHP.Tape.same
#print axioms FccHP.Tape.reps_eq
#print axioms FccHP.Tape.modulus_eq
#print axioms FccHP.Tape.tuple_eq
#print axioms FccHP.Tape.rule_eq
#print axioms FccHP.Tape.encode_eq
#print axioms FccHP.Tape.expansive
#print axioms FccHP.Tape.packing
#print axioms FccHP.Tape.bounds
#print axioms FccHP.Verifier.circuit_word
#print axioms FccHP.Threshold.Problem.Plan.ratio
#check FccHP.Tower.irreducible
#check FccHP.Tape.rule_eq
#check FccHP.Tape.packing
#print FccHP.Protect.Guarantee
#print axioms FccHP.Verifier.verified
#print axioms FccHP.Threshold.Problem.Plan.correct
#check FccHP.Verifier.compile
#check FccHP.Threshold.Problem.Plan.correct
#print axioms FccHP.Materialize.freeze_eq
#print axioms FccHP.Materialize.amplify_eq
#print axioms FccHP.Verifier.compile_eq
#check FccHP.Verifier.compile_eq
#print axioms FccHP.Valuation.preserve
#print axioms FccHP.Valuation.test_ok
#print axioms FccHP.Valuation.Bundle.invariant
#print axioms FccHP.Valuation.Bundle.compare_ok
#print axioms FccHP.Valuation.threshold_ok
#print axioms FccHP.Valuation.Objective.test_iff
#print axioms FccHP.Valuation.Objective.Presents.correct
#print axioms FccHP.Valuation.monomial
#print axioms FccHP.Valuation.Objective.reduction
#print axioms FccHP.StepCode.translate
#print axioms FccHP.StepCode.score
#print axioms FccHP.StepCode.optimal
#print axioms FccHP.StepCode.allowed
#print axioms FccHP.StepCode.bounded
#print axioms FccHP.Valuation.Objective.encoded
#check FccHP.Valuation.Objective.compile
#check FccHP.Valuation.Objective.reduction
#check FccHP.Valuation.Objective.encoded
#print axioms FccHP.Materialize.entries_le
#print axioms FccHP.Materialize.run_entries
#check FccHP.Materialize.run_entries
#print axioms FccHP.Format.Input.round
#print axioms FccHP.Format.Input.parse_iff
#print axioms FccHP.Format.Input.lengths
#print axioms FccHP.Format.validate_iff
#print axioms FccHP.Format.check_iff
#print axioms FccHP.Format.exact_score
#print axioms FccHP.Format.check_size
#print axioms FccHP.Format.Source.value_iff
#print axioms FccHP.Format.sizes
#print axioms FccHP.Format.transfer
#print axioms FccHP.Format.range
#print axioms FccHP.Format.good_iff
#print axioms FccHP.Format.factor
#check FccHP.Format.sizes
#check FccHP.Format.transfer
#check FccHP.Format.factor
#print axioms FccHP.Scan.four_eq
#print axioms FccHP.Scan.read_index
#print axioms FccHP.Scan.hit_eq
#print axioms FccHP.Scan.counts_le
#print axioms FccHP.Scan.displacement
#print axioms FccHP.Scan.same_eq
#print axioms FccHP.Scan.close_eq
#print axioms FccHP.Scan.valid_iff
#print axioms FccHP.Scan.distinct_iff
#print axioms FccHP.Scan.pairs_eq
#print axioms FccHP.Scan.exact_eval
#print axioms FccHP.Scan.pairs_bound
#print axioms FccHP.Scan.Term.uniform
#print axioms FccHP.Scan.Program.count_eq
#print axioms FccHP.Scan.Program.contacts
#print axioms FccHP.Scan.Program.correct
#print axioms FccHP.Scan.Program.resources
#check FccHP.Scan.exact_eval
#check FccHP.Scan.Term.uniform
#check FccHP.Scan.Program.resources
#print axioms FccHP.Machine.space
#print axioms FccHP.Machine.read_bound
#print axioms FccHP.Machine.sum_run
#print axioms FccHP.Machine.correct
#print axioms FccHP.Machine.ready
#print axioms FccHP.Machine.calc_ok
#print axioms FccHP.Machine.publish
#print axioms FccHP.Machine.produced
#print axioms FccHP.Machine.scoreMachine
#print axioms FccHP.Machine.feasibility
#print axioms FccHP.Machine.fcc
#check FccHP.Machine.scoreMachine
#check FccHP.Machine.fcc
#print axioms FccHP.Source.motion
#print axioms FccHP.Source.run_ok
#print axioms FccHP.Source.result_exact
#print axioms FccHP.Source.machine_output
#print axioms FccHP.Source.Form.emit_eq
#print axioms FccHP.Source.Bus.grow_read
#print axioms FccHP.Source.Bus.layer_bound
#print axioms FccHP.Source.step_eq
#print axioms FccHP.Source.unroll_eq
#print axioms FccHP.Source.unroll_size
#print axioms FccHP.Source.unpack_pad
#print axioms FccHP.Source.output_size
#print axioms FccHP.Source.output_eq
#print axioms FccHP.Source.write_inj
#print axioms FccHP.Source.Bus.exact_outcome
#print axioms FccHP.Source.Compiler.output
#print axioms FccHP.Source.Algorithm.correct
#print axioms FccHP.Source.Algorithm.guaranteed
#print axioms FccHP.Source.Algorithm.sound
#print axioms FccHP.Source.Algorithm.complete
#print axioms FccHP.Source.Algorithm.transfer
#print axioms FccHP.Source.Algorithm.ratio
#print axioms FccHP.Source.Algorithm.description_le
#print axioms FccHP.Source.Algorithm.word_length
#print axioms FccHP.Source.Algorithm.finite
#print axioms FccHP.Source.Algorithm.factors
#check FccHP.Source.Algorithm.finite
#check FccHP.Source.Algorithm.factors
#print FccHP.Source.Algorithm
#print axioms FccHP.Valuation.selectGate_eq
#print axioms FccHP.Effective.precision_pr
#print axioms FccHP.Effective.find_pr
#print axioms FccHP.Effective.band
#print axioms FccHP.Effective.map_pr
#print axioms FccHP.Effective.map_ok
#print axioms FccHP.Effective.names_exist
#print axioms FccHP.Effective.names_unique
#print axioms FccHP.Effective.plan_pr
#print axioms FccHP.Effective.plan_eq
#print axioms FccHP.Effective.effective
#check FccHP.Effective.effective
#print axioms FccHP.Source.Bus.prepend_eq
#print axioms FccHP.Finish.scan
#print axioms FccHP.Finish.rewind
#print axioms FccHP.Finish.returned
#print axioms FccHP.Finish.raw
#print axioms FccHP.Stream.filled
#print axioms FccHP.Stream.copied
#print axioms FccHP.Stream.finished
#print axioms FccHP.Stream.input_safe
#print axioms FccHP.Stream.emitted
#print axioms FccHP.Stream.program_ok
#print axioms FccHP.Stream.Spec.machine
#print axioms FccHP.Stream.Spec.unary
#print axioms FccHP.Stream.loose
#print axioms FccHP.Stream.easy
#print axioms FccHP.Stream.restore
#print axioms FccHP.Stream.final_pass
#check FccHP.Stream.Spec.machine
#check FccHP.Stream.easy
#check FccHP.Stream.final_pass
#print axioms FccHP.Layout.disj
#print axioms FccHP.Layout.step
#print axioms FccHP.Layout.first_cost
#print axioms FccHP.Layout.total
#print axioms FccHP.Layout.gates_eq
#print axioms FccHP.Layout.dimensions
#print axioms FccHP.Layout.numeric
#print axioms FccHP.Layout.bit_header
#print axioms FccHP.Layout.prefix_spec
#print axioms FccHP.Layout.generated
#print axioms FccHP.Layout.padded_spec
#print axioms FccHP.Layout.pad_machine
#print axioms FccHP.Layout.split
#print axioms FccHP.Layout.ends
#print axioms FccHP.Layout.grow_keeps
#print axioms FccHP.Layout.constant_pin
#print axioms FccHP.Layout.output_pin
#print axioms FccHP.Layout.pin_eq
#print axioms FccHP.Layout.accept
#print axioms FccHP.Layout.value
#check FccHP.Layout.dimensions
#check FccHP.Layout.ends
#check FccHP.Layout.value
#print axioms FccHP.Flat.add
#print axioms FccHP.Flat.block_length
#print axioms FccHP.Flat.postorder
#print axioms FccHP.Flat.row
#print axioms FccHP.Flat.row_tip
#print axioms FccHP.Flat.stage_pins
#print axioms FccHP.Flat.stage_view
#print axioms FccHP.Flat.exact_schedule
#print axioms FccHP.Flat.circuit
#print axioms FccHP.Flat.view_ok
#print axioms FccHP.Flat.exact_core
#print axioms FccHP.Flat.exact
#print axioms FccHP.Flat.ordered
#print axioms FccHP.Flat.program
#check FccHP.Flat.exact_schedule
#check FccHP.Flat.ordered
#check FccHP.Flat.program
#print axioms FccHP.Series.Num.sum
#print axioms FccHP.Series.Num.prior
#print axioms FccHP.Series.Word.append
#print axioms FccHP.Series.Word.each
#print axioms FccHP.Series.compile
#print axioms FccHP.Series.machine
#print axioms FccHP.Series.ends
#print axioms FccHP.Series.factor
#print axioms FccHP.Series.Columns.each
#print axioms FccHP.Series.Columns.data
#print axioms FccHP.Series.gate
#print axioms FccHP.Net.alternatives
#print axioms FccHP.Net.choices
#print axioms FccHP.Net.lookup
#print axioms FccHP.Net.table
#check FccHP.Series.ends
#check FccHP.Series.factor
#print axioms FccHP.Series.Num.branch
#print axioms FccHP.Series.Num.divConst
#print axioms FccHP.Series.Num.modConst
#print axioms FccHP.Net.firstSize
#print axioms FccHP.Net.prefixSize
#print axioms FccHP.Net.pins
#print axioms FccHP.Net.readout
#print axioms FccHP.Net.rule
#print axioms FccHP.Net.run
#print axioms FccHP.Net.pair_cell
#print axioms FccHP.Net.candidate
#print axioms FccHP.Net.boot
#print axioms FccHP.Net.columns
#print axioms FccHP.Net.writer
#print axioms FccHP.Net.machine
#print axioms FccHP.Net.correct
#check FccHP.Net.machine
#check FccHP.Net.correct
#print axioms FccHP.Keep.supports
#print axioms FccHP.Keep.follow
#print axioms FccHP.Keep.complete
#print axioms FccHP.Keep.cut_eq
#print axioms FccHP.Keep.wrap
#print axioms FccHP.Keep.retain
#print axioms FccHP.Keep.right
#print axioms FccHP.Keep.left
#print axioms FccHP.Keep.both
#print axioms FccHP.Keep.source
#print axioms FccHP.Keep.withFold
#print axioms FccHP.Keep.endPoints
#check FccHP.Keep.source
#check FccHP.Keep.withFold
#check FccHP.Keep.endPoints
#print axioms FccHP.Orbit.supports
#print axioms FccHP.Orbit.run
#print axioms FccHP.Orbit.Plan.execute
#print axioms FccHP.Orbit.Plan.machine
#print axioms FccHP.Orbit.Process.iterate
#print axioms FccHP.GraphTape.round
#print axioms FccHP.GraphTape.length
#print axioms FccHP.GraphTape.Seed.fits
#print axioms FccHP.GraphTape.amplify
#print axioms FccHP.Halve.machine
#print axioms FccHP.Halve.start
#print axioms FccHP.GraphTape.prepare
#print axioms FccHP.GraphTape.machine
#check FccHP.Orbit.Process.iterate
#check FccHP.GraphTape.prepare
#check FccHP.GraphTape.machine
#print axioms FccHP.GraphRow.division
#print axioms FccHP.GraphRow.vertices
#print axioms FccHP.GraphRow.actual
#print axioms FccHP.GraphRow.writers
#print axioms FccHP.GraphRow.leftMachine
#print axioms FccHP.GraphRow.expanded
#print axioms FccHP.GraphRow.machineExpand
#print axioms FccHP.GraphRow.reduce
#print axioms FccHP.GraphRow.amplification
#print axioms FccHP.Template.localize
#print axioms FccHP.Template.accepts
#print axioms FccHP.Template.loc
#check FccHP.GraphRow.amplification
#check FccHP.Template.loc
#print axioms FccHP.Access.dimensions
#print axioms FccHP.Access.left
#print axioms FccHP.Access.right
#print axioms FccHP.Access.predicate
#print axioms FccHP.Access.designated
#print axioms FccHP.Access.reading
#print axioms FccHP.Access.readers
#print axioms FccHP.Occurrence.exact
#print axioms FccHP.Occurrence.copies_eq
#print axioms FccHP.Occurrence.slot
#print axioms FccHP.Occurrence.chosen
#print axioms FccHP.Occurrence.select_eq
#print axioms FccHP.Occurrence.readers
#print axioms FccHP.Occurrence.ranked
#check FccHP.Occurrence.selectCost
#print axioms FccHP.Port.echo_fast
#print axioms FccHP.Port.machine
#print axioms FccHP.Port.wire
#print axioms FccHP.Rotation.grow_eq
#print axioms FccHP.Rotation.advance
#print axioms FccHP.Rotation.stepCost
#print axioms FccHP.Rotation.level
#print axioms FccHP.Rotation.bound
#print axioms FccHP.Rotation.producer
#print axioms FccHP.Rotation.pad_eq
#print axioms FccHP.Rotation.reverse_eq
#print axioms FccHP.Rotation.routes
#print axioms FccHP.Rotation.certified
#print axioms FccHP.Rotation.equality_machine
#print axioms FccHP.Rotation.equality_exact
#check FccHP.Rotation.certified
#check FccHP.Rotation.equality_exact
#print axioms FccHP.Program.Output.pair
#print axioms FccHP.Program.Value.choose
#print axioms FccHP.Program.Code.lookup
#print axioms FccHP.Motion.adjCost
#print axioms FccHP.Motion.partner
#print axioms FccHP.Motion.tagged
#print axioms FccHP.Motion.move
#print axioms FccHP.Motion.machine
#print axioms FccHP.Motion.trip
#print axioms FccHP.Motion.right
#print axioms FccHP.Motion.read
#print axioms FccHP.Motion.rule
#print axioms FccHP.Motion.check
#print axioms FccHP.Motion.powered
#print axioms FccHP.Motion.side
#check FccHP.Motion.machine
#check FccHP.Motion.side
#print axioms FccHP.Program.unpair
#print axioms FccHP.Program.cases
#print axioms FccHP.Indexed.test
#print axioms FccHP.Program.collect
#print axioms FccHP.Issue.table
#print axioms FccHP.Issue.flags
#print axioms FccHP.Issue.prepared
#print axioms FccHP.Issue.maskBit
#print axioms FccHP.Issue.address
#print axioms FccHP.Batch.size
#print axioms FccHP.Batch.machine
#print axioms FccHP.Batch.each
#print axioms FccHP.Issue.writers
#print axioms FccHP.Issue.step
#print axioms FccHP.Issue.amplification
#print axioms FccHP.Limit.exact
#print axioms FccHP.Limit.amplification
#print axioms FccHP.Limit.total
#check FccHP.Issue.writers
#check FccHP.Issue.amplification
#check FccHP.Limit.total
#print axioms FccHP.Limit.circuit
#print axioms FccHP.Limit.tester
#check FccHP.Limit.tester
#print axioms FccHP.Column.Plan.write
#print axioms FccHP.Column.Plan.amplify
#print axioms FccHP.Column.Family.atRow
#print axioms FccHP.Column.sum
#print axioms FccHP.Column.Rules.plan
#print axioms FccHP.Column.Rules.write
#print axioms FccHP.Column.Rules.amplify
#print axioms FccHP.Column.circuit
#check FccHP.Column.circuit
#print axioms FccHP.Unary.sum
#print axioms FccHP.Unary.Test.all
#print axioms FccHP.Unary.trial
#print axioms FccHP.Unary.minimal
#print axioms FccHP.Unary.search
#print axioms FccHP.Unary.iterate
#print axioms FccHP.Unary.modPow
#print axioms FccHP.Unary.prime
#print axioms FccHP.Unary.difference
#print axioms FccHP.Unary.dot_eq
#print axioms FccHP.Unary.encodeAt
#print axioms FccHP.RuleCost.initial
#print axioms FccHP.RuleCost.transition
#print axioms FccHP.RuleCost.emit
#print axioms FccHP.RuleCost.Plan.gate
#print axioms FccHP.RuleCost.Plan.network
#print axioms FccHP.RuleCost.Plan.amplify
#print axioms FccHP.GateTape.parse
#print axioms FccHP.GateTape.machine
#print axioms FccHP.GateTape.tester
#check FccHP.GateTape.machine
#check FccHP.GateTape.tester
#print axioms FccHP.Stages.run
#print axioms FccHP.GateTape.input
#print axioms FccHP.Evaluate.state
#print axioms FccHP.Evaluate.bits
#print axioms FccHP.Scale.bit_eq
#print axioms FccHP.Scale.constants
#print axioms FccHP.Scale.latch
#print axioms FccHP.CompareCost.table
#print axioms FccHP.CompareCost.packet
#print axioms FccHP.CompareCost.machine
#print axioms FccHP.CompareCost.select
#print axioms FccHP.CompareCost.planned
#check FccHP.CompareCost.machine
#check FccHP.CompareCost.planned
#print axioms FccHP.ClauseCost.compile
#print axioms FccHP.ClauseCost.rank
#print axioms FccHP.ClauseCost.select_eq
#print axioms FccHP.ClauseCost.Plan.wire
#print axioms FccHP.ClauseCost.expanded
#print axioms FccHP.ClauseCost.fromSource
#print axioms FccHP.ClauseCost.after_eq
#print axioms FccHP.TripleCost.compile
#print axioms FccHP.TorusCost.compile
#print axioms FccHP.TorusCost.fromInput
#print axioms FccHP.RepeatCost.atRank
#print axioms FccHP.RepeatCost.scan
#print axioms FccHP.RepeatCost.compile
#print axioms FccHP.RepeatCost.planned
#check FccHP.RepeatCost.planned
#print axioms FccHP.HeightCost.exact
#print axioms FccHP.HeightCost.shape
#print axioms FccHP.WordPrint.blocks
#print axioms FccHP.WordPrint.word
#print axioms FccHP.WordPrint.encoder
#print axioms FccHP.PathCost.root
#print axioms FccHP.PathCost.Node.done
#print axioms FccHP.PathCost.trace
#print axioms FccHP.PathCost.access
#print axioms FccHP.PathCost.encoder
#check FccHP.PathCost.Stage
#check FccHP.PathCost.encoder
#print axioms FccHP.FieldTable.Ops.next
#print axioms FccHP.FieldTable.bound
#print axioms FccHP.FieldTable.Ops.write
#print axioms FccHP.FieldTable.read
#print axioms FccHP.FieldTable.tower
#print axioms FccHP.FieldTable.stage
#print axioms FccHP.FieldTable.internal
#check FccHP.FieldTable.internal
#print axioms FccHP.PolyCost.product
#print axioms FccHP.PolyCost.reduce
#print axioms FccHP.PolyCost.value
#print axioms FccHP.PolyCost.modulus
#print axioms FccHP.PolyCost.evaluate
#print axioms FccHP.PolyCost.ruleBit
#print axioms FccHP.PolyCost.stage
#print axioms FccHP.PolyCost.access
#print axioms FccHP.PolyCost.encoder
#check FccHP.PolyCost.stage
#check FccHP.PolyCost.encoder
#print axioms FccHP.RecoverCost.feasible
#print axioms FccHP.RecoverCost.legal_iff
#print axioms FccHP.RecoverCost.allStrings
#print axioms FccHP.RecoverCost.realize
#print axioms FccHP.RecoverCost.compare
#print axioms FccHP.RecoverCost.better
#print axioms FccHP.RecoverCost.resultCost
#print axioms FccHP.RecoverCost.suffice
#print axioms FccHP.ProbeCost.counter
#print axioms FccHP.ProbeCost.point
#print axioms FccHP.ProbeCost.path
#print axioms FccHP.ProbeCost.realize
#check FccHP.ProbeCost.Readback
#check FccHP.ProbeCost.realize
#print axioms FccHP.Physical.center
#print axioms FccHP.Physical.matchCost
#print axioms FccHP.Physical.lookup
#print axioms FccHP.Physical.candidate
#print axioms FccHP.Physical.keep
#print axioms FccHP.Physical.phase
#print axioms FccHP.Physical.Board.phaseCost
#print axioms FccHP.Physical.Packing.size
#print axioms FccHP.Physical.decode
#print axioms FccHP.Physical.actual
#print axioms FccHP.Physical.verify
#print axioms FccHP.Physical.readback
#print axioms FccHP.Physical.realize
#check FccHP.Physical.decode
#check FccHP.Physical.actual
#check FccHP.Physical.realize
#print axioms FccHP.CorrectCost.nearestCost
#print axioms FccHP.CorrectCost.sample
#print axioms FccHP.CorrectCost.Elem.div
#print axioms FccHP.CorrectCost.solve_cons
#print axioms FccHP.CorrectCost.Table.front
#print axioms FccHP.CorrectCost.Table.solve
#print axioms FccHP.CorrectCost.first
#print axioms FccHP.CorrectCost.second
#print axioms FccHP.CorrectCost.correctCost
#print axioms FccHP.CorrectCost.correction
#print axioms FccHP.CorrectCost.realize
#check FccHP.CorrectCost.Table.solve
#check FccHP.CorrectCost.correction
#check FccHP.CorrectCost.realize
#print axioms FccHP.ProjectCost.localCost
#print axioms FccHP.ProjectCost.torus
#print axioms FccHP.ProjectCost.decodeCost
#print axioms FccHP.ProjectCost.pickCost
#print axioms FccHP.ProjectCost.vote
#print axioms FccHP.ProjectCost.observeCost
#print axioms FccHP.ProjectCost.projection
#print axioms FccHP.ProjectCost.realize
#print axioms FccHP.reduction
#print axioms FccHP.apx_hard
#print axioms FccHP.fcc_certified
#print axioms FccHP.ptas_transfer
#check FccHP.ProjectCost.realize
#print FccHP.APX
#print FccHP.Source.Algorithm
#print FccHP.RatioPair
#print FccHP.Transfers
#print FccHP.PTASReduction
#check FccHP.apx_hard
#check FccHP.fcc_certified
#check FccHP.ptas_transfer

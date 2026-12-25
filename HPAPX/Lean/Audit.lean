import CubicHP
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
    if (`CubicHP).isPrefixOf modName then
      modules := modules.insert modName
      total := total + 1
      for ax in ← Lean.collectAxioms name do
        unless [``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError m!"Unapproved dependency {ax} in {modName}, declaration {name}"
        used := used.insert ax
  if total == 0 then throwError "CubicHP modules missing"
  -- A missing root import would otherwise silently omit that file.
  for entry in ← (System.FilePath.mk "CubicHP").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Missing module stem"
      let modName := Name.str `CubicHP stem
      unless modules.contains modName do
        throwError m!"No audited declarations from {entry.path}. Check the root import."
  logInfo m!"Checked {total} declarations in {modules.toList}. Axioms {used.toList}."

#print axioms CubicHP.Fold.sum_mates
#print axioms CubicHP.Fold.degree_budget
#print axioms CubicHP.Fold.deficient_bound
#print axioms CubicHP.Fold.fill
#print axioms CubicHP.Spell.syntax_word
#print axioms CubicHP.slots_iff
#print axioms CubicHP.Fold.zone_bound
#print axioms CubicHP.Fold.middle_straight
#print axioms CubicHP.Fold.middle_bond
#print axioms CubicHP.Fold.Face.slab
#print axioms CubicHP.Bridge.straight
#print axioms CubicHP.Spell.exceptions_bound
#print axioms CubicHP.Spell.rigidity
#print axioms CubicHP.Graph.length_bound
#print axioms CubicHP.Graph.h_bounds
#print axioms CubicHP.Graph.zone
#print axioms CubicHP.Gate.four
#print axioms CubicHP.Gate.Window.true_mirrors
#print axioms CubicHP.Fold.Motion.of_reading
#print axioms CubicHP.Fold.read_of_word
#print axioms CubicHP.Fold.Width.unique
#print axioms CubicHP.Fold.width_four
#print axioms CubicHP.Fold.two_straight
#print axioms CubicHP.Fold.Motion.detour
#print axioms CubicHP.Spell.located
#print axioms CubicHP.Reading.reverse
#print axioms CubicHP.Graph.physical
#check CubicHP.Graph.physical
#print axioms CubicHP.Fold.parity
#print axioms CubicHP.Spell.offset_parity
#print axioms CubicHP.Spell.strand_even
#print axioms CubicHP.best_exists
#print axioms CubicHP.Approx.budget
#print axioms CubicHP.Spell.locate_middle
#print axioms CubicHP.Spell.Address.unique
#print axioms CubicHP.Spell.face_read
#print axioms CubicHP.Graph.roles
#print axioms CubicHP.Spell.Event.four_black
#print axioms CubicHP.Spell.Event.turn_parity
#print axioms CubicHP.Spell.Event.interior
#print axioms CubicHP.Fold.Motion.detour_bonds
#print axioms CubicHP.Fold.Warning.incompatible
#print axioms CubicHP.Fold.Pair.resolve
#print axioms CubicHP.Spell.At.straight
#print axioms CubicHP.Spell.Event.verdict
#print axioms CubicHP.Spell.widths
#print axioms CubicHP.Graph.exact_gates
#check CubicHP.Graph.exact_gates
#print axioms CubicHP.Spell.locate_twin
#print axioms CubicHP.Spell.early
#print axioms CubicHP.Fold.inner_position
#print axioms CubicHP.Spell.inner_switch
#print axioms CubicHP.Spell.outer_persist
#print axioms CubicHP.Spell.Directed.center
#print axioms CubicHP.Graph.persistence
#check CubicHP.Graph.persistence
#print axioms CubicHP.Intervals.visit
#print axioms CubicHP.Visit.parity
#print axioms CubicHP.Graph.center_iff_return
#check CubicHP.Graph.center_iff_return
#print axioms CubicHP.Spell.roster_count
#print axioms CubicHP.Graph.roster_counts
#print axioms CubicHP.Graph.overlap_bound
#print axioms CubicHP.Graph.frequent
#print axioms CubicHP.Spell.pivot_center
#print axioms CubicHP.Graph.coverage
#print axioms CubicHP.Graph.multiple_bound
#check CubicHP.Graph.roster_counts
#check CubicHP.Graph.coverage
#check CubicHP.Graph.multiple_bound
#print axioms CubicHP.Graph.two_box_cost
#print axioms CubicHP.Spell.Cross.four
#print axioms CubicHP.Spell.Uses.unique
#print axioms CubicHP.Spell.Pivot.unique
#print axioms CubicHP.Spell.Pivot.exchange
#print axioms CubicHP.Graph.five_lane
#check CubicHP.Graph.five_lane
#print axioms CubicHP.clock_alignment
#print axioms CubicHP.Compares.decode
#print axioms CubicHP.supply_layout
#print axioms CubicHP.Row.same_level
#print axioms CubicHP.Graph.Reference.unique
#print axioms CubicHP.Graph.survival
#print axioms CubicHP.Graph.UsesStart.unique
#check CubicHP.Compares.decode
#check CubicHP.Graph.survival
#check CubicHP.Graph.UsesStart.unique
#print axioms CubicHP.Spell.At.foldBack
#print axioms CubicHP.Row.wings
#print axioms CubicHP.Row.frame
#print axioms CubicHP.Row.Frame.exclude
#print axioms CubicHP.Graph.remaining_data
#print axioms CubicHP.Graph.packet_rows
#check CubicHP.Graph.packet_rows
#print axioms CubicHP.Row.step
#print axioms CubicHP.Spell.Occurs.transit
#print axioms CubicHP.Spell.Cross.center_of_spoke
#print axioms CubicHP.Row.Step.advance
#print axioms CubicHP.Graph.packet_path
#check CubicHP.Graph.packet_path
#print axioms CubicHP.Spell.Occurs.travel
#print axioms CubicHP.Graph.Station.pivot
#print axioms CubicHP.Graph.Station.split
#print axioms CubicHP.Graph.Station.carry
#print axioms CubicHP.Graph.Corridor.follow
#print axioms CubicHP.Graph.Corridor.compare
#print axioms CubicHP.Graph.Comparison.unique
#print axioms CubicHP.Graph.local_decoder
#check CubicHP.Graph.local_decoder
#print axioms CubicHP.Layout.indices
#print axioms CubicHP.Row.canonical
#print axioms CubicHP.Graph.Reference.id
#print axioms CubicHP.Graph.extraction
#print axioms CubicHP.Graph.site_inj
#print axioms CubicHP.Graph.block_radius
#print axioms CubicHP.Graph.accepts.near
#check CubicHP.Graph.extraction
#check CubicHP.Graph.block_radius
#print axioms CubicHP.Graph.recover_packing
#print axioms CubicHP.Graph.Separates.cover
#print axioms CubicHP.Graph.Separates.loss
#print axioms CubicHP.Graph.recovery
#print axioms CubicHP.Graph.recovery_scaled
#check CubicHP.Graph.recovery
#check CubicHP.Graph.recovery_scaled
#print axioms CubicHP.Code.duplicate_bound
#print axioms CubicHP.Code.Expands.lift
#print axioms CubicHP.Code.double_count
#print axioms CubicHP.Code.flagged_bound
#print axioms CubicHP.Code.Separated.step
#print axioms CubicHP.Code.Certified.step
#check CubicHP.Code.Certified.step
#print axioms CubicHP.Graph.reference_limit
#print axioms CubicHP.Graph.tag_limit
#print axioms CubicHP.Code.block_step
#print axioms CubicHP.Code.Chain.certify
#print axioms CubicHP.Code.Chain.flags
#print axioms CubicHP.Code.Chain.recovery
#check CubicHP.Code.Chain.flags
#check CubicHP.Code.Chain.recovery
#print axioms CubicHP.Code.scale_gap
#print axioms CubicHP.Code.symbol_bits
#print axioms CubicHP.Code.list_volume
#print axioms CubicHP.Code.cascade_chain
#print axioms CubicHP.Code.packets_min
#print axioms CubicHP.Code.packets_max
#print axioms CubicHP.Code.root_width
#print axioms CubicHP.Graph.label_inj
#print axioms CubicHP.Graph.names_chain
#print axioms CubicHP.Code.ImageBound.valid
#print axioms CubicHP.Graph.coded_length
#print axioms CubicHP.Graph.coded_h
#print axioms CubicHP.Graph.coded_flags
#print axioms CubicHP.Graph.coded_recovery
#check CubicHP.Graph.coded_flags
#check CubicHP.Graph.coded_recovery
#print axioms CubicHP.Code.specialize_injective
#print axioms CubicHP.Code.Reads.count
#print axioms CubicHP.Code.mask_powers
#print axioms CubicHP.Code.PowerTable.image_bound
#print axioms CubicHP.Code.squareRep_power
#print axioms CubicHP.Code.polynomial_image
#print axioms CubicHP.Code.map_exists
#print axioms CubicHP.Code.family_exists
#print axioms CubicHP.Code.local_codes
#print axioms CubicHP.Code.recovery_exists
#check CubicHP.Code.polynomial_image
#check CubicHP.Code.local_codes
#check CubicHP.Code.recovery_exists
#print axioms CubicHP.Build.through_core
#print axioms CubicHP.Build.shuttle_partition
#print axioms CubicHP.Build.shuttle_connect
#print axioms CubicHP.Build.triangle_program
#print axioms CubicHP.Build.Program.install
#print axioms CubicHP.Build.Installed.single
#print axioms CubicHP.Build.Installed.clear
#print axioms CubicHP.Graph.cross_walk
#check CubicHP.Build.Installed.footprint_perm
#check CubicHP.Graph.cross_walk
#print axioms CubicHP.Build.tile_unique
#print axioms CubicHP.Build.neighbor
#print axioms CubicHP.Build.rim_bound
#print axioms CubicHP.Build.patch_rim
#print axioms CubicHP.Graph.h_exact
#print axioms CubicHP.Build.graph_mids
#print axioms CubicHP.Build.contact_budget
#print axioms CubicHP.Build.core_thick
#print axioms CubicHP.Build.lost_rails
#print axioms CubicHP.Build.Filled.score
#print axioms CubicHP.Graph.loaded_deficit
#check CubicHP.Graph.h_exact
#check CubicHP.Graph.loaded_deficit
#print axioms CubicHP.Build.park_cross
#print axioms CubicHP.Build.park_matched
#print axioms CubicHP.Build.park_unmatched
#print axioms CubicHP.Graph.Packing.permutations
#print axioms CubicHP.Graph.placement
#print axioms CubicHP.Build.trace_fold
#print axioms CubicHP.Build.wire_single
#print axioms CubicHP.Build.wired_fold
#print axioms CubicHP.Graph.forward_of_routing
#check CubicHP.Graph.placement
#check CubicHP.Graph.forward_of_routing
#print axioms CubicHP.Build.Arm.Pair.apart
#print axioms CubicHP.Build.Exterior.slack_even
#print axioms CubicHP.Build.Exterior.away
#print axioms CubicHP.Build.canRoute
#print axioms CubicHP.Graph.forward
#check CubicHP.Build.canRoute
#check CubicHP.Graph.forward
#print axioms CubicHP.Graph.fold_loss
#print axioms CubicHP.Graph.packed_bound
#print axioms CubicHP.Graph.transfer
#print axioms CubicHP.Code.transfer_exists
#check CubicHP.Graph.transfer
#check CubicHP.Code.transfer_exists
#print axioms CubicHP.Threshold.ready
#print axioms CubicHP.Threshold.squeeze
#print axioms CubicHP.Threshold.Ready.extract
#print axioms CubicHP.Threshold.weights
#print axioms CubicHP.Threshold.Bundle.degree
#print axioms CubicHP.Threshold.Bundle.sum_loss
#print axioms CubicHP.Threshold.copy_degree
#print axioms CubicHP.Threshold.comparison
#print axioms CubicHP.Threshold.good_copy
#print axioms CubicHP.Threshold.at_threshold
#print axioms CubicHP.Threshold.length_bound
#print axioms CubicHP.Threshold.Instance.last_exists
#print axioms CubicHP.Threshold.Instance.selects
#print axioms CubicHP.Threshold.transfer
#print axioms CubicHP.Threshold.guarantee
#check CubicHP.Threshold.at_threshold
#check CubicHP.Threshold.transfer
#check CubicHP.Threshold.guarantee
#print axioms CubicHP.Patch.classify
#print axioms CubicHP.Patch.propagate
#print axioms CubicHP.Patch.ends_iff
#print axioms CubicHP.Patch.localize
#print axioms CubicHP.Patch.face_unique
#print axioms CubicHP.Patch.six_inc
#print axioms CubicHP.Patch.degree
#print axioms CubicHP.Patch.uniform
#print axioms CubicHP.Patch.damage_bound
#print axioms CubicHP.Patch.matching
#print axioms CubicHP.Patch.matching_loss
#print axioms CubicHP.Patch.graph_size
#print axioms CubicHP.Patch.paint_packing
#print axioms CubicHP.Patch.perfect
#print axioms CubicHP.Patch.source
#check CubicHP.Patch.matching_loss
#check CubicHP.Patch.perfect
#check CubicHP.Patch.source
#print axioms CubicHP.Clause.truth
#print axioms CubicHP.Clause.special_true
#print axioms CubicHP.Clause.loss
#print axioms CubicHP.Clause.complete
#print axioms CubicHP.Clause.covered
#print axioms CubicHP.Clause.degree
#print axioms CubicHP.Clause.cycle
#print axioms CubicHP.Clause.graph_source
#print axioms CubicHP.Clause.formula_source
#print axioms CubicHP.Clause.guarantee
#check CubicHP.Clause.loss
#check CubicHP.Clause.complete
#check CubicHP.Clause.guarantee
#print axioms CubicHP.Clause.Edges.Expands.size
#print axioms CubicHP.Clause.Edges.Expands.bound
#print axioms CubicHP.Clause.Edges.complete
#print axioms CubicHP.Clause.Edges.Expands.loss
#print axioms CubicHP.Clause.Edges.Local.expands
#print axioms CubicHP.Clause.split_source
#print axioms CubicHP.Clause.three_guarantee
#print axioms CubicHP.Constraint.complete
#print axioms CubicHP.Constraint.loss
#print axioms CubicHP.Constraint.to_three
#print axioms CubicHP.Constraint.guarantee
#print axioms CubicHP.Constraint.source
#print axioms CubicHP.Constraint.from_tester
#check CubicHP.Clause.Edges.Expands.loss
#check CubicHP.Constraint.loss
#check CubicHP.Constraint.from_tester
#print axioms CubicHP.Witness.distance_book
#print axioms CubicHP.Witness.mistake
#print axioms CubicHP.Witness.symbol_bound
#print axioms CubicHP.Witness.solvable
#print axioms CubicHP.Witness.unique_product
#print axioms CubicHP.Witness.correct
#print axioms CubicHP.Linear.solves
#print axioms CubicHP.Witness.locate_ok
#print axioms CubicHP.Witness.coefficients_eq
#print axioms CubicHP.Witness.restore_correct
#print axioms CubicHP.Witness.fieldCodec
#print axioms CubicHP.Witness.witnessCode
#print axioms CubicHP.Witness.quadratic
#print axioms CubicHP.Witness.check_iff
#print axioms CubicHP.Witness.from_tests
#check CubicHP.Witness.restore_correct
#check CubicHP.Witness.from_tests
#print axioms CubicHP.Ratios.increasing
#print axioms CubicHP.Ratios.right
#print axioms CubicHP.Ratios.left
#print axioms CubicHP.Ratios.iso
#print axioms CubicHP.Ratios.levels_inc
#print axioms CubicHP.Ratios.ratioIso
#print axioms CubicHP.Ratios.requested
#print axioms CubicHP.Ratios.large
#print axioms CubicHP.Ratios.allowed
#print axioms CubicHP.Ratios.shrink
#print axioms CubicHP.Ratios.widen
#print axioms CubicHP.Ratios.baseline
#print axioms CubicHP.Ratios.result
#print axioms CubicHP.Ratios.guarantee
#check CubicHP.Ratios.ratioIso
#check CubicHP.Ratios.guarantee
#print axioms CubicHP.Alphabet.symbol_write
#print axioms CubicHP.Alphabet.pack_inputs
#print axioms CubicHP.Alphabet.pack_aux
#print axioms CubicHP.Alphabet.failed_eq
#print axioms CubicHP.Alphabet.converted
#print axioms CubicHP.Alphabet.guarantee
#print axioms CubicHP.Expansion.endpoints
#print axioms CubicHP.Expansion.incident_le
#print axioms CubicHP.Expansion.crossing_le
#print axioms CubicHP.Expansion.local_bounds
#print axioms CubicHP.Expansion.guarantee
#print axioms CubicHP.BinarySource.roundtrip
#print axioms CubicHP.BinarySource.represents
#print axioms CubicHP.BinarySource.guarantee
#check CubicHP.BinarySource.guarantee
#print axioms CubicHP.Mix.projection_bound
#print axioms CubicHP.Mix.line_energy
#print axioms CubicHP.Mix.span
#print axioms CubicHP.Mix.few_directions
#print axioms CubicHP.Mix.seed_bound
#print axioms CubicHP.Mix.small
#print axioms CubicHP.Mix.zig_bound
#print axioms CubicHP.Mix.squared
#print axioms CubicHP.Mix.tower_bound
#print axioms CubicHP.Mix.graphs_bound
#print axioms CubicHP.Mix.exit_energy
#print axioms CubicHP.Mix.expansion
#print axioms CubicHP.Mix.incident_bound
#print axioms CubicHP.Mix.two_sides
#print axioms CubicHP.Mix.projected
#print axioms CubicHP.Mix.all_sizes
#print axioms CubicHP.Mix.family_ok
#print axioms CubicHP.BinarySource.from_assignment_tests
#check CubicHP.Mix.family_ok
#check CubicHP.BinarySource.from_assignment_tests
#print axioms CubicHP.Tower.no_root
#print axioms CubicHP.Tower.good_next
#print axioms CubicHP.Tower.Chart.twice_degree
#print axioms CubicHP.Tower.Chart.twice_value
#print axioms CubicHP.Tower.Chart.tower
#print axioms CubicHP.Tower.Chart.initial_inj
#print axioms CubicHP.Tower.Chart.evaluate_eq
#print axioms CubicHP.Tower.Chart.at_root
#print axioms CubicHP.Tower.Chart.table
#print axioms CubicHP.Tower.symbol_ok
#print axioms CubicHP.Tower.level_ok
#print axioms CubicHP.Tower.family_ok
#print axioms CubicHP.Tower.labels_ok
#print axioms CubicHP.Tower.quartic
#print axioms CubicHP.Tower.codec
#print axioms CubicHP.Tower.accept_iff
#print axioms CubicHP.Tower.source_explicit
#print axioms CubicHP.Tower.target
#print axioms CubicHP.Tower.solution
#print axioms CubicHP.Tower.guarantee
#check CubicHP.Tower.labels_ok
#check CubicHP.Tower.guarantee
#print axioms CubicHP.Amplify.Problem.exact_iff
#print axioms CubicHP.Amplify.Amplifier.perfect
#print axioms CubicHP.Amplify.Amplifier.loss
#print axioms CubicHP.Amplify.Amplifier.exact_recovery
#print axioms CubicHP.Amplify.Amplifier.row_bound
#print axioms CubicHP.Amplify.Amplifier.variable_bound
#print axioms CubicHP.Amplify.Circuit.counts
#print axioms CubicHP.Amplify.Circuit.sound
#print axioms CubicHP.Amplify.Circuit.complete
#print axioms CubicHP.Amplify.test_source
#print axioms CubicHP.Amplify.threshold_source
#print axioms CubicHP.Amplify.guarantee
#print axioms CubicHP.Amplify.probability_bound
#print axioms CubicHP.Amplify.compose_errors
#check CubicHP.Amplify.guarantee
#check CubicHP.Amplify.compose_errors

#print axioms CubicHP.LongCode.correction
#print axioms CubicHP.LongCode.Stable.linear
#print axioms CubicHP.LongCode.Stable.close
#print axioms CubicHP.LongCode.rigid
#print axioms CubicHP.LongCode.point
#print axioms CubicHP.LongCode.unique
#print axioms CubicHP.LongCode.select
#print axioms CubicHP.LongCode.perfect
#print axioms CubicHP.LongCode.sound
#print axioms CubicHP.LongCode.Game.lookup_test
#print axioms CubicHP.LongCode.Game.complete_compile
#print axioms CubicHP.LongCode.Game.compiled_error
#check CubicHP.LongCode.sound
#check CubicHP.LongCode.Game.compiled_error

#print axioms CubicHP.PortWalk.Graph.second_moment
#print axioms CubicHP.PortWalk.Graph.reverse
#print axioms CubicHP.PortWalk.Graph.best
#print axioms CubicHP.PortWalk.Graph.independent
#print axioms CubicHP.PortWalk.Graph.budget
#print axioms CubicHP.PortWalk.Graph.bound
#print axioms CubicHP.PortWalk.System.complete
#print axioms CubicHP.PortWalk.System.sound
#print axioms CubicHP.PortWalk.System.sound_compile
#print axioms CubicHP.Amplify.Normalizer.amplifier
#check CubicHP.PortWalk.System.sound
#check CubicHP.Amplify.Normalizer.amplifier

#print axioms CubicHP.Normalize.port_inj
#print axioms CubicHP.Normalize.pad_inj
#print axioms CubicHP.Normalize.Directed.same_error
#print axioms CubicHP.Normalize.mix_error
#print axioms CubicHP.Normalize.mixing
#print axioms CubicHP.Normalize.valid_forward
#print axioms CubicHP.Normalize.total_cost
#print axioms CubicHP.Normalize.charge
#print axioms CubicHP.Normalize.fixed
#print axioms CubicHP.Normalize.amplifier
#print axioms CubicHP.CircuitTransfer.recovery
#print axioms CubicHP.CircuitTransfer.target
#print axioms CubicHP.CircuitTransfer.solution
#print axioms CubicHP.CircuitTransfer.guarantee
#check CubicHP.CircuitTransfer.recovery
#check CubicHP.CircuitTransfer.guarantee

#print axioms CubicHP.Direction.roundtrip
#print axioms CubicHP.Direction.shifted
#print axioms CubicHP.Direction.recovers
#print axioms CubicHP.Direction.preserves
#print axioms CubicHP.Direction.feasible_size
#print axioms CubicHP.Direction.bounded
#print axioms CubicHP.Direction.performance
#print axioms CubicHP.Direction.guarantee
#print axioms CubicHP.TransferSize.width
#print axioms CubicHP.TransferSize.polynomial_length
#print axioms CubicHP.TransferSize.polynomial_witness
#check CubicHP.Direction.guarantee
#check CubicHP.TransferSize.polynomial_length

#print axioms CubicHP.Machine.request_inj
#print axioms CubicHP.Machine.Compiler.correct
#print axioms CubicHP.Wires.Expr.spec
#print axioms CubicHP.Wires.batch_spec
#print axioms CubicHP.Sim.stopped
#print axioms CubicHP.Sim.Enumeration.advance
#print axioms CubicHP.Sim.Enumeration.output_symbol
#print axioms CubicHP.Sim.Enumeration.decision_cost
#print axioms CubicHP.Sim.Enumeration.decision_pair
#print axioms CubicHP.Machine.Check.exact
#print axioms CubicHP.Machine.Check.bound
#print axioms CubicHP.Machine.correct
#print axioms CubicHP.Machine.lengths
#print axioms CubicHP.Machine.threshold_implication
#check CubicHP.Machine.correct
#check CubicHP.Machine.lengths
#check CubicHP.Machine.threshold_implication

#print axioms CubicHP.Wires.splice_spec
#print axioms CubicHP.Wires.Device.choose_eval
#print axioms CubicHP.Wires.Device.scanned
#print axioms CubicHP.Wires.Device.test_iff
#print axioms CubicHP.Sim.Enumeration.bit_at
#print axioms CubicHP.Machine.hardware
#print axioms CubicHP.Machine.Hardware.values
#print axioms CubicHP.Machine.Hardware.branch_iff
#print axioms CubicHP.Machine.Hardware.exact
#print axioms CubicHP.Machine.Hardware.gates
#print axioms CubicHP.Machine.Hardware.correct
#print axioms CubicHP.Machine.Hardware.lengths
#print axioms CubicHP.Machine.Hardware.transfer
#print axioms CubicHP.Machine.Hardware.of_effective
#check CubicHP.Machine.Hardware.transfer
#check CubicHP.Machine.Hardware.of_effective
#print axioms CubicHP.Machine.Trim.run
#print axioms CubicHP.Machine.Trim.remove
#print axioms CubicHP.Machine.Bridge.compile
#print axioms CubicHP.Machine.Bridge.poly
#print axioms CubicHP.Machine.Bridge.uniform
#print axioms CubicHP.Machine.Stack.simulate
#print axioms CubicHP.Machine.Stack.trace
#print axioms CubicHP.Machine.Stack.poly
#print axioms CubicHP.Machine.Stack.uniform
#print axioms CubicHP.Machine.Stack.Run.size
#print axioms CubicHP.Machine.Stack.finish_run
#print axioms CubicHP.Machine.Stack.Fast.trans
#print axioms CubicHP.Machine.Stack.Fast.computes
#print axioms CubicHP.Machine.Stack.Fast.poly
#print axioms CubicHP.Machine.Stack.fix
#print axioms CubicHP.Machine.Stack.effective
#print axioms CubicHP.Machine.Stack.sufficient
#check CubicHP.Machine.Stack.effective
#check CubicHP.Machine.Stack.sufficient
#print axioms CubicHP.Machine.Stack.Fast.pair
#print axioms CubicHP.Machine.Stack.Fast.fst
#print axioms CubicHP.Machine.Stack.Fast.snd
#print axioms CubicHP.Machine.Stack.Fast.append
#print axioms CubicHP.Machine.Stack.Fast.const
#print axioms CubicHP.Machine.Stack.Fast.branch
#print axioms CubicHP.Machine.Stack.loop_run
#print axioms CubicHP.Machine.Stack.Fast.iterate
#print axioms CubicHP.Machine.Stack.Fast.inspect
#print axioms CubicHP.Machine.Stack.Fast.casesOf
#print axioms CubicHP.Machine.Stack.Simulate.Clean.unique
#print axioms CubicHP.Machine.Stack.Simulate.Row.next_spec
#print axioms CubicHP.Machine.Stack.Simulate.simulation
#print axioms CubicHP.Machine.Stack.Simulate.Readable.step
#print axioms CubicHP.Machine.Stack.Simulate.fast
#print axioms CubicHP.Machine.Stack.of_poly
#print axioms CubicHP.Machine.Stack.of_computes
#print axioms CubicHP.Machine.Stack.poly_iff
#print axioms CubicHP.Machine.Stack.computes_iff
#print axioms CubicHP.Machine.Stack.Fast.parameter
#print axioms CubicHP.Machine.Stack.Fast.call
#print axioms CubicHP.Machine.Stack.seed
#print axioms CubicHP.Machine.Stack.seedValue
#print axioms CubicHP.Machine.Stack.feasible
#print axioms CubicHP.Machine.Stack.value
#print axioms CubicHP.Machine.Stack.safeValue
#check CubicHP.Machine.Stack.poly_iff
#check CubicHP.Machine.Stack.computes_iff
#check CubicHP.Machine.Stack.safeValue
#print axioms CubicHP.Machine.Stack.Fast.fold
#print axioms CubicHP.Machine.Stack.Count.mul
#print axioms CubicHP.Machine.Stack.Count.sub
#print axioms CubicHP.Machine.Stack.Count.pow2
#print axioms CubicHP.Machine.Stack.Count.greatest
#print axioms CubicHP.Machine.Stack.Count.div
#print axioms CubicHP.Machine.Stack.Count.gcd
#print axioms CubicHP.Machine.Stack.canonical
#print axioms CubicHP.Machine.Stack.inc_nat
#print axioms CubicHP.Machine.Stack.Count.binary
#print axioms CubicHP.Machine.Stack.Scan.result
#print axioms CubicHP.Machine.Stack.Fast.value
#print axioms CubicHP.Machine.Stack.numerator
#print axioms CubicHP.Machine.Stack.denominator
#print axioms CubicHP.Machine.Stack.Fraction.encode
#print axioms CubicHP.Machine.Stack.precision_fast
#print axioms CubicHP.Machine.Stack.levels_fast
#print axioms CubicHP.Machine.Stack.bucket_fast
#print axioms CubicHP.Machine.Stack.interpolate_fast
#print axioms CubicHP.Machine.Stack.invert_fast
#print axioms CubicHP.Machine.Stack.ratio_machine
#print axioms CubicHP.Machine.Stack.reverse_machine
#print axioms CubicHP.Machine.Stack.parameter_call
#print axioms CubicHP.Machine.Stack.implement
#print axioms CubicHP.Machine.Stack.transfer
#print axioms CubicHP.Machine.Stack.of_programs
#check CubicHP.Machine.Stack.transfer
#check CubicHP.Machine.Stack.of_programs
#print axioms CubicHP.Machine.Stack.Count.eval
#print axioms CubicHP.Machine.Stack.Fast.discard
#print axioms CubicHP.Machine.Stack.result_cmp
#print axioms CubicHP.Machine.Stack.Fast.compareBits
#print axioms CubicHP.Machine.Stack.Fast.binaryLE
#print axioms CubicHP.Machine.Stack.prefer
#print axioms CubicHP.Machine.Stack.pick
#print axioms CubicHP.Machine.Stack.length_call
#print axioms CubicHP.Machine.Stack.best_ok
#print axioms CubicHP.Machine.Stack.best_step
#print axioms CubicHP.Machine.Stack.select_fast
#print axioms CubicHP.Machine.Stack.select_eq
#print axioms CubicHP.Machine.Stack.from_lists
#print axioms CubicHP.Machine.Stack.of_generators
#print axioms CubicHP.Machine.Stack.list_size
#print axioms CubicHP.Machine.Stack.list_bounds
#print axioms CubicHP.Machine.Stack.Indexed.count
#print axioms CubicHP.Machine.Stack.Indexed.candidates
#print axioms CubicHP.Machine.Stack.of_indexed
#print axioms CubicHP.Machine.Stack.BitsAt.gather
#print axioms CubicHP.Machine.Stack.word_bounds
#print axioms CubicHP.Machine.Stack.of_accessors
#check CubicHP.Machine.Stack.select_fast
#check CubicHP.Machine.Stack.of_accessors
#print axioms CubicHP.Machine.Stack.Scale.partition
#print axioms CubicHP.Machine.Stack.Scale.small
#print axioms CubicHP.Machine.Stack.Scale.shift
#print axioms CubicHP.Machine.Stack.Scale.carry_bound
#print axioms CubicHP.Machine.Stack.Scale.twice_fast
#print axioms CubicHP.Machine.Stack.Scale.plus_fast
#print axioms CubicHP.Machine.Stack.Scale.advance_out
#print axioms CubicHP.Machine.Stack.Scale.width
#print axioms CubicHP.Machine.Stack.Scale.scaled
#print axioms CubicHP.Machine.Stack.Scale.limit
#print axioms CubicHP.Machine.Stack.Scale.powers
#print axioms CubicHP.Machine.Stack.Scale.seed_limit
#print axioms CubicHP.Machine.Stack.Scale.shifted
#print axioms CubicHP.Machine.Stack.Scale.parity
#print axioms CubicHP.Machine.Stack.Scale.shift_zero
#print axioms CubicHP.Machine.Stack.Scale.advance_gate
#print axioms CubicHP.Machine.Stack.Scale.interpret_gate
#print axioms CubicHP.Machine.Stack.Scale.setup
#check CubicHP.Machine.Stack.Scale.seed_limit
#check CubicHP.Machine.Stack.Scale.setup

#print axioms CubicHP.Wires.Layout.earlier
#print axioms CubicHP.Wires.Layout.compiled
#print axioms CubicHP.Wires.Layout.emit
#print axioms CubicHP.Wires.Layout.spliced
#print axioms CubicHP.Wires.Layout.Makes.join
#print axioms CubicHP.Wires.Layout.batched
#print axioms CubicHP.Wires.Layout.generates
#print axioms CubicHP.Wires.Layout.makes_choose
#print axioms CubicHP.Wires.Layout.makes_compare
#print axioms CubicHP.Wires.Layout.makes_selector
#print axioms CubicHP.Wires.Layout.family
#print axioms CubicHP.Wires.Layout.budget
#print axioms CubicHP.Wires.Layout.constraints
#check CubicHP.Wires.Layout.family
#check CubicHP.Wires.Layout.constraints

#print axioms CubicHP.Machine.Stack.Table.append
#print axioms CubicHP.Machine.Stack.Table.query
#print axioms CubicHP.Machine.Stack.Table.reads
#print axioms CubicHP.Machine.Stack.Reads.space
#print axioms CubicHP.Machine.Stack.Reads.tabulate
#print axioms CubicHP.Machine.Stack.Table.ofFn
#print axioms CubicHP.Machine.Stack.Table.get
#print axioms CubicHP.Machine.Stack.Layout.Gates.boolean
#print axioms CubicHP.Machine.Stack.Layout.Gates.of_bits
#print axioms CubicHP.Machine.Stack.Layout.Emits.gate
#print axioms CubicHP.Machine.Stack.Layout.Emits.port
#print axioms CubicHP.Machine.Stack.Layout.Emits.check
#print axioms CubicHP.Machine.Stack.Fast.testBits
#print axioms CubicHP.Machine.Stack.Fast.readTest
#print axioms CubicHP.Machine.Stack.Supplies.access
#print axioms CubicHP.Machine.Stack.Layout.Emits.compiled
#print axioms CubicHP.Machine.Stack.Layout.Emits.input
#print axioms CubicHP.Machine.Stack.Layout.compile_machine
#print axioms CubicHP.Machine.Stack.Layout.projection_machine
#print axioms CubicHP.Machine.Stack.Layout.threshold_compile
#check CubicHP.Machine.Stack.Layout.compile_machine
#check CubicHP.Machine.Stack.Layout.projection_machine
#check CubicHP.Machine.Stack.Layout.threshold_compile

#print axioms CubicHP.Wires.Layout.position
#print axioms CubicHP.Wires.Layout.state_price
#print axioms CubicHP.Wires.Layout.cell_price
#print axioms CubicHP.Wires.Layout.Prices.whole
#print axioms CubicHP.Wires.Layout.Prices.state_slot
#print axioms CubicHP.Wires.Layout.Prices.cell_slot
#print axioms CubicHP.Wires.Layout.shape
#print axioms CubicHP.Wires.Layout.quadratic
#print axioms CubicHP.Wires.Layout.branch_count
#print axioms CubicHP.Wires.Layout.selector_count
#print axioms CubicHP.Wires.Layout.family_count
#print axioms CubicHP.Machine.Stack.Pins.steps
#print axioms CubicHP.Machine.Stack.Pins.size
#print axioms CubicHP.Machine.Stack.Pins.earlier
#print axioms CubicHP.Machine.Stack.Pins.address
#print axioms CubicHP.Machine.Stack.Pins.output
#print axioms CubicHP.Machine.Stack.Pins.observation
#print axioms CubicHP.Machine.Stack.Pins.count_fast
#print axioms CubicHP.Machine.Stack.Pins.row_count
#print axioms CubicHP.Machine.Stack.Pins.result
#print axioms CubicHP.Machine.Stack.Pins.reader_iff
#print axioms CubicHP.Machine.Stack.Pins.constraints
#print axioms CubicHP.Machine.Stack.Pins.all_thresholds
#check CubicHP.Wires.Layout.family_count
#check CubicHP.Machine.Stack.Pins.result
#check CubicHP.Machine.Stack.Pins.all_thresholds

#print axioms CubicHP.Machine.Stack.Table.flatten
#print axioms CubicHP.Machine.Stack.flat_bound
#print axioms CubicHP.Machine.Stack.Pins.Rows.all
#print axioms CubicHP.Machine.Stack.Pins.Rows.back
#print axioms CubicHP.Machine.Stack.Pins.Built.gate
#print axioms CubicHP.Machine.Stack.Pins.Built.any
#print axioms CubicHP.Machine.Stack.Pins.enabled_gate
#print axioms CubicHP.Machine.Stack.Pins.out_state
#print axioms CubicHP.Machine.Stack.Pins.out_cell
#print axioms CubicHP.Machine.Stack.Pins.next_state
#print axioms CubicHP.Machine.Stack.Pins.next_cell
#print axioms CubicHP.Machine.Stack.Pins.inlet_eq
#print axioms CubicHP.Machine.Stack.Pins.inlet_fast
#print axioms CubicHP.Machine.Stack.Pins.initial_cell
#print axioms CubicHP.Machine.Stack.Pins.assemble
#print axioms CubicHP.Machine.Stack.Pins.initial_layer
#print axioms CubicHP.Machine.Stack.Pins.next_layer
#print axioms CubicHP.Machine.Stack.Pins.update_rows
#print axioms CubicHP.Machine.Stack.Pins.simulate
#print axioms CubicHP.Wires.Layout.Prices.ordered
#print axioms CubicHP.Wires.Layout.sliced
#print axioms CubicHP.Wires.Layout.device_rows
#check CubicHP.Machine.Stack.Pins.initial_layer
#check CubicHP.Machine.Stack.Pins.next_layer
#check CubicHP.Machine.Stack.Pins.simulate

#print axioms CubicHP.Wires.Layout.series
#print axioms CubicHP.Wires.Layout.sequence_out
#print axioms CubicHP.Wires.Layout.choose_step
#print axioms CubicHP.Wires.Layout.choose_split
#print axioms CubicHP.Wires.Layout.select_rows
#print axioms CubicHP.Machine.Stack.Pins.retained
#print axioms CubicHP.Machine.Stack.Pins.compare_fast
#print axioms CubicHP.Machine.Stack.Pins.branch_fast
#print axioms CubicHP.Machine.Stack.Pins.left_rows
#print axioms CubicHP.Machine.Stack.Pins.right_rows
#print axioms CubicHP.Machine.Stack.Pins.selector_rows
#print axioms CubicHP.Machine.Stack.Pins.generate
#print axioms CubicHP.Machine.Stack.Pins.reader
#print axioms CubicHP.Machine.Stack.Pins.supply
#print axioms CubicHP.Machine.Stack.Pins.table_fast
#print axioms CubicHP.Machine.Stack.Pins.uniform
#print axioms CubicHP.Machine.Stack.Pins.polynomial
#print axioms CubicHP.Machine.Stack.Pins.recovery
#print axioms CubicHP.Machine.Stack.Pins.candidate_fast
#print axioms CubicHP.Machine.Stack.Fast.take
#print axioms CubicHP.Machine.Stack.chosen
#print axioms CubicHP.Machine.Stack.Fast.firstIndex
#print axioms CubicHP.Machine.Stack.Fast.extract
#print axioms CubicHP.Machine.Stack.Fast.from_compiled
#print axioms CubicHP.Machine.Stack.unpad_machine
#check CubicHP.Machine.Stack.Pins.reader
#check CubicHP.Machine.Stack.Pins.uniform
#check CubicHP.Machine.Stack.Pins.polynomial
#check CubicHP.Machine.Stack.unpad_machine
#check CubicHP.Machine.Stack.Pins.candidate_fast

#print axioms CubicHP.Machine.Stack.positive_width
#print axioms CubicHP.Machine.Stack.width_nat
#print axioms CubicHP.Machine.Stack.width_pred
#print axioms CubicHP.Machine.Stack.Count.clog
#print axioms CubicHP.Machine.Stack.test_size
#print axioms CubicHP.Machine.Stack.problem_size
#print axioms CubicHP.Machine.Stack.Fast.reverseFold
#print axioms CubicHP.Machine.Stack.Count.quotPower
#print axioms CubicHP.Machine.Stack.Count.logUp
#print axioms CubicHP.Machine.Stack.Count.cover
#print axioms CubicHP.Machine.Stack.Rounds.sizes
#print axioms CubicHP.Machine.Stack.Rounds.forward_size
#print axioms CubicHP.Machine.Stack.Rounds.backward_size
#print axioms CubicHP.Machine.Stack.Rounds.Machines.map
#print axioms CubicHP.Machine.Stack.Rounds.Machines.back
#print axioms CubicHP.Machine.Stack.Rounds.prefix_fast
#print axioms CubicHP.Machine.Stack.Rounds.trace
#print axioms CubicHP.Machine.Stack.Rounds.backward_fast
#print axioms CubicHP.Machine.Stack.Rounds.iterate
#print axioms CubicHP.Machine.Stack.Rounds.padded
#print axioms CubicHP.Machine.Stack.Rounds.dimensions
#print axioms CubicHP.Machine.Stack.Rounds.fixed_dimensions
#print axioms CubicHP.Machine.Stack.Rounds.shape_machine
#print axioms CubicHP.Machine.Stack.Rounds.concrete
#print axioms CubicHP.Machine.Stack.Rounds.full_shape
#print axioms CubicHP.Machine.Stack.Rounds.source_shape
#print axioms CubicHP.Machine.Stack.Pins.amplified_fast
#print axioms CubicHP.Machine.Stack.Pins.amplified_table
#print axioms CubicHP.Machine.Stack.Pins.amplified_candidate
#print axioms CubicHP.Machine.Stack.Pins.fixed_programs
#check CubicHP.Machine.Stack.Rounds.iterate
#check CubicHP.Machine.Stack.Pins.fixed_programs
#check CubicHP.Machine.Stack.Rounds.full_shape
#check CubicHP.Machine.Stack.Rounds.source_shape

#print axioms CubicHP.Machine.Stack.Selects.bind
#print axioms CubicHP.Machine.Stack.Selects.bit
#print axioms CubicHP.Machine.Stack.Selects.pair
#print axioms CubicHP.Machine.Stack.Selects.of_count
#print axioms CubicHP.Machine.Stack.Selects.assemble
#print axioms CubicHP.Machine.Stack.Count.split_fixed
#print axioms CubicHP.Machine.Stack.Table.joined
#print axioms CubicHP.Machine.Stack.Fast.assignment
#print axioms CubicHP.Machine.Stack.Count.filter
#print axioms CubicHP.Machine.Stack.Literals.unpack
#print axioms CubicHP.Machine.Stack.Literals.address
#print axioms CubicHP.Machine.Stack.Literals.sign_eq
#print axioms CubicHP.Machine.Stack.Literals.Available.ternary
#print axioms CubicHP.Machine.Stack.Literals.projection
#print axioms CubicHP.Machine.Stack.Games.Edge.locate
#print axioms CubicHP.Machine.Stack.Games.Available.compile
#print axioms CubicHP.Machine.Stack.Games.back
#print axioms CubicHP.Machine.Stack.Games.compile_machine
#print axioms CubicHP.Machine.Stack.Games.decode_machine
#print axioms CubicHP.Machine.Stack.Walks.Ports.run
#print axioms CubicHP.Machine.Stack.Walks.Ports.pass
#print axioms CubicHP.Machine.Stack.Walks.Ports.relation
#print axioms CubicHP.Machine.Stack.Walks.Available.power
#print axioms CubicHP.Machine.Stack.Walks.Available.compile
#print axioms CubicHP.Machine.Stack.Walks.Ports.predict
#print axioms CubicHP.Machine.Stack.Walks.Ports.vote
#print axioms CubicHP.Machine.Stack.Walks.Ports.round
#print axioms CubicHP.Machine.Stack.Walks.Ports.recover
#print axioms CubicHP.Machine.Stack.Positions.address
#print axioms CubicHP.Machine.Stack.Positions.total
#print axioms CubicHP.Machine.Stack.Positions.zeros
#print axioms CubicHP.Machine.Stack.Positions.vote
#print axioms CubicHP.Machine.Stack.Positions.recover
#print axioms CubicHP.Machine.Stack.Rounds.one_forward
#print axioms CubicHP.Machine.Stack.Rounds.one_reverse
#print axioms CubicHP.Machine.Stack.Rounds.fixed_size
#print axioms CubicHP.Machine.Stack.Rounds.fixed_vote
#print axioms CubicHP.Machine.Stack.Rounds.fixed_step
#print axioms CubicHP.Machine.Stack.Rounds.all_rounds
#check CubicHP.Machine.Stack.Games.compile_machine
#check CubicHP.Machine.Stack.Games.decode_machine
#check CubicHP.Machine.Stack.Rounds.Local
#check CubicHP.Machine.Stack.Rounds.fixed_step
#check CubicHP.Machine.Stack.Rounds.all_rounds

#print axioms CubicHP.Machine.Stack.Count.locate
#print axioms CubicHP.Machine.Stack.Expander.Stored.get
#print axioms CubicHP.Machine.Stack.Expander.Stored.count
#print axioms CubicHP.Machine.Stack.Expander.Stored.build
#print axioms CubicHP.Machine.Stack.Expander.higher
#print axioms CubicHP.Machine.Stack.Expander.grow_table
#print axioms CubicHP.Machine.Stack.Expander.size
#print axioms CubicHP.Machine.Stack.Expander.build
#print axioms CubicHP.Machine.Stack.Expander.covering
#print axioms CubicHP.Machine.Stack.Expander.graphs_at
#print axioms CubicHP.Machine.Stack.Expander.graphs_back
#print axioms CubicHP.Machine.Stack.Expander.padded_at
#print axioms CubicHP.Machine.Stack.Expander.route
#print axioms CubicHP.Machine.Stack.Positions.rank_point
#print axioms CubicHP.Machine.Stack.Positions.rank_fast
#print axioms CubicHP.Machine.Stack.Positions.point_fast
#print axioms CubicHP.Machine.Stack.Positions.move
#print axioms CubicHP.Machine.Stack.Sockets.inverse
#print axioms CubicHP.Machine.Stack.Sockets.apply_at
#print axioms CubicHP.Machine.Stack.Sockets.move
#print axioms CubicHP.Machine.Stack.Sockets.reverse
#print axioms CubicHP.Machine.Stack.Sockets.relation
#print axioms CubicHP.Machine.Stack.Sockets.directions
#print axioms CubicHP.Machine.Stack.Sockets.mix
#print axioms CubicHP.Machine.Stack.Sockets.normalized
#print axioms CubicHP.Machine.Stack.Rounds.lookup
#print axioms CubicHP.Machine.Stack.Rounds.step
#print axioms CubicHP.Machine.Stack.Rounds.complete
#print axioms CubicHP.Machine.Stack.Rounds.generate
#print axioms CubicHP.Machine.Stack.Rounds.recover
#print axioms CubicHP.Machine.Stack.Rounds.amplification
#print axioms CubicHP.Machine.Stack.Pins.systems_fast
#print axioms CubicHP.Machine.Stack.Pins.systems_uniform
#print axioms CubicHP.Machine.Stack.Pins.systems_poly
#print axioms CubicHP.Machine.Stack.Pins.decoded_fast
#print axioms CubicHP.Machine.Stack.Pins.decoded_uniform
#print axioms CubicHP.Machine.Stack.Pins.source_machines
#check CubicHP.Machine.Stack.Rounds.lookup
#check CubicHP.Machine.Stack.Rounds.generate
#check CubicHP.Machine.Stack.Rounds.recover
#check CubicHP.Machine.Stack.Rounds.amplification
#check CubicHP.Machine.Stack.Pins.source_machines
#check CubicHP.Machine.Stack.Pins.decoded_uniform

#print axioms CubicHP.Machine.Stack.Forms.Ready.pull
#print axioms CubicHP.Machine.Stack.Forms.Ready.supply
#print axioms CubicHP.Machine.Stack.Forms.clauses
#print axioms CubicHP.Machine.Stack.Forms.Ready.dst
#print axioms CubicHP.Machine.Stack.Forms.Ready.edge
#print axioms CubicHP.Machine.Stack.Forms.second
#print axioms CubicHP.Machine.Stack.Forms.Ready.address
#print axioms CubicHP.Machine.Stack.Forms.Ready.sign
#print axioms CubicHP.Machine.Stack.Forms.Ready.split
#print axioms CubicHP.Machine.Stack.Forms.restore
#print axioms CubicHP.Machine.Stack.Forms.Ready.unsplit
#print axioms CubicHP.Machine.Stack.Forms.undo
#print axioms CubicHP.Machine.Stack.Forms.machines
#print axioms CubicHP.Machine.Stack.Forms.reduction
#print axioms CubicHP.Machine.Stack.Fast.sumIndex
#print axioms CubicHP.Machine.Stack.Rounds.Machines.inContext
#print axioms CubicHP.Machine.Stack.Rounds.Machines.withState
#print axioms CubicHP.Machine.Stack.Pins.signed
#print axioms CubicHP.Machine.Stack.Pins.limited_fast
#print axioms CubicHP.Machine.Stack.Pins.agree
#print axioms CubicHP.Machine.Stack.Pins.compose
#print axioms CubicHP.Machine.Stack.Pins.fromSplit_fast
#print axioms CubicHP.Machine.Stack.Pins.limited_uniform
#print axioms CubicHP.Machine.Stack.Pins.limited_poly
#print axioms CubicHP.Machine.Stack.Pins.bounded_source
#check CubicHP.Machine.Stack.Forms.reduction
#check CubicHP.Machine.Stack.Pins.signed
#check CubicHP.Machine.Stack.Pins.fromSplit_fast
#check CubicHP.Machine.Stack.Pins.bounded_source

#print axioms CubicHP.Machine.Stack.Forms.ordered
#print axioms CubicHP.Machine.Stack.Forms.successor
#print axioms CubicHP.Machine.Stack.Forms.cyclic
#print axioms CubicHP.Machine.Stack.Forms.Ready.rotate
#print axioms CubicHP.Machine.Stack.Forms.alt
#print axioms CubicHP.Machine.Stack.Forms.Ready.column
#print axioms CubicHP.Machine.Stack.Forms.Ready.choice
#print axioms CubicHP.Machine.Stack.Forms.Ready.extra
#print axioms CubicHP.Machine.Stack.Forms.Ready.special
#print axioms CubicHP.Machine.Stack.Forms.Ready.spare
#print axioms CubicHP.Machine.Stack.Forms.left
#print axioms CubicHP.Machine.Stack.Forms.middle
#print axioms CubicHP.Machine.Stack.Forms.right
#print axioms CubicHP.Machine.Stack.Forms.alternative
#print axioms CubicHP.Machine.Stack.Forms.Ready.token
#print axioms CubicHP.Machine.Stack.Forms.Ready.positive
#print axioms CubicHP.Machine.Stack.Forms.Ready.assign
#print axioms CubicHP.Machine.Stack.Fast.someIndex
#print axioms CubicHP.Machine.Stack.Fast.marked
#print axioms CubicHP.Machine.Stack.Fast.marking
#print axioms CubicHP.Machine.Stack.Triples.Emits.side
#print axioms CubicHP.Machine.Stack.Triples.Emits.count
#print axioms CubicHP.Machine.Stack.Triples.Emits.table
#print axioms CubicHP.Machine.Stack.Triples.Emits.get
#print axioms CubicHP.Machine.Stack.Triples.emit
#print axioms CubicHP.Machine.Stack.Triples.generate
#print axioms CubicHP.Machine.Stack.Triples.parse
#print axioms CubicHP.Machine.Stack.Triples.reduction
#print axioms CubicHP.Machine.Stack.Triples.withSelection
#print axioms CubicHP.Machine.Stack.Pins.matched_at
#print axioms CubicHP.Machine.Stack.Pins.matched_fast
#print axioms CubicHP.Machine.Stack.Pins.token_agreement
#print axioms CubicHP.Machine.Stack.Pins.token_map
#print axioms CubicHP.Machine.Stack.Pins.fromMatching_fast
#print axioms CubicHP.Machine.Stack.Pins.matched_uniform
#print axioms CubicHP.Machine.Stack.Pins.matched_poly
#print axioms CubicHP.Machine.Stack.Pins.matching_source
#check CubicHP.Machine.Stack.Triples.reduction
#check CubicHP.Machine.Stack.Pins.matched_at
#check CubicHP.Machine.Stack.Pins.token_map
#check CubicHP.Machine.Stack.Pins.fromMatching_fast
#check CubicHP.Machine.Stack.Pins.matching_source

#print axioms CubicHP.Machine.Stack.Patches.length
#print axioms CubicHP.Machine.Stack.Patches.shared
#print axioms CubicHP.Machine.Stack.Patches.put
#print axioms CubicHP.Machine.Stack.Patches.edge_at
#print axioms CubicHP.Machine.Stack.Patches.corner_at
#print axioms CubicHP.Machine.Stack.Patches.inside
#print axioms CubicHP.Machine.Stack.Patches.outside
#print axioms CubicHP.Machine.Stack.Patches.independent
#print axioms CubicHP.Machine.Stack.Patches.privateEdge
#print axioms CubicHP.Machine.Stack.Patches.rimEdge
#print axioms CubicHP.Machine.Stack.Patches.innerBlock
#print axioms CubicHP.Machine.Stack.Patches.outerBlock
#print axioms CubicHP.Machine.Stack.Patches.readPair
#print axioms CubicHP.Machine.Stack.Patches.testFace
#print axioms CubicHP.Machine.Stack.Patches.testAll
#print axioms CubicHP.Machine.Stack.Patches.choose
#print axioms CubicHP.Machine.Stack.Patches.generate
#print axioms CubicHP.Machine.Stack.Patches.parse
#print axioms CubicHP.Machine.Stack.Patches.guarantees
#print axioms CubicHP.Machine.Stack.Patches.reduction
#print axioms CubicHP.Machine.Stack.Patches.readSelection
#print axioms CubicHP.Machine.Stack.Patches.withGraph
#print axioms CubicHP.Machine.Stack.Graphs.Emits.len
#print axioms CubicHP.Machine.Stack.Graphs.Emits.ab
#print axioms CubicHP.Machine.Stack.Graphs.Emits.bc
#print axioms CubicHP.Machine.Stack.Graphs.Emits.ac
#print axioms CubicHP.Machine.Stack.Graphs.emit
#print axioms CubicHP.Machine.Stack.Graphs.index
#print axioms CubicHP.Machine.Stack.Graphs.split
#print axioms CubicHP.Machine.Stack.Graphs.member
#print axioms CubicHP.Machine.Stack.Fast.memberOf
#print axioms CubicHP.Machine.Stack.Fast.tabulateSet
#print axioms CubicHP.Machine.Stack.Pins.graph_at
#print axioms CubicHP.Machine.Stack.Pins.graphs_fast
#print axioms CubicHP.Machine.Stack.Pins.graphs_uniform
#print axioms CubicHP.Machine.Stack.Pins.graphs_poly
#print axioms CubicHP.Machine.Stack.Pins.built
#print axioms CubicHP.Machine.Stack.Pins.parts_eq
#print axioms CubicHP.Machine.Stack.Pins.fromGraph_fast
#print axioms CubicHP.Machine.Stack.Pins.convert_mask
#print axioms CubicHP.Machine.Stack.Pins.retrieve_eq
#print axioms CubicHP.Machine.Stack.Pins.graph_source
#check CubicHP.Machine.Stack.Patches.Guarantees
#check CubicHP.Machine.Stack.Patches.reduction
#check CubicHP.Machine.Stack.Pins.parts_eq
#check CubicHP.Machine.Stack.Pins.retrieve_eq
#check CubicHP.Machine.Stack.Pins.graph_source

#print axioms CubicHP.Machine.Stack.Count.pairNat
#print axioms CubicHP.Machine.Stack.Counts.len
#print axioms CubicHP.Machine.Stack.Counts.get
#print axioms CubicHP.Machine.Stack.Counts.take
#print axioms CubicHP.Machine.Stack.Counts.sum
#print axioms CubicHP.Machine.Stack.Counts.offset
#print axioms CubicHP.Machine.Stack.offset_test
#print axioms CubicHP.Machine.Stack.Counts.rank
#print axioms CubicHP.Machine.Stack.Counts.split
#print axioms CubicHP.Machine.Stack.records_flatten
#print axioms CubicHP.Machine.Stack.Table.blocks
#print axioms CubicHP.Machine.Stack.Table.indexed
#print axioms CubicHP.Machine.Stack.Table.optional
#print axioms CubicHP.Machine.Stack.Unions.Sizes.take
#print axioms CubicHP.Machine.Stack.Unions.Sizes.base
#print axioms CubicHP.Machine.Stack.Unions.Sizes.target
#print axioms CubicHP.Machine.Stack.Unions.Sizes.copies
#print axioms CubicHP.Machine.Stack.Unions.Sizes.weights
#print axioms CubicHP.Machine.Stack.Unions.Sizes.total
#print axioms CubicHP.Machine.Stack.Unions.address_eq
#print axioms CubicHP.Machine.Stack.Unions.Sizes.index
#print axioms CubicHP.Machine.Stack.Unions.Sizes.invert
#print axioms CubicHP.Machine.Stack.Unions.family
#print axioms CubicHP.Machine.Stack.Unions.Family.take
#print axioms CubicHP.Machine.Stack.Unions.Family.atGraph
#print axioms CubicHP.Machine.Stack.Unions.markPair
#print axioms CubicHP.Machine.Stack.Unions.Family.row
#print axioms CubicHP.Machine.Stack.Unions.Family.emit
#print axioms CubicHP.Machine.Stack.Unions.Sizes.query
#print axioms CubicHP.Machine.Stack.Unions.Sizes.project
#print axioms CubicHP.Machine.Stack.Unions.Sizes.collect
#print axioms CubicHP.Machine.Stack.Pins.graphs_table
#print axioms CubicHP.Machine.Stack.Pins.family
#print axioms CubicHP.Machine.Stack.Pins.combined_fast
#print axioms CubicHP.Machine.Stack.Pins.combined_uniform
#print axioms CubicHP.Machine.Stack.Pins.combined_poly
#print axioms CubicHP.Machine.Stack.Pins.component_decoder
#print axioms CubicHP.Machine.Stack.Pins.fromTable
#print axioms CubicHP.Machine.Stack.Pins.answers_fast
#print axioms CubicHP.Machine.Stack.Pins.answers_indexed
#print axioms CubicHP.Machine.Stack.Pins.union_source
#print axioms CubicHP.Machine.Stack.Pins.graph_input
#print axioms CubicHP.Machine.Stack.Pins.word_via_graph
#print axioms CubicHP.Machine.Stack.Pins.mask_via_graph
#print axioms CubicHP.Machine.Stack.Pins.list_eq
#print axioms CubicHP.Machine.Stack.Pins.table_via_graph
#print axioms CubicHP.Machine.Stack.Pins.of_graph_programs
#print axioms CubicHP.Machine.Stack.Coded.agreement
#check CubicHP.Machine.Stack.Unions.Family.emit
#check CubicHP.Machine.Stack.Unions.Sizes.project
#check CubicHP.Machine.Stack.Pins.union_source
#check CubicHP.Machine.Stack.Coded.Programs
#check CubicHP.Machine.Stack.Coded.agreement
#check CubicHP.Machine.Stack.Pins.of_graph_programs

#print axioms CubicHP.Machine.Stack.Signed.const
#print axioms CubicHP.Machine.Stack.Signed.diff
#print axioms CubicHP.Machine.Stack.Signed.add
#print axioms CubicHP.Machine.Stack.Signed.sub
#print axioms CubicHP.Machine.Stack.Signed.eq
#print axioms CubicHP.Machine.Stack.Signed.take
#print axioms CubicHP.Machine.Stack.Signed.sum
#print axioms CubicHP.Machine.Stack.Position.const
#print axioms CubicHP.Machine.Stack.Position.of_select
#print axioms CubicHP.Machine.Stack.Position.sub
#print axioms CubicHP.Machine.Stack.Position.eq
#print axioms CubicHP.Machine.Stack.Position.add
#print axioms CubicHP.Machine.Stack.Position.mem
#print axioms CubicHP.Machine.Stack.Position.adj
#print axioms CubicHP.Machine.Stack.Position.take
#print axioms CubicHP.Machine.Stack.Position.sum
#print axioms CubicHP.Machine.Stack.Fast.allFin
#print axioms CubicHP.Machine.Stack.Fast.allPairs
#print axioms CubicHP.Machine.Stack.Walks.step_next
#print axioms CubicHP.Machine.Stack.Walks.next
#print axioms CubicHP.Machine.Stack.Walks.check_next
#print axioms CubicHP.Machine.Stack.Walks.parse_iff
#print axioms CubicHP.Machine.Stack.Walks.length
#print axioms CubicHP.Machine.Stack.Walks.readBit
#print axioms CubicHP.Machine.Stack.Walks.direction
#print axioms CubicHP.Machine.Stack.Walks.legal
#print axioms CubicHP.Machine.Stack.Walks.prefix_eq
#print axioms CubicHP.Machine.Stack.Walks.point_at
#print axioms CubicHP.Machine.Stack.Walks.accepted
#print axioms CubicHP.Machine.Stack.Walks.valid_iff
#print axioms CubicHP.Machine.Stack.Walks.implies
#print axioms CubicHP.Machine.Stack.Walks.distinct
#print axioms CubicHP.Machine.Stack.Walks.unit
#print axioms CubicHP.Machine.Stack.Walks.validate
#print axioms CubicHP.Machine.Stack.Walks.letters_word
#print axioms CubicHP.Machine.Stack.Walks.word_size
#print axioms CubicHP.Machine.Stack.Walks.isH
#print axioms CubicHP.Machine.Stack.Walks.access
#print axioms CubicHP.Machine.Stack.Walks.Access.get
#print axioms CubicHP.Machine.Stack.Walks.Access.take
#print axioms CubicHP.Machine.Stack.Walks.count_eq
#print axioms CubicHP.Machine.Stack.Walks.test
#print axioms CubicHP.Machine.Stack.Walks.score
#print axioms CubicHP.Machine.Stack.Walks.hp_letters
#print axioms CubicHP.Machine.Stack.Walks.test_poly
#print axioms CubicHP.Machine.Stack.Walks.value_poly
#print axioms CubicHP.Machine.Stack.Walks.verification
#print axioms CubicHP.Machine.Stack.Coded.checked
#print axioms CubicHP.Machine.Stack.Coded.programs
#print axioms CubicHP.Machine.Stack.Coded.of_checked
#check CubicHP.Machine.Stack.Walks.valid_iff
#check CubicHP.Machine.Stack.Walks.validate
#check CubicHP.Machine.Stack.Walks.score
#check CubicHP.Machine.Stack.Walks.verifier
#check CubicHP.Machine.Stack.Walks.verification
#check CubicHP.Machine.Stack.Coded.Extraction
#check CubicHP.Machine.Stack.Coded.of_checked

#print axioms CubicHP.Machine.Stack.setBits_size
#print axioms CubicHP.Machine.Stack.Fast.setCard
#print axioms CubicHP.Machine.Stack.Fast.setEmpty
#print axioms CubicHP.Machine.Stack.Slices.zero
#print axioms CubicHP.Machine.Stack.Slices.step
#print axioms CubicHP.Machine.Stack.Slices.done
#print axioms CubicHP.Machine.Stack.Slices.best_eq
#print axioms CubicHP.Machine.Stack.Slices.preferFast
#print axioms CubicHP.Machine.Stack.Slices.maximum
#print axioms CubicHP.Machine.Stack.Slices.Lists.fin
#print axioms CubicHP.Machine.Stack.Slices.Lists.pair
#print axioms CubicHP.Machine.Stack.Slices.Lists.atPos
#print axioms CubicHP.Machine.Stack.Slices.Lists.first
#print axioms CubicHP.Machine.Stack.Slices.first
#print axioms CubicHP.Machine.Stack.Slices.Index.take
#print axioms CubicHP.Machine.Stack.Slices.Tags.take
#print axioms CubicHP.Machine.Stack.Slices.Layout.take
#print axioms CubicHP.Machine.Stack.Slices.Tags.equal
#print axioms CubicHP.Machine.Stack.Slices.touch
#print axioms CubicHP.Machine.Stack.Slices.binding
#print axioms CubicHP.Machine.Stack.Slices.accepts
#print axioms CubicHP.Machine.Stack.Slices.listed
#print axioms CubicHP.Machine.Stack.Slices.Index.rank
#print axioms CubicHP.Machine.Stack.Slices.split
#print axioms CubicHP.Machine.Stack.Slices.size
#print axioms CubicHP.Machine.Stack.Slices.rank2
#print axioms CubicHP.Machine.Stack.Slices.split2
#print axioms CubicHP.Machine.Stack.Slices.extract
#print axioms CubicHP.Machine.Stack.Slices.pairLeft
#print axioms CubicHP.Machine.Stack.Slices.pairRight
#print axioms CubicHP.Machine.Stack.Slices.triangle
#print axioms CubicHP.Machine.Stack.Slices.member
#print axioms CubicHP.Machine.Stack.Slices.slice
#print axioms CubicHP.Machine.Stack.Slices.recovery
#print axioms CubicHP.Machine.Stack.Coded.decode_eq
#print axioms CubicHP.Machine.Stack.Coded.decode_codes
#print axioms CubicHP.Machine.Stack.Coded.decode_layout
#print axioms CubicHP.Machine.Stack.Coded.of_layout
#check CubicHP.Machine.Stack.Slices.maximum
#check CubicHP.Machine.Stack.Slices.first
#check CubicHP.Machine.Stack.Slices.binding
#check CubicHP.Machine.Stack.Slices.extract
#check CubicHP.Machine.Stack.Slices.recovery
#check CubicHP.Machine.Stack.Coded.LayoutProgram
#check CubicHP.Machine.Stack.Coded.of_layout

#print axioms CubicHP.Machine.Stack.Table.build
#print axioms CubicHP.Machine.Stack.Table.rows
#print axioms CubicHP.Machine.Stack.Table.row
#print axioms CubicHP.Machine.Stack.Table.change
#print axioms CubicHP.Machine.Stack.Table.take
#print axioms CubicHP.Machine.Stack.Table.drop
#print axioms CubicHP.Machine.Stack.Table.reverse
#print axioms CubicHP.Machine.Stack.Weave.gates
#print axioms CubicHP.Machine.Stack.Weave.active
#print axioms CubicHP.Machine.Stack.Weave.supplyPlanRows
#print axioms CubicHP.Machine.Stack.Weave.invariant
#print axioms CubicHP.Machine.Stack.Weave.finish_eq
#print axioms CubicHP.Machine.Stack.Weave.lengths
#print axioms CubicHP.Machine.Stack.Weave.bound
#print axioms CubicHP.Machine.Stack.Weave.space
#print axioms CubicHP.Machine.Stack.Weave.finish
#print axioms CubicHP.Machine.Stack.Weave.feed
#print axioms CubicHP.Machine.Stack.Weave.supplyRows
#print axioms CubicHP.Machine.Stack.Weave.dataRows
#print axioms CubicHP.Machine.Stack.Weave.dataStrands
#print axioms CubicHP.Machine.Stack.Weave.supplyStrands
#print axioms CubicHP.Machine.Stack.Weave.idleStrand
#print axioms CubicHP.Machine.Stack.Weave.strands
#print axioms CubicHP.Machine.Stack.Weave.dimersFast
#print axioms CubicHP.Machine.Stack.Weave.throughFast
#print axioms CubicHP.Machine.Stack.Weave.spanFast
#print axioms CubicHP.Machine.Stack.Weave.between
#print axioms CubicHP.Machine.Stack.Weave.capFast
#print axioms CubicHP.Machine.Stack.Weave.compiled
#print axioms CubicHP.Machine.Stack.Weave.pieceTable
#print axioms CubicHP.Machine.Stack.Weave.wordFast
#print axioms CubicHP.Machine.Stack.Weave.generate
#print axioms CubicHP.Machine.Stack.Weave.difference
#print axioms CubicHP.Machine.Stack.Weave.originFast
#print axioms CubicHP.Machine.Stack.Weave.missesFast
#print axioms CubicHP.Machine.Stack.Weave.visitFast
#print axioms CubicHP.Machine.Stack.Weave.indexFast
#print axioms CubicHP.Machine.Stack.Weave.dataPosition
#print axioms CubicHP.Machine.Stack.Weave.returnPosition
#print axioms CubicHP.Machine.Stack.Weave.layout
#print axioms CubicHP.Machine.Stack.Coded.generated
#print axioms CubicHP.Machine.Stack.Coded.programs_of_tags
#print axioms CubicHP.Machine.Stack.Coded.of_tags
#check CubicHP.Machine.Stack.Weave.supplyRows
#check CubicHP.Machine.Stack.Weave.generate
#check CubicHP.Machine.Stack.Weave.layout
#check CubicHP.Machine.Stack.Coded.TagProgram
#check CubicHP.Machine.Stack.Coded.programs_of_tags
#check CubicHP.Machine.Stack.Coded.of_tags

#print axioms CubicHP.Machine.Stack.Coding.width_eq
#print axioms CubicHP.Machine.Stack.Coding.logTwo
#print axioms CubicHP.Machine.Stack.Coding.scales
#print axioms CubicHP.Machine.Stack.Coding.scaleCount
#print axioms CubicHP.Machine.Stack.Coding.within
#print axioms CubicHP.Machine.Stack.Coding.upper
#print axioms CubicHP.Machine.Stack.Coding.scaleAt
#print axioms CubicHP.Machine.Stack.Coding.monotone
#print axioms CubicHP.Machine.Stack.Coding.short
#print axioms CubicHP.Machine.Stack.Coding.heightCount
#print axioms CubicHP.Machine.Stack.Coding.spans
#print axioms CubicHP.Machine.Stack.Coding.port_small
#print axioms CubicHP.Machine.Stack.Coding.capacity
#print axioms CubicHP.Machine.Stack.Coding.portCount
#print axioms CubicHP.Machine.Stack.Coding.spanCount
#print axioms CubicHP.Machine.Stack.Coding.packetCount
#print axioms CubicHP.Machine.Stack.Coding.dimensions
#print axioms CubicHP.Machine.Stack.Coding.vertex_inj
#print axioms CubicHP.Machine.Stack.Coding.endpoint
#print axioms CubicHP.Machine.Stack.Coding.vertices
#print axioms CubicHP.Machine.Stack.Coding.first
#print axioms CubicHP.Machine.Stack.Coding.number
#print axioms CubicHP.Machine.Stack.Coding.vector
#print axioms CubicHP.Machine.Stack.Coding.bitAt
#print axioms CubicHP.Machine.Stack.Coding.root
#print axioms CubicHP.Machine.Stack.Coding.split_source
#print axioms CubicHP.Machine.Stack.Coding.same
#print axioms CubicHP.Machine.Stack.Coding.name_eq
#print axioms CubicHP.Machine.Stack.Coding.atRoot
#print axioms CubicHP.Machine.Stack.Coding.lower
#print axioms CubicHP.Machine.Stack.Coding.continuation
#print axioms CubicHP.Machine.Stack.Coding.atZero
#print axioms CubicHP.Machine.Stack.Coding.parameter
#print axioms CubicHP.Machine.Stack.Coding.digitFast
#print axioms CubicHP.Machine.Stack.Coding.expand
#print axioms CubicHP.Machine.Stack.Coding.name
#print axioms CubicHP.Machine.Stack.Coding.tags
#print axioms CubicHP.Machine.Stack.Coding.of_symbols
#check CubicHP.Machine.Stack.Coding.dimensions
#check CubicHP.Machine.Stack.Coding.root
#check CubicHP.Machine.Stack.Coding.name_eq
#check CubicHP.Machine.Stack.Coding.SymbolProgram
#check CubicHP.Machine.Stack.Coding.expand
#check CubicHP.Machine.Stack.Coding.tags
#check CubicHP.Machine.Stack.Coding.of_symbols

#print axioms CubicHP.Machine.Stack.Quad.Jobs.atDepth
#print axioms CubicHP.Machine.Stack.Quad.Jobs.fits
#print axioms CubicHP.Machine.Stack.Quad.Jobs.descend
#print axioms CubicHP.Machine.Stack.Quad.pathStep
#print axioms CubicHP.Machine.Stack.Quad.request
#print axioms CubicHP.Machine.Stack.Quad.layerBound
#print axioms CubicHP.Machine.Stack.Quad.rowCount
#print axioms CubicHP.Machine.Stack.Quad.layerSpace
#print axioms CubicHP.Machine.Stack.Quad.terminals
#print axioms CubicHP.Machine.Stack.Quad.inner
#print axioms CubicHP.Machine.Stack.Quad.compute
#print axioms CubicHP.Machine.Stack.BinaryTower.halves
#print axioms CubicHP.Machine.Stack.BinaryTower.gen
#print axioms CubicHP.Machine.Stack.BinaryTower.inv
#print axioms CubicHP.Machine.Stack.BinaryTower.zipped
#print axioms CubicHP.Machine.Stack.BinaryTower.addFast
#print axioms CubicHP.Machine.Stack.BinaryTower.halfCount
#print axioms CubicHP.Machine.Stack.BinaryTower.lengths
#print axioms CubicHP.Machine.Stack.BinaryTower.shift_len
#print axioms CubicHP.Machine.Stack.BinaryTower.unshift_len
#print axioms CubicHP.Machine.Stack.BinaryTower.halve
#print axioms CubicHP.Machine.Stack.BinaryTower.shiftPrograms
#print axioms CubicHP.Machine.Stack.BinaryTower.shiftFast
#print axioms CubicHP.Machine.Stack.BinaryTower.unshiftFast
#print axioms CubicHP.Machine.Stack.BinaryTower.times_len
#print axioms CubicHP.Machine.Stack.BinaryTower.joinFast
#print axioms CubicHP.Machine.Stack.BinaryTower.productPrograms
#print axioms CubicHP.Machine.Stack.BinaryTower.multiply
#print axioms CubicHP.Machine.Stack.BinaryTower.baseLaw
#print axioms CubicHP.Machine.Stack.BinaryTower.pairSize
#print axioms CubicHP.Machine.Stack.BinaryTower.pairAdd
#print axioms CubicHP.Machine.Stack.BinaryTower.pairGen
#print axioms CubicHP.Machine.Stack.BinaryTower.pairInverse
#print axioms CubicHP.Machine.Stack.BinaryTower.product_bind
#print axioms CubicHP.Machine.Stack.BinaryTower.pairMul
#print axioms CubicHP.Machine.Stack.BinaryTower.doubleLaw
#print axioms CubicHP.Machine.Stack.BinaryTower.castLaw
#print axioms CubicHP.Machine.Stack.BinaryTower.towerLaw
#print axioms CubicHP.Machine.Stack.BinaryTower.ground_law
#print axioms CubicHP.Machine.Stack.BinaryTower.extension_law
#print axioms CubicHP.Machine.Stack.BinaryTower.Operation.repeatFast
#print axioms CubicHP.Machine.Stack.BinaryTower.squareOp
#print axioms CubicHP.Machine.Stack.BinaryTower.inverseOp
#print axioms CubicHP.Machine.Stack.BinaryTower.inverse_power
#print axioms CubicHP.Machine.Stack.BinaryTower.power_bits
#print axioms CubicHP.Machine.Stack.BinaryTower.adjusted
#print axioms CubicHP.Machine.Stack.BinaryTower.powerFast
#check CubicHP.Machine.Stack.Quad.compute
#check CubicHP.Machine.Stack.BinaryTower.multiply
#check CubicHP.Machine.Stack.BinaryTower.ground_law
#check CubicHP.Machine.Stack.BinaryTower.extension_law
#check CubicHP.Machine.Stack.BinaryTower.adjusted
#check CubicHP.Machine.Stack.BinaryTower.powerFast

#print axioms CubicHP.Machine.Stack.BinaryTower.form_size
#print axioms CubicHP.Machine.Stack.BinaryTower.evalBits
#print axioms CubicHP.Machine.Stack.BinaryTower.formPrograms
#print axioms CubicHP.Machine.Stack.BinaryTower.formFast
#print axioms CubicHP.Machine.Stack.BinaryTower.evaluateFast
#print axioms CubicHP.Machine.Stack.BinaryTower.point_order
#print axioms CubicHP.Machine.Stack.BinaryTower.initialFast
#print axioms CubicHP.Machine.Stack.BinaryTower.valueFast
#print axioms CubicHP.Machine.Stack.BinaryTower.flatOrder
#print axioms CubicHP.Machine.Stack.BinaryTower.padOrder
#print axioms CubicHP.Machine.Stack.BinaryTower.symbol_order
#print axioms CubicHP.Machine.Stack.BinaryTower.symbolFast
#print axioms CubicHP.Machine.Stack.BinaryTower.levelFast
#print axioms CubicHP.Machine.Stack.BinaryTower.symbols
#print axioms CubicHP.Machine.unrestricted_cubic_hp_apx_hard
#print axioms CubicHP.Machine.unrestricted_cubic_hp_certificate
#check CubicHP.Machine.Stack.BinaryTower.evalBits
#check CubicHP.Machine.Stack.BinaryTower.formFast
#check CubicHP.Machine.Stack.BinaryTower.symbol_order
#check CubicHP.Machine.Stack.BinaryTower.symbols
#check CubicHP.Machine.unrestricted_cubic_hp_apx_hard
#check CubicHP.Machine.unrestricted_cubic_hp_certificate
#print axioms CubicHP.Machine.unrestricted_walk_transfer
#check CubicHP.Machine.unrestricted_walk_transfer

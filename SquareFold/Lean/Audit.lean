import SquareFold

/-! Audit the current public frontier. A conditional result is always
printed with its signature. -/
open SquareFold
#print Certified
#check assemble
#print axioms assemble
#print axioms optimum_bound
#print axioms finite_cover
#print axioms distinct_entries
#print axioms Large.table
#print axioms Large.from_bounds
#print axioms Large.symmetric
#print axioms Plans.approximation
#print axioms Fan.draw
#print axioms Fan.atStart
#print axioms Fan.turn_points
#print axioms Fan.triple_points
#check Fan.guarantee
#print axioms Fan.guarantee
#print axioms small_of_interval
#print axioms perimeter
#print axioms Circle.marks_le
#print axioms Circle.interval_of_coverage
#check from_certificates
#print axioms from_certificates
#print axioms Circle.sum_exact
#print axioms Circle.coverage_iff
#print axioms Projection.alternatives
#print axioms Projection.prune
#print axioms Rung.link
#print axioms Rung.short
#print axioms Rung.tall
#print axioms Rung.slideLeft
#print axioms Rung.slideRight
#print axioms Rung.Layer.stack
#print axioms Rung.Layer.toFold
#print axioms Rung.Loop.paid_claims
#print axioms Rung.Layer.pays_stack
#print axioms Rung.Layer.paid_closed
#print axioms Rung.Layer.pays_right
#print axioms Rung.Layer.pays_left
#print axioms Rung.Layer.pays_switch
#print axioms Rung.hook
#print axioms Rung.Layer.pays_hooks
#print axioms Rung.Layer.pays_partners
#print axioms Rung.Layer.pays_partnersRev
#print axioms Rung.Schedule.realizes
#print axioms Demo.certified
#print axioms Demo.coordinates
#print axioms Demo.actual
#print axioms Circle.diff_stretch
#print axioms Circle.dist_present
#print axioms Circle.Extends.guards
#print axioms Circle.expand
#print axioms Circle.interpret
#print axioms Circle.Plan.realizes
#check Circle.realizes
#print axioms Circle.realizes
#check from_plans
#print axioms from_plans
#print axioms Circle.Search.at_move
#print axioms Circle.depth
#print axioms Circle.Search.cache_eq
#print axioms Circle.Search.solved
#print axioms Circle.Search.dominates
#print axioms Circle.Search.enough
#print axioms Demo.optimized
#print Circle.Search.Witnesses
#check from_witnesses
#print axioms from_witnesses
#print axioms Circle.arc_parity
#print axioms Circle.Quad.works
#print axioms Circle.Cover.adequate
#print axioms Circle.checked6
#print axioms Circle.checked7
#print axioms Circle.checked8
#print axioms Circle.Search.covered_three
#check Circle.Search.through_three
#print axioms Circle.Search.through_three
#check from_four
#print axioms from_four
#print axioms Circle.Partial.transition
#print axioms Circle.Partial.Path.validated
#print axioms Circle.Partial.Tree.verified
#print axioms Circle.Partial.Book.checked
#print axioms Circle.Partial.Complete.join
#print axioms Circle.Search.covered_4
#print axioms Circle.Search.covered_5
#print axioms Circle.Search.covered_6
#check Circle.Search.through_6
#print axioms Circle.Search.through_6
#check from_seven
#print axioms from_seven
#print axioms Circle.dist_rot
#print axioms Circle.relabel
#print axioms Circle.Orbit.prune
#print axioms Circle.Orbit.sufficient
#print axioms Circle.Orbit.Balanced7.covered
#print axioms Circle.Orbit.Balanced8.covered
#print axioms Circle.Orbit.Balanced9.covered
#check Circle.Search.through_nine
#print axioms Circle.Search.through_nine
#print axioms Circle.Search.eight
#print Circle.Search.Pending
#print axioms Circle.Search.jumps
#print axioms Circle.Search.short_of_pending
#check from_thresholds
#print axioms from_thresholds
#print axioms Circle.merged_dist
#print axioms Circle.lift_merged
#print axioms Circle.transfer_sublist
#print axioms Circle.Incomplete.either
#print axioms Circle.Orbit.least
#print axioms Circle.Orbit.Forest.checked
#print axioms Circle.Orbit.Region.sufficient
#print axioms Circle.Orbit.Projected10.covered
#print axioms Circle.Bands.clock
#print axioms Circle.Bands.script
#print axioms Circle.Plan.robust_sound
#print axioms Circle.Partial.Refine.checked
#print axioms Circle.Orbit.Projected10.finalRow
#print axioms Circle.Search.covered_ten
#print axioms Circle.Search.nine
#check Circle.Search.through_eleven
#print axioms Circle.Search.through_eleven
#print Circle.Search.Tail
#check from_twelve
#print axioms from_twelve
#print axioms Circle.Orbit.Compact12.covered
#print axioms Circle.Search.ten
#check Circle.Search.through_twelve
#print axioms Circle.Search.through_twelve
#check Circle.Search.requested_thirteen
#print axioms Circle.Search.requested_thirteen
#print axioms from_thirteen
#print axioms Circle.Orbit.Compact13.covered
#print axioms Circle.Orbit.Compact13.finalRow0
#print axioms Circle.Orbit.Compact13.full
#print axioms Circle.Search.eleven
#check Circle.Search.through_thirteen
#print axioms Circle.Search.through_thirteen
#check Circle.Search.requested_fourteen
#print axioms Circle.Search.requested_fourteen
#print axioms from_fourteen
#print axioms Middle.atCount_excludes
#print axioms Middle.beyond_nonneg
#print axioms Middle.screen_excludes
#print axioms Middle.count
#print axioms Middle.count_hard
#print axioms Middle.score
#print axioms Middle.earned
#print axioms Middle.resolved
#check Middle.exact_split
#print axioms Middle.exact_split
#print axioms Plans.middle_of_split
#check from_split
#print axioms from_split
#print axioms Middle.top_bound
#print axioms Middle.flag_bound
#print axioms Middle.extremes
#print axioms Middle.rejected_false
#print axioms Middle.tested_excludes
#print axioms Middle.verified
#print axioms Middle.extra_count
#print axioms Middle.detailed_count
#print axioms Middle.flagged_score
#print axioms Middle.earned_flags
#print axioms Middle.keys
#print axioms Middle.consistent
#check Middle.survives
#print axioms Middle.survives
#print axioms Plans.detailed_of_flags
#check from_flags
#print axioms from_flags
#print axioms Middle.mixed_missing
#print axioms Middle.Matrix.product_bound
#print axioms Middle.protect
#print axioms Middle.Matrix.correction
#print axioms Middle.Matrix.floor_bound
#print axioms Middle.Matrix.universal
#check Middle.Matrix.half
#print axioms Middle.Matrix.half
#print axioms Middle.odd_check
#print axioms Middle.edge_bound
#print axioms Middle.Filters.accepted
#print axioms Middle.Filters.eliminated
#print axioms Middle.directedTable
#print axioms Middle.directed_count
#print axioms Middle.finer_count
#print axioms Middle.restricted
#print axioms Middle.directed_score
#print axioms Middle.Remaining.survives
#print axioms Plans.profiles_of_directed
#check from_directed
#print axioms from_directed
#print axioms Units.criterion
#print axioms Units.mate_injective
#print axioms Units.mixed
#print axioms Units.solo_long
#print axioms Units.total
#print axioms Units.forced
#print axioms Units.split_seconds
#print axioms Units.mixed_eq
#check Units.directed_bound
#print axioms Units.directed_bound
#print axioms Units.reading
#print axioms Units.reverse_count
#print axioms Units.limits
#print axioms Units.edge_count
#print axioms Units.isolated_bound
#print axioms Units.Products.ledger
#print axioms Units.Products.directed
#print axioms Units.at_entry
#print axioms Units.at_cap
#print axioms Plans.middle_of_common
#print axioms Plans.drawings_of_common
#check from_products
#print axioms from_products
#print axioms Units.rep_mem
#print axioms Units.mass_fiber
#print axioms Units.card_heads
#print axioms Units.block_count
#print axioms Units.block_sum
#print axioms Units.totalX
#print axioms Units.totalY
#print axioms Units.base_total
#print axioms Units.edge_total
#print axioms Cuts.fits
#print axioms Cuts.nested
#print axioms Cuts.uniqueX
#print axioms Cuts.uniqueY
#print axioms Cuts.coversX
#print axioms Cuts.coversY
#check Cuts.subproduct
#print axioms Cuts.subproduct
#print axioms Cuts.transfer
#print axioms Cuts.transfer_inj
#print axioms Cuts.aggregate
#print axioms Cuts.average
#print axioms Units.apart_arms
#print axioms Units.net_sum
#print axioms Units.insertion_sum
#print axioms Units.price_bound
#print axioms Units.dominates
#print axioms Units.Comparison.products
#print axioms Units.arms_disjoint
#print axioms Units.obligation_of_cuts
#print axioms Plans.common_of_cuts
#check from_cuts
#print axioms from_cuts
#print axioms Units.near_one
#print axioms Units.near_twice
#print axioms Units.near_bounds
#print axioms Units.earliest
#print axioms Units.near_three
#print axioms Units.Bonus.front_rest
#print axioms Units.Bonus.rest_card
#print axioms Units.Bonus.twice_card
#print axioms Units.Bonus.short_twice
#print axioms Units.Bonus.short_second
#print axioms Units.Bonus.partial_sub
#print axioms Units.Bonus.full_limit
#print axioms Units.Bonus.partial_bound
#print axioms Units.Bonus.side_sub
#print axioms Units.Bonus.shallow_bound
#print axioms Units.Bonus.compulsory_bound
#print axioms Units.Bonus.front_bound
#print axioms Units.Bonus.first_bound
#print axioms Units.Bonus.second_bound
#print axioms Units.Bonus.total_bound
#print axioms Units.Bonus.opening_bound
#check Units.Bonus.enough
#print axioms Units.Bonus.enough
#print axioms Units.Prices.comparison
#print axioms Plans.cuts_of_prices
#check from_prices
#print axioms from_prices
#print axioms Units.Tag.table
#print axioms Units.Tag.first_tag
#print axioms Units.Tag.late_tag
#print axioms Units.Bonus.ordinary_one
#print axioms Units.Bonus.ordinary_two
#print axioms Units.Bonus.ordinary
#print axioms Units.Bonus.opening
#print axioms Units.Bonus.terminal_one
#print axioms Units.Bonus.terminal_three
#print axioms Units.Bonus.posted_bound
#print axioms Units.touches_eq
#print axioms Units.close_cost
#print axioms Units.deep_cost
#print axioms Units.caps_paid
#print axioms Units.basic_bound
#print axioms Units.table_price
#print axioms Units.cut_le
#print axioms Plans.Request.fit
#print axioms Plans.prices_of_tables
#check from_tables
#print axioms from_tables
#print axioms Replay.advance
#print axioms Replay.promise_ok
#print axioms Replay.sound
#print axioms Replay.Plain.checked
#print axioms Replay.Marked.checked
#check Replay.closed
#print axioms Replay.closed
#print axioms Replay.ordinary_checked
#print axioms Replay.terminal_checked
#print axioms Replay.begin_checked
#print axioms Replay.concrete
#print axioms Replay.price_label
#print axioms Replay.weak_length
#print axioms Replay.offered
#print axioms Replay.budget
#print axioms Replay.Schedule.legal
#print axioms Replay.Schedule.total_price
#print axioms Replay.Schedule.single
#check Replay.Schedule.guarantee
#print axioms Replay.Schedule.guarantee
#print axioms Replay.Schedule.realized
#print axioms Replay.drawing_bound
#print axioms Plans.insertion_of_scheduled
#check from_schedules
#print axioms from_schedules
#print axioms Replay.regular
#print axioms Replay.terminal_payment
#print axioms Replay.omitted
#print axioms Replay.insertion_eq
#print axioms Replay.moreBack
#print axioms Replay.addBlock
#print axioms Drawing.flip_rules
#print axioms Drawing.weaker
#print axioms Drawing.Trail.join
#print axioms Drawing.close
#print axioms Drawing.Tile.wrap
#print axioms Drawing.horizontal
#print axioms Drawing.horizontal_pays
#print axioms Drawing.Tile.wrap_pays
#print axioms Drawing.Tile.with_rung
#print axioms Drawing.Opening.loop
#print axioms Drawing.Opening.collect
#print axioms Drawing.Stack.compile
#print axioms Drawing.Stack.pays
#check Drawing.Stack.collect
#print axioms Drawing.Stack.collect
#print axioms Drawing.Opening.single_pays
#print axioms Drawing.turn
#print axioms Drawing.turn_pays
#print axioms Drawing.Opening.vertical
#print axioms Drawing.Opening.sideways
#print axioms Drawing.Opening.Double.payRight
#print axioms Drawing.Opening.Double.payLeft
#print axioms Drawing.Opening.drawn
#check Drawing.Opening.seed_fold
#print axioms Drawing.Opening.seed_fold
#print axioms Drawing.Tile.flip
#print axioms Drawing.Tile.flip_pays
#print axioms Drawing.Route.attach
#print axioms Drawing.Route.flip
#print axioms Drawing.Route.extend
#print axioms Drawing.pivot
#print axioms Drawing.share_pays
#print axioms Drawing.Request.sizes
#print axioms Drawing.Produces.flip
#print axioms Drawing.rise_route
#print axioms Drawing.Route.trim
#print axioms Drawing.Request.vertical_even
#print axioms Drawing.Request.high_change
#print axioms Drawing.Request.rise
#print axioms Drawing.slide
#print axioms Drawing.partners
#print axioms Drawing.Request.turn_allowed
#print axioms Drawing.Request.even
#print axioms Drawing.Request.low_change
#print axioms Drawing.Request.side_change
#print axioms Drawing.Request.square
#print axioms Drawing.Request.odd
#check Drawing.Request.unsigned
#print axioms Drawing.Request.unsigned
#print axioms Drawing.bonuses
#print axioms Drawing.Tile.onA
#print axioms Drawing.Tile.onB
#print axioms Drawing.Tile.across
#print axioms Drawing.marked_right
#print axioms Drawing.marked_left
#print axioms Drawing.marked_tall
#print axioms Drawing.ring_of_mem
#print axioms Drawing.ring_pair
#print axioms Drawing.marked_middle
#print axioms Drawing.signed
#print axioms Drawing.Chain.sizes
#print axioms Drawing.Chain.split
#print axioms Drawing.Chain.append
#print axioms Drawing.Chain.marked
#check Drawing.options
#print axioms Drawing.options
#print axioms Drawing.orient
#print axioms Drawing.decoded
#print axioms Drawing.Pending.move
#print axioms Drawing.Route.parity
#print axioms Drawing.Pass.step
#print axioms Drawing.Pass.trans
#print axioms Drawing.Pass.cover
#print axioms Drawing.Pending.follow
#check Drawing.Pending.after_feed
#print axioms Drawing.Pending.after_feed
#check Drawing.Pending.close
#print axioms Drawing.Pending.close
#print axioms Drawing.Aligned.follow
#print axioms Drawing.Aligned.cover
#print axioms Drawing.Chain.even
#print axioms Drawing.Chain.switched
#print axioms Drawing.Chain.map
#print axioms Drawing.checked
#print axioms Drawing.offered
#print axioms Drawing.Pending.seed
#print axioms Drawing.Front.finish
#print axioms Drawing.Front.follow
#print axioms Drawing.Front.seed
#print axioms Drawing.Front.run
#print axioms Drawing.Initial.front
#print axioms Drawing.Starts.run
#print axioms Drawing.rebase_time
#print axioms Drawing.initial_short
#print axioms Drawing.right_start
#print axioms Drawing.left_start
#check Drawing.begin_layout
#print axioms Drawing.begin_layout
#print axioms Drawing.Layout.front
#check Drawing.Layout.paid
#print axioms Drawing.Layout.paid
#check Drawing.Layout.bound
#print axioms Drawing.Layout.bound
#print axioms Drawing.Placement.fold
#check Drawing.common_fold
#print axioms Drawing.common_fold
#check insertion_exists
#print axioms insertion_exists
#check Drawing.Example.test
#print axioms Drawing.Example.test
#print axioms Drawing.backwards_paid
#print axioms Drawing.restore_paid
#print axioms Sites.Board.present
#print axioms Sites.physical
#print axioms Sites.initial
#print axioms Sites.History.place
#print axioms Sites.History.first
#print axioms Sites.History.next
#print axioms Drawing.Chain.weaken
#print axioms Sites.Head.tail
#print axioms Sites.Head.advance
#print axioms Sites.Head.full_chain
#print axioms Sites.Head.last_chain
#print axioms Sites.Match.clear
#print axioms Sites.Match.caps
#print axioms Sites.Match.outside
#print axioms Sites.Match.first
#print axioms Sites.Match.next
#print axioms Sites.Match.terminal
#print axioms Sites.Match.alone
#check Sites.selected_frame
#print axioms Sites.selected_frame
#check Sites.Frame.matched
#print axioms Sites.Frame.matched
#print axioms Sites.Frame.entry
#print axioms Sites.Frame.left_order
#print axioms Sites.Frame.right_order
#print axioms Sites.Order.consecutive

#print axioms Sites.mem_fiber
#print axioms Sites.Belongs.fits
#print axioms Sites.Belongs.draw
#print axioms Sites.Belongs.inj
#print axioms Sites.Belongs.nested
#print axioms Sites.Belongs.beforeX
#print axioms Sites.Belongs.beforeY
#print axioms Sites.Belongs.opens
#print axioms Sites.Belongs.room
#print axioms Sites.Adjacent.gapX
#print axioms Sites.Adjacent.gapY
#print axioms Sites.Adjacent.enterX
#print axioms Sites.Adjacent.enterY
#print axioms Sites.Adjacent.direct
#print axioms Sites.Approach.pay
#print axioms Sites.Approach.close
#print axioms Sites.Prefix.peel
#print axioms Sites.Prefix.full
#print axioms Sites.Bridges.trace
#check Sites.Bridges.place
#print axioms Sites.Bridges.place
#print axioms Sites.direct
#print axioms Sites.base_placement
#print axioms Sites.base
#check Sites.base_witness
#print axioms Sites.base_witness
#check Sites.placed_iff
#print axioms Sites.placed_iff
#print axioms Sites.insertion_of_blocks

#print axioms Sites.Turn.chain
#print axioms Sites.Stay.chain
#print axioms Sites.Back.openBlock
#print axioms Sites.Back.switch
#print axioms Sites.Back.stay
#check Sites.Rectangle.run
#print axioms Sites.Rectangle.run
#print axioms Sites.Rectangle.charge
#print axioms Sites.Rectangle.beginBlock
#print axioms Sites.Rectangle.after
#print axioms Sites.Ended.place
#print axioms Sites.Ended.resume
#print axioms Sites.After.room
#print axioms Sites.intervals
#print axioms Sites.billing
#print axioms Sites.single
#print axioms Sites.Dispatch.place
#print axioms Sites.in_pool
#print axioms Sites.pool_image
#print axioms Sites.poolX
#print axioms Sites.poolY
#print axioms Sites.amount
#print axioms Sites.Routing.send
#check Sites.Routing.placed
#print axioms Sites.Routing.placed

#print axioms Sites.Owned.apart
#print axioms Sites.Owned.positions
#print axioms Sites.Owned.distance
#print axioms Sites.Owned.leave
#print axioms Sites.Owned.before
#print axioms Sites.Owned.witness
#print axioms Sites.Span.unique
#print axioms Sites.Span.certify
#print axioms Sites.Span.interior
#print axioms Sites.Span.exterior
#print axioms Sites.pos_range
#print axioms Sites.Frame.forward
#print axioms Sites.Belongs.middle
#print axioms Sites.Belongs.immediate
#print axioms Sites.Belongs.width
#print axioms Sites.Belongs.retained
#print axioms Sites.Belongs.moved
#print axioms Sites.Frame.anchors
#print axioms Sites.Frame.count
#print axioms Sites.Owned.hit
#print axioms Sites.leave
#print axioms Sites.arrive
#print axioms Sites.rectangle
#print axioms Sites.transfer
#print axioms Sites.Transfer.length
#print axioms Sites.Transfer.ahead
#check Sites.Frame.routing
#print axioms Sites.Frame.routing
#check Sites.placements
#print axioms Sites.placements
#check Sites.simultaneous
#print axioms Sites.simultaneous
#check hasPlacements
#print axioms hasPlacements
#check insertion_witness
#print axioms insertion_witness

#print axioms Units.center_sub
#print axioms Units.center_coords
#print axioms Units.center_card
#print axioms Units.no_next
#print axioms Units.centers_single
#print axioms Units.center_gap
#print axioms Units.center_edges
#print axioms Sites.Frame.restrict
#print axioms Sites.subset_placed
#check Sites.subset_witness
#print axioms Sites.subset_witness
#print axioms Sites.nonnegative
#print axioms Units.center_estimate
#print axioms Units.center_equal
#check Units.center_fold
#print axioms Units.center_fold
#print axioms Units.select_paid
#print axioms Units.select_score
#print axioms Units.runPrice.raise
#print axioms Units.Joint.raise
#print axioms Units.jointAt.more
#check Units.joint_witness
#print axioms Units.joint_witness
#print axioms Units.Joint.center
#check seeded_exists
#print axioms seeded_exists
#print axioms Plans.Request.joint
#print axioms Plans.combined_insertions
#print axioms Plans.combined_centers
#print axioms Plans.combined_finer
#check from_joint
#print axioms from_joint

#print axioms Alignment.minimum
#print axioms Alignment.turn_net
#print axioms Alignment.turn_good
#print axioms Alignment.Valid.net
#print axioms Alignment.scan_ok
#print axioms Alignment.scan_good
#print axioms Alignment.Balanced.join
#print axioms Alignment.attach_ok
#check Alignment.pieces_ok
#print axioms Alignment.pieces_ok
#print axioms Alignment.project_cycle
#print axioms Alignment.circular
#print axioms Alignment.xs_cycle
#print axioms Alignment.ys_cycle
#print axioms Alignment.Balanced.due
#print axioms Alignment.Balanced.order
#print axioms Alignment.Balanced.ordinal
#print axioms Alignment.Balanced.between
#print axioms Alignment.Balanced.centerList
#print axioms Alignment.Balanced.partnerList
#check Alignment.rows
#print axioms Alignment.rows
#check Alignment.totals
#print axioms Alignment.totals
#print axioms Alignment.mark_at
#print axioms Alignment.marked_count
#print axioms Alignment.Climb.append
#print axioms Alignment.column_rank
#print axioms Alignment.climbs
#print axioms Alignment.doubled
#print axioms Alignment.Climb.initial
#check Alignment.separated
#print axioms Alignment.separated

#print axioms Alignment.win_iff
#print axioms Alignment.win_flip
#print axioms Alignment.win_mono
#print axioms Alignment.loss_step
#print axioms Alignment.discount
#print axioms Alignment.tally_lower
#print axioms Alignment.tally_at
#print axioms Alignment.tally_swap
#print axioms Alignment.telescope
#print axioms Alignment.one_flag
#print axioms Alignment.final_saving
#print axioms Alignment.no_reuse
#print axioms Alignment.recovery_credit
#check Alignment.run_pair
#print axioms Alignment.run_pair
#print axioms Alignment.comparison
#check Alignment.all_runs
#print axioms Alignment.all_runs
#print axioms Alignment.projected_bound
#print axioms Alignment.tally_rotate
#print axioms Alignment.sweep
#check Alignment.shifts
#print axioms Alignment.shifts
#print axioms Alignment.slot_marks
#print axioms Alignment.collect_tags
#print axioms Alignment.grouped
#print axioms Alignment.refund_sum
#print axioms Alignment.priced
#print axioms Alignment.all_savings
#print axioms Alignment.column_sum
#print axioms Alignment.prices
#print axioms Alignment.row_price
#print axioms Alignment.Reading.aligned
#check Alignment.Reading.estimate
#print axioms Alignment.Reading.estimate
#check Alignment.Reading.directed
#print axioms Alignment.Reading.directed
#print axioms Alignment.Reading.unflagged

#print axioms Alignment.tip_count
#print axioms Alignment.tip_first
#print axioms Alignment.first_tip
#print axioms Alignment.tip_mass
#print axioms Alignment.last_order
#print axioms Alignment.projections
#print axioms Alignment.inventories
#print axioms Alignment.sizes_eq
#print axioms Alignment.disjoint
#print axioms Alignment.inventory_counts
#print axioms Alignment.inventory_mass
#check Alignment.parameters
#print axioms Alignment.parameters
#check Alignment.prepared
#print axioms Alignment.prepared
#check Alignment.directed
#print axioms Alignment.directed
#print axioms Alignment.Bound.center
#print axioms Plans.difficult_of_alignments
#check from_rows
#print axioms from_rows
#check Units.center_forward
#print axioms Units.center_forward

#print axioms Alignment.Cell.marks_slot
#print axioms Alignment.Cell.marks_prior
#print axioms Alignment.Reading.ending_run
#print axioms Alignment.Reading.part_slot
#print axioms Alignment.Reading.part_prior
#print axioms Alignment.Reading.slots
#print axioms Alignment.Reading.cell_count
#print axioms Alignment.Reading.ends
#print axioms Alignment.Reading.run_perm
#print axioms Alignment.Reading.tag_list
#print axioms Alignment.insert_price
#check Alignment.emit_price
#print axioms Alignment.emit_price
#print axioms Alignment.sum_some
#print axioms Alignment.cross_some
#print axioms Alignment.cross_perm
#print axioms Alignment.cross_map
#print axioms Alignment.Reading.reductions
#print axioms Alignment.Reading.additions
#print axioms Alignment.Reading.matrix
#print axioms Alignment.sum_zip
#print axioms Alignment.Reading.length_bound
#check Alignment.Reading.offer_sum
#print axioms Alignment.Reading.offer_sum
#print axioms Alignment.Reading.due_eq
#check Alignment.Reading.adjusted_eq
#print axioms Alignment.Reading.adjusted_eq

#print axioms Alignment.incidence_nonneg
#print axioms Alignment.sum_tips
#print axioms Alignment.bond_iff
#check Alignment.all_edges
#print axioms Alignment.all_edges
#print axioms Alignment.outgoing_nonneg
#print axioms Alignment.cell_product
#print axioms Alignment.reading_edges
#print axioms Alignment.inserted_zero_budget
#print axioms Alignment.usage
#print axioms Alignment.row_usage
#check Alignment.edge_budget
#print axioms Alignment.edge_budget
#print axioms Alignment.total_due
#check Alignment.from_lists
#print axioms Alignment.from_lists

#print axioms Alignment.circuit_rotate
#print axioms Alignment.closing
#print axioms Alignment.circuit_cons
#print axioms Alignment.circuit_add
#print axioms Alignment.circuit_delta
#print axioms Alignment.inside_pos
#print axioms Alignment.cut_first
#print axioms Alignment.inside_nonneg
#print axioms Alignment.inside_zero
#print axioms Alignment.cut_second
#print axioms Alignment.two_arcs
#print axioms Alignment.inside_lap
#print axioms Alignment.oneTurn.budget
#print axioms Alignment.Match.heads
#print axioms Alignment.jump_nonneg
#print axioms Alignment.arc_account
#print axioms Alignment.no_jump
#print axioms Alignment.jump_budget
#check Alignment.two_nested
#print axioms Alignment.two_nested
#print axioms Alignment.indexFor_ok
#print axioms Alignment.unroll_ok
#print axioms Alignment.zero_of_intact
#print axioms Alignment.chain_true
#print axioms Alignment.cut_exists
#print axioms Alignment.divide_rotated
#print axioms Alignment.no_crossings
#check Alignment.divide_nested
#print axioms Alignment.divide_nested
#print axioms Alignment.parts_rotated
#print axioms Alignment.part_mem
#print axioms Alignment.part_chain
#print axioms Alignment.part_nested
#print axioms Alignment.PricedParts.bound
#check Alignment.from_parts
#print axioms Alignment.from_parts
#print axioms Plans.alignments_of_parts
#check from_arcs
#print axioms from_arcs

#print axioms Alignment.span_eq
#print axioms Alignment.Shape.span_bounds
#check Alignment.Shape.overlap
#print axioms Alignment.Shape.overlap
#print axioms Alignment.Shape.outer_one
#print axioms Alignment.Shape.inner_one
#print axioms Alignment.Shape.losses
#print axioms Alignment.trim_spec
#print axioms Alignment.trim_prefix
#print axioms Alignment.trim_bound
#print axioms Alignment.loss_nonneg
#print axioms Alignment.bill_bound
#check Alignment.trim_bill
#print axioms Alignment.trim_bill
#print axioms Alignment.nested.entries
#print axioms Alignment.Entry.advance_bounds
#print axioms Alignment.Entry.clear
#print axioms Alignment.trimmed_clear
#print axioms Alignment.drawable_trim
#print axioms Alignment.insert_start
#print axioms Alignment.tax_lower
#print axioms Alignment.emit_start
#print axioms Alignment.offers_start
#print axioms Alignment.Geometry.ready
#check Alignment.Geometry.priced
#print axioms Alignment.Geometry.priced

#print axioms Alignment.rotation_cut
#print axioms Alignment.sorted_next
#print axioms Alignment.plain_successor
#print axioms Alignment.mem_center
#print axioms Alignment.plain_center
#print axioms Alignment.plain_intervenes
#print axioms Alignment.plain_gap
#print axioms Alignment.arm_sides
#print axioms Alignment.signed_flip
#print axioms Alignment.Sides.spaced
#print axioms Alignment.Sides.distance
#print axioms Alignment.plain_source
#print axioms Alignment.cell_center
#print axioms Alignment.cell_tip
#print axioms Alignment.plain_empty
#print axioms Alignment.prior_mem
#print axioms Alignment.prior_flag
#check Alignment.insertion_free
#print axioms Alignment.insertion_free
#print axioms Alignment.Origin.partner
#print axioms Alignment.Origin.head
#print axioms Alignment.Origin.account
#print axioms Alignment.Origin.shape
#print axioms Alignment.origin_insert
#print axioms Alignment.end_origin
#print axioms Alignment.emit_origin
#check Alignment.plan_origin
#print axioms Alignment.plan_origin
#print axioms Alignment.plan_shape
#check Alignment.arm_shape
#print axioms Alignment.arm_shape
#check Alignment.plan_geometry
#print axioms Alignment.plan_geometry

#print axioms Alignment.chain_local
#print axioms Alignment.Trace.extend
#print axioms Alignment.Trace.append
#print axioms Alignment.trace_left
#print axioms Alignment.trace_right
#print axioms Alignment.trace_gap
#print axioms Alignment.sub_centers
#print axioms Alignment.sub_partners
#print axioms Alignment.trace_zero
#check Alignment.trace_segment
#print axioms Alignment.trace_segment
#print axioms Alignment.Window.prefix
#print axioms Alignment.Window.suffix
#print axioms Alignment.Window.tail
#print axioms Alignment.window_row
#print axioms Alignment.Window.initial
#print axioms Alignment.Window.breakpoint
#print axioms Alignment.marks_length
#print axioms Alignment.path_segment
#print axioms Alignment.trace_piece
#print axioms Alignment.seam_room
#print axioms Alignment.trace_pieces
#print axioms Alignment.chain_rotation
#print axioms Alignment.sub_rotation
#check Alignment.trace_rows
#print axioms Alignment.trace_rows
#print axioms Alignment.OrderedTrace.restrict
#print axioms Alignment.trace_aligned
#check Alignment.column_trace
#print axioms Alignment.column_trace

#print axioms Alignment.prevs_one
#print axioms Alignment.prevs_next
#print axioms Alignment.rotate_flat
#print axioms Alignment.balanced_last
#print axioms Alignment.prior_end
#check Alignment.prior_neighbor
#print axioms Alignment.prior_neighbor
#print axioms Alignment.marked_pos
#print axioms Alignment.supplies_flip
#print axioms Alignment.no_supply
#print axioms Alignment.marker_insert
#print axioms Alignment.marker_emit
#print axioms Alignment.filtered_markers
#check Alignment.plan_trace
#print axioms Alignment.plan_trace
#check Alignment.plan_anchor_order
#print axioms Alignment.plan_anchor_order

#print axioms Alignment.Closed.rotate
#print axioms Alignment.Closed.previous
#print axioms Alignment.closed_map
#print axioms Alignment.closed_prev_pairs
#print axioms Alignment.part_chain_internal
#check Alignment.ending_cell
#print axioms Alignment.ending_cell
#print axioms Alignment.block_chain
#print axioms Alignment.closed_cells
#print axioms Alignment.filter_unique
#print axioms Alignment.column_projection
#print axioms Alignment.aligned_predecessor
#check Alignment.column_unique
#print axioms Alignment.column_unique
#print axioms Alignment.marker_label
#print axioms Alignment.unused_tip
#print axioms Alignment.inserted_unused
#check Alignment.plan_unused
#print axioms Alignment.plan_unused

#print axioms Alignment.adjacent_int
#print axioms Alignment.room_step
#print axioms Alignment.Sides.opposite
#print axioms Alignment.Sides.partners
#print axioms Alignment.first_bounds
#print axioms Alignment.spot_lt
#print axioms Alignment.route_center
#print axioms Alignment.anchor_center
#print axioms Alignment.plan_spot
#check Alignment.plan_turn
#print axioms Alignment.plan_turn
#print axioms Alignment.physical_turns
#check Alignment.physical_parts
#print axioms Alignment.physical_parts
#check Alignment.priced_lists
#print axioms Alignment.priced_lists
#print axioms Plans.arcs_of_drawings
#check from_drawings
#print axioms from_drawings

#print axioms Alignment.same_entries
#print axioms Alignment.switched_entries
#print axioms Alignment.wrap_length
#print axioms Alignment.drift_bound
#print axioms Alignment.drift_parity
#print axioms Alignment.center_entry
#print axioms Alignment.tips_skip
#print axioms Alignment.consistent_tip
#print axioms Alignment.partner_entry
#check Alignment.same_rule
#print axioms Alignment.same_rule
#print axioms Alignment.intervening
#print axioms Alignment.tip_spacing
#print axioms Alignment.marker_distance
#print axioms Alignment.marker_inj
#check Alignment.switch_partner
#print axioms Alignment.switch_partner
#check Alignment.switch_center
#print axioms Alignment.switch_center
#print axioms Alignment.insert_limit
#check Alignment.entry_of_prices
#print axioms Alignment.entry_of_prices

#print axioms Alignment.first_backed
#print axioms Alignment.backed_filter
#print axioms Alignment.closed_paired
#print axioms Alignment.double_mark
#print axioms Alignment.paired_end
#print axioms Alignment.backs_step
#check Alignment.paired_plan
#print axioms Alignment.paired_plan

#print axioms Alignment.internal_progress
#print axioms Alignment.no_ending
#print axioms Alignment.block_progress
#print axioms Alignment.closed_progress
#print axioms Alignment.linked_rows
#print axioms Alignment.unit_columns
#print axioms Alignment.flag_of_unit
#print axioms Alignment.routed_y
#print axioms Alignment.routed_pos
#print axioms Alignment.no_increment
#print axioms Alignment.discount_flag
#print axioms Alignment.local_discount
#check Alignment.plan_discount
#print axioms Alignment.plan_discount
#check Alignment.plan_entries
#print axioms Alignment.plan_entries
#check Alignment.physical_geometry
#print axioms Alignment.physical_geometry
#print axioms Alignment.drawnList_ok
#check Alignment.drawn_arms
#print axioms Alignment.drawn_arms
#print axioms Plans.drawings_of_scores
#check from_scores
#print axioms from_scores

#print axioms Alignment.choose_spec
#check Alignment.choices_size
#print axioms Alignment.choices_size
#print axioms Alignment.choice_mem
#print axioms Alignment.proposal_max
#print axioms Alignment.proposal_ok
#check Alignment.winningList_ok
#print axioms Alignment.winningList_ok
#check Alignment.winningList_covers
#print axioms Alignment.winningList_covers
#print axioms compare_draw
#print axioms Plans.Request.covers_candidate
#print axioms Plans.scores_of_winner
#check from_winner
#print axioms from_winner

#print axioms Directed.both_short
#print axioms Directed.short_long
#print axioms Directed.side_double
#print axioms Directed.short_pivot
#print axioms Directed.small_ok
#check Directed.routes_ok
#print axioms Directed.routes_ok
#print axioms Directed.Strand.first
#print axioms Directed.Strand.last
#print axioms Directed.Strand.size
#print axioms Directed.Strand.len
#print axioms Directed.Strand.nonempty
#print axioms Directed.Strand.split
#print axioms Directed.Strand.append
#print axioms Directed.Strand.map
#print axioms Directed.Strand.from_chain
#print axioms Directed.option_ok
#print axioms Directed.oriented
#print axioms Directed.decoded
#print axioms Directed.positive_step
#print axioms Directed.Pending.positive
#print axioms Directed.Pending.step
#print axioms Directed.Pending.cover
#check Directed.Pending.follow_ok
#print axioms Directed.Pending.follow_ok

#print axioms Directed.advance
#print axioms Directed.promise_ok
#check Directed.sound
#print axioms Directed.sound
#print axioms Directed.Bank.checked
#check Directed.Bank.closed
#print axioms Directed.Bank.closed

#print axioms Directed.Strand.merge_ok
#print axioms Directed.Pending.seed_ok
#print axioms Directed.Front.finish
#print axioms Directed.Front.follow
#print axioms Directed.Front.seed
#print axioms Directed.Front.run
#print axioms Directed.root_positive
#print axioms Directed.start_front
#print axioms Directed.start_run
#print axioms Directed.path_mode
#print axioms Directed.Layout.legal
#print axioms Directed.Layout.front
#check Directed.Layout.bound
#print axioms Directed.Layout.bound

#print axioms Directed.extras
#print axioms Directed.site_left
#print axioms Directed.site_right
#print axioms Directed.marks_of_origin
#check Directed.marks_selected
#print axioms Directed.marks_selected
#print axioms Directed.right_hit
#print axioms Directed.Marks.ends
#print axioms Directed.span_odd
#print axioms Directed.widths
#print axioms Directed.tails
#print axioms Directed.first_ok
#print axioms Directed.tail_chain
#print axioms Directed.tails_start
#check Directed.opening
#print axioms Directed.opening

#print axioms Directed.GapCode.size
#print axioms Directed.ordinary
#print axioms Directed.changed
#print axioms Directed.encode
#print axioms Directed.letter
#print axioms Directed.room_eq
#print axioms Directed.transfer_left
#print axioms Directed.transfer_right
#print axioms Directed.strand_of_gap
#print axioms Directed.Letter.feed
#print axioms Directed.History.first
#print axioms Directed.History.next
#print axioms Directed.History.finish
#print axioms Directed.History.extend
#check Directed.pay_list
#print axioms Directed.pay_list
#check Directed.pay_winner
#print axioms Directed.pay_winner
#check Directed.winner_exists
#print axioms Directed.winner_exists

#check Plans.basic_of_winner
#print axioms Plans.basic_of_winner
#print axioms Plans.Basic.obligation
#print axioms Plans.Basic.drawings
#print axioms Plans.Basic.large
#print axioms Plans.Basic.easy
#check Plans.Basic.against_large
#print axioms Plans.Basic.against_large
#check joint_coverage
#print axioms joint_coverage

#print axioms Middle.matrix_table
#print axioms Middle.matrix_checked
#print axioms Middle.matrix_group
#print axioms Middle.basic_count
#print axioms Middle.flag_left
#print axioms Middle.Both.failure
#print axioms Middle.matrix_score
#print axioms Units.Products.both
#print axioms Plans.Basic.matrix_paid
#check Plans.Basic.paid
#print axioms Plans.Basic.paid
#check Plans.Basic.middle
#print axioms Plans.Basic.middle
#check from_basic
#print axioms from_basic

#print axioms Middle.Matrix.short_squares
#print axioms Middle.Matrix.mixed_cap
#print axioms Middle.Matrix.rectangle
#print axioms Middle.Matrix.spaced
#print axioms Units.separated_bound
#print axioms Units.long_le
#print axioms Units.marked_credit
#print axioms Units.centers_separated
#check Units.center_credit
#print axioms Units.center_credit
#print axioms Middle.spaced_table
#print axioms Middle.spaced_checked
#print axioms Middle.spaced_group
#print axioms Middle.covered_count
#print axioms Middle.rest_count
#print axioms Middle.both_credits
#print axioms Middle.spaced_score
#print axioms Units.Products.spaced
#check winner_incidence
#print axioms winner_incidence
#print axioms Plans.centered_of_winner
#print axioms Plans.Centered.spaced_paid
#check Plans.Centered.earned
#print axioms Plans.Centered.earned
#print axioms Plans.Centered.finish
#check centered_exists
#print axioms centered_exists
#check from_centered
#print axioms from_centered

#print axioms Directed.positive_tails

#print axioms Prior.sound
#print axioms Prior.Bank.checked
#check Prior.Bank.closed
#print axioms Prior.Bank.closed
#print axioms Prior.positive_tails
#print axioms Prior.Layout.legal
#print axioms Prior.Layout.front
#check Prior.Layout.bound
#print axioms Prior.Layout.bound

section
open SquareFold.Prior
open SquareFold.Prior.Bank

-- A wrong previous-partner bit, an incomplete double-opening ticket,
-- and the entry whose legality genuinely needs the remembered bit.
example : valid (nodes.set 1 (((nodes[1]?).getD root).1,true)) tickets = false :=
  by decide +kernel
example : valid nodes (tickets.set 0 ((tickets.headD []).set 3 (67,[0]))) = false :=
  by decide +kernel
example : label true 4 4 true false 4 ∉ inputs 0 false := by decide +kernel
example : label true 4 4 true false 4 ∈ inputs 0 true := by decide +kernel
end

#print axioms Prior.widths
#print axioms Prior.sides
#print axioms Prior.endpoints
#print axioms Prior.Placed.starts
#print axioms Prior.right_site
#print axioms Prior.counted
#print axioms Prior.Price.intervals
#check Prior.Price.skip
#print axioms Prior.Price.skip
#check Prior.Price.caps
#print axioms Prior.Price.caps
#print axioms Prior.across
#print axioms Prior.Physical.price
#check Prior.Physical.placed
#print axioms Prior.Physical.placed

#print axioms Prior.fields
#print axioms Prior.opening_ok
#print axioms Prior.tails_start
#check Prior.opening
#print axioms Prior.opening
#print axioms Prior.ordinary
#print axioms Prior.unshifted
#print axioms Prior.even_gap
#print axioms Prior.odd_gap
#print axioms Prior.same_double
#print axioms Prior.same_single
#print axioms Prior.switched
#check Prior.encode
#print axioms Prior.encode
#print axioms Prior.Code.physical
#print axioms Prior.extent
#print axioms Prior.new_left
#print axioms Prior.new_right
#print axioms Prior.Code.step
#print axioms Prior.ready
#print axioms Prior.History.first
#print axioms Prior.History.next
#print axioms Prior.History.finish
#print axioms Prior.before
#print axioms Prior.History.pay_tail
#check Prior.pay_nested
#print axioms Prior.pay_nested
#print axioms Prior.pay_circle
#check Prior.physical_circle
#print axioms Prior.physical_circle

#print axioms Middle.Matrix.long_rectangle
#print axioms Middle.Matrix.flag_credit
#print axioms Units.tip_cap
#print axioms Units.before_cap
#print axioms Units.flag_matrix
#print axioms Units.bin_min
#print axioms Units.Joint.cost_le
#print axioms Units.Joint.flag_bound
#check Units.Joint.exposed
#print axioms Units.Joint.exposed

#print axioms Alignment.atPlain_nonneg
#print axioms Alignment.piece_flag
#print axioms Alignment.piece_partners
#print axioms Alignment.count_atPlain
#print axioms Alignment.count_exposed
#print axioms Prior.chosen_sub
#print axioms Prior.chosen_coords
#print axioms Prior.chosen_units
#print axioms Prior.chosen_fix
#print axioms Prior.chosen_sides
#print axioms Prior.chosen_disjoint
#print axioms Prior.chosen_more
#print axioms Prior.parameters
#print axioms Prior.tip_order
#print axioms Prior.count_nonneg
#print axioms Prior.flag_tips
#check Prior.obstruction
#print axioms Prior.obstruction

#print axioms Alignment.rank_rebate
#print axioms Alignment.charge_flag
#print axioms Alignment.reserved_pair
#print axioms Alignment.reserved_runs
#print axioms Alignment.last_once
#print axioms Alignment.retained_bound
#print axioms Alignment.retained_nonneg
#print axioms Alignment.single_price
#print axioms Alignment.Reading.singleton_count
#print axioms Alignment.Reading.kept
#check Alignment.Reading.strong_estimate
#print axioms Alignment.Reading.strong_estimate
#print axioms Prior.early_min
#print axioms Prior.expense_le
#print axioms Prior.lower
#print axioms Prior.total_eq
#print axioms Prior.charge_eq
#print axioms Prior.net_eq
#print axioms Prior.Counts.upper
#print axioms Prior.Counts.directed
#check Prior.flag_of_counts
#print axioms Prior.flag_of_counts

#print axioms Prior.both_sum
#print axioms Prior.ordinary_nonneg
#print axioms Prior.center_perm
#print axioms Prior.partner_perm
#print axioms Prior.ordinary_product
#print axioms Prior.apart_tips
#print axioms Prior.ordinary_sum
#print axioms Prior.extra_nonneg
#print axioms Prior.clash_bound
#print axioms Prior.extra_sum
#print axioms Prior.cell_x
#print axioms Prior.collision
#print axioms Prior.unequal
#print axioms Prior.inserted_touch
#print axioms Prior.insert_bound
#print axioms Prior.basic_touch
#print axioms Prior.usage
#check Prior.cap_sum
#print axioms Prior.cap_sum

#print axioms Prior.now
#print axioms Prior.before_perm
#print axioms Prior.now_sum
#print axioms Prior.before_sum
#print axioms Prior.one_sum
#print axioms Prior.two_sum
#print axioms Prior.blocked_sum
#print axioms Prior.x_sum
#print axioms Prior.binary
#print axioms Prior.early_nonneg
#print axioms Prior.weight_bounds
#print axioms Prior.pointwise
#print axioms Prior.weight_sum
#print axioms Prior.earlyCount_nonneg
#print axioms Prior.late_bound
#print axioms Prior.double_bounds
#print axioms Prior.plain_two
#print axioms Prior.half_prize
#print axioms Prior.earlier
#print axioms Prior.both_priorities
#print axioms Prior.lookup_key
#print axioms Prior.unique_reading
#print axioms Prior.award_eq
#print axioms Prior.award_positive
#print axioms Prior.allowed
#print axioms Prior.win_mem
#print axioms Prior.rank_pos
#print axioms Prior.no_insert
#print axioms Prior.plain_prize
#print axioms Prior.asked
#print axioms Prior.ask_total
#print axioms Prior.prize_total
#print axioms Prior.gain_total
#check Prior.counts
#print axioms Prior.counts
#check Prior.flag_of_paid
#print axioms Prior.flag_of_paid

#print axioms Plans.rest_of_prior
#check from_prior
#print axioms from_prior

#print axioms Prior.prize_limit
#print axioms Prior.award_limit
#print axioms Prior.rule_limit
#print axioms Prior.Source.head
#print axioms Prior.cell_y
#print axioms Prior.prior_y
#print axioms Prior.insert_source
#print axioms Prior.emit_source
#print axioms Prior.plan_source
#check Prior.plan_physical
#print axioms Prior.plan_physical
#check Prior.per_shift
#print axioms Prior.per_shift
#print axioms Prior.column_trace
#print axioms Prior.marker_insert
#print axioms Prior.marker_emit
#print axioms Prior.plan_trace
#print axioms Prior.plan_anchor_order
#print axioms Prior.column_projection
#print axioms Prior.aligned_predecessor
#print axioms Prior.column_unique
#print axioms Prior.unused_tip
#print axioms Prior.inserted_unused
#print axioms Prior.plan_unused
#print axioms Prior.anchor_center
#print axioms Prior.plan_spot
#print axioms Prior.plan_turn
#check Prior.physical_turns
#print axioms Prior.physical_turns

#print axioms Prior.Source.partner_mem
#print axioms Prior.Source.centerSite
#print axioms Prior.consistent_tip
#print axioms Prior.partner_entry
#print axioms Prior.same_rule
#print axioms Prior.marker_inj
#print axioms Prior.switch_partner
#print axioms Prior.switch_center
#print axioms Prior.entry_of_prices
#print axioms Prior.paired_end
#print axioms Prior.backs_step
#print axioms Prior.paired_plan
#print axioms Prior.linked_rows
#print axioms Prior.unit_columns
#print axioms Prior.zero_blocked
#print axioms Prior.local_discount
#print axioms Prior.plan_discount
#print axioms Prior.free_entry
#check Prior.free_circle
#print axioms Prior.free_circle

#print axioms Prior.closed_windows
#print axioms Prior.high_prize
#print axioms Prior.needs_late
#print axioms Prior.prior_ranks
#print axioms Prior.prior_offer
#print axioms Prior.linked_support
#print axioms Prior.first_supported
#print axioms Prior.support_filter
#print axioms Prior.closed_support
#print axioms Prior.support_plan
#check Prior.follows_circle
#print axioms Prior.follows_circle
#check Prior.shift_witness
#print axioms Prior.shift_witness
#print axioms Prior.trials_length
#print axioms Prior.trials_mem
#print axioms Prior.fold_max
#print axioms Prior.best_max
#print axioms Prior.best_fold
#print axioms Prior.single_winner
#check Prior.winner_exists
#print axioms Prior.winner_exists

#print axioms Plans.prior_payments
#print axioms Plans.regrouped_of_winners
#print axioms Plans.Regrouped.paid
#print axioms Plans.Regrouped.finish
#check regrouped_exists
#print axioms regrouped_exists
#check regrouped_count
#print axioms regrouped_count
#check regrouped_witness
#print axioms regrouped_witness
#check from_regrouped
#print axioms from_regrouped

#print axioms Middle.overlap_side
#print axioms Middle.Matrix.squares
#print axioms Middle.Matrix.charged
#print axioms Middle.Matrix.overlapX
#print axioms Middle.Matrix.overlapY
#print axioms Middle.overlap_table
#print axioms Middle.overlap_checked
#check Middle.profiles_count
#print axioms Middle.profiles_count
#print axioms Middle.tightened
#print axioms Middle.overlap_score
#print axioms Units.other_symm
#print axioms Units.twice_marked
#print axioms Units.other_eq
#print axioms Units.all_marks
#print axioms Units.recovered
#print axioms Units.signed_bond
#print axioms Units.incident
#print axioms Units.left_union
#print axioms Units.right_union
#check Units.isolated_credit
#print axioms Units.isolated_credit
#print axioms Units.Products.overlap_bound
#check Plans.common_prices
#print axioms Plans.common_prices
#print axioms Plans.corrected_of_winners
#print axioms Plans.Corrected.overlap_paid
#print axioms Plans.Corrected.earned
#print axioms Plans.Corrected.finish
#print axioms corrected_exists
#check corrected_witness
#print axioms corrected_witness
#check from_corrected
#print axioms from_corrected

#print axioms Units.long_first_iff
#print axioms Units.one_direction
#print axioms Units.union_exact
#print axioms Units.y_image
#check Units.degree_one
#print axioms Units.degree_one
#print axioms Units.separated_loss
#print axioms Units.omitted_count
#print axioms Units.occupied
#print axioms Units.omitted_directed
#check Units.omitted_limits
#print axioms Units.omitted_limits
#check Units.free_centers
#print axioms Units.free_centers

#print axioms Middle.Matrix.imbalance
#print axioms Middle.Matrix.surplus
#print axioms Middle.Matrix.charge_full
#check Middle.Matrix.exact_overlap
#print axioms Middle.Matrix.exact_overlap
#check Middle.Matrix.flag_rectangle
#print axioms Middle.Matrix.flag_rectangle
#print axioms Units.flag_caps
#print axioms Prior.tight_cost
#print axioms Prior.tight_of_paid
#print axioms Middle.surplus_table
#print axioms Middle.surplus_checked
#check Middle.pending_count
#print axioms Middle.pending_count
#print axioms Middle.larger
#print axioms Middle.extra_bound
#print axioms Units.Products.extra
#print axioms Middle.tight_cap
#print axioms Middle.surplus_score
#print axioms Plans.all_prior
#print axioms Plans.budgeted_of_winners
#print axioms Plans.Budgeted.surplus_paid
#print axioms Plans.Budgeted.earned
#print axioms Plans.Budgeted.finish
#print axioms budgeted_exists
#check budgeted_witness
#print axioms budgeted_witness
#check from_budgeted
#print axioms from_budgeted

#print axioms Middle.target_cut
#print axioms Middle.large_target
#check covered_parities
#print axioms covered_parities
#print axioms Plans.Budgeted.competes
#check covered_words
#print axioms covered_words

#print axioms Cuts.rank_order
#print axioms Cuts.earlier
#print axioms Cuts.gap_order
#print axioms Cuts.rotate_gap
#print axioms Cuts.split_of_order
#print axioms Cuts.split_right
#print axioms Cuts.split_left
#print axioms Cuts.sum_covered
#check Cuts.Split.price
#print axioms Cuts.Split.price
#print axioms Units.pair_pays
#check Units.gap_price
#print axioms Units.gap_price
#print axioms Units.partX_sub
#print axioms Units.partY_sub
#print axioms Units.left_gap
#print axioms Units.right_gap
#print axioms Units.Peaks.raise
#check Units.peak_witness
#print axioms Units.peak_witness

#print axioms Large.Parts.rest
#print axioms Large.Parts.row
#print axioms Large.Parts.lower
#print axioms Large.Parts.many
#check Large.Parts.budget
#print axioms Large.Parts.budget
#print axioms Units.bins_parts
#print axioms Units.Peaks.partition
#print axioms Units.total_most
#print axioms Units.twice_eq
#print axioms Units.twice_low
#print axioms Units.twice_bounds
#print axioms Units.most_bounds
#check Units.Comparison.budget
#print axioms Units.Comparison.budget
#print axioms Units.exposed_once
#print axioms Units.exposed_bound
#check Prior.run_flags
#print axioms Prior.run_flags
#print axioms Middle.RunBudget.q_cap
#print axioms Middle.RunBudget.lower
#print axioms Middle.RunBudget.first
#print axioms Middle.RunBudget.many
#print axioms Middle.RunBudget.forced
#print axioms Middle.RunBudget.remains
#print axioms Middle.runRow_excludes
#print axioms Middle.run_excludes
#print axioms Middle.run_table
#print axioms Middle.run_checked
#check Middle.afterRuns_count
#print axioms Middle.afterRuns_count
#check Units.Comparison.run_score
#print axioms Units.Comparison.run_score
#print axioms peak_exists
#print axioms Plans.withRuns_of_winners
#print axioms Plans.WithRuns.run_paid
#print axioms Plans.WithRuns.earned
#print axioms Plans.WithRuns.finish
#print axioms runs_exist
#check runs_witness
#print axioms runs_witness
#check from_runs
#print axioms from_runs

#print axioms Large.double_row
#print axioms Large.two_parts
#print axioms Large.Parts.concentrated
#print axioms Units.Peaks.depth
#print axioms Units.high_half
#print axioms Units.Comparison.deep
#print axioms Middle.deepRow_excludes
#print axioms Middle.deep_excludes
#print axioms Middle.deep_table
#print axioms Middle.deep_checked
#print axioms Middle.afterDepth_count
#print axioms Middle.depth_cut
#print axioms Middle.depth_target
#print axioms Units.Comparison.deep_score
#print axioms Plans.WithRuns.deep_paid
#print axioms Plans.WithRuns.deep_earned
#print axioms Plans.WithRuns.deep_finish
#print axioms depth_witness
#print axioms covered_159
#print axioms Plans.WithRuns.competes
#check depth_words
#print axioms depth_words
#check from_depth
#print axioms from_depth

#print axioms Units.keep_step
#print axioms Units.keep_pairs
#print axioms Units.keep_heads
#print axioms Units.choose_units
#print axioms Units.doubles_sub
#print axioms Units.doubles_mono
#print axioms Units.chooseA
#print axioms Units.chooseB
#print axioms Cuts.project
#print axioms Cuts.Split.full
#print axioms Units.full_price
#print axioms Cuts.rank_at
#print axioms Cuts.split_right_sub
#print axioms Cuts.split_left_sub
#print axioms Units.bonus_mono
#print axioms Units.bestRun_mono
#print axioms Units.bestRun_bound
#print axioms Units.prefer_left
#print axioms Units.prefer_right
#print axioms Units.Priority.raise
#check Units.priority_witness
#print axioms Units.priority_witness
#print axioms Units.Priority.peaks

#print axioms Units.Comparison.budget_with_cap
#print axioms Units.Comparison.depth_at
#print axioms Middle.Deep.necessary
#print axioms Middle.Deep.available
#print axioms Units.bestRun_cap
#print axioms Units.Priority.cap
#print axioms Middle.priorityRow_excludes
#print axioms Middle.priority_excludes
#print axioms Middle.priority_table
#print axioms Middle.priority_checked
#print axioms Middle.afterPriority_count
#print axioms Middle.priority_cut
#print axioms Middle.priority_target
#print axioms Units.Comparison.priority_score
#print axioms priority_search
#print axioms Plans.withPriority_of_winners
#print axioms Plans.WithPriority.priority_paid
#print axioms Plans.WithPriority.priority_earned
#print axioms Plans.WithPriority.priority_finish
#print axioms priority_exists
#print axioms priority_plans
#print axioms covered_130
#print axioms Plans.payment_suffices
#print axioms Plans.WithPriority.competes
#check priority_words
#print axioms priority_words
#check from_priority
#print axioms from_priority

#print axioms Large.run_flip
#print axioms Large.Parts.strip
#print axioms Large.Parts.peeled_cap
#print axioms Large.Parts.marked_order
#print axioms Large.Parts.marked
#print axioms Units.center_occupied
#print axioms Units.occupied_bound
#print axioms Units.Comparison.demand
#print axioms Middle.demand_excludes
#print axioms Middle.demand_table
#print axioms Middle.demand_checked
#print axioms Middle.afterDemand_count
#print axioms Units.Comparison.demand_score
#print axioms Plans.WithPriority.demand_paid
#print axioms Plans.WithPriority.demand_earned
#print axioms Plans.WithPriority.demand_finish
#print axioms demand_plans
#print axioms Plans.WithPriority.demand_competes
#check demand_words
#print axioms demand_words
#check from_demand
#print axioms from_demand

#print axioms Circle.Search.short_list
#print axioms Circle.Search.short_iff
#print axioms Middle.demand_list
#print axioms Middle.demand_iff
#check demand_parities
#print axioms demand_parities

#print axioms Units.Bonus.freeHead
#print axioms Units.Bonus.longHead
#print axioms Units.Bonus.longHit
#print axioms Units.Bonus.longBoth_sub
#print axioms Units.Bonus.free_misses
#print axioms Units.Bonus.free_code
#print axioms Units.Bonus.long_code
#print axioms Units.Bonus.free_separate
#print axioms Units.Bonus.free_award
#print axioms Units.Bonus.free_bonus
#print axioms Units.Bonus.inside_sub
#print axioms Units.Bonus.inside_count
#print axioms Units.Bonus.posted_extra
#print axioms Units.Bonus.supplemented
#print axioms Units.Bonus.free_count
#print axioms Units.Bonus.long_count
#print axioms Units.Bonus.spare_le
#print axioms Units.Bonus.floor_le
#print axioms Units.posted_price
#print axioms Units.posted_bill
#print axioms Units.posted_cancel
#print axioms Units.reading_witness
#print axioms Units.CompletePrices.raise
#print axioms Units.complete_prices
#check Units.CompletePrices.budget
#print axioms Units.CompletePrices.budget
#print axioms both_search
#check common_both
#print axioms common_both

#print axioms Units.Bonus.slope_payment
#print axioms Units.Bonus.long_credit
#print axioms Units.CompletePrices.isolation
#print axioms Large.unequal_nat
#print axioms Large.unequal
#print axioms Units.Priority.left_cap
#print axioms Units.CompletePrices.unequal
#print axioms Middle.unequal_excludes
#print axioms Middle.unequal_table
#print axioms Middle.unequal_checked
#print axioms Middle.afterUnequal_count
#print axioms Middle.unequal_list
#print axioms Units.Comparison.unequal_score
#print axioms Plans.WithBoth.unequal_paid
#print axioms Plans.WithBoth.unequal_earned
#print axioms Plans.WithBoth.unequal_finish
#print axioms both_exists
#print axioms unequal_plans
#print axioms Plans.WithBoth.unequal_competes
#check unequal_words
#print axioms unequal_words
#check from_unequal
#print axioms from_unequal

#print axioms Large.Parts.full_rows
#print axioms Large.Parts.strip_gain
#print axioms Large.Parts.count_order
#print axioms Large.Parts.paired
#print axioms Middle.Matrix.paired_credit
#print axioms Units.Bonus.paired_payment
#print axioms Units.Bonus.paired
#print axioms Middle.Scan.accepted
#print axioms Large.pairedZ_le
#print axioms Large.paired_accept
#print axioms Units.ordinary_bill
#print axioms Units.exposed_single
#print axioms Units.flags_single
#print axioms Units.CompletePrices.paired
#print axioms Middle.paired_excludes
#print axioms Units.Comparison.paired_score
#print axioms Middle.paired_table
#print axioms Middle.paired_checked
#print axioms Middle.afterPaired_count
#print axioms Middle.paired_list
#print axioms Middle.Scan.chosen
#print axioms Middle.paired_cut
#print axioms Middle.paired_target
#print axioms Plans.WithBoth.paired_paid
#print axioms Plans.WithBoth.paired_earned
#print axioms Plans.WithBoth.paired_finish
#print axioms paired_plans
#print axioms covered_104
#print axioms Plans.WithBoth.paired_competes
#check paired_words
#print axioms paired_words
#check paired_parities
#print axioms paired_parities
#check from_paired
#print axioms from_paired

#print axioms Middle.Matrix.refined
#print axioms Middle.Matrix.residual
#print axioms Units.Bonus.spare_payment
#print axioms Units.Bonus.first_paid
#print axioms Units.Bonus.second_paid
#print axioms Units.Bonus.spare_price
#print axioms covered_91

#print axioms Units.Bonus.joint_count
#print axioms Units.Bonus.trade_line
#print axioms Units.Bonus.trade_bonus
#print axioms Units.Bonus.trade_price

#print axioms Units.Bonus.trade_given
#print axioms Middle.split_bound
#print axioms Units.Bonus.split_price
#print axioms Middle.batch26
#print axioms Middle.batch33
#print axioms Middle.batch35
#print axioms Middle.batch43
#print axioms Middle.batch50
#print axioms Middle.batch58

#print axioms Large.Parts.trimmed
#print axioms Middle.paired_sound
#print axioms Middle.trim_sound
#print axioms Units.CompletePrices.charged
#print axioms Middle.charge_excludes
#print axioms Units.Comparison.charge_score
#print axioms Middle.trim_table
#print axioms Middle.trim_list
#print axioms Middle.afterTrim_count
#print axioms Plans.WithBoth.charge_paid
#print axioms Plans.WithBoth.trim_earned
#print axioms Plans.WithBoth.trim_finish
#print axioms trim_plans
#print axioms Plans.WithBoth.trim_competes
#check trim_words
#print axioms trim_words
#check from_trim
#print axioms from_trim

#print axioms Middle.Scan.portion0
#print axioms Middle.Scan.portion10
#print axioms Middle.Scan.portion12
#print axioms Middle.Scan.portion13
#print axioms Middle.Scan.portion14
#print axioms Middle.Scan.portion15
#print axioms Middle.Scan.portion16
#print axioms Middle.Scan.portion17
#print axioms Middle.Scan.portion18
#print axioms Middle.Scan.portion19
#print axioms Middle.Scan.portion20
#print axioms Middle.Scan.portion21
#print axioms Middle.Scan.portion22
#print axioms Middle.Scan.portion23
#print axioms Middle.Scan.portion24
#print axioms Middle.Scan.portion25
#print axioms Middle.Scan.portion26
#print axioms Middle.Scan.portion27
#print axioms Middle.Scan.portion28
#print axioms Middle.Scan.portion29
#print axioms Middle.Scan.portion30
#print axioms Middle.Scan.portion31
#print axioms Middle.Matrix.curved
#print axioms Middle.Matrix.tangent
#print axioms Middle.Matrix.curved_price
#print axioms Units.Bonus.endpoint
#print axioms Units.Bonus.curve_shared
#print axioms Units.Bonus.curve_simple
#print axioms Units.Bonus.curve_price
#print axioms Middle.SoundCharge.curve
#print axioms Middle.curve_budget
#print axioms Middle.curve_sound
#print axioms Units.CompletePrices.with_curve
#print axioms Units.Comparison.curve_score
#print axioms Middle.between_intro
#print axioms Middle.Scan.specialize
#print axioms Middle.Scan.one
#print axioms Middle.Scan.join
#print axioms Middle.Scan.of_segment
#print axioms Middle.Scan.curve_table
#print axioms Middle.curve_list
#print axioms Middle.afterCurve_count
#print axioms Middle.curve_cut
#print axioms Middle.curve_target
#print axioms Plans.WithBoth.curve_paid
#print axioms Plans.WithBoth.curve_earned
#print axioms Plans.WithBoth.curve_finish
#print axioms curve_plans
#print axioms covered_88
#print axioms Plans.WithBoth.curve_competes
#check curve_words
#print axioms curve_words
#check curve_parities
#print axioms curve_parities
#check from_curve
#print axioms from_curve

#print axioms Middle.Scan.bands
#print axioms Middle.paired_parts
#print axioms Middle.trim_segment
#print axioms Large.packed_row
#print axioms Large.packed_sum
#print axioms Large.packed_min
#print axioms Large.exact_min
#print axioms Large.positive_sum
#print axioms Large.positive_parts
#print axioms Large.positive_left
#check Large.minimum_lower
#print axioms Large.minimum_lower
#check Large.minimum_attained
#print axioms Large.minimum_attained
#check Middle.block_budget
#print axioms Middle.block_budget
#print axioms Middle.block_sound

#print axioms Middle.outside_limit
#check Middle.two_blocks
#print axioms Middle.two_blocks
#print axioms Units.ArcSeparated.mono
#print axioms Units.ArcSeparated.split
#check Units.block_witness
#print axioms Units.block_witness
#print axioms Units.outside_of_score
#print axioms Middle.block24
#print axioms Middle.block31
#print axioms Middle.block32
#print axioms Middle.block39
#print axioms Units.evenSpace_X
#print axioms Units.intact_bound
#print axioms Units.crossing_bound
#check Units.clip_singles
#print axioms Units.clip_singles

#print axioms Units.Arc.trans
#print axioms Units.Arc.flip
#print axioms Units.Arc.strict
#print axioms Units.Arc.cut
#print axioms Units.Arc.extremes
#print axioms Units.Arc.after_owner
#print axioms Units.Arc.pair_order
#print axioms Units.Arc.actual_gap
#print axioms Units.Arc.early_units
#print axioms Units.Arc.late_units
#print axioms Units.Arc.both_sites
#print axioms Units.Arc.Gap.read
#print axioms Units.Arc.Gap.early_lt
#print axioms Units.Arc.Gap.lt_late
#print axioms Units.Arc.front_clip
#print axioms Units.Arc.back_clip
#print axioms Units.Arc.total_outside
#print axioms Units.Arc.Gap.early_safe
#print axioms Units.Arc.Gap.late_safe
#print axioms Units.Arc.indices
#print axioms Units.Arc.Safe.trial
#check Units.Arc.Gap.trial
#print axioms Units.Arc.Gap.trial
#print axioms Units.BlockPrice.raise
#print axioms Units.BlockPrice.cap
#print axioms Units.block_price
#check Units.blocks_witness
#print axioms Units.blocks_witness
#print axioms Units.CompletePrices.supply_ready
#print axioms Units.Comparison.ready_score
#check Middle.blocks_list
#print axioms Middle.blocks_list
#print axioms Middle.afterBlocks_count
#print axioms Middle.blocks_cut
#print axioms Middle.blocks_target
#print axioms blocks_search
#print axioms Plans.WithBlocks.blocks_paid
#print axioms Plans.WithBlocks.blocks_earned
#print axioms Plans.WithBlocks.blocks_finish
#print axioms blocks_exists
#print axioms blocks_plans
#print axioms covered_75
#print axioms Plans.WithBlocks.blocks_competes
#check blocks_words
#print axioms blocks_words
#check blocks_parities
#print axioms blocks_parities
#check from_blocks
#print axioms from_blocks

#print axioms Units.Bonus.solo_cover
#check Units.Bonus.solo_price
#print axioms Units.Bonus.solo_price
#print axioms Middle.WithBlock.solo
#print axioms Middle.solo_equal
#print axioms Middle.solo_sound
#print axioms Middle.solo25
#print axioms Plans.WithBlocks.extra_paid
#print axioms Middle.solo_list
#print axioms Middle.afterSolo_count
#print axioms Plans.WithBlocks.solo_earned
#print axioms Plans.WithBlocks.solo_finish
#print axioms Plans.WithBlocks.solo_competes
#check solo_words
#print axioms solo_words
#check from_solo
#print axioms from_solo

#print axioms Middle.Mass.one
#print axioms Middle.Mass.join
#print axioms Middle.Mass.of_segment
#print axioms Middle.Mass.bands
#print axioms Middle.Mass.case29
#print axioms Middle.Mass.case30
#print axioms Units.retained_bound
#check Units.retained_doubles
#print axioms Units.retained_doubles
#print axioms Units.RetainPrice.raise
#print axioms Units.RetainPrice.cap
#print axioms Units.retain_price
#print axioms Units.WeightPrice.raise
#print axioms Units.WeightPrice.cap
#print axioms Units.weight_price
#print axioms Units.MassPrice.raise
#print axioms Units.mass_witness
#print axioms Units.CompletePrices.supply_if
#print axioms Units.Comparison.score_if
#print axioms Units.Comparison.mass_score
#print axioms Units.Arc.slot_lt
#print axioms Units.Arc.compare_slot
#print axioms Units.Arc.wt_full
#print axioms Units.Arc.wt_step
#check Units.Arc.weighted_cut
#print axioms Units.Arc.weighted_cut
#print axioms Units.Arc.Safe.weight_limit
#print axioms Units.Arc.Gap.weight_trial
#print axioms Units.Arc.next_order
#print axioms Units.Arc.last_coord
#print axioms Units.Arc.sub_owner
#print axioms Units.Arc.sep_coord
#print axioms Units.Arc.follow_between
#print axioms Units.Arc.bin_card
#print axioms Units.Arc.last_data
#print axioms Units.Arc.y_bins
#print axioms Units.Arc.last_between
#print axioms Units.Arc.x_bins
#print axioms Units.Arc.other_lasts
#check Units.Arc.bin_difference
#print axioms Units.Arc.bin_difference
#print axioms Large.Parts.wide_row
#check Large.Parts.wide_rows
#print axioms Large.Parts.wide_rows
#print axioms Large.Parts.wide_accept
#print axioms Middle.mass_budget
#print axioms Middle.mass_accept
#print axioms Middle.scan_row
#print axioms Middle.scan_excludes
#check Middle.mass_list
#print axioms Middle.mass_list
#print axioms Middle.afterMass_count
#print axioms Middle.mass_cut
#print axioms Middle.mass_target
#print axioms Plans.WithMass.mass_paid
#print axioms Plans.WithMass.mass_earned
#print axioms Plans.WithMass.mass_finish
#print axioms Plans.WithMass.mass_competes
#print axioms mass_search
#print axioms mass_exists
#print axioms mass_plans
#print axioms covered_65
#check mass_words
#print axioms mass_words
#check mass_parities
#print axioms mass_parities
#check from_mass
#print axioms from_mass

#print axioms Middle.Sparse.one
#print axioms Middle.Sparse.join
#print axioms Middle.Sparse.of_segment
#print axioms Middle.Sparse.bands
#print axioms Middle.Sparse.case17
#print axioms Middle.Sparse.case18
#print axioms Middle.Sparse.case22
#print axioms Middle.Sparse.case23
#print axioms Large.area_row
#print axioms Large.area_pairs
#print axioms Large.Parts.raising
#print axioms Large.Parts.three
#check Large.Parts.peeled_area
#print axioms Large.Parts.peeled_area
#print axioms Middle.box_inside
#print axioms Middle.box_bound
#check Middle.bill_box
#print axioms Middle.bill_box
#print axioms Middle.box_accept
#check Middle.sparse_accept
#print axioms Middle.sparse_accept
#print axioms Units.Comparison.sparse_score
#check Middle.sparse_list
#print axioms Middle.sparse_list
#print axioms Middle.afterSparse_count
#print axioms Middle.sparse_cut
#print axioms Middle.sparse_target
#print axioms Plans.WithMass.sparse_paid
#print axioms Plans.WithMass.sparse_earned
#print axioms Plans.WithMass.sparse_finish
#print axioms Plans.WithMass.sparse_competes
#print axioms sparse_plans
#print axioms covered_62
#check sparse_words
#print axioms sparse_words
#check sparse_parities
#print axioms sparse_parities
#check from_sparse
#print axioms from_sparse

#print axioms Middle.Count.case15
#print axioms Middle.Count.case16
#print axioms Large.Parts.sum_cap
#print axioms Large.Parts.min_count
#check Large.Parts.peel_minimum
#print axioms Large.Parts.peel_minimum
#print axioms Large.Parts.count_accept
#print axioms Units.Bonus.flat_line
#print axioms Units.Bonus.curve_pos
#check Units.Bonus.flat_price
#print axioms Units.Bonus.flat_price
#print axioms Units.sparse_refines
#check Units.count_refines
#print axioms Units.count_refines
#print axioms Units.Comparison.refined_score
#check Middle.counted_list
#print axioms Middle.counted_list
#print axioms Middle.afterCount_count
#print axioms Middle.counted_cut
#print axioms Middle.counted_target
#print axioms Plans.WithMass.counted_paid
#print axioms Plans.WithMass.counted_earned
#print axioms Plans.WithMass.counted_finish
#print axioms Plans.WithMass.counted_competes
#print axioms counted_plans
#print axioms covered_counts
#check counted_words
#print axioms counted_words
#check counted_parities
#print axioms counted_parities
#check from_counts
#print axioms from_counts

#print axioms Units.singleton_total
#print axioms Units.even_price
#check Units.even_bill
#print axioms Units.even_bill
#print axioms Swing.Hit.plus
#print axioms Swing.Matchup.Valid.marks
#print axioms Swing.Matchup.Valid.shape
#print axioms Swing.Matchup.Valid.span_eq
#print axioms Swing.Matchup.Valid.clear
#print axioms Swing.Matchup.follows
#print axioms Swing.pay
#print axioms Swing.size
#print axioms Swing.mem
#print axioms Swing.valid
#print axioms Swing.ordered
#check Swing.together
#print axioms Swing.together
#print axioms Swing.shift_card
#print axioms Swing.Before.disjoint
#print axioms Swing.Before.rotate
#print axioms Swing.Tight.rotate
#print axioms Swing.Four.rotate
#print axioms Swing.Four.mixed
#print axioms Swing.Four.single
#print axioms Swing.ordered_bound
#print axioms Swing.both_bounds
#check Swing.Four.pair_bound
#print axioms Swing.Four.pair_bound
#print axioms Swing.split_card
#print axioms Swing.split_at
#print axioms Swing.Tight.room
#print axioms Swing.Tight.rolled
#print axioms Swing.Tight.roll_card
#print axioms Swing.Group.rolled
#print axioms Swing.Group.restrict
#print axioms Swing.two_blocks
#print axioms Swing.free_sub
#print axioms Swing.enough
#print axioms Swing.mid_count
#print axioms Swing.mid_endpoints
#print axioms Swing.cross_gap
#print axioms Swing.same_room
#print axioms Swing.tight_sites
#print axioms Swing.groups
#print axioms Swing.two_labels
#print axioms Swing.label_site
#print axioms Swing.next_label
#print axioms Swing.split_order
#print axioms Swing.Price.raise
#print axioms Swing.price
#check Swing.witness
#print axioms Swing.witness
#print axioms Large.Parts.swing_accept
#check Units.swing_sound
#print axioms Units.swing_sound
#print axioms Units.Comparison.swing_score
#print axioms Middle.SwingScan.case20
#check Middle.swing_list
#print axioms Middle.swing_list
#print axioms Middle.afterSwing_count
#print axioms Middle.swing_cut
#print axioms Middle.swing_target
#print axioms swing_search
#print axioms swing_exists
#print axioms Plans.WithSwing.swing_paid
#print axioms Plans.WithSwing.swing_earned
#print axioms Plans.WithSwing.swing_finish
#print axioms Plans.WithSwing.swing_competes
#print axioms swing_plans
#print axioms covered_swing
#check swing_words
#print axioms swing_words
#check swing_parities
#print axioms swing_parities
#check from_swing
#print axioms from_swing

#print axioms Middle.leastTo_le
#print axioms Middle.twin_mono
#print axioms Middle.Matrix.twin_core
#check Units.both_opposite
#print axioms Units.both_opposite
#print axioms Units.Bonus.twin_spare
#print axioms Units.Bonus.twin_price
#check Units.twins_sound
#print axioms Units.twins_sound
#print axioms Middle.TwinScan.case21
#check Middle.twin_list
#print axioms Middle.twin_list
#print axioms Middle.afterTwin_count
#print axioms Middle.twin_cut
#print axioms Middle.twin_target
#print axioms Plans.WithSwing.twin_paid
#print axioms Plans.WithSwing.twin_earned
#print axioms Plans.WithSwing.twin_finish
#print axioms Plans.WithSwing.twin_competes
#print axioms twin_plans
#print axioms covered_twin
#check twin_words
#print axioms twin_words
#check twin_parities
#print axioms twin_parities
#check from_twins
#print axioms from_twins

#print axioms Middle.exact_mark_mono
#print axioms Middle.Matrix.exact_curved
#print axioms Middle.Matrix.exact_twin_core
#print axioms Units.Bonus.marked_prices
#check Units.exact_marks_sound
#print axioms Units.exact_marks_sound
#print axioms Middle.ExactMarkScan.case8
#check Middle.exact_mark_list
#print axioms Middle.exact_mark_list
#print axioms Middle.afterExactMark_count
#print axioms Middle.exact_mark_cut
#print axioms Middle.exact_mark_target
#print axioms Plans.WithSwing.exact_mark_paid
#print axioms Plans.WithSwing.exact_mark_earned
#print axioms Plans.WithSwing.exact_mark_finish
#print axioms Plans.WithSwing.exact_mark_competes
#print axioms exact_mark_plans
#print axioms covered_exact_mark
#check exact_mark_words
#print axioms exact_mark_words
#check exact_mark_parities
#print axioms exact_mark_parities
#check from_exact_marks
#print axioms from_exact_marks

#print axioms Middle.leastOver_le
#print axioms Middle.corner_min
#print axioms Middle.Matrix.corner_bill
#print axioms Units.both_matching
#print axioms Units.Bonus.corner_extra
#print axioms Units.Bonus.corner_price
#check Units.corners_sound
#print axioms Units.corners_sound
#print axioms Middle.CornerScan.case13
#print axioms Middle.CornerScan.case14
#print axioms Middle.CornerScan.case291
#check Middle.corner_list
#print axioms Middle.corner_list
#print axioms Middle.afterCorner_count
#print axioms Middle.corner_cut
#print axioms Middle.corner_target
#print axioms Plans.WithSwing.corner_paid
#print axioms Plans.WithSwing.corner_earned
#print axioms Plans.WithSwing.corner_finish
#print axioms Plans.WithSwing.corner_competes
#print axioms corner_plans
#print axioms covered_corner
#print axioms corner_budget
#check corner_words
#print axioms corner_words
#check corner_parities
#print axioms corner_parities
#check from_corners
#print axioms from_corners

#print axioms Units.Arc.label_data
#print axioms Units.Arc.occupied_count
#print axioms Units.Arc.marked_gap
#print axioms Units.Arc.both_bins
#check Units.Arc.reverse_gap
#print axioms Units.Arc.reverse_gap
#print axioms Units.Bonus.long_capacity
#print axioms Units.Bonus.slot_price
#print axioms Units.Bonus.fast_price
#print axioms Swing.lost_bound
#print axioms Swing.free_total
#print axioms Swing.before_bin
#print axioms Swing.disjoint_roll
#print axioms Swing.Window.Setup.ordered
#print axioms Swing.Window.Setup.end_cap
#print axioms Swing.Window.Setup.offer
#print axioms Swing.Window.bands
#check Swing.Window.Setup.cap
#print axioms Swing.Window.Setup.cap
#print axioms Swing.final_setup
#print axioms Swing.final_bound
#print axioms Swing.bin_lower
#print axioms Swing.bin_cap
#print axioms Swing.free_price
#print axioms Swing.slot_demand
#check Swing.slot_witness
#print axioms Swing.slot_witness
#print axioms Large.Parts.trial_accept
#print axioms Units.slot_mono
#print axioms Units.slot_accept
#print axioms Units.Comparison.slot_score
#print axioms slot_search
#print axioms slot_exists
#check Middle.slot_list
#print axioms Middle.slot_list
#print axioms Middle.afterSlot_count
#print axioms Middle.slot_cut
#print axioms Middle.slot_target
#check Plans.WithSlots.slot_paid
#print axioms Plans.WithSlots.slot_paid
#print axioms covered_slot
#print axioms slot_budget

#print axioms Units.Arc.pieces
#print axioms Units.Arc.site_step
#print axioms Units.Arc.partition_sites
#check Units.Arc.site_bisect
#print axioms Units.Arc.site_bisect
#print axioms Units.Arc.one_crossing
#print axioms Units.Arc.Gap.same_cut
#print axioms Units.Arc.Gap.rest_safe
#print axioms Units.Arc.Gap.prior_safe
#check Units.Arc.Gap.site_trial
#print axioms Units.Arc.Gap.site_trial
#print axioms Units.SitePrice.cap
#print axioms Units.site_price
#check Units.site_witness
#print axioms Units.site_witness
#print axioms Units.site_accept
#print axioms Units.Comparison.site_score
#print axioms site_search
#print axioms site_exists
#check Middle.site_list
#print axioms Middle.site_list
#print axioms Middle.afterSite_count
#print axioms Middle.site_cut
#print axioms Middle.site_target
#check Plans.WithSites.site_paid
#print axioms Plans.WithSites.site_paid
#print axioms covered_site
#print axioms site_budget

#print axioms Swing.Window.Setup.offerAt
#print axioms Swing.Window.bands_at
#print axioms Middle.SlotScan.per_row
#print axioms Middle.SlotScan.split
#print axioms Middle.SlotScan.left
#print axioms Middle.SlotScan.right
#check Middle.SlotScan.case19
#print axioms Middle.SlotScan.case19
#print axioms Plans.WithSlots.slot_earned
#print axioms Plans.WithSlots.slot_finish
#print axioms Plans.WithSlots.slot_competes
#print axioms slot_plans
#print axioms slot_words
#check slot_parities
#print axioms slot_parities
#check from_slots
#print axioms from_slots

#check Middle.SiteScan.case6
#print axioms Middle.SiteScan.case6
#print axioms Plans.WithSites.site_earned
#print axioms Plans.WithSites.site_finish
#print axioms Plans.WithSites.site_competes
#print axioms site_plans
#print axioms site_words
#check site_parities
#print axioms site_parities
#check from_sites
#print axioms from_sites

#print axioms Middle.Matrix.stop_upper
#check Middle.Matrix.dual_bill
#print axioms Middle.Matrix.dual_bill
#print axioms Units.Bonus.dual_price
#print axioms Swing.Window.AllowedAt.edge
#print axioms Swing.Window.AllowedAt.first
#print axioms Swing.Window.AllowedAt.second
#check Swing.Window.Setup.cap29
#print axioms Swing.Window.Setup.cap29
#print axioms Swing.final_bound29
#print axioms Swing.bin_cap29
#print axioms Swing.CapDemand.raise
#print axioms Swing.cap_demand
#check Swing.cap_witness
#print axioms Swing.cap_witness
#print axioms Units.cap29_mono
#print axioms Units.dual_cut_accept
#print axioms Units.Comparison.dual_score
#print axioms dual_cut_search
#print axioms dual_cut_exists
#check Middle.dual_cut_list
#print axioms Middle.dual_cut_list
#print axioms Middle.afterDualCut_count
#print axioms Middle.dual_cut_limits
#print axioms Middle.dual_cut_target
#print axioms Plans.WithDualCuts.dual_cut_paid
#print axioms covered_dual_cut
#print axioms dual_cut_budget
#print axioms Middle.DualCutScan.left
#print axioms Middle.DualCutScan.right
#check Middle.DualCutScan.case7
#print axioms Middle.DualCutScan.case7
#print axioms Plans.WithDualCuts.dual_cut_earned
#print axioms Plans.WithDualCuts.dual_cut_finish
#print axioms Plans.WithDualCuts.dual_cut_competes
#print axioms dual_cut_plans
#print axioms dual_cut_words
#check dual_cut_parities
#print axioms dual_cut_parities
#check from_dual_cuts
#print axioms from_dual_cuts

#print axioms Sites.Earned.feed
#print axioms Sites.Ended.extra
#print axioms Sites.History.finishExtra
#print axioms Sites.Match.lastExtra
#print axioms Units.Bonus.unmarked_head_bonus
#print axioms Units.Bonus.unmarked_head_code
#print axioms Units.Bonus.unmarked_head_posted
#print axioms Sites.Match.nextExtra
#print axioms Sites.Return.pay
#print axioms Sites.Return.close
#print axioms Sites.Ended.more
#print axioms Cuts.offset_eq
#print axioms Cuts.NextY.unique
#print axioms Cuts.inner_next
#print axioms Cuts.wrap_next
#print axioms Sites.Adjacent.nextY
#check Sites.Transfer.nextY
#print axioms Sites.Transfer.nextY
#check Sites.exposed_count
#print axioms Sites.exposed_count
#print axioms Sites.Ended.back
#print axioms Sites.Routing.opening
#print axioms Sites.Routing.after
#print axioms Sites.return_trace
#print axioms Sites.return_total
#check Sites.Frame.improved
#print axioms Sites.Frame.improved
#print axioms Sites.return_price
#print axioms Units.debit_point
#print axioms Units.debit_sum
#print axioms Units.return_bill
#check Units.return_min
#print axioms Units.return_min
#check Units.return_witness
#print axioms Units.return_witness

#print axioms Swing.Window.AllowedAt.edge16
#print axioms Swing.Window.AllowedAt.first16
#print axioms Swing.Window.AllowedAt.second16
#print axioms Swing.Window.Setup.offerEven
#check Swing.Window.Setup.cap34
#print axioms Swing.Window.Setup.cap34
#print axioms Swing.final_bound34
#print axioms Swing.bin_cap34
#print axioms Swing.rank_demand
#print axioms Swing.rank_witness
#print axioms Swing.free_witness
#print axioms Units.Arc.central_head
#print axioms Units.Arc.omit_one
#print axioms Units.Arc.Gap.shift_outside
#check Units.Arc.Gap.shift_trial
#print axioms Units.Arc.Gap.shift_trial
#print axioms Units.ShiftPrice.cap
#print axioms Units.shift_price
#check Units.shift_witness
#print axioms Units.shift_witness
#print axioms Large.Parts.return_accept
#print axioms Units.cap34_mono
#print axioms Units.returns_accept
#print axioms Units.Comparison.return_score
#print axioms ReturnSearch.raise
#print axioms return_search
#print axioms return_exists
#print axioms Middle.return_list
#print axioms Middle.afterReturn_count
#print axioms Middle.return_limits
#print axioms Middle.return_target
#print axioms Plans.WithReturns.return_paid
#print axioms covered_return
#print axioms return_budget
#print axioms Middle.shift_list
#print axioms Middle.afterShift_count
#print axioms Middle.shift_limits
#print axioms Middle.shift_target
#print axioms Plans.WithReturns.shift_paid
#print axioms covered_shift
#print axioms shift_budget
#check Middle.ReturnScan.case11
#print axioms Middle.ReturnScan.case11
#print axioms Plans.WithReturns.return_earned
#print axioms Plans.WithReturns.return_finish
#print axioms Plans.WithReturns.return_competes
#print axioms return_plans
#print axioms return_words
#check return_parities
#print axioms return_parities
#check from_returns
#print axioms from_returns

#print axioms Units.half_price
#check Units.half_witness
#print axioms Units.half_witness
#print axioms Units.Arc.Safe.six_limit
#print axioms Units.Arc.Gap.six_trial
#check Units.Arc.Gap.six_shift
#print axioms Units.Arc.Gap.six_shift
#print axioms Units.SixPrice.cap
#print axioms Units.six_price
#check Units.six_witness
#print axioms Units.six_witness

#print axioms Swing.picked_sub
#print axioms Swing.picked_size
#print axioms Swing.picked_label
#print axioms Swing.picked_order
#print axioms Swing.joined_fold
#print axioms Swing.pair_demand
#check Swing.pair_witness
#print axioms Swing.pair_witness
#print axioms Large.Parts.peak_tail
#check Large.Parts.peak_minimum
#print axioms Large.Parts.peak_minimum

#print axioms Middle.ShiftScan.left
#print axioms Middle.ShiftScan.right
#check Middle.ShiftScan.case12
#print axioms Middle.ShiftScan.case12
#print axioms Plans.WithReturns.shift_earned
#print axioms Plans.WithReturns.shift_finish
#print axioms Plans.WithReturns.shift_competes
#print axioms shift_plans
#print axioms shift_words
#check shift_parities
#print axioms shift_parities
#check from_shift
#print axioms from_shift

#print axioms Units.tiled_cover
#print axioms Units.opposite_starts
#print axioms Units.links_bound
#print axioms Units.link_charge
#check Units.two_readings
#print axioms Units.two_readings
#print axioms Units.flip_X
#print axioms Units.flip_Y
#print axioms Units.full_sum
#print axioms Units.choose_reading
#print axioms Units.link_reading
#print axioms Middle.Matrix.tilted_bill
#print axioms Units.Bonus.link_price
#print axioms Units.Bonus.whole_credit
#print axioms Units.Bonus.stamp_le
#print axioms Units.Bonus.stamp_count
#print axioms Units.rounded_price
#check Units.rounded_bill
#print axioms Units.rounded_bill

#print axioms Swing.Window.AllowedAt.edge12
#print axioms Swing.Window.AllowedAt.first12
#print axioms Swing.Window.AllowedAt.second12
#check Swing.Window.Setup.cap26
#print axioms Swing.Window.Setup.cap26
#print axioms Swing.final_bound26
#print axioms Swing.bin_cap26
#print axioms Swing.small_rank_demand
#print axioms Swing.small_rank_witness
#print axioms Swing.thin_of_six
#print axioms Swing.Four.thin
#print axioms Swing.thin_blocks
#print axioms Swing.one_side
#print axioms Swing.thin_positions
#print axioms Swing.thin_fold
#print axioms Swing.three_thin
#print axioms Swing.triple
#check Swing.triple_witness
#print axioms Swing.triple_witness
#print axioms Large.Parts.peak_accept
#print axioms Units.cap26_mono
#print axioms Units.link_accept
#print axioms link_search
#print axioms link_exists
#print axioms Middle.link_list
#print axioms Middle.afterLink_count
#print axioms Middle.link_limits
#check Plans.WithLinks.link_paid
#print axioms Plans.WithLinks.link_paid
#print axioms covered_link
#print axioms link_budget

#check Middle.LinkScan.case4
#print axioms Middle.LinkScan.case4
#print axioms Plans.WithLinks.link_earned
#print axioms Plans.WithLinks.link_finish
#print axioms Plans.WithLinks.link_competes
#print axioms link_plans
#print axioms link_words
#check link_parities
#print axioms link_parities
#check from_link
#print axioms from_link

#print axioms Units.Bonus.lone_code
#print axioms Units.Bonus.saved_extra
#print axioms Units.Bonus.saved_price
#check Units.Bonus.saved_count
#print axioms Units.Bonus.saved_count
#print axioms Units.Bonus.saved_total
#print axioms Units.saved_posted
#print axioms Units.saved_return
#print axioms Units.saved_min
#print axioms Middle.Matrix.single_bill
#print axioms Units.Bonus.single_price
#check Swing.Window.Setup.cap22
#print axioms Swing.Window.Setup.cap22
#print axioms Swing.final_bound22
#print axioms Swing.bin_cap22
#print axioms Swing.short_rank_demand
#print axioms Swing.short_rank_witness
#print axioms Units.cap22_mono
#print axioms Units.single_accept
#print axioms Units.single_extension
#print axioms single_exists
#print axioms Middle.single_list
#print axioms Middle.afterSingle_count
#print axioms Middle.single_limits
#print axioms Middle.single_target
#check Plans.WithSingles.single_paid
#print axioms Plans.WithSingles.single_paid
#print axioms single_budget

#print axioms Middle.SingleScan.left
#print axioms Middle.SingleScan.right
#check Middle.SingleScan.case290
#print axioms Middle.SingleScan.case290
#print axioms Plans.WithSingles.single_earned
#print axioms Plans.WithSingles.single_finish
#print axioms Plans.WithSingles.single_competes
#print axioms single_plans
#print axioms single_words
#check single_budgets
#print axioms single_budgets
#check from_single
#print axioms from_single

#check Swing.Stops.five
#print axioms Swing.Stops.five
#check Swing.Stops.six
#print axioms Swing.Stops.six

#print axioms Swing.FirstSlot.seventeen
#print axioms Swing.FirstSlot.eighteen
#print axioms Large.three_columns
#check Large.Parts.arc_minimum
#print axioms Large.Parts.arc_minimum

#print axioms Large.Parts.stops_accept
#print axioms Units.Bonus.arc_price
#check Units.arc_accept
#print axioms Units.arc_accept
#print axioms Swing.Arcs.trim
#print axioms Swing.Arcs.Clear.tight
#print axioms Swing.Arcs.core_clear
#print axioms Swing.Arcs.short_witness
#print axioms Swing.Arcs.limited_witness
#print axioms Swing.Arcs.Limited.both
#print axioms Swing.Arcs.arrange
#print axioms Swing.Arcs.Frame.single
#print axioms Swing.Arcs.Frame.pair
#print axioms Swing.Arcs.Frame.crossed
#print axioms Swing.Arcs.Frame.two
#print axioms Swing.Arcs.Frame.index
#print axioms Swing.Arcs.Indexed.out
#print axioms Swing.Arcs.Indexed.mid
#print axioms Swing.Arcs.Frame.rot
#check Swing.Arcs.Indexed.stops
#print axioms Swing.Arcs.Indexed.stops
#print axioms Swing.Arcs.Indexed.last_block
#print axioms Swing.Arcs.Indexed.first_slot
#print axioms Swing.Arcs.Clear.roll_at
#print axioms Swing.Arcs.Frame.terminal
#print axioms Swing.Arcs.physical
#check Swing.Arcs.physical_peak
#print axioms Swing.Arcs.physical_peak

#print axioms Swing.Arcs.Indexed.at_count
#print axioms Swing.Arcs.Indexed.run
#print axioms Swing.Arcs.Cluster.rolled
#print axioms Swing.Arcs.Cluster.lower
#print axioms Swing.Arcs.Frame.limit
#print axioms Swing.Arcs.Frame.cut_limit
#print axioms Swing.Arcs.Frame.distances
#print axioms Swing.Arcs.Frame.forbid
#print axioms Swing.Arcs.reps_union
#print axioms Swing.Arcs.reps_card
#print axioms Swing.Arcs.reps_pair
#print axioms Swing.Arcs.read_roll
#print axioms Swing.Arcs.near_rep
#print axioms Swing.Arcs.Frame.rep_read
#print axioms Swing.Arcs.Frame.cluster
#print axioms Swing.Arcs.Frame.bin_order
#print axioms Swing.Arcs.bin_forbid
#check Swing.Arcs.physical_pair
#print axioms Swing.Arcs.physical_pair
#print axioms Units.arc_witness
#check Units.arc_extension
#print axioms Units.arc_extension
#print axioms arc_exists
#print axioms Middle.arc_list
#print axioms Middle.afterArc_count
#print axioms Middle.arc_target
#check Plans.WithArcs.arc_paid
#print axioms Plans.WithArcs.arc_paid
#print axioms arc_budget

#print axioms Middle.ArcScan.left
#print axioms Middle.ArcScan.right
#check Middle.ArcScan.case5
#print axioms Middle.ArcScan.case5
#print axioms Plans.WithArcs.arc_earned
#print axioms Plans.WithArcs.arc_finish
#print axioms arc_plans
#print axioms Plans.WithArcs.arc_competes
#print axioms arc_words
#check arc_budgets
#print axioms arc_budgets
#check from_arc
#print axioms from_arc

#print axioms Swing.Arcs.Indexed.windows
#print axioms Swing.Arcs.Frame.slot_window
#print axioms Swing.Arcs.physical_slot
#print axioms Swing.Arcs.Frame.orient
#print axioms Swing.Arcs.bin_groups
#print axioms Swing.FirstSlot.peak19_39
#print axioms Swing.FirstSlot.peak20_38
#print axioms Swing.FirstSlot.peak20_39
#print axioms Swing.FirstSlot.peak21_37
#print axioms Swing.Windows.gap20_6
#print axioms Swing.Windows.gap20_7
#print axioms Swing.Windows.gap21_6
#print axioms Swing.Arcs.Frame.wide_start
#print axioms Swing.Arcs.Frame.wide_oriented
#print axioms Swing.Arcs.Frame.wide
#check Swing.Arcs.wide_pair
#print axioms Swing.Arcs.wide_pair
#check Swing.Arcs.wide_peak
#print axioms Swing.Arcs.wide_peak

#print axioms Large.flex_columns
#print axioms Large.Parts.wide_minimum
#print axioms Large.Parts.wide_pair_accept
#print axioms Units.wide_arc_accept
#print axioms Units.wide_arc_witness
#check Units.wide_arc_extension
#print axioms Units.wide_arc_extension
#print axioms wide_arc_exists
#print axioms Middle.wide_arc_list
#print axioms Middle.afterWideArc_count
#print axioms Middle.wide_arc_target
#check Plans.WithWideArcs.wide_arc_paid
#print axioms Plans.WithWideArcs.wide_arc_paid
#print axioms wide_arc_budget

#print axioms Swing.TestPair.flip
#print axioms Swing.TestPair.other
#print axioms Swing.TestPair.lower
#print axioms Swing.TestPair.large
#print axioms Swing.TestPair.cap
#check Swing.TestPair.triangle
#print axioms Swing.TestPair.triangle
#print axioms Swing.Arcs.Limited.single
#print axioms Swing.Arcs.Limited.six
#print axioms Swing.Arcs.rank_front
#print axioms Swing.Arcs.Limited.split_test
#print axioms Swing.Arcs.pair_positions
#print axioms Swing.Arcs.pair_at
#print axioms Swing.Arcs.distance_pair
#print axioms Swing.Arcs.ordered_three
#check Swing.Arcs.three_free
#print axioms Swing.Arcs.three_free

#print axioms Swing.Windows.gap22_6
#print axioms Swing.Windows.seven
#print axioms Swing.FirstSlot.peak22_40
#print axioms Swing.FirstSlot.peak22_38
#print axioms Swing.FirstSlot.peak21_39
#print axioms Swing.FirstSlot.peak19_41
#print axioms Swing.Arcs.Frame.six_reps
#print axioms Swing.Arcs.triangle_single
#check Swing.Arcs.triangle_pair
#print axioms Swing.Arcs.triangle_pair
#check Swing.Arcs.triangle_peak
#print axioms Swing.Arcs.triangle_peak
#print axioms Large.Parts.pair_columns
#print axioms Large.Parts.triangle_pair_accept
#print axioms Units.triangle_accept
#print axioms Units.triangle_extension
#print axioms Middle.triangle_list
#print axioms Middle.afterTriangle_count
#print axioms Middle.triangle_target
#check Plans.WithWideArcs.triangle_paid
#print axioms Plans.WithWideArcs.triangle_paid
#print axioms triangle_budget

#print axioms Middle.Sparse.row_cover
#check Middle.Sparse.part_cover
#print axioms Middle.Sparse.part_cover

#print axioms Middle.TriangleScan.cellsL
#print axioms Middle.TriangleScan.cellsR
#print axioms Middle.TriangleScan.L5
#print axioms Middle.TriangleScan.L6
#print axioms Middle.TriangleScan.L7
#print axioms Middle.TriangleScan.L8
#print axioms Middle.TriangleScan.L9

#check Middle.WideArcScan.case9
#print axioms Middle.WideArcScan.case9
#print axioms Plans.WithWideArcs.wide_arc_earned
#print axioms Plans.WithWideArcs.wide_arc_finish
#print axioms wide_arc_plans
#print axioms Plans.WithWideArcs.wide_arc_competes
#print axioms wide_arc_words
#check wide_arc_budgets
#print axioms wide_arc_budgets
#check from_wide_arc
#print axioms from_wide_arc
#print axioms Middle.TriangleScan.L10
#print axioms Middle.TriangleScan.L11
#print axioms Middle.TriangleScan.L12
#print axioms Middle.TriangleScan.L13
#print axioms Middle.TriangleScan.L14

#print axioms Swing.Arcs.trim_one
#print axioms Swing.Arcs.Frame.single_core
#print axioms Swing.Arcs.Frame.two_core
#check Swing.Arcs.Indexed.guarded
#print axioms Swing.Arcs.Indexed.guarded
#print axioms Swing.FirstSlot.dozen14
#print axioms Swing.FirstSlot.dozen15
#print axioms Swing.FirstSlot.dozen16
#print axioms Swing.Windows.dozenSix
#print axioms Swing.Guarded.five0
#print axioms Swing.Guarded.five4
#print axioms Swing.Windows.dozen16_4
#print axioms Swing.Windows.dozen16_5
#print axioms Swing.Windows.dozen15_5
#print axioms Swing.Guarded.dozen15_4
#check Swing.Arcs.reps_precise
#print axioms Swing.Arcs.reps_precise
#print axioms Swing.Arcs.full_clear
#print axioms Swing.Arcs.Indexed.guard_zero
#print axioms Swing.Arcs.Indexed.dozen_extremes
#print axioms Swing.Arcs.Frame.dozen_size
#print axioms Swing.Arcs.Indexed.no_five
#print axioms Swing.Arcs.Frame.protected_five
#check Swing.Arcs.dozen_single
#print axioms Swing.Arcs.dozen_single
#print axioms Middle.TriangleScan.L15
#print axioms Middle.DozenScan.L8
#print axioms Middle.DozenScan.L9
#print axioms Middle.DozenScan.L10

#print axioms Swing.Arcs.Frame.dozen_start
#print axioms Swing.Arcs.Frame.dozen_oriented
#print axioms Swing.Arcs.Frame.dozen
#print axioms Swing.Arcs.guarded_groups
#check Swing.Arcs.dozen_pair
#print axioms Swing.Arcs.dozen_pair
#print axioms Large.Parts.dozen_pair_accept
#print axioms Units.dozen_accept
#print axioms Units.dozen_witness
#print axioms Units.dozen_extension
#print axioms dozen_exists
#print axioms Middle.dozen_list
#print axioms Middle.afterDozen_count
#print axioms Middle.dozen_target
#check Plans.WithDozens.dozen_paid
#print axioms Plans.WithDozens.dozen_paid
#print axioms dozen_budget
#print axioms Middle.TriangleScan.L16
#print axioms Middle.DozenScan.L11

#print axioms Swing.Matchup.Close.marks
#print axioms Swing.Matchup.Close.shape
#print axioms Swing.Matchup.Close.clear
#print axioms Swing.Matchup.step
#check Swing.close_pay
#print axioms Swing.close_pay
#print axioms Swing.Near.single
#print axioms Swing.Near.draw
#print axioms Swing.Near.witness
#print axioms Swing.Near.Low.ring
#print axioms Swing.Near.Low.rotate
#print axioms Swing.Arcs.Frame.wrap
#print axioms Swing.Arcs.Frame.close_pair
#print axioms Swing.Arcs.strip_both
#print axioms Swing.Arcs.Frame.half_open
#print axioms Swing.Arcs.Frame.open_closed
#check Swing.Arcs.Indexed.close_windows
#print axioms Swing.Arcs.Indexed.close_windows
#print axioms Middle.TriangleScan.L17
#print axioms Middle.TriangleScan.L18
#print axioms Middle.TriangleScan.L19
#print axioms Middle.TriangleScan.L20
#print axioms Middle.TriangleScan.L21
#print axioms Middle.DozenScan.L12
#print axioms Middle.DozenScan.L13
#print axioms Middle.DozenScan.L14
#print axioms Middle.DozenScan.L15

#print axioms Swing.Arcs.Indexed.last_half
#print axioms Swing.Arcs.Indexed.close_first
#print axioms Swing.Arcs.Frame.close_slot
#print axioms Swing.CloseFirst.h13_17_32
#print axioms Swing.CloseFirst.h13_17_29
#print axioms Swing.CloseFirst.h13_16_30
#print axioms Swing.CloseFirst.h13_15_31
#print axioms Swing.CloseWindows.g13_17_31
#print axioms Swing.CloseWindows.g13_16_32
#print axioms Swing.CloseWindows.g13_16_30
#print axioms Swing.CloseWindows.g13_15_31
#print axioms Swing.Arcs.close_physical_slot
#check Swing.Arcs.close_peak
#print axioms Swing.Arcs.close_peak
#print axioms Swing.Arcs.Frame.close_reps
#check Swing.Arcs.close_single
#print axioms Swing.Arcs.close_single
#print axioms Swing.Arcs.gap_limits
#print axioms Middle.TriangleScan.left
#print axioms Middle.TriangleScan.R8
#print axioms Middle.TriangleScan.R9
#print axioms Middle.TriangleScan.R10
#print axioms Middle.DozenScan.L16

#print axioms Swing.Near.ChainSize.paid_bound
#print axioms Swing.Near.ChainSize.shorter
#print axioms Swing.Near.Low.bound
#print axioms Swing.Near.hit_move
#print axioms Swing.Near.move_pair
#print axioms Swing.Near.chain_count
#print axioms Swing.Near.normalized
#print axioms Swing.Near.pick_none
#print axioms Swing.Near.pick_some
#print axioms Swing.Near.trans
#print axioms Swing.Near.fits_ok
#check Swing.Near.table_size
#print axioms Swing.Near.table_size
#print axioms Swing.Near.table_ok
#print axioms Swing.Near.representative
#check Swing.Near.solve_none
#print axioms Swing.Near.solve_none
#check Swing.Near.solve_some
#print axioms Swing.Near.solve_some
#print axioms Middle.TriangleScan.R11

#print axioms Middle.TriangleScan.R12
#print axioms Middle.DozenScan.equal
#check Middle.DozenScan.case2
#print axioms Middle.DozenScan.case2
#print axioms Plans.WithDozens.dozen_earned
#print axioms Plans.WithDozens.dozen_finish
#print axioms dozen_plans
#print axioms Plans.WithDozens.dozen_competes
#print axioms dozen_words
#check dozen_budgets
#print axioms dozen_budgets
#check from_dozen
#print axioms from_dozen

#print axioms Middle.TriangleScan.R13
#print axioms Swing.CloseWindows.g13_17_30
#print axioms Swing.CloseWindows.gap17_4
#print axioms Swing.CloseWindows.gap17_5
#print axioms Swing.CloseWindows.gap16_4
#print axioms Swing.CloseWindows.gap16_5
#print axioms Swing.CloseWindows.gap16_6
#print axioms Swing.CloseWindows.gap15_5
#print axioms Swing.CloseWindows.gap15_6
#print axioms Swing.CloseWindows.gap15_7
#print axioms Swing.Arcs.Frame.no_two
#print axioms Swing.Arcs.Frame.sum_order
#print axioms Swing.Arcs.Frame.close_sum
#check Swing.Arcs.close_y_pair
#print axioms Swing.Arcs.close_y_pair
#print axioms Middle.TightTurnScan.cellsL
#print axioms Middle.TightTurnScan.cellsR

#print axioms Middle.TriangleScan.R14
#print axioms Middle.TightTurnScan.L12
#print axioms Large.Parts.peak_list
#check Large.Parts.peak_both
#print axioms Large.Parts.peak_both
#print axioms Large.Parts.max_two
#print axioms Large.Parts.tight_pair_accept
#print axioms Units.twice_cap
#print axioms Units.tight_accept
#print axioms Units.tight_witness
#print axioms Units.tight_x
#print axioms Units.tight_pair
#check Units.tight_extension
#print axioms Units.tight_extension

#print axioms Middle.TightTurnScan.L14
#print axioms Swing.Arcs.count_turn
#print axioms Swing.Arcs.count_wrap
#print axioms Swing.Arcs.Indexed.turn_count
#print axioms Swing.Arcs.Indexed.pivoted
#print axioms Swing.Arcs.Indexed.turn_x
#print axioms Swing.Arcs.Indexed.turn_y
#print axioms Swing.Arcs.Indexed.wheel
#print axioms Swing.Arcs.Indexed.peak
#print axioms Swing.Arcs.Peak.reduce
#print axioms Swing.Arcs.roll_twice
#print axioms Swing.Arcs.Bunch.turned
#print axioms Swing.Arcs.Bunch.slot
#print axioms Swing.Arcs.one_bunch
#print axioms Swing.Arcs.bin_loss
#print axioms Swing.Arcs.Wheel.joint
#print axioms Swing.Arcs.Frame.joint
#check Swing.Arcs.close_joint
#print axioms Swing.Arcs.close_joint

#print axioms Middle.TriangleScan.R15
#print axioms Middle.TightTurnScan.L17
#print axioms Swing.Near.Low.full
#print axioms Swing.Near.Low.limited
#print axioms Swing.two_rows
#print axioms Swing.Before.via
#print axioms Swing.Six.rotate
#print axioms Swing.Six.nested
#print axioms Swing.Six.first_two
#print axioms Swing.Arcs.Placed.merge
#print axioms Swing.Arcs.Indexed.count_up
#print axioms Swing.Arcs.Indexed.stretch_size
#print axioms Swing.Arcs.Indexed.placed_before
#print axioms Swing.Arcs.Indexed.placed_tight
#print axioms Swing.Arcs.three_test
#print axioms Swing.Arcs.Indexed.two_test
#check Swing.Arcs.Indexed.three_slots
#print axioms Swing.Arcs.Indexed.three_slots
#print axioms Swing.Arcs.Indexed.filled
#print axioms Swing.Arcs.Wheel.eight
#print axioms Swing.Arcs.Wheel.seven
#print axioms Swing.Arcs.Wheel.nines3
#print axioms Swing.Arcs.Wheel.nines12
#print axioms Swing.Arcs.TestThree.fifteen
#print axioms Swing.Arcs.Indexed.no_nines
#print axioms Swing.Arcs.Indexed.peak16
#print axioms Swing.Arcs.Indexed.peak15
#print axioms Swing.Arcs.Indexed.eight_small
#print axioms Swing.Arcs.Indexed.pair16
#print axioms Swing.Arcs.Indexed.pair15
#print axioms Swing.Arcs.Bunch.origin
#print axioms Swing.Arcs.Indexed.union_two
#print axioms Swing.Arcs.Frame.two_bunches
#check Swing.Arcs.close_pair_bins
#print axioms Swing.Arcs.close_pair_bins
#print axioms Swing.Arcs.Placed.bunch
#print axioms Swing.Arcs.Indexed.two_relaxed
#print axioms Swing.Arcs.Indexed.triple15
#print axioms Swing.Arcs.two_ok
#print axioms Swing.Arcs.TestThree.ok
#print axioms Swing.Arcs.covered
#print axioms Swing.Arcs.Wheel.three746
#print axioms Swing.Arcs.Wheel.three764
#print axioms Swing.Arcs.Wheel.three666
#print axioms Swing.Arcs.Indexed.triple16
#print axioms Swing.Arcs.Indexed.triple_order
#print axioms Swing.Arcs.Frame.three_bunches
#check Swing.Arcs.close_three_bins
#print axioms Swing.Arcs.close_three_bins
#check Units.tight_geometry
#print axioms Units.tight_geometry

#print axioms Middle.TightTurnScan.left
#print axioms Middle.ninety_list
#print axioms Middle.afterNinety_count
#print axioms Middle.ninety_limits
#print axioms Middle.ninety_target
#print axioms Plans.WithDozens.ninety_earned
#print axioms ninety_budget
#print axioms tight_turn_exists
#print axioms Middle.tight_list
#print axioms Middle.afterTight_count
#print axioms Middle.tight_limits
#print axioms Middle.tight_target
#check Plans.WithTightTurns.tight_paid
#print axioms Plans.WithTightTurns.tight_paid
#check Plans.WithTightTurns.tight_earned
#print axioms Plans.WithTightTurns.tight_earned
#print axioms tight_budget

#print axioms Middle.TriangleScan.R16
#print axioms Middle.TriangleScan.R17
#print axioms Middle.TightTurnScan.R8
#print axioms Middle.TightTurnScan.R9
#print axioms Middle.TightTurnScan.R10
#print axioms Middle.TightTurnScan.R11
#print axioms Swing.Near.Strand.prepend
#print axioms Swing.Arcs.Route.pull
#print axioms Swing.Arcs.Indexed.period_gap
#print axioms Swing.Arcs.Indexed.wall_row
#print axioms Swing.Arcs.Indexed.room
#print axioms Swing.Arcs.Indexed.available
#print axioms Swing.Arcs.Indexed.band_bounds
#print axioms Swing.Arcs.Indexed.prepend_left
#print axioms Swing.Arcs.Indexed.prepend_right
#print axioms Swing.Arcs.Indexed.strand
#check Swing.Arcs.Indexed.route_bound
#print axioms Swing.Arcs.Indexed.route_bound
#print axioms Swing.Arcs.Indexed.turned_closed
#print axioms Swing.Arcs.Indexed.no_routes
#print axioms Swing.Arcs.Indexed.marked_core
#print axioms Swing.Arcs.Indexed.placed_pivot
#print axioms Swing.Arcs.Indexed.marked_grant
#check Swing.Arcs.Indexed.marked_routes
#print axioms Swing.Arcs.Indexed.marked_routes
#print axioms Swing.Arcs.Indexed.plain_routes

#print axioms Middle.TriangleScan.R18
#print axioms Middle.TightTurnScan.R12
#print axioms Middle.TightTurnScan.R13
#print axioms Swing.Arcs.Proof.link
#print axioms Swing.Arcs.Proof.branch
#print axioms Swing.Arcs.Proof.force
#print axioms Swing.Arcs.Proof.adjacent
#print axioms Swing.Arcs.Proof.one
#print axioms Swing.Arcs.Proof.space
#print axioms Swing.Arcs.Proof.left
#print axioms Swing.Arcs.Proof.right
#print axioms Swing.Arcs.Wheel.noPeak15_27_7
#print axioms Swing.Arcs.Wheel.noPeak14_28_7
#print axioms Swing.Arcs.Wheel.noPeak14_29_6
#print axioms Swing.Arcs.Frame.thin
#check Swing.Arcs.Bunch.small
#print axioms Swing.Arcs.Bunch.small
#check Swing.Arcs.nested_bin
#print axioms Swing.Arcs.nested_bin

#print axioms Swing.Arcs.Frame.disjoint_turn
#print axioms Swing.Arcs.Indexed.closed_run
#print axioms Swing.Arcs.Frame.empty_bound
#print axioms Swing.Arcs.nested_single
#print axioms Swing.Arcs.empty13_29_6
#print axioms Swing.Arcs.empty13_30_5
#print axioms Swing.Arcs.empty14_28_5
#print axioms Swing.Arcs.empty16_27_4
#check Swing.Arcs.nested_gaps
#print axioms Swing.Arcs.nested_gaps

#print axioms Middle.TriangleScan.R19
#print axioms Middle.TightTurnScan.R14
#print axioms Large.split_mins
#print axioms Large.split_sum
#print axioms Large.packed_le
#print axioms Large.high_shared
#print axioms Large.low_shared
#print axioms Large.shared_row
#print axioms Large.shared_min
#print axioms Large.shared_both
#print axioms Large.Parts.excess_peel
#print axioms Large.Parts.shared_size
#check Large.Parts.shared_estimate
#print axioms Large.Parts.shared_estimate
#print axioms Swing.Arcs.nested_reps
#print axioms Swing.Arcs.fiber_excess
#print axioms Swing.Arcs.use_once
#print axioms Swing.Arcs.shared_x
#print axioms Swing.Arcs.shared_y
#check Swing.Arcs.shared_centers
#print axioms Swing.Arcs.shared_centers
#check Swing.Arcs.shared_tokens
#print axioms Swing.Arcs.shared_tokens

#print axioms Swing.Arcs.Wheel.noPeak15_26_8
#print axioms Swing.Arcs.Wheel.noPeak14_26_10
#print axioms Swing.Arcs.empty14_25_6
#print axioms Swing.Arcs.Wheel.noPeak14_27_7
#print axioms Swing.Arcs.Wheel.noPeak15_27_5
#print axioms Swing.Arcs.empty15_27_4
#print axioms Swing.Arcs.empty14_28_4
#print axioms Swing.Arcs.empty14_27_4
#print axioms Swing.Arcs.empty15_28_3
#print axioms Swing.Arcs.empty14_29_3
#print axioms Large.shareX_pos
#print axioms Large.shareY_pos
#print axioms Large.Parts.no_excess
#print axioms Large.Parts.cap_excess
#print axioms Swing.Arcs.x_limit
#print axioms Swing.Arcs.y_limit
#print axioms Middle.TightTurnScan.R15

#print axioms Large.Parts.shared_accept
#print axioms Units.shared_accept
#print axioms Units.shared_witness
#check Units.shared_extension
#print axioms Units.shared_extension

#print axioms Middle.TriangleScan.R20
#print axioms Middle.TightTurnScan.R16
#print axioms Units.CompletePrices.direct_supply
#check Units.Comparison.direct_score
#print axioms Units.Comparison.direct_score
#print axioms Middle.Direct.excludes
#print axioms Middle.Direct.interior
#print axioms Middle.Direct.accepted
#print axioms Middle.Direct.divide
#print axioms Middle.Direct.side64L
#print axioms Middle.Direct.side64R
#print axioms Middle.Direct.unit20_20
#print axioms Middle.Direct.unit21_21
#print axioms Middle.Direct.unit22_22
#print axioms Middle.Direct.unit22_23
#print axioms Middle.Direct.unit22_24
#print axioms Middle.Direct.unit22_25
#print axioms Middle.Direct.unit22_26
#print axioms Middle.Direct.unit22_27
#print axioms Middle.Direct.unit22_28
#print axioms Middle.Direct.unit22_29
#print axioms Middle.Direct.unit22_30
#print axioms Middle.Direct.unit23_23
#print axioms Middle.Direct.unit23_24
#print axioms Middle.Direct.cover61
#print axioms Middle.Direct.side61
#check Middle.Direct.final_two
#print axioms Middle.Direct.final_two
#print axioms Middle.Direct.chosen

#print axioms Middle.TriangleScan.R21
#print axioms Middle.TightTurnScan.R17
#print axioms Middle.Direct.one
#print axioms Middle.Direct.join
#print axioms Middle.Direct.of_segment
#print axioms Middle.SharedScan.cellsL
#print axioms Middle.SharedScan.L6
#print axioms Middle.SharedScan.L7
#print axioms Middle.SharedScan.L8
#print axioms Middle.SharedScan.L9
#print axioms Mixed.sound
#print axioms Mixed.Bank.checked
#print axioms Mixed.Bank.closed
#print axioms Mixed.Layout.legal
#print axioms Mixed.Layout.front
#print axioms Mixed.Layout.bound
#print axioms Mixed.code
#print axioms Mixed.letter
#print axioms Mixed.opening
#print axioms Mixed.Letter.feed
#print axioms Mixed.History.first
#print axioms Mixed.History.next
#print axioms Mixed.History.finish
#print axioms Mixed.History.extend
#print axioms Mixed.pay_list
#print axioms Mixed.Pair.Valid.marks
#print axioms Mixed.Pair.Valid.ends
#print axioms Mixed.Pair.price
#print axioms Mixed.Pair.Before.step
#print axioms Mixed.load_eq
#print axioms Mixed.pay
#check Mixed.guarantee
#print axioms Mixed.guarantee

#print axioms Middle.TightTurnScan.R18
#print axioms Middle.TightTurnScan.R19
#print axioms Middle.TightTurnScan.R20
#print axioms Middle.TightTurnScan.R21
#print axioms Middle.TightTurnScan.R22
#print axioms Middle.TightTurnScan.R23
#print axioms Middle.TightTurnScan.R24
#print axioms Middle.TightTurnScan.R25
#print axioms Middle.TightTurnScan.R26
#print axioms Middle.TightTurnScan.R27
#print axioms Middle.TightTurnScan.R28
#print axioms Middle.TightTurnScan.R29
#print axioms Middle.TightTurnScan.R35
#print axioms Middle.TightTurnScan.R64
#print axioms Middle.TightTurnScan.right
#print axioms Middle.TightTurnScan.case3
#print axioms Middle.seventy_list
#print axioms Middle.afterSeventy_count
#print axioms Middle.seventy_target
#print axioms Plans.WithTightTurns.seventy_earned
#print axioms Plans.WithTightTurns.seventy_finish
#print axioms seventy_budget
#print axioms seventy_plans
#print axioms Plans.WithTightTurns.seventy_competes
#print axioms seventy_words
#check seventy_budgets
#print axioms seventy_budgets
#check from_seventy
#print axioms from_seventy
#print axioms Middle.SharedScan.L10
#print axioms Mixed.gap_shift
#print axioms Mixed.valid_move
#print axioms Mixed.move_pair
#print axioms Mixed.alphabet_size
#print axioms Mixed.normalized
#print axioms Mixed.checkHit_ok
#print axioms Mixed.checkPair_ok
#print axioms Mixed.trans
#print axioms Mixed.fits_ok
#print axioms Mixed.best_le
#print axioms Mixed.table_size
#print axioms Mixed.table_ok
#print axioms Mixed.representative
#print axioms Mixed.pool_size
#print axioms Mixed.solve_some
#print axioms Mixed.solve_legal
#print axioms Mixed.solve_max
#check Mixed.witness
#print axioms Mixed.witness
#print axioms Units.mixed_witness
#print axioms mixed_exists
#print axioms Plans.WithMixed.final_paid

#print axioms Mixed.row_eq
#print axioms Mixed.sweep_eq
#print axioms Mixed.search_eq

#print axioms Middle.TriangleScan.R22
#print axioms Middle.SharedScan.L11
#print axioms Mixed.separate_types
#print axioms Mixed.token_count
#print axioms Mixed.first_site
#print axioms Mixed.second_site
#print axioms Mixed.token_hit
#print axioms Mixed.no_two
#print axioms Mixed.tight_tokens
#print axioms Mixed.cross
#print axioms Mixed.free_gap
#print axioms Mixed.Pair.Before.distinct
#print axioms Mixed.singles_le
#print axioms Mixed.Low.exclude
#print axioms Mixed.listing
#print axioms Mixed.Listing.at_rank
#print axioms Mixed.Line.offset
#print axioms Mixed.Line.at_cut
#print axioms Mixed.Line.cut_le
#print axioms Mixed.Line.cut_period
#print axioms Mixed.build_rows
#print axioms Mixed.tight_centers
#print axioms Mixed.Rows.x_lt
#print axioms Mixed.Rows.y_le
#print axioms Mixed.Rows.wheel
#print axioms Mixed.Rows.room
#print axioms Mixed.Strip.bill
#print axioms Mixed.Strip.prepend
#print axioms Mixed.Rows.prepend_left
#print axioms Mixed.Rows.prepend_right
#print axioms Mixed.Rows.strip
#check Mixed.Rows.no_routes
#print axioms Mixed.Rows.no_routes

#print axioms Middle.TriangleScan.R23
#print axioms Middle.TriangleScan.R24
#print axioms Middle.TriangleScan.R25
#print axioms Middle.TriangleScan.R26
#print axioms Middle.TriangleScan.R27
#print axioms Middle.TriangleScan.R28
#print axioms Middle.TriangleScan.R29
#print axioms Middle.TriangleScan.R30
#print axioms Middle.TriangleScan.R31
#print axioms Middle.TriangleScan.R32
#print axioms Middle.TriangleScan.R33
#print axioms Middle.TriangleScan.R34
#print axioms Middle.TriangleScan.R39
#print axioms Middle.TriangleScan.R64
#print axioms Middle.TriangleScan.right
#print axioms Middle.TriangleScan.case10
#print axioms Plans.WithTightTurns.earned
#print axioms Plans.WithTightTurns.tight_finish
#print axioms tight_plans
#print axioms Plans.WithTightTurns.tight_competes
#print axioms tight_words
#print axioms tight_budgets
#print axioms covered_now
#check verified_budgets
#print axioms verified_budgets
#check from_tight
#print axioms from_tight
#print axioms Middle.SharedScan.L12
#print axioms Mixed.token_before
#print axioms Mixed.clear_lap
#print axioms Mixed.Listing.window
#print axioms Mixed.Listing.last_before
#print axioms Mixed.Listing.coord
#print axioms Mixed.lifted_mod
#print axioms Mixed.listed
#print axioms Mixed.avoid
#print axioms Mixed.place
#print axioms Mixed.Placement.card
#print axioms Mixed.Placement.union
#print axioms Mixed.Rows.offset
#print axioms Mixed.Rows.two
#print axioms Mixed.prefer
#print axioms Mixed.two_bins
#check Mixed.pair_bound
#print axioms Mixed.pair_bound
#print axioms Mixed.Proof.read_at
#print axioms Mixed.Proof.seeds
#print axioms Mixed.Proof.space
#print axioms Mixed.Proof.one
#print axioms Mixed.Proof.left
#print axioms Mixed.Proof.right

#print axioms Middle.SharedScan.L13
#print axioms Middle.SharedScan.L14
#print axioms Middle.SharedScan.L15
#print axioms Middle.SharedScan.L16
#print axioms Middle.SharedScan.L17
#print axioms Middle.SharedScan.L19
#print axioms Middle.SharedScan.L22
#print axioms Middle.SharedScan.L64
#print axioms Middle.SharedScan.left
#print axioms Mixed.lock
#print axioms Mixed.Grid.ceiling
#print axioms Mixed.ceiling17_25_13_13
#print axioms Mixed.ceiling17_27_13_10
#print axioms Mixed.ceiling18_25_13_9
#print axioms Mixed.ceiling18_30_13_7
#check Mixed.first_two
#print axioms Mixed.first_two
#print axioms Large.Parts.mixed_accept
#print axioms Units.mixed_accept
#print axioms Units.mixed_extension
#print axioms Middle.Direct.alternative
#check Plans.WithMixed.at64
#print axioms Plans.WithMixed.at64
#print axioms Middle.MixedScan.cellsR
#print axioms Middle.MixedScan.R6
#print axioms Middle.MixedScan.R7

#print axioms Mixed.Rows.flat
#print axioms Mixed.Rows.single
#print axioms Mixed.Rows.double
#print axioms Mixed.stop20_27_14_8
#print axioms Mixed.gaps18_28_13_8
#print axioms Mixed.gaps16_28_12_6
#print axioms Mixed.lift_card
#print axioms Mixed.Listing.locate
#print axioms Mixed.Listing.span
#print axioms Mixed.Rows.one_group
#print axioms Mixed.Rows.two_groups
#print axioms Mixed.vacant
#print axioms Mixed.ordered
#print axioms Mixed.covered
#print axioms Mixed.covers
#print axioms Mixed.count_one
#print axioms Mixed.count_two
#print axioms Mixed.group_bound
#check Mixed.population
#print axioms Mixed.population
#check Units.opposite
#print axioms Units.opposite
#print axioms Middle.MixedScan.R8
#print axioms Middle.MixedScan.R9

#print axioms Middle.MixedScan.R10
#print axioms Mixed.covered_precise
#print axioms Mixed.rank_bound
#print axioms Mixed.represented
#check Mixed.choose_for
#print axioms Mixed.choose_for
#print axioms Mixed.selected_cap
#check Mixed.selected_pair
#print axioms Mixed.selected_pair
#print axioms Mixed.stop16_24_12_7
#print axioms Mixed.stop16_25_12_6
#print axioms Mixed.stop19_25_13_7
#print axioms Mixed.gaps15_25_11_6
#print axioms Mixed.gaps17_26_12_7
#print axioms Mixed.gaps15_26_11_5
#print axioms Mixed.gaps14_25_11_6
#print axioms Mixed.ceiling15_24_11_9
#print axioms Mixed.ceiling15_25_11_6
#print axioms Mixed.ceiling14_25_11_8
#print axioms Mixed.ceiling14_27_11_7
#print axioms Mixed.ceiling14_28_11_6
#print axioms Mixed.ceiling17_23_12_9
#print axioms Mixed.ceiling17_26_12_7
#print axioms Mixed.ceiling16_24_12_9
#print axioms Mixed.ceiling19_25_13_15

#print axioms Mixed.Firm.seed
#print axioms Mixed.JointGrid.pair
#print axioms Mixed.gaps14_27_11_5
#print axioms Mixed.FinalJoint.grid
#print axioms Mixed.FinalFirm.grid
#print axioms Mixed.FinalOne.first
#print axioms Mixed.at_equality
#print axioms Mixed.wide_lift
#print axioms Mixed.Rows.margin_clear
#print axioms Mixed.Rows.margin_count
#print axioms Mixed.block_at
#check Mixed.strict_pair
#print axioms Mixed.strict_pair
#print axioms Mixed.peak_mod
#print axioms Mixed.rotate_rank
#print axioms Mixed.Rows.joint_bound
#print axioms Mixed.if_large
#check Mixed.alternative
#print axioms Mixed.alternative
#print axioms Mixed.one_peak
#print axioms Mixed.solo_limit
#print axioms Mixed.combined_limit
#print axioms Mixed.center_tables
#print axioms Mixed.partner_tables
#print axioms Mixed.partner_solo
#print axioms Large.Parts.final_pair_accept
#print axioms Units.final_accept
#print axioms Units.final_extension
#print axioms Middle.last_two
#print axioms Plans.WithMixed.at61
#print axioms Plans.WithMixed.all_paid
#check Plans.WithMixed.complete_middle
#print axioms Plans.WithMixed.complete_middle
#print axioms Middle.FinalScan.cellsL
#print axioms Middle.FinalScan.L5
#print axioms Middle.FinalScan.L6
#print axioms Middle.FinalScan.L7
#print axioms Middle.FinalScan.L8
#check from_last
#print axioms from_last

#print axioms Middle.FinalScan.L9
#print axioms Middle.MixedScan.R11
#print axioms Circle.Orbit.least_score
#print axioms Circle.score_fixed
#print axioms Circle.transfer_at
#print axioms Circle.Orbit.Ticket.provesAt
#print axioms Circle.Orbit.ShortForest.checked
#print axioms Circle.Orbit.ShortRegion.join
#print axioms Circle.Orbit.ShortRegion.regular
#print axioms Circle.Orbit.ShortRegion.sufficient
#print axioms Circle.Short.extra_hit
#print axioms Circle.Short.hit
#print axioms Circle.Short.old
#print axioms Circle.Short.start
#print axioms Circle.Short.next
#check Circle.Short.cover
#print axioms Circle.Short.cover
#print axioms short_plans
#print axioms Plans.by_budget
#print axioms Plans.direct_rounded
#check Plans.direct_certified
#print axioms Plans.direct_certified

#print axioms Sweep.Ready.records
#print axioms Sweep.Records.atRow
#print axioms Sweep.Records.above
#print axioms Sweep.Records.align
#print axioms Sweep.Records.legal
#print axioms Sweep.Records.x
#print axioms Sweep.adjacent
#print axioms Sweep.Records.ready
#print axioms Sweep.records_read
#check Sweep.ready_iff
#print axioms Sweep.ready_iff
#print axioms Sweep.Records.touches_iff
#check Sweep.Records.exact_price
#print axioms Sweep.Records.exact_price

#print axioms Circle.Orbit.Short15W12.covered
#print axioms Circle.Short.extend
#print axioms Circle.Short.through34
#print axioms as_far_as
#check verified34
#print axioms verified34

#print axioms Middle.FinalScan.L10
#print axioms Middle.MixedScan.R12
#print axioms Sweep.radius
#print axioms Sweep.inside_box
#print axioms Sweep.box_shift
#print axioms Sweep.box_unit
#print axioms Sweep.box_legal
#print axioms Sweep.box_contacts
#print axioms Sweep.Thin.boxed
#print axioms Sweep.no_rise
#print axioms Sweep.ink_exact
#print axioms Sweep.ink_bound
#print axioms Sweep.same_ink
#print axioms Sweep.Thin.breaks
#print axioms Sweep.Code.decode_key
#print axioms Sweep.Code.key_lt
#print axioms Sweep.Code.pos
#print axioms Sweep.Code.digit_lt
#print axioms Sweep.Code.push_lt
#print axioms Sweep.Code.run_push
#print axioms Sweep.Code.initial
#print axioms Sweep.Code.represent
#check Sweep.Code.count_eval
#print axioms Sweep.Code.count_eval
#check Sweep.Code.complete
#print axioms Sweep.Code.complete
#print axioms Sweep.Code.Route.sound
#check Sweep.Code.Best.dominates
#print axioms Sweep.Code.Best.dominates

#print axioms Sweep.arg_lt
#print axioms Sweep.arg_le
#print axioms Sweep.Network.Valid.upper
#print axioms Sweep.Network.path_last
#print axioms Sweep.Network.realizes
#print axioms Sweep.Network.optimal
#print axioms Sweep.good_iff
#print axioms Sweep.linked_iff
#print axioms Sweep.Code.route_iff
#print axioms Sweep.Code.feasible
#print axioms Sweep.Code.search_best
#print axioms Sweep.Records.extract_eq
#print axioms Sweep.Code.result_legal
#check Sweep.Code.dominates
#print axioms Sweep.Code.dominates
#print axioms Sweep.Code.rounded
#check Sweep.Code.certified
#print axioms Sweep.Code.certified

#print axioms Sweep.Time.Check.bit
#print axioms Sweep.Time.Check.of_decide
#print axioms Sweep.Time.Check.out
#print axioms Sweep.Time.Check.change
#print axioms Sweep.Time.Check.neg
#print axioms Sweep.Time.Check.both
#print axioms Sweep.Time.Check.either
#print axioms Sweep.Time.Check.imp
#print axioms Sweep.Time.Check.same
#print axioms Sweep.Time.Check.eq
#print axioms Sweep.Time.Check.le
#print axioms Sweep.Time.Check.lt
#print axioms Sweep.Time.Check.choose
#print axioms Sweep.Time.base
#print axioms Sweep.Time.width
#print axioms Sweep.Time.extent
#print axioms Sweep.Time.decoder
#print axioms Sweep.Time.pickBit
#print axioms Sweep.Time.Instruction.choose
#print axioms Sweep.Time.program
#print axioms Sweep.Time.access
#print axioms Sweep.Time.row
#print axioms Sweep.Time.consecutive
#print axioms Sweep.Time.ReadRow.proper
#print axioms Sweep.Time.ReadRow.step
#print axioms Sweep.Time.ReadRow.start
#print axioms Sweep.Time.ReadRow.finish
#print axioms Sweep.Time.inputSize
#print axioms Sweep.Time.isH
#print axioms Sweep.Time.near
#print axioms Sweep.Time.item_sum
#check Sweep.Time.ReadRow.weight
#print axioms Sweep.Time.ReadRow.weight

#print axioms Circle.Orbit.Short17W13.covered
#print axioms Circle.Short.through37
#check verified37
#print axioms verified37
#print axioms Sweep.Time.arg_bound
#print axioms Sweep.Time.argmax
#print axioms Sweep.Time.Values.read
#print axioms Sweep.Time.Values.copy
#print axioms Sweep.Time.initial
#print axioms Sweep.Time.offer
#print axioms Sweep.Time.parent
#print axioms Sweep.Time.update
#print axioms Sweep.Time.winner
#print axioms Sweep.Time.gain_bound
#print axioms Sweep.Time.value_bound
#print axioms Sweep.Time.layer_bound
#check Sweep.Time.forward
#print axioms Sweep.Time.forward

#print axioms Sweep.Network.back_lt
#print axioms Sweep.Network.follows
#print axioms Sweep.Network.back_eq
#print axioms Sweep.Time.backtrack
#print axioms Sweep.Time.trace_row
#print axioms Sweep.Time.point_bound
#print axioms Sweep.Time.ordinate
#print axioms Sweep.Time.abscissa
#print axioms Sweep.Time.branch
#print axioms Sweep.Time.code_eq
#print axioms Sweep.Time.triple
#print axioms Sweep.Time.pieces
#print axioms Sweep.Time.output
#check Sweep.Time.poly
#print axioms Sweep.Time.poly
#check Sweep.Time.thin_optimizer
#print axioms Sweep.Time.thin_optimizer
#check Sweep.Time.of_thin
#print axioms Sweep.Time.of_thin

#print axioms Middle.FinalScan.L11
#print axioms Sweep.Cross.swap
#print axioms Sweep.Cross.step
#print axioms Sweep.Thin.grow
#print axioms Sweep.thin_of_columns
#print axioms Sweep.Thin.better
#print axioms Sweep.Thin.sweep
#print axioms Sweep.turn_cols
#print axioms Sweep.triple_cols
#print axioms Sweep.draw_thin
#print axioms Sweep.start_thin
#print axioms Sweep.fan_thin
#print axioms Sweep.tiny_thin
#print axioms Sweep.within
#check Sweep.fan_machine
#print axioms Sweep.fan_machine
#print axioms Sweep.Narrow.grow
#print axioms Sweep.Narrow.restrict
#print axioms Sweep.Narrow.mirror
#check Sweep.narrow_stack
#print axioms Sweep.narrow_stack

#print axioms Sweep.Bounded.stack
#print axioms Sweep.Bounded.closed
#print axioms Sweep.Bounded.toFold
#print axioms Sweep.rise_narrow
#print axioms Sweep.bend_narrow
#print axioms Sweep.link_narrow
#print axioms Sweep.hook_narrow
#print axioms Sweep.Bounded.pair_of
#print axioms Sweep.Bounded.changed
#print axioms Sweep.Bounded.rev
#print axioms Sweep.prepare_bounded
#print axioms Sweep.slideR_bounded
#print axioms Sweep.slideL_bounded
#print axioms Sweep.price_bounded
#print axioms Sweep.pack_bounded
#print axioms Sweep.tall_narrow
#print axioms Sweep.short_narrow
#print axioms Sweep.build_bounded
#print axioms Sweep.built_cast
#print axioms Sweep.expand_bounded
#print axioms Sweep.piece_bounded
#print axioms Sweep.schedule_cast
#print axioms Sweep.schedule_more
#print axioms Sweep.interpret_bounded
#check Sweep.draw_plan
#print axioms Sweep.draw_plan
#print axioms Sweep.line_thin
#print axioms Sweep.apply_thin
#print axioms Sweep.candidate_thin
#print axioms Sweep.interval_thin
#print axioms Sweep.best_thin
#print axioms Sweep.small_thin
#print axioms Sweep.short_comparison
#print axioms Sweep.short_machine
#check Sweep.machine37
#print axioms Sweep.machine37
#print axioms Middle.MixedScan.R13

#print axioms Sweep.Peak.narrow
#check Sweep.Climb.wrap
#print axioms Sweep.Climb.wrap
#print axioms Sweep.peak_close
#print axioms Sweep.Narrow.reverse
#print axioms Sweep.flip_open
#print axioms Sweep.single_open
#print axioms Sweep.vertical_open
#print axioms Sweep.sideways_open
#print axioms Sweep.circuit_bound
#print axioms Sweep.rising_rise
#print axioms Sweep.rising_link
#print axioms Sweep.rising_tall
#print axioms Sweep.rising_short
#print axioms Sweep.rising_straight
#print axioms Sweep.rising_bend
#print axioms Sweep.Rising.stack
#print axioms Sweep.Ascends.stack
#print axioms Sweep.Ascends.pair_of
#print axioms Sweep.ascends_slide
#print axioms Sweep.ascends_prepare
#print axioms Sweep.ascends_partners
#print axioms Sweep.climb_flat
#print axioms Sweep.climb_turn
#print axioms Sweep.Climb.flip
#print axioms Sweep.climb_pivot
#print axioms Sweep.climb_share
#print axioms Sweep.climb_lowRise
#print axioms Sweep.climb_highRise
#print axioms Sweep.climb_switch
#print axioms Sweep.climb_start
#print axioms Drawing.Opening.drawn_narrow
#check Drawing.Opening.seed_slim
#print axioms Drawing.Opening.seed_slim
#print axioms Drawing.Uphill.ends
#print axioms Drawing.Uphill.attach
#print axioms Drawing.Uphill.flip
#print axioms Drawing.Uphill.basic
#print axioms Drawing.Uphill.extend
#print axioms Drawing.Uphill.trim
#print axioms Drawing.Uphill.parity
#print axioms Drawing.share_pays_up
#print axioms Drawing.Supplies.flip
#print axioms Drawing.single_route_up
#print axioms Drawing.pair_route_up
#print axioms Drawing.Request.finish_up
#print axioms Drawing.rise_route_up
#print axioms Drawing.Request.vertical_even_up
#print axioms Drawing.Request.high_change_up
#print axioms Drawing.via_up
#print axioms Drawing.tall_route_up
#print axioms Drawing.link_route_up
#print axioms Drawing.Request.rise_up
#print axioms Drawing.slide_up
#print axioms Drawing.partners_up
#print axioms Drawing.Request.partners_up
#print axioms Drawing.Request.turn_allowed_up
#print axioms Drawing.Request.flat_even_up
#print axioms Drawing.Request.even_up
#print axioms Drawing.low_prefix_up
#print axioms Drawing.side_prefix_up
#print axioms Drawing.Request.low_change_up
#print axioms Drawing.Request.side_change_up
#print axioms Drawing.Request.square_up
#print axioms Drawing.Request.flat_odd_up
#print axioms Drawing.Request.odd_up
#print axioms Drawing.Request.unsigned_up
#print axioms Drawing.bonuses_up
#print axioms Drawing.ring_of_mem_up
#print axioms Drawing.ring_pair_up
#print axioms Drawing.marked_middle_up
#print axioms Drawing.marked_tall_up
#print axioms Drawing.marked_right_up
#print axioms Drawing.marked_left_up
#print axioms Drawing.signed_up
#print axioms Drawing.options_up
#print axioms Drawing.orient_up
#check Drawing.Pending.move_up
#print axioms Drawing.Pending.move_up
#print axioms Drawing.Transit.idle
#print axioms Drawing.Transit.step
#print axioms Drawing.Transit.trans
#print axioms Drawing.Transit.cover
#print axioms Drawing.Pending.follow_up
#print axioms Drawing.SummitFront.finish
#print axioms Drawing.SummitFront.follow
#print axioms Drawing.SummitFront.seed
#print axioms Drawing.SummitFront.run
#print axioms Drawing.Initial.front_up
#print axioms Drawing.Starts.run_up
#print axioms Drawing.Layout.front_up
#print axioms Drawing.Layout.paid_up
#check Drawing.Layout.bound_up
#print axioms Drawing.Layout.bound_up

#print axioms Directed.both_short_up
#print axioms Directed.short_long_up
#print axioms Directed.side_double_up
#print axioms Directed.short_pivot_up
#print axioms Directed.small_ok_up
#print axioms Directed.routes_ok_up
#print axioms Directed.option_ok_up
#print axioms Directed.oriented_up
#print axioms Directed.positive_step_up
#print axioms Directed.Pending.step_up
#print axioms Directed.Pending.follow_ok_up
#print axioms Directed.SummitFront.finish
#print axioms Directed.SummitFront.follow
#print axioms Directed.SummitFront.seed
#print axioms Directed.SummitFront.run
#print axioms Directed.start_front_up
#print axioms Directed.start_run_up
#print axioms Directed.Layout.front_up
#print axioms Directed.Layout.bound_up
#print axioms Prior.Layout.front_up
#print axioms Prior.Layout.bound_up
#print axioms Mixed.Layout.front_up
#print axioms Mixed.Layout.bound_up
#print axioms Sweep.Thin.backwards
#print axioms Slim.restore_paid
#print axioms Slim.select_paid
#print axioms Slim.select_score
#print axioms Directed.History.finish_up
#print axioms Mixed.History.finish_up
#print axioms Prior.History.finish_up
#print axioms Directed.pay_list_up
#print axioms Directed.pay_winner_up
#print axioms Mixed.pay_list_up
#print axioms Prior.History.pay_tail_up
#print axioms Prior.pay_nested_up
#print axioms Prior.pay_circle_up
#print axioms Prior.physical_circle_up
#print axioms Drawing.Placement.fold_up
#print axioms Drawing.common_fold_up
#print axioms insertion_exists_up
#print axioms Sites.simultaneous_up
#print axioms insertion_witness_up
#print axioms Sites.subset_witness_up
#print axioms Units.joint_witness_up
#print axioms Mixed.pay_up
#print axioms Mixed.guarantee_up
#print axioms Swing.pay_up
#print axioms Swing.together_up
#print axioms Swing.Four.mixed_up
#print axioms Swing.Four.single_up
#print axioms Swing.close_pay_up
#print axioms Swing.Near.ChainSize.paid_bound_up
#print axioms Swing.Near.witness_up
#print axioms Mixed.witness_up
#print axioms Units.peak_witness_up
#print axioms Units.prefer_left_up
#print axioms Units.prefer_right_up
#print axioms Units.priority_witness_up
#print axioms Swing.Four.pair_bound_up
#print axioms Swing.two_blocks_up
#print axioms Swing.Arcs.limited_witness_up
#print axioms Swing.Arcs.short_witness_up
#print axioms Units.reading_witness_up
#print axioms Prior.per_shift_up
#print axioms Prior.shift_witness_up
#print axioms Prior.best_fold_up
#print axioms Prior.single_winner_up
#print axioms Units.complete_prices_up
#print axioms Units.block_witness_up
#print axioms Units.Arc.Safe.trial_up
#print axioms Units.Arc.Gap.trial_up
#print axioms Units.retain_price_up
#print axioms Units.Arc.Safe.weight_limit_up
#print axioms Units.Arc.Gap.weight_trial_up
#print axioms Units.block_price_up
#print axioms Units.blocks_witness_up
#print axioms Units.weight_price_up
#print axioms Units.mass_witness_up
#print axioms Swing.price_up
#print axioms Swing.witness_up
#print axioms Swing.Window.Setup.end_cap_up
#print axioms Swing.Window.Setup.offerAt_up
#print axioms Swing.Window.Setup.offer_up
#print axioms Swing.Window.Setup.cap_up
#print axioms Swing.final_bound_up
#print axioms Swing.bin_cap_up
#print axioms Swing.Window.Setup.offerEven_up
#print axioms Swing.Window.Setup.cap34_up
#print axioms Swing.final_bound34_up
#print axioms Swing.bin_cap34_up
#print axioms Swing.free_price_up
#print axioms Swing.slot_demand_up
#print axioms Swing.slot_witness_up
#print axioms Swing.rank_demand_up
#print axioms Swing.rank_witness_up
#print axioms Swing.free_witness_up
#print axioms Swing.joined_fold_up
#print axioms Swing.pair_demand_up
#print axioms Swing.pair_witness_up
#print axioms Sites.SlimEarned.reduce
#print axioms Sites.SlimEarned.feed
#print axioms Sites.Ended.extra_up
#print axioms Sites.History.finishExtra_up
#print axioms Sites.Match.lastExtra_up
#print axioms Sites.Return.close_up
#print axioms Sites.no_first_up
#print axioms Sites.no_after_up
#print axioms Sites.Routing.opening_up
#print axioms Sites.Routing.after_up
#print axioms Sites.return_trace_up
#print axioms Sites.return_total_up
#print axioms Sites.Frame.improved_up
#print axioms Swing.Four.thin_up
#print axioms Swing.thin_blocks_up
#print axioms Swing.thin_fold_up
#print axioms Units.half_witness_up
#print axioms Units.Arc.Safe.six_limit_up
#print axioms Units.Arc.Gap.six_trial_up
#print axioms Units.Arc.Gap.six_shift_up
#print axioms Units.six_price_up
#print axioms Units.six_witness_up
#print axioms Units.Arc.Gap.site_trial_up
#print axioms Units.site_price_up
#print axioms Units.site_witness_up
#print axioms Sites.return_price_up
#print axioms Units.return_witness_up
#print axioms Swing.Window.Setup.cap26_up
#print axioms Swing.final_bound26_up
#print axioms Swing.bin_cap26_up
#print axioms Swing.small_rank_demand_up
#print axioms Swing.small_rank_witness_up
#print axioms Swing.triple_up
#print axioms Swing.triple_witness_up
#print axioms Swing.Window.Setup.cap22_up
#print axioms Swing.final_bound22_up
#print axioms Swing.bin_cap22_up
#print axioms Swing.short_rank_demand_up
#print axioms Swing.short_rank_witness_up
#print axioms Swing.Window.Setup.cap29_up
#print axioms Swing.final_bound29_up
#print axioms Swing.bin_cap29_up
#print axioms Swing.cap_demand_up
#print axioms Swing.cap_witness_up
#print axioms Units.Arc.Gap.shift_trial_up
#print axioms Units.shift_price_up
#print axioms Units.shift_witness_up
#print axioms Units.wide_arc_witness_up
#print axioms Units.dozen_witness_up
#print axioms Units.shared_witness_up
#print axioms Units.arc_witness_up
#print axioms Units.tight_witness_up
#print axioms Units.mixed_witness_up
#print axioms Sweep.best_slim
#print axioms Sweep.best_thin_all
#print axioms Sweep.best_paid
#print axioms Sweep.best_score
#print axioms Sweep.best_seeded
#print axioms Sweep.best_directed
#print axioms Sweep.best_prior
#print axioms Sweep.best_priority
#print axioms Sweep.best_combo
#print axioms Sweep.best_withPriority
#print axioms Sweep.best_withBoth
#print axioms Sweep.best_withBlocks
#print axioms Sweep.best_withMass
#print axioms Sweep.best_withSwing
#print axioms Sweep.best_withSlots
#print axioms Sweep.best_withSites
#print axioms Sweep.best_withDualCuts
#print axioms Sweep.best_withReturns
#print axioms Sweep.best_withLinks
#print axioms Sweep.best_withSingles
#print axioms Sweep.best_withArcs
#print axioms Sweep.best_withWideArcs
#print axioms Sweep.best_withDozens
#print axioms Sweep.best_withTightTurns
#check Sweep.best_withMixed
#print axioms Sweep.best_withMixed
#print axioms Sweep.comparison_thin
#print axioms Sweep.comparison_large
#print axioms Sweep.comparison_middle
#print axioms Sweep.compare
#print axioms Sweep.long_comparison
#print axioms Sweep.timed_ranges
#check Sweep.timed37
#print axioms Sweep.timed37
#print axioms Sweep.remaining_middle
#print axioms Sweep.timed_middle
#check Sweep.certified_of_comparisons
#print axioms Sweep.certified_of_comparisons
#check Sweep.certified_of_tables
#print axioms Sweep.certified_of_tables
#print axioms Circle.Orbit.Short18W14.part0
#print axioms Circle.Orbit.Short18W14.part199

#print axioms Middle.MixedScan.R14

#print axioms Middle.MixedScan.R15
#print axioms Middle.MixedScan.R16
#print axioms Middle.MixedScan.R17
#print axioms Middle.MixedScan.R19
#print axioms Middle.MixedScan.R22
#print axioms Middle.MixedScan.R64
#print axioms Middle.MixedScan.right
#check Sweep.sixtyFour
#print axioms Sweep.sixtyFour
#print axioms Sweep.above61
#print axioms Sweep.timed_above61
#check Sweep.timed37_62
#print axioms Sweep.timed37_62
#print axioms Middle.FinalScan.L12
#print axioms Circle.Orbit.Short18W14.part200
#print axioms Circle.Orbit.Short18W14.part399

#print axioms Lane.base_pos
#print axioms Lane.rad_pos
#print axioms Lane.small
#print axioms Lane.above
#print axioms Lane.low_succ
#print axioms Lane.le_all
#print axioms Lane.le
#print axioms Lane.ext
#print axioms Lane.low_add
#print axioms Lane.add
#print axioms Lane.low_sub
#print axioms Lane.sub
#print axioms Lane.low_mul
#print axioms Lane.mul
#print axioms Lane.shl
#print axioms Lane.bits
#print axioms Lane.shr_bit
#print axioms Lane.View.get
#print axioms Lane.View.raw
#print axioms Lane.View.zero
#print axioms Lane.View.map
#print axioms Lane.View.bound
#print axioms Lane.View.plus
#check Lane.View.minus
#print axioms Lane.View.minus
#print axioms Lane.View.times
#print axioms Lane.View.shift
#print axioms Lane.View.band
#print axioms Lane.View.bor
#print axioms Lane.View.bxor
#print axioms Lane.View.mask_shr
#print axioms Lane.ones_succ
#print axioms Lane.one_view
#print axioms Lane.broadcast_view
#print axioms Lane.pick_view
#print axioms Lane.first_le
#print axioms Lane.front_view
#print axioms Lane.pop_view
#print axioms Lane.factor
#print axioms Lane.first_exact
#print axioms Lane.first_pow
#print axioms Lane.first_ne
#print axioms Lane.tail_le
#check Lane.first_inc
#print axioms Lane.first_inc
#print axioms Lane.Flag.view
#print axioms Lane.Flag.true_view
#print axioms Lane.Flag.false_view
#print axioms Lane.Flag.bit
#print axioms Lane.Flag.all
#print axioms Lane.Flag.none
#print axioms Lane.Flag.neg
#print axioms Lane.Flag.band
#print axioms Lane.Flag.bor
#print axioms Lane.Flag.bxor
#print axioms Lane.high_bit
#print axioms Lane.high_flag
#print axioms Lane.nonzero_flag
#print axioms Lane.ge_flag
#check Lane.gt_flag
#print axioms Lane.gt_flag
#print axioms Middle.FinalScan.L13
#print axioms Circle.Orbit.Short18W14.part400
#print axioms Circle.Orbit.Short18W14.part599
#print axioms Circle.Orbit.Short18W14.part600
#print axioms Circle.Orbit.Short18W14.part799

#print axioms Middle.FinalScan.L14
#print axioms Middle.FinalScan.L15
#print axioms Middle.FinalScan.L16
#print axioms Middle.FinalScan.L17
#print axioms Middle.FinalScan.L19
#print axioms Middle.FinalScan.L22
#print axioms Middle.FinalScan.L64
#print axioms Middle.FinalScan.inside
#print axioms Middle.FinalScan.both
#print axioms Sweep.sixtyOne
#check Sweep.all_middle
#print axioms Sweep.all_middle
#print axioms Sweep.from61
#print axioms Sweep.timed_short
#check Sweep.timed37_61
#print axioms Sweep.timed37_61
#print axioms Sweep.from_witnesses
#check Sweep.from_short
#print axioms Sweep.from_short
#check Sweep.from_scores
#print axioms Sweep.from_scores
#print axioms Circle.Orbit.Short18W14.part800
#print axioms Circle.Orbit.Short18W14.part999

#print axioms Lane.room
#print axioms Lane.space
#print axioms Lane.bank
#print axioms Lane.Narrow.raw
#print axioms Lane.Narrow.bound
#print axioms Lane.Narrow.twice
#print axioms Lane.Narrow.double
#print axioms Lane.Narrow.front_ok
#print axioms Lane.Narrow.pop_ok
#print axioms Lane.Narrow.active
#print axioms Lane.Narrow.later
#print axioms Lane.Single.bonus_le
#print axioms Lane.hits_ok
#print axioms Lane.far_ok
#print axioms Lane.near_ok
#print axioms Lane.allows_ok
#print axioms Lane.free_ok
#print axioms Lane.bit_cost
#print axioms Lane.bonus_ok
#print axioms Lane.Single.gain_le
#print axioms Lane.Single.idle
#print axioms Lane.step_ok
#print axioms Lane.Single.walk_le
#print axioms Lane.Single.walk_zero
#print axioms Lane.cut_rows
#print axioms Lane.cut_length
#print axioms Lane.Rows.length
#print axioms Lane.walk_ok
#print axioms Lane.opening_ok
#print axioms Lane.score_ok
#print axioms Lane.Single.cut_length
#print axioms Lane.Single.score_le
#print axioms Lane.success_ok
#print axioms Lane.Single.ordered
#print axioms Lane.Single.begin_code
#print axioms Lane.Single.before
#print axioms Lane.Single.of_code
#print axioms Lane.Single.located
#print axioms Lane.Single.consecutive
#print axioms Lane.Single.bit_mask
#print axioms Lane.Single.bit_hit
#print axioms Lane.Single.near_hit
#print axioms Lane.Single.Masks.label
#print axioms Lane.Single.Masks.far_at
#print axioms Lane.Single.Masks.near_at
#print axioms Lane.Single.Masks.far_code
#print axioms Lane.Single.Masks.near_code
#print axioms Lane.Single.Masks.outside
#print axioms Lane.Single.truth
#print axioms Lane.Single.xor_ne
#print axioms Lane.Single.as_move
#print axioms Lane.Single.step_of_masks
#print axioms Lane.Single.cut_powers
#print axioms Lane.Single.active_step
#print axioms Lane.Single.recover
#check Lane.Single.certified
#print axioms Lane.Single.certified
#print axioms Lane.fit_fields
#print axioms Lane.fit_narrow
#print axioms Lane.read_result
#check Lane.path_of_result
#print axioms Lane.path_of_result
#check Lane.hit_of_result
#print axioms Lane.hit_of_result

#print axioms Lane.keep_ok
#print axioms Lane.mux_ok
#print axioms Lane.shifted
#print axioms Lane.low_next
#print axioms Lane.stages_ok
#print axioms Lane.roll_ok
#print axioms Lane.repeated
#print axioms Lane.marked_iff
#print axioms Lane.representation
#print axioms Lane.lengths
#print axioms Lane.repeat_ok
#print axioms Lane.coordinates
#print axioms Lane.result_le
#print axioms Lane.test_ok
#print axioms Lane.all_zero
#print axioms Lane.all_join
#print axioms Lane.partition
#print axioms Lane.fit_iff
#print axioms Lane.cases_three
#print axioms Lane.Covered.lift
#check Lane.Covered.sublist
#print axioms Lane.Covered.sublist
#print axioms Lane.invert
#print axioms Lane.Flag.iff_on
#print axioms Lane.fit64
#print axioms Lane.power_small
#print axioms Lane.below_iff
#print axioms Lane.pivot_ok
#print axioms Lane.nonzero_iff
#print axioms Lane.test_bit
#print axioms Lane.Paths.proves
#check Lane.Choices.proves
#print axioms Lane.Choices.proves
#print axioms Circle.Orbit.Short18W14.part1000
#print axioms Circle.Orbit.Short18W14.part1199

#print axioms Lane.first_bound
#print axioms Lane.first_read
#print axioms Lane.key_read
#print axioms Lane.key_word
#print axioms Lane.weight_valid
#print axioms Lane.word_drop
#print axioms Lane.member
#print axioms Lane.known
#print axioms Lane.counts
#print axioms Lane.Range.join
#check Lane.Range.enough
#print axioms Lane.Range.enough
#print axioms Lane.key_ext
#print axioms Lane.first_one
#print axioms Lane.cycle_bit
#print axioms Lane.cyc_bound
#print axioms Lane.suffix_bits
#print axioms Lane.high_bits
#print axioms Lane.low_bits
#print axioms Lane.top_bound
#check Lane.Range.rotate
#print axioms Lane.Range.rotate
#print axioms Lane.reserved
#print axioms Lane.Range.dead
#print axioms Lane.word_cat
#print axioms Lane.word_ones
#print axioms Lane.word_zeros
#print axioms Lane.word_run
#print axioms Lane.left_word
#print axioms Lane.right_word
#check Lane.Range.project
#print axioms Lane.Range.project
#print axioms Circle.Orbit.Short18W14.part1200
#print axioms Circle.Orbit.Short18W14.part1399

#print axioms Lane.head_digit
#print axioms Lane.next_digit
#print axioms Lane.before_digit
#print axioms Lane.last_digit
#check Lane.Range.chain_ok
#print axioms Lane.Range.chain_ok
#print axioms Lane.weight_step
#print axioms Lane.weight_bound
#print axioms Lane.weight_pad
#print axioms Lane.Bounded.six
#print axioms Lane.Bounded.one
#print axioms Lane.Bounded.const
#print axioms Lane.Bounded.plus
#print axioms Lane.Bounded.minus
#print axioms Lane.Bounded.narrow
#print axioms Lane.Bounded.nz
#print axioms Lane.Bounded.gt_iff
#print axioms Lane.Bounded.same_iff
#print axioms Lane.weights_ok
#print axioms Lane.everyBit.get
#print axioms Lane.Window.good
#print axioms Lane.Window.Good.suffixSize
#print axioms Lane.Window.Good.count
#print axioms Lane.Window.Good.rest
#print axioms Lane.mask_limit
#print axioms Lane.mask_width
#print axioms Lane.wrap_ok
#print axioms Lane.Window.Good.skip
#print axioms Lane.Bounded.five
#print axioms Lane.Bounded.move
#print axioms Lane.Bounded.run
#print axioms Lane.Pair.good
#print axioms Lane.Pair.Good.left_ok
#print axioms Lane.Pair.Good.right_ok
#print axioms Lane.Pair.Good.shape_ok
#print axioms Lane.Pair.Good.solve
#check Lane.Sheet.proves
#print axioms Lane.Sheet.proves
#print axioms Circle.Orbit.Short18W14.part1400
#print axioms Circle.Orbit.Short18W14.part1599

#print axioms Circle.Orbit.Short18W14.part1600
#print axioms Circle.Orbit.Short18W14.part1799

#print axioms Circle.Orbit.Batch20W15.prefix0
#print axioms Circle.Orbit.Batch20W15.prefix1
#check Circle.Orbit.Batch20W15.prefix2
#print axioms Circle.Orbit.Batch20W15.prefix2

#print axioms Circle.Orbit.Short18W14.part1800
#print axioms Circle.Orbit.Short18W14.part1999

#print axioms Circle.Orbit.Batch18W14.total0
#print axioms Circle.Orbit.Batch18W14.total1
#print axioms Circle.Orbit.Batch18W14.total2
#print axioms Circle.Orbit.Batch18W14.total3
#print axioms Circle.Orbit.Batch18W14.total4
#print axioms Circle.Orbit.Batch18W14.total5
#print axioms Circle.Orbit.Batch18W14.total6
#print axioms Circle.Orbit.Batch18W14.total7
#print axioms Circle.Orbit.Batch18W14.total8
#print axioms Circle.Orbit.Batch18W14.total9
#print axioms Circle.Orbit.Batch18W14.total10
#print axioms Circle.Orbit.Batch18W14.total11
#print axioms Circle.Orbit.Batch18W14.total12
#print axioms Circle.Orbit.Batch18W14.total13
#print axioms Circle.Orbit.Batch18W14.total14
#print axioms Circle.Orbit.Batch18W14.total15
#print axioms Circle.Orbit.Batch18W14.total16
#print axioms Circle.Orbit.Batch18W14.total17
#print axioms Circle.Orbit.Batch18W14.total18
#print axioms Circle.Orbit.Batch18W14.total19
#print axioms Circle.Orbit.Batch18W14.total20
#check Circle.Orbit.Batch18W14.covered
#print axioms Circle.Orbit.Batch18W14.covered

#print axioms Circle.Orbit.Batch20W15.total0
#check Circle.Orbit.Batch20W15.covered
#print axioms Circle.Orbit.Batch20W15.covered

#print axioms Lane.Range.overlap
#check Lane.Range.last
#print axioms Lane.Range.last
#print axioms Circle.Short.through40
#print axioms Circle.Short.through43
#check Sweep.timed43_61
#print axioms Sweep.timed43_61

#print axioms Circle.Orbit.Batch21W16.total0
#print axioms Circle.Orbit.Batch21W16.total1
#print axioms Circle.Orbit.Batch21W16.total2
#print axioms Circle.Orbit.Batch21W16.total3
#print axioms Circle.Orbit.Batch21W16.total4
#print axioms Circle.Orbit.Batch21W16.total5
#print axioms Circle.Orbit.Batch21W16.total6
#print axioms Circle.Orbit.Batch21W16.total7
#print axioms Circle.Orbit.Batch21W16.total8
#print axioms Circle.Orbit.Batch21W16.total9
#print axioms Circle.Orbit.Batch21W16.total10
#print axioms Circle.Orbit.Batch21W16.total11
#print axioms Circle.Orbit.Batch21W16.total12
#print axioms Circle.Orbit.Batch21W16.total13
#print axioms Circle.Orbit.Batch21W16.total14
#print axioms Circle.Orbit.Batch21W16.total15
#print axioms Circle.Orbit.Batch21W16.total16
#print axioms Circle.Orbit.Batch21W16.total17
#print axioms Circle.Orbit.Batch21W16.total18
#print axioms Circle.Orbit.Batch21W16.total19
#print axioms Circle.Orbit.Batch21W16.total20
#print axioms Circle.Orbit.Batch21W16.total21
#print axioms Circle.Orbit.Batch21W16.total22
#print axioms Circle.Orbit.Batch21W16.total23
#print axioms Circle.Orbit.Batch21W16.total24
#print axioms Circle.Orbit.Batch21W16.total25
#print axioms Circle.Orbit.Batch21W16.total26
#print axioms Circle.Orbit.Batch21W16.total27
#print axioms Circle.Orbit.Batch21W16.total28
#check Circle.Orbit.Batch21W16.covered
#print axioms Circle.Orbit.Batch21W16.covered

#print axioms Circle.Short.through46
#check Sweep.timed46_61
#print axioms Sweep.timed46_61

#print axioms Circle.Orbit.Batch23W17.total0
#print axioms Circle.Orbit.Batch23W17.total1
#print axioms Circle.Orbit.Batch23W17.total2
#print axioms Circle.Orbit.Batch23W17.total3
#print axioms Circle.Orbit.Batch23W17.total4
#print axioms Circle.Orbit.Batch23W17.total5
#print axioms Circle.Orbit.Batch23W17.total6
#print axioms Circle.Orbit.Batch23W17.total7
#print axioms Circle.Orbit.Batch23W17.total8
#print axioms Circle.Orbit.Batch23W17.total9
#print axioms Circle.Orbit.Batch23W17.total10
#print axioms Circle.Orbit.Batch23W17.total11
#print axioms Circle.Orbit.Batch23W17.total12
#check Circle.Orbit.Batch23W17.covered
#print axioms Circle.Orbit.Batch23W17.covered

#print axioms Circle.Short.through49
#check Sweep.timed49_61
#print axioms Sweep.timed49_61

#check Lane.shared
#print axioms Lane.shared
#print axioms Lane.forward_start
#print axioms Lane.backward_start
#print axioms Lane.next_forward
#print axioms Lane.sharedZeros
#print axioms Lane.sharedOnes
#print axioms Lane.Reach.next
#print axioms Lane.bare_iff
#check Lane.Reach.proves
#print axioms Lane.Reach.proves
#print axioms Lane.Range.reach
#print axioms Lane.stop_eq
#print axioms Lane.enter_iff
#print axioms Lane.residual
#print axioms Lane.next_mark
#print axioms Lane.triple_word
#print axioms Lane.triple_right
#print axioms Lane.triple_left
#check Lane.reach_triple
#print axioms Lane.reach_triple

#print axioms Lane.Reach.seed
#print axioms Lane.chain_cursor
#check Lane.align_ok
#print axioms Lane.align_ok
#print axioms Lane.Edge.good
#print axioms Lane.Edge.Good.src_ok
#print axioms Lane.Edge.Good.dst_ok
#print axioms Lane.Edge.Good.skip_ok
#print axioms Lane.Edge.Good.right_ok
#print axioms Lane.Edge.Good.shape_ok
#print axioms Lane.Runs.low
#print axioms Lane.Runs.proves
#print axioms Lane.Edge.Good.solve
#check Lane.Edge.proves
#print axioms Lane.Edge.proves

#print axioms Circle.Orbit.Batch24W18.total0
#print axioms Circle.Orbit.Batch24W18.total1
#print axioms Circle.Orbit.Batch24W18.total2
#print axioms Circle.Orbit.Batch24W18.total3
#print axioms Circle.Orbit.Batch24W18.total4
#print axioms Circle.Orbit.Batch24W18.total5
#print axioms Circle.Orbit.Batch24W18.total6
#check Circle.Orbit.Batch24W18.total7
#print axioms Circle.Orbit.Batch24W18.total7

#print axioms Circle.Orbit.Batch24W18.total8
#print axioms Circle.Orbit.Batch24W18.total9
#print axioms Circle.Orbit.Batch24W18.total10
#print axioms Circle.Orbit.Batch24W18.total11
#print axioms Circle.Orbit.Batch24W18.total12
#print axioms Circle.Orbit.Batch24W18.total13
#print axioms Circle.Orbit.Batch24W18.total14
#print axioms Circle.Orbit.Batch24W18.total15
#print axioms Circle.Orbit.Batch24W18.total16
#print axioms Circle.Orbit.Batch24W18.total17
#print axioms Circle.Orbit.Batch24W18.total18
#check Circle.Orbit.Batch24W18.total19
#print axioms Circle.Orbit.Batch24W18.total19

#print axioms Circle.Orbit.Batch24W18.total20
#print axioms Circle.Orbit.Batch24W18.total21
#print axioms Circle.Orbit.Batch24W18.total22
#print axioms Circle.Orbit.Batch24W18.total23
#print axioms Circle.Orbit.Batch24W18.total24
#print axioms Circle.Orbit.Batch24W18.total25
#print axioms Circle.Orbit.Batch24W18.total26
#print axioms Circle.Orbit.Batch24W18.total27
#print axioms Circle.Orbit.Batch24W18.total28
#print axioms Circle.Orbit.Batch24W18.total29
#print axioms Circle.Orbit.Batch24W18.total30
#print axioms Circle.Orbit.Batch24W18.total31
#print axioms Circle.Orbit.Batch24W18.total32
#print axioms Circle.Orbit.Batch24W18.total33
#print axioms Circle.Orbit.Batch24W18.total34
#print axioms Circle.Orbit.Batch24W18.total35
#print axioms Circle.Orbit.Batch24W18.total36
#print axioms Circle.Orbit.Batch24W18.total37
#print axioms Circle.Orbit.Batch24W18.total38
#print axioms Circle.Orbit.Batch24W18.total39
#print axioms Circle.Orbit.Batch24W18.total40
#print axioms Circle.Orbit.Batch24W18.total41
#print axioms Circle.Orbit.Batch24W18.total42
#print axioms Circle.Orbit.Batch24W18.total43
#print axioms Circle.Orbit.Batch24W18.total44
#print axioms Circle.Orbit.Batch24W18.total45
#print axioms Circle.Orbit.Batch24W18.total46
#print axioms Circle.Orbit.Batch24W18.total47
#print axioms Circle.Orbit.Batch24W18.total48
#print axioms Circle.Orbit.Batch24W18.total49
#print axioms Circle.Orbit.Batch24W18.total50
#print axioms Circle.Orbit.Batch24W18.total51
#print axioms Circle.Orbit.Batch24W18.total52
#print axioms Circle.Orbit.Batch24W18.total53
#print axioms Circle.Orbit.Batch24W18.total54
#print axioms Circle.Orbit.Batch24W18.total55
#print axioms Circle.Orbit.Batch24W18.total56
#print axioms Circle.Orbit.Batch24W18.total57
#print axioms Circle.Orbit.Batch24W18.total58
#print axioms Circle.Orbit.Batch24W18.total59
#print axioms Circle.Orbit.Batch24W18.total60
#print axioms Circle.Orbit.Batch24W18.total61
#print axioms Circle.Orbit.Batch24W18.total62
#print axioms Circle.Orbit.Batch24W18.total63
#print axioms Circle.Orbit.Batch24W18.total64
#print axioms Circle.Orbit.Batch24W18.total65
#print axioms Circle.Orbit.Batch24W18.total66
#print axioms Circle.Orbit.Batch24W18.total67
#print axioms Circle.Orbit.Batch24W18.total68
#print axioms Circle.Orbit.Batch24W18.total69
#print axioms Circle.Orbit.Batch24W18.total70
#print axioms Circle.Orbit.Batch24W18.total71
#print axioms Circle.Orbit.Batch24W18.total72
#print axioms Circle.Orbit.Batch24W18.total73
#print axioms Circle.Orbit.Batch24W18.total74
#print axioms Circle.Orbit.Batch24W18.total75
#print axioms Circle.Orbit.Batch24W18.total76
#print axioms Circle.Orbit.Batch24W18.total77
#print axioms Circle.Orbit.Batch24W18.total78
#print axioms Circle.Orbit.Batch24W18.total79
#print axioms Circle.Orbit.Batch24W18.total80
#print axioms Circle.Orbit.Batch24W18.total81
#print axioms Circle.Orbit.Batch24W18.total82
#print axioms Circle.Orbit.Batch24W18.total83
#print axioms Circle.Orbit.Batch24W18.total84
#print axioms Circle.Orbit.Batch24W18.total85
#print axioms Circle.Orbit.Batch24W18.total86
#print axioms Circle.Orbit.Batch24W18.total87
#print axioms Circle.Orbit.Batch24W18.total88
#print axioms Circle.Orbit.Batch24W18.total89
#print axioms Circle.Orbit.Batch24W18.total90
#print axioms Circle.Orbit.Batch24W18.total91
#print axioms Circle.Orbit.Batch24W18.total92
#print axioms Circle.Orbit.Batch24W18.total93
#print axioms Circle.Orbit.Batch24W18.total94
#print axioms Circle.Orbit.Batch24W18.total95
#print axioms Circle.Orbit.Batch24W18.total96
#print axioms Circle.Orbit.Batch24W18.total97
#print axioms Circle.Orbit.Batch24W18.total98
#print axioms Circle.Orbit.Batch24W18.total99
#print axioms Circle.Orbit.Batch24W18.total100
#print axioms Circle.Orbit.Batch24W18.total101
#print axioms Circle.Orbit.Batch24W18.total102
#print axioms Circle.Orbit.Batch24W18.total103
#print axioms Circle.Orbit.Batch24W18.total104
#print axioms Circle.Orbit.Batch24W18.total105
#print axioms Circle.Orbit.Batch24W18.total106
#print axioms Circle.Orbit.Batch24W18.total107
#print axioms Circle.Orbit.Batch24W18.total108
#print axioms Circle.Orbit.Batch24W18.total109
#print axioms Circle.Orbit.Batch24W18.total110
#print axioms Circle.Orbit.Batch24W18.total111
#print axioms Circle.Orbit.Batch24W18.total112
#print axioms Circle.Orbit.Batch24W18.total113
#print axioms Circle.Orbit.Batch24W18.total114
#print axioms Circle.Orbit.Batch24W18.total115
#print axioms Circle.Orbit.Batch24W18.total116
#print axioms Circle.Orbit.Batch24W18.total117
#print axioms Circle.Orbit.Batch24W18.total118
#print axioms Circle.Orbit.Batch24W18.total119
#print axioms Circle.Orbit.Batch24W18.total120
#print axioms Circle.Orbit.Batch24W18.total121
#check Circle.Orbit.Batch24W18.covered
#print axioms Circle.Orbit.Batch24W18.covered

#print axioms Circle.Short.through52
#check Sweep.timed52_61
#print axioms Sweep.timed52_61

#print axioms Circle.Orbit.Batch26W19.total0
#print axioms Circle.Orbit.Batch26W19.total1
#print axioms Circle.Orbit.Batch26W19.total2
#print axioms Circle.Orbit.Batch26W19.total3
#print axioms Circle.Orbit.Batch26W19.total4
#print axioms Circle.Orbit.Batch26W19.total5
#print axioms Circle.Orbit.Batch26W19.total6
#check Circle.Orbit.Batch26W19.total7
#print axioms Circle.Orbit.Batch26W19.total7

#print axioms Circle.Orbit.Batch26W19.total8
#print axioms Circle.Orbit.Batch26W19.total9
#print axioms Circle.Orbit.Batch26W19.total10
#print axioms Circle.Orbit.Batch26W19.total11
#print axioms Circle.Orbit.Batch26W19.total12
#print axioms Circle.Orbit.Batch26W19.total13
#print axioms Circle.Orbit.Batch26W19.total14
#print axioms Circle.Orbit.Batch26W19.total15
#check Circle.Orbit.Batch26W19.total16
#print axioms Circle.Orbit.Batch26W19.total16

#print axioms Circle.Orbit.Batch26W19.total17
#print axioms Circle.Orbit.Batch26W19.total18
#print axioms Circle.Orbit.Batch26W19.total19
#print axioms Circle.Orbit.Batch26W19.total20
#print axioms Circle.Orbit.Batch26W19.total21
#print axioms Circle.Orbit.Batch26W19.total22
#print axioms Circle.Orbit.Batch26W19.total23
#print axioms Circle.Orbit.Batch26W19.total24
#print axioms Circle.Orbit.Batch26W19.total25
#print axioms Circle.Orbit.Batch26W19.total26
#print axioms Circle.Orbit.Batch26W19.total27
#check Circle.Orbit.Batch26W19.total28
#print axioms Circle.Orbit.Batch26W19.total28

#print axioms Circle.Orbit.Batch26W19.total29
#print axioms Circle.Orbit.Batch26W19.total30
#print axioms Circle.Orbit.Batch26W19.total31
#print axioms Circle.Orbit.Batch26W19.total32
#print axioms Circle.Orbit.Batch26W19.total33
#print axioms Circle.Orbit.Batch26W19.total34
#print axioms Circle.Orbit.Batch26W19.total35
#print axioms Circle.Orbit.Batch26W19.total36
#print axioms Circle.Orbit.Batch26W19.total37
#print axioms Circle.Orbit.Batch26W19.total38
#print axioms Circle.Orbit.Batch26W19.total39
#print axioms Circle.Orbit.Batch26W19.total40
#print axioms Circle.Orbit.Batch26W19.total41
#check Circle.Orbit.Batch26W19.covered
#print axioms Circle.Orbit.Batch26W19.covered

#print axioms Circle.Short.through55
#check Sweep.timed55_61
#print axioms Sweep.timed55_61

#print axioms Bits.back
#print axioms Bits.all_words
#print axioms Bits.read_binary
#print axioms Bits.greatest
#check Bits.of_certified
#print axioms Bits.of_certified

#print axioms Circle.Orbit.Batch27W20.total0
#print axioms Circle.Orbit.Batch27W20.total1
#print axioms Circle.Orbit.Batch27W20.total2
#print axioms Circle.Orbit.Batch27W20.total3
#print axioms Circle.Orbit.Batch27W20.total4
#print axioms Circle.Orbit.Batch27W20.total5
#print axioms Circle.Orbit.Batch27W20.total6
#print axioms Circle.Orbit.Batch27W20.total7
#print axioms Circle.Orbit.Batch27W20.total8
#check Circle.Orbit.Batch27W20.total9
#print axioms Circle.Orbit.Batch27W20.total9

#print axioms Circle.Orbit.Batch27W20.total10
#print axioms Circle.Orbit.Batch27W20.total11
#print axioms Circle.Orbit.Batch27W20.total12
#print axioms Circle.Orbit.Batch27W20.total13
#print axioms Circle.Orbit.Batch27W20.total14
#print axioms Circle.Orbit.Batch27W20.total15
#print axioms Circle.Orbit.Batch27W20.total16
#print axioms Circle.Orbit.Batch27W20.total17
#print axioms Circle.Orbit.Batch27W20.total18
#check Circle.Orbit.Batch27W20.total19
#print axioms Circle.Orbit.Batch27W20.total19

#print axioms Circle.Partial.Refine.paid
#check Lane.Range.refined
#print axioms Lane.Range.refined

#print axioms Circle.Orbit.Batch28W21.total0
#print axioms Circle.Orbit.Batch28W21.total1
#print axioms Circle.Orbit.Batch28W21.total2
#check Circle.Orbit.Batch28W21.total3
#print axioms Circle.Orbit.Batch28W21.total3

#print axioms Public.step_code
#print axioms Public.parsed_code
#print axioms Public.decoded
#check Public.read_walk
#print axioms Public.read_walk

#print axioms Public.count
#print axioms Public.names
#check Public.statement
#print axioms Public.statement

#print Public.code
#print Public.differences
#print Public.instructions
#print Public.adjacent
#print Public.walk
#print Public.score
#print Public.result
#print Public.Theorem

#print axioms Circle.Orbit.Batch27W20.total20
#print axioms Circle.Orbit.Batch27W20.total21
#print axioms Circle.Orbit.Batch27W20.total22
#print axioms Circle.Orbit.Batch27W20.total23
#print axioms Circle.Orbit.Batch27W20.total24
#print axioms Circle.Orbit.Batch27W20.total25
#print axioms Circle.Orbit.Batch27W20.total26
#print axioms Circle.Orbit.Batch27W20.total27
#print axioms Circle.Orbit.Batch27W20.total28
#check Circle.Orbit.Batch27W20.total29
#print axioms Circle.Orbit.Batch27W20.total29

#print axioms Circle.Orbit.Batch28W21.total4
#print axioms Circle.Orbit.Batch28W21.total5
#print axioms Circle.Orbit.Batch28W21.total6
#check Circle.Orbit.Batch28W21.total7
#print axioms Circle.Orbit.Batch28W21.total7

#print axioms Circle.Orbit.Batch27W20.total30
#print axioms Circle.Orbit.Batch27W20.total31
#print axioms Circle.Orbit.Batch27W20.total32
#print axioms Circle.Orbit.Batch27W20.total33
#print axioms Circle.Orbit.Batch27W20.total34
#print axioms Circle.Orbit.Batch27W20.total35
#print axioms Circle.Orbit.Batch27W20.total36
#print axioms Circle.Orbit.Batch27W20.total37
#print axioms Circle.Orbit.Batch27W20.total38
#check Circle.Orbit.Batch27W20.total39
#print axioms Circle.Orbit.Batch27W20.total39

#print axioms Circle.Orbit.Batch28W21.total8
#print axioms Circle.Orbit.Batch28W21.total9
#print axioms Circle.Orbit.Batch28W21.total10
#check Circle.Orbit.Batch28W21.total11
#print axioms Circle.Orbit.Batch28W21.total11

#print axioms Circle.Orbit.Batch27W20.total40
#print axioms Circle.Orbit.Batch27W20.total41
#print axioms Circle.Orbit.Batch27W20.total42
#print axioms Circle.Orbit.Batch27W20.total43
#print axioms Circle.Orbit.Batch27W20.total44
#print axioms Circle.Orbit.Batch27W20.total45
#print axioms Circle.Orbit.Batch27W20.total46
#print axioms Circle.Orbit.Batch27W20.total47
#print axioms Circle.Orbit.Batch27W20.total48
#check Circle.Orbit.Batch27W20.total49
#print axioms Circle.Orbit.Batch27W20.total49
#print axioms Circle.Orbit.Batch28W21.total12
#print axioms Circle.Orbit.Batch28W21.total13
#print axioms Circle.Orbit.Batch28W21.total14
#print axioms Circle.Orbit.Batch28W21.total15
#print axioms Circle.Orbit.Batch28W21.total16
#print axioms Circle.Orbit.Batch28W21.total17
#print axioms Circle.Orbit.Batch28W21.total18
#print axioms Circle.Orbit.Batch28W21.total19
#print axioms Circle.Orbit.Batch28W21.total20
#print axioms Circle.Orbit.Batch28W21.total21
#print axioms Circle.Orbit.Batch28W21.total22
#check Circle.Orbit.Batch28W21.total23
#print axioms Circle.Orbit.Batch28W21.total23

#print axioms LastRanges.twenty
#print axioms LastRanges.joined
#print axioms LastRanges.twentyOne
#check LastRanges.assemble
#print axioms LastRanges.assemble
#check LastRanges.statement
#print axioms LastRanges.statement

#print axioms Public.decode_steps
#print axioms Public.read_steps
#print axioms Public.reconstruct
#print axioms Public.unique
#check Public.actual
#print axioms Public.actual
#check Public.decoded_guarantee
#print axioms Public.decoded_guarantee

#print axioms Circle.Orbit.Batch27W20.total50
#print axioms Circle.Orbit.Batch27W20.total51
#print axioms Circle.Orbit.Batch27W20.total52
#print axioms Circle.Orbit.Batch27W20.total53
#print axioms Circle.Orbit.Batch27W20.total54
#print axioms Circle.Orbit.Batch27W20.total55
#print axioms Circle.Orbit.Batch27W20.total56
#print axioms Circle.Orbit.Batch27W20.total57
#print axioms Circle.Orbit.Batch27W20.total58
#check Circle.Orbit.Batch27W20.total59
#print axioms Circle.Orbit.Batch27W20.total59
#print axioms Circle.Orbit.Batch28W21.total24
#print axioms Circle.Orbit.Batch28W21.total25
#print axioms Circle.Orbit.Batch28W21.total26
#check Circle.Orbit.Batch28W21.total27
#print axioms Circle.Orbit.Batch28W21.total27
#print axioms Circle.Orbit.Batch28W21B.total0
#print axioms Circle.Orbit.Batch28W21B.total1
#print axioms Circle.Orbit.Batch28W21B.total2
#check Circle.Orbit.Batch28W21B.total3
#print axioms Circle.Orbit.Batch28W21B.total3
#print axioms Circle.Orbit.Batch28W21C.total0
#print axioms Circle.Orbit.Batch28W21C.total1
#print axioms Circle.Orbit.Batch28W21C.total2
#check Circle.Orbit.Batch28W21C.total3
#print axioms Circle.Orbit.Batch28W21C.total3

#print axioms Circle.Orbit.Batch27W20.total60
#print axioms Circle.Orbit.Batch27W20.total61
#print axioms Circle.Orbit.Batch27W20.total62
#print axioms Circle.Orbit.Batch27W20.total63
#print axioms Circle.Orbit.Batch27W20.total64
#print axioms Circle.Orbit.Batch27W20.total65
#print axioms Circle.Orbit.Batch27W20.total66
#print axioms Circle.Orbit.Batch27W20.total67
#print axioms Circle.Orbit.Batch27W20.total68
#check Circle.Orbit.Batch27W20.total69
#print axioms Circle.Orbit.Batch27W20.total69
#print axioms Circle.Orbit.Batch28W21.total28
#print axioms Circle.Orbit.Batch28W21.total29
#print axioms Circle.Orbit.Batch28W21.total30
#print axioms Circle.Orbit.Batch28W21.total31
#print axioms Circle.Orbit.Batch28W21.total32
#print axioms Circle.Orbit.Batch28W21.total33
#print axioms Circle.Orbit.Batch28W21.total34
#check Circle.Orbit.Batch28W21.total35
#print axioms Circle.Orbit.Batch28W21.total35
#print axioms Circle.Orbit.Batch28W21B.total4
#print axioms Circle.Orbit.Batch28W21B.total5
#print axioms Circle.Orbit.Batch28W21B.total6
#print axioms Circle.Orbit.Batch28W21B.total7
#print axioms Circle.Orbit.Batch28W21B.total8
#print axioms Circle.Orbit.Batch28W21B.total9
#print axioms Circle.Orbit.Batch28W21B.total10
#check Circle.Orbit.Batch28W21B.total11
#print axioms Circle.Orbit.Batch28W21B.total11
#print axioms Circle.Orbit.Batch28W21C.total4
#print axioms Circle.Orbit.Batch28W21C.total5
#print axioms Circle.Orbit.Batch28W21C.total6
#print axioms Circle.Orbit.Batch28W21C.total7
#print axioms Circle.Orbit.Batch28W21C.total8
#print axioms Circle.Orbit.Batch28W21C.total9
#print axioms Circle.Orbit.Batch28W21C.total10
#check Circle.Orbit.Batch28W21C.total11
#print axioms Circle.Orbit.Batch28W21C.total11

#print axioms Circle.Orbit.Batch27W20.total70
#print axioms Circle.Orbit.Batch27W20.total71
#print axioms Circle.Orbit.Batch27W20.total72
#print axioms Circle.Orbit.Batch27W20.total73
#print axioms Circle.Orbit.Batch27W20.total74
#print axioms Circle.Orbit.Batch27W20.total75
#print axioms Circle.Orbit.Batch27W20.total76
#print axioms Circle.Orbit.Batch27W20.total77
#print axioms Circle.Orbit.Batch27W20.total78
#print axioms Circle.Orbit.Batch27W20.total79
#print axioms Circle.Orbit.Batch27W20.total80
#print axioms Circle.Orbit.Batch27W20.total81
#print axioms Circle.Orbit.Batch27W20.total82
#print axioms Circle.Orbit.Batch27W20.total83
#print axioms Circle.Orbit.Batch27W20.total84
#print axioms Circle.Orbit.Batch27W20.total85
#print axioms Circle.Orbit.Batch27W20.total86
#print axioms Circle.Orbit.Batch27W20.total87
#print axioms Circle.Orbit.Batch27W20.total88
#check Circle.Orbit.Batch27W20.total89
#print axioms Circle.Orbit.Batch27W20.total89
#print axioms Circle.Orbit.Batch28W21.total36
#print axioms Circle.Orbit.Batch28W21.total37
#print axioms Circle.Orbit.Batch28W21.total38
#print axioms Circle.Orbit.Batch28W21.total39
#print axioms Circle.Orbit.Batch28W21.total40
#print axioms Circle.Orbit.Batch28W21.total41
#print axioms Circle.Orbit.Batch28W21.total42
#print axioms Circle.Orbit.Batch28W21.total43
#print axioms Circle.Orbit.Batch28W21.total44
#print axioms Circle.Orbit.Batch28W21.total45
#print axioms Circle.Orbit.Batch28W21.total46
#check Circle.Orbit.Batch28W21.total47
#print axioms Circle.Orbit.Batch28W21.total47
#print axioms Circle.Orbit.Batch28W21B.total12
#print axioms Circle.Orbit.Batch28W21B.total13
#print axioms Circle.Orbit.Batch28W21B.total14
#print axioms Circle.Orbit.Batch28W21B.total15
#print axioms Circle.Orbit.Batch28W21B.total16
#print axioms Circle.Orbit.Batch28W21B.total17
#print axioms Circle.Orbit.Batch28W21B.total18
#print axioms Circle.Orbit.Batch28W21B.total19
#print axioms Circle.Orbit.Batch28W21B.total20
#print axioms Circle.Orbit.Batch28W21B.total21
#print axioms Circle.Orbit.Batch28W21B.total22
#check Circle.Orbit.Batch28W21B.total23
#print axioms Circle.Orbit.Batch28W21B.total23
#print axioms Circle.Orbit.Batch28W21C.total12
#print axioms Circle.Orbit.Batch28W21C.total13
#print axioms Circle.Orbit.Batch28W21C.total14
#print axioms Circle.Orbit.Batch28W21C.total15
#print axioms Circle.Orbit.Batch28W21C.total16
#print axioms Circle.Orbit.Batch28W21C.total17
#print axioms Circle.Orbit.Batch28W21C.total18
#print axioms Circle.Orbit.Batch28W21C.total19
#print axioms Circle.Orbit.Batch28W21C.total20
#print axioms Circle.Orbit.Batch28W21C.total21
#print axioms Circle.Orbit.Batch28W21C.total22
#check Circle.Orbit.Batch28W21C.total23
#print axioms Circle.Orbit.Batch28W21C.total23

#print axioms Circle.Orbit.Batch27W20.total90
#print axioms Circle.Orbit.Batch27W20.total91
#print axioms Circle.Orbit.Batch27W20.total92
#print axioms Circle.Orbit.Batch27W20.total93
#print axioms Circle.Orbit.Batch27W20.total94
#print axioms Circle.Orbit.Batch27W20.total95
#print axioms Circle.Orbit.Batch27W20.total96
#print axioms Circle.Orbit.Batch27W20.total97
#print axioms Circle.Orbit.Batch27W20.total98
#print axioms Circle.Orbit.Batch27W20.total99
#print axioms Circle.Orbit.Batch27W20.total100
#print axioms Circle.Orbit.Batch27W20.total101
#print axioms Circle.Orbit.Batch27W20.total102
#print axioms Circle.Orbit.Batch27W20.total103
#print axioms Circle.Orbit.Batch27W20.total104
#print axioms Circle.Orbit.Batch27W20.total105
#print axioms Circle.Orbit.Batch27W20.total106
#print axioms Circle.Orbit.Batch27W20.total107
#print axioms Circle.Orbit.Batch27W20.total108
#check Circle.Orbit.Batch27W20.total109
#print axioms Circle.Orbit.Batch27W20.total109
#print axioms Circle.Orbit.Batch28W21.total48
#print axioms Circle.Orbit.Batch28W21.total49
#print axioms Circle.Orbit.Batch28W21.total50
#print axioms Circle.Orbit.Batch28W21.total51
#print axioms Circle.Orbit.Batch28W21.total52
#print axioms Circle.Orbit.Batch28W21.total53
#print axioms Circle.Orbit.Batch28W21.total54
#print axioms Circle.Orbit.Batch28W21.total55
#print axioms Circle.Orbit.Batch28W21.total56
#print axioms Circle.Orbit.Batch28W21.total57
#print axioms Circle.Orbit.Batch28W21.total58
#print axioms Circle.Orbit.Batch28W21.total59
#print axioms Circle.Orbit.Batch28W21.total60
#print axioms Circle.Orbit.Batch28W21.total61
#print axioms Circle.Orbit.Batch28W21.total62
#check Circle.Orbit.Batch28W21.total63
#print axioms Circle.Orbit.Batch28W21.total63
#print axioms Circle.Orbit.Batch28W21B.total24
#print axioms Circle.Orbit.Batch28W21B.total25
#print axioms Circle.Orbit.Batch28W21B.total26
#print axioms Circle.Orbit.Batch28W21B.total27
#print axioms Circle.Orbit.Batch28W21B.total28
#print axioms Circle.Orbit.Batch28W21B.total29
#print axioms Circle.Orbit.Batch28W21B.total30
#print axioms Circle.Orbit.Batch28W21B.total31
#print axioms Circle.Orbit.Batch28W21B.total32
#print axioms Circle.Orbit.Batch28W21B.total33
#print axioms Circle.Orbit.Batch28W21B.total34
#print axioms Circle.Orbit.Batch28W21B.total35
#print axioms Circle.Orbit.Batch28W21B.total36
#print axioms Circle.Orbit.Batch28W21B.total37
#print axioms Circle.Orbit.Batch28W21B.total38
#check Circle.Orbit.Batch28W21B.total39
#print axioms Circle.Orbit.Batch28W21B.total39
#print axioms Circle.Orbit.Batch28W21C.total24
#print axioms Circle.Orbit.Batch28W21C.total25
#print axioms Circle.Orbit.Batch28W21C.total26
#print axioms Circle.Orbit.Batch28W21C.total27
#print axioms Circle.Orbit.Batch28W21C.total28
#print axioms Circle.Orbit.Batch28W21C.total29
#print axioms Circle.Orbit.Batch28W21C.total30
#print axioms Circle.Orbit.Batch28W21C.total31
#print axioms Circle.Orbit.Batch28W21C.total32
#print axioms Circle.Orbit.Batch28W21C.total33
#print axioms Circle.Orbit.Batch28W21C.total34
#print axioms Circle.Orbit.Batch28W21C.total35
#print axioms Circle.Orbit.Batch28W21C.total36
#print axioms Circle.Orbit.Batch28W21C.total37
#print axioms Circle.Orbit.Batch28W21C.total38
#check Circle.Orbit.Batch28W21C.total39
#print axioms Circle.Orbit.Batch28W21C.total39

#print axioms Circle.Orbit.Batch27W20.total110
#print axioms Circle.Orbit.Batch27W20.total111
#print axioms Circle.Orbit.Batch27W20.total112
#print axioms Circle.Orbit.Batch27W20.total113
#print axioms Circle.Orbit.Batch27W20.total114
#print axioms Circle.Orbit.Batch27W20.total115
#print axioms Circle.Orbit.Batch27W20.total116
#print axioms Circle.Orbit.Batch27W20.total117
#print axioms Circle.Orbit.Batch27W20.total118
#print axioms Circle.Orbit.Batch27W20.total119
#print axioms Circle.Orbit.Batch27W20.total120
#print axioms Circle.Orbit.Batch27W20.total121
#print axioms Circle.Orbit.Batch27W20.total122
#print axioms Circle.Orbit.Batch27W20.total123
#print axioms Circle.Orbit.Batch27W20.total124
#print axioms Circle.Orbit.Batch27W20.total125
#print axioms Circle.Orbit.Batch27W20.total126
#print axioms Circle.Orbit.Batch27W20.total127
#print axioms Circle.Orbit.Batch27W20.total128
#print axioms Circle.Orbit.Batch27W20.total129
#print axioms Circle.Orbit.Batch27W20.total130
#print axioms Circle.Orbit.Batch27W20.total131
#print axioms Circle.Orbit.Batch27W20.total132
#print axioms Circle.Orbit.Batch27W20.total133
#print axioms Circle.Orbit.Batch27W20.total134
#print axioms Circle.Orbit.Batch27W20.total135
#print axioms Circle.Orbit.Batch27W20.total136
#print axioms Circle.Orbit.Batch27W20.total137
#print axioms Circle.Orbit.Batch27W20.total138
#check Circle.Orbit.Batch27W20.total139
#print axioms Circle.Orbit.Batch27W20.total139
#print axioms Circle.Orbit.Batch28W21.total64
#print axioms Circle.Orbit.Batch28W21.total65
#print axioms Circle.Orbit.Batch28W21.total66
#print axioms Circle.Orbit.Batch28W21.total67
#print axioms Circle.Orbit.Batch28W21.total68
#print axioms Circle.Orbit.Batch28W21.total69
#print axioms Circle.Orbit.Batch28W21.total70
#print axioms Circle.Orbit.Batch28W21.total71
#print axioms Circle.Orbit.Batch28W21.total72
#print axioms Circle.Orbit.Batch28W21.total73
#print axioms Circle.Orbit.Batch28W21.total74
#check Circle.Orbit.Batch28W21.total75
#print axioms Circle.Orbit.Batch28W21.total75
#print axioms Circle.Orbit.Batch28W21B.total40
#print axioms Circle.Orbit.Batch28W21B.total41
#print axioms Circle.Orbit.Batch28W21B.total42
#print axioms Circle.Orbit.Batch28W21B.total43
#print axioms Circle.Orbit.Batch28W21B.total44
#print axioms Circle.Orbit.Batch28W21B.total45
#print axioms Circle.Orbit.Batch28W21B.total46
#print axioms Circle.Orbit.Batch28W21B.total47
#print axioms Circle.Orbit.Batch28W21B.total48
#print axioms Circle.Orbit.Batch28W21B.total49
#print axioms Circle.Orbit.Batch28W21B.total50
#print axioms Circle.Orbit.Batch28W21B.total51
#print axioms Circle.Orbit.Batch28W21B.total52
#print axioms Circle.Orbit.Batch28W21B.total53
#print axioms Circle.Orbit.Batch28W21B.total54
#check Circle.Orbit.Batch28W21B.total55
#print axioms Circle.Orbit.Batch28W21B.total55
#print axioms Circle.Orbit.Batch28W21C.total40
#print axioms Circle.Orbit.Batch28W21C.total41
#print axioms Circle.Orbit.Batch28W21C.total42
#print axioms Circle.Orbit.Batch28W21C.total43
#print axioms Circle.Orbit.Batch28W21C.total44
#print axioms Circle.Orbit.Batch28W21C.total45
#print axioms Circle.Orbit.Batch28W21C.total46
#print axioms Circle.Orbit.Batch28W21C.total47
#print axioms Circle.Orbit.Batch28W21C.total48
#print axioms Circle.Orbit.Batch28W21C.total49
#print axioms Circle.Orbit.Batch28W21C.total50
#print axioms Circle.Orbit.Batch28W21C.total51
#print axioms Circle.Orbit.Batch28W21C.total52
#print axioms Circle.Orbit.Batch28W21C.total53
#print axioms Circle.Orbit.Batch28W21C.total54
#check Circle.Orbit.Batch28W21C.total55
#print axioms Circle.Orbit.Batch28W21C.total55

#print axioms Circle.Orbit.Batch27W20.total140
#print axioms Circle.Orbit.Batch27W20.total141
#print axioms Circle.Orbit.Batch27W20.total142
#print axioms Circle.Orbit.Batch27W20.total143
#print axioms Circle.Orbit.Batch27W20.total144
#print axioms Circle.Orbit.Batch27W20.total145
#print axioms Circle.Orbit.Batch27W20.total146
#print axioms Circle.Orbit.Batch27W20.total147
#print axioms Circle.Orbit.Batch27W20.total148
#check Circle.Orbit.Batch27W20.total149
#print axioms Circle.Orbit.Batch27W20.total149
#print axioms Circle.Orbit.Batch28W21.total76
#print axioms Circle.Orbit.Batch28W21.total77
#print axioms Circle.Orbit.Batch28W21.total78
#print axioms Circle.Orbit.Batch28W21.total79
#print axioms Circle.Orbit.Batch28W21.total80
#print axioms Circle.Orbit.Batch28W21.total81
#print axioms Circle.Orbit.Batch28W21.total82
#check Circle.Orbit.Batch28W21.total83
#print axioms Circle.Orbit.Batch28W21.total83
#print axioms Circle.Orbit.Batch28W21B.total56
#print axioms Circle.Orbit.Batch28W21B.total57
#print axioms Circle.Orbit.Batch28W21B.total58
#check Circle.Orbit.Batch28W21B.total59
#print axioms Circle.Orbit.Batch28W21B.total59
#print axioms Circle.Orbit.Batch28W21C.total56
#print axioms Circle.Orbit.Batch28W21C.total57
#print axioms Circle.Orbit.Batch28W21C.total58
#check Circle.Orbit.Batch28W21C.total59
#print axioms Circle.Orbit.Batch28W21C.total59

#print axioms Circle.Orbit.Batch27W20.total150
#print axioms Circle.Orbit.Batch27W20.total151
#print axioms Circle.Orbit.Batch27W20.total152
#print axioms Circle.Orbit.Batch27W20.total153
#print axioms Circle.Orbit.Batch27W20.total154
#print axioms Circle.Orbit.Batch27W20.total155
#print axioms Circle.Orbit.Batch27W20.total156
#print axioms Circle.Orbit.Batch27W20.total157
#print axioms Circle.Orbit.Batch27W20.total158
#print axioms Circle.Orbit.Batch27W20.total159
#print axioms Circle.Orbit.Batch27W20.total160
#print axioms Circle.Orbit.Batch27W20.total161
#print axioms Circle.Orbit.Batch27W20.total162
#print axioms Circle.Orbit.Batch27W20.total163
#print axioms Circle.Orbit.Batch27W20.total164
#print axioms Circle.Orbit.Batch27W20.total165
#print axioms Circle.Orbit.Batch27W20.total166
#print axioms Circle.Orbit.Batch27W20.total167
#print axioms Circle.Orbit.Batch27W20.total168
#check Circle.Orbit.Batch27W20.total169
#print axioms Circle.Orbit.Batch27W20.total169
#print axioms Circle.Orbit.Batch28W21.total84
#print axioms Circle.Orbit.Batch28W21.total85
#print axioms Circle.Orbit.Batch28W21.total86
#print axioms Circle.Orbit.Batch28W21.total87
#print axioms Circle.Orbit.Batch28W21.total88
#print axioms Circle.Orbit.Batch28W21.total89
#print axioms Circle.Orbit.Batch28W21.total90
#print axioms Circle.Orbit.Batch28W21.total91
#print axioms Circle.Orbit.Batch28W21.total92
#print axioms Circle.Orbit.Batch28W21.total93
#print axioms Circle.Orbit.Batch28W21.total94
#print axioms Circle.Orbit.Batch28W21.total95
#print axioms Circle.Orbit.Batch28W21.total96
#print axioms Circle.Orbit.Batch28W21.total97
#print axioms Circle.Orbit.Batch28W21.total98
#check Circle.Orbit.Batch28W21.total99
#print axioms Circle.Orbit.Batch28W21.total99
#print axioms Circle.Orbit.Batch28W21B.total60
#print axioms Circle.Orbit.Batch28W21B.total61
#print axioms Circle.Orbit.Batch28W21B.total62
#print axioms Circle.Orbit.Batch28W21B.total63
#print axioms Circle.Orbit.Batch28W21B.total64
#print axioms Circle.Orbit.Batch28W21B.total65
#print axioms Circle.Orbit.Batch28W21B.total66
#print axioms Circle.Orbit.Batch28W21B.total67
#print axioms Circle.Orbit.Batch28W21B.total68
#print axioms Circle.Orbit.Batch28W21B.total69
#print axioms Circle.Orbit.Batch28W21B.total70
#print axioms Circle.Orbit.Batch28W21B.total71
#print axioms Circle.Orbit.Batch28W21B.total72
#print axioms Circle.Orbit.Batch28W21B.total73
#print axioms Circle.Orbit.Batch28W21B.total74
#check Circle.Orbit.Batch28W21B.total75
#print axioms Circle.Orbit.Batch28W21B.total75
#print axioms Circle.Orbit.Batch28W21C.total60
#print axioms Circle.Orbit.Batch28W21C.total61
#print axioms Circle.Orbit.Batch28W21C.total62
#print axioms Circle.Orbit.Batch28W21C.total63
#print axioms Circle.Orbit.Batch28W21C.total64
#print axioms Circle.Orbit.Batch28W21C.total65
#print axioms Circle.Orbit.Batch28W21C.total66
#print axioms Circle.Orbit.Batch28W21C.total67
#print axioms Circle.Orbit.Batch28W21C.total68
#print axioms Circle.Orbit.Batch28W21C.total69
#print axioms Circle.Orbit.Batch28W21C.total70
#print axioms Circle.Orbit.Batch28W21C.total71
#print axioms Circle.Orbit.Batch28W21C.total72
#print axioms Circle.Orbit.Batch28W21C.total73
#print axioms Circle.Orbit.Batch28W21C.total74
#check Circle.Orbit.Batch28W21C.total75
#print axioms Circle.Orbit.Batch28W21C.total75

#print axioms Circle.Orbit.Batch27W20.total170
#print axioms Circle.Orbit.Batch27W20.total171
#print axioms Circle.Orbit.Batch27W20.total172
#print axioms Circle.Orbit.Batch27W20.total173
#print axioms Circle.Orbit.Batch27W20.total174
#print axioms Circle.Orbit.Batch27W20.total175
#print axioms Circle.Orbit.Batch27W20.total176
#print axioms Circle.Orbit.Batch27W20.total177
#print axioms Circle.Orbit.Batch27W20.total178
#print axioms Circle.Orbit.Batch27W20.total179
#print axioms Circle.Orbit.Batch27W20.total180
#print axioms Circle.Orbit.Batch27W20.total181
#print axioms Circle.Orbit.Batch27W20.total182
#print axioms Circle.Orbit.Batch27W20.total183
#print axioms Circle.Orbit.Batch27W20.total184
#print axioms Circle.Orbit.Batch27W20.total185
#print axioms Circle.Orbit.Batch27W20.total186
#print axioms Circle.Orbit.Batch27W20.total187
#print axioms Circle.Orbit.Batch27W20.total188
#print axioms Circle.Orbit.Batch27W20.total189
#print axioms Circle.Orbit.Batch27W20.total190
#print axioms Circle.Orbit.Batch27W20.total191
#print axioms Circle.Orbit.Batch27W20.total192
#print axioms Circle.Orbit.Batch27W20.total193
#print axioms Circle.Orbit.Batch27W20.total194
#print axioms Circle.Orbit.Batch27W20.total195
#print axioms Circle.Orbit.Batch27W20.total196
#print axioms Circle.Orbit.Batch27W20.total197
#print axioms Circle.Orbit.Batch27W20.total198
#check Circle.Orbit.Batch27W20.total199
#print axioms Circle.Orbit.Batch27W20.total199
#print axioms Circle.Orbit.Batch28W21.total100
#print axioms Circle.Orbit.Batch28W21.total101
#print axioms Circle.Orbit.Batch28W21.total102
#print axioms Circle.Orbit.Batch28W21.total103
#print axioms Circle.Orbit.Batch28W21.total104
#print axioms Circle.Orbit.Batch28W21.total105
#print axioms Circle.Orbit.Batch28W21.total106
#print axioms Circle.Orbit.Batch28W21.total107
#print axioms Circle.Orbit.Batch28W21.total108
#print axioms Circle.Orbit.Batch28W21.total109
#print axioms Circle.Orbit.Batch28W21.total110
#print axioms Circle.Orbit.Batch28W21.total111
#print axioms Circle.Orbit.Batch28W21.total112
#print axioms Circle.Orbit.Batch28W21.total113
#print axioms Circle.Orbit.Batch28W21.total114
#check Circle.Orbit.Batch28W21.total115
#print axioms Circle.Orbit.Batch28W21.total115
#print axioms Circle.Orbit.Batch28W21B.total76
#print axioms Circle.Orbit.Batch28W21B.total77
#print axioms Circle.Orbit.Batch28W21B.total78
#print axioms Circle.Orbit.Batch28W21B.total79
#print axioms Circle.Orbit.Batch28W21B.total80
#print axioms Circle.Orbit.Batch28W21B.total81
#print axioms Circle.Orbit.Batch28W21B.total82
#print axioms Circle.Orbit.Batch28W21B.total83
#print axioms Circle.Orbit.Batch28W21B.total84
#print axioms Circle.Orbit.Batch28W21B.total85
#print axioms Circle.Orbit.Batch28W21B.total86
#print axioms Circle.Orbit.Batch28W21B.total87
#print axioms Circle.Orbit.Batch28W21B.total88
#print axioms Circle.Orbit.Batch28W21B.total89
#print axioms Circle.Orbit.Batch28W21B.total90
#check Circle.Orbit.Batch28W21B.total91
#print axioms Circle.Orbit.Batch28W21B.total91
#print axioms Circle.Orbit.Batch28W21C.total76
#print axioms Circle.Orbit.Batch28W21C.total77
#print axioms Circle.Orbit.Batch28W21C.total78
#print axioms Circle.Orbit.Batch28W21C.total79
#print axioms Circle.Orbit.Batch28W21C.total80
#print axioms Circle.Orbit.Batch28W21C.total81
#print axioms Circle.Orbit.Batch28W21C.total82
#print axioms Circle.Orbit.Batch28W21C.total83
#print axioms Circle.Orbit.Batch28W21C.total84
#print axioms Circle.Orbit.Batch28W21C.total85
#print axioms Circle.Orbit.Batch28W21C.total86
#print axioms Circle.Orbit.Batch28W21C.total87
#print axioms Circle.Orbit.Batch28W21C.total88
#print axioms Circle.Orbit.Batch28W21C.total89
#print axioms Circle.Orbit.Batch28W21C.total90
#check Circle.Orbit.Batch28W21C.total91
#print axioms Circle.Orbit.Batch28W21C.total91

#print axioms Circle.Orbit.Batch27W20.total200
#print axioms Circle.Orbit.Batch27W20.total201
#print axioms Circle.Orbit.Batch27W20.total202
#print axioms Circle.Orbit.Batch27W20.total203
#print axioms Circle.Orbit.Batch27W20.total204
#print axioms Circle.Orbit.Batch27W20.total205
#print axioms Circle.Orbit.Batch27W20.total206
#print axioms Circle.Orbit.Batch27W20.total207
#print axioms Circle.Orbit.Batch27W20.total208
#print axioms Circle.Orbit.Batch27W20.total209
#print axioms Circle.Orbit.Batch27W20.total210
#print axioms Circle.Orbit.Batch27W20.total211
#print axioms Circle.Orbit.Batch27W20.total212
#print axioms Circle.Orbit.Batch27W20.total213
#print axioms Circle.Orbit.Batch27W20.total214
#print axioms Circle.Orbit.Batch27W20.total215
#print axioms Circle.Orbit.Batch27W20.total216
#print axioms Circle.Orbit.Batch27W20.total217
#print axioms Circle.Orbit.Batch27W20.total218
#print axioms Circle.Orbit.Batch27W20.total219
#print axioms Circle.Orbit.Batch27W20.total220
#print axioms Circle.Orbit.Batch27W20.total221
#print axioms Circle.Orbit.Batch27W20.total222
#print axioms Circle.Orbit.Batch27W20.total223
#print axioms Circle.Orbit.Batch27W20.total224
#print axioms Circle.Orbit.Batch27W20.total225
#print axioms Circle.Orbit.Batch27W20.total226
#print axioms Circle.Orbit.Batch27W20.total227
#check Circle.Orbit.Batch27W20.covered
#print axioms Circle.Orbit.Batch27W20.covered

#print axioms Circle.Short.through57
#check Sweep.timed57_61
#print axioms Sweep.timed57_61
#check Sweep.from_three
#print axioms Sweep.from_three

#print axioms Circle.Orbit.Batch28W21.total116
#print axioms Circle.Orbit.Batch28W21.total117
#print axioms Circle.Orbit.Batch28W21.total118
#print axioms Circle.Orbit.Batch28W21.total119
#print axioms Circle.Orbit.Batch28W21.total120
#print axioms Circle.Orbit.Batch28W21.total121
#print axioms Circle.Orbit.Batch28W21.total122
#print axioms Circle.Orbit.Batch28W21.total123
#print axioms Circle.Orbit.Batch28W21.total124
#print axioms Circle.Orbit.Batch28W21.total125
#print axioms Circle.Orbit.Batch28W21.total126
#print axioms Circle.Orbit.Batch28W21.total127
#print axioms Circle.Orbit.Batch28W21.total128
#print axioms Circle.Orbit.Batch28W21.total129
#print axioms Circle.Orbit.Batch28W21.total130
#check Circle.Orbit.Batch28W21.total131
#print axioms Circle.Orbit.Batch28W21.total131
#print axioms Circle.Orbit.Batch28W21B.total92
#print axioms Circle.Orbit.Batch28W21B.total93
#print axioms Circle.Orbit.Batch28W21B.total94
#print axioms Circle.Orbit.Batch28W21B.total95
#print axioms Circle.Orbit.Batch28W21B.total96
#print axioms Circle.Orbit.Batch28W21B.total97
#print axioms Circle.Orbit.Batch28W21B.total98
#print axioms Circle.Orbit.Batch28W21B.total99
#print axioms Circle.Orbit.Batch28W21B.total100
#print axioms Circle.Orbit.Batch28W21B.total101
#print axioms Circle.Orbit.Batch28W21B.total102
#print axioms Circle.Orbit.Batch28W21B.total103
#print axioms Circle.Orbit.Batch28W21B.total104
#print axioms Circle.Orbit.Batch28W21B.total105
#print axioms Circle.Orbit.Batch28W21B.total106
#print axioms Circle.Orbit.Batch28W21B.total107
#print axioms Circle.Orbit.Batch28W21B.total108
#print axioms Circle.Orbit.Batch28W21B.total109
#print axioms Circle.Orbit.Batch28W21B.total110
#check Circle.Orbit.Batch28W21B.total111
#print axioms Circle.Orbit.Batch28W21B.total111
#print axioms Circle.Orbit.Batch28W21C.total92
#print axioms Circle.Orbit.Batch28W21C.total93
#print axioms Circle.Orbit.Batch28W21C.total94
#print axioms Circle.Orbit.Batch28W21C.total95
#print axioms Circle.Orbit.Batch28W21C.total96
#print axioms Circle.Orbit.Batch28W21C.total97
#print axioms Circle.Orbit.Batch28W21C.total98
#print axioms Circle.Orbit.Batch28W21C.total99
#print axioms Circle.Orbit.Batch28W21C.total100
#print axioms Circle.Orbit.Batch28W21C.total101
#print axioms Circle.Orbit.Batch28W21C.total102
#print axioms Circle.Orbit.Batch28W21C.total103
#print axioms Circle.Orbit.Batch28W21C.total104
#print axioms Circle.Orbit.Batch28W21C.total105
#print axioms Circle.Orbit.Batch28W21C.total106
#print axioms Circle.Orbit.Batch28W21C.total107
#print axioms Circle.Orbit.Batch28W21C.total108
#print axioms Circle.Orbit.Batch28W21C.total109
#print axioms Circle.Orbit.Batch28W21C.total110
#check Circle.Orbit.Batch28W21C.total111
#print axioms Circle.Orbit.Batch28W21C.total111

#print axioms Circle.Orbit.Batch28W21.total132
#print axioms Circle.Orbit.Batch28W21.total133
#print axioms Circle.Orbit.Batch28W21.total134
#print axioms Circle.Orbit.Batch28W21.total135
#print axioms Circle.Orbit.Batch28W21.total136
#print axioms Circle.Orbit.Batch28W21.total137
#print axioms Circle.Orbit.Batch28W21.total138
#print axioms Circle.Orbit.Batch28W21.total139
#print axioms Circle.Orbit.Batch28W21.total140
#print axioms Circle.Orbit.Batch28W21.total141
#print axioms Circle.Orbit.Batch28W21.total142
#print axioms Circle.Orbit.Batch28W21.total143
#print axioms Circle.Orbit.Batch28W21.total144
#print axioms Circle.Orbit.Batch28W21.total145
#print axioms Circle.Orbit.Batch28W21.total146
#print axioms Circle.Orbit.Batch28W21.total147
#print axioms Circle.Orbit.Batch28W21.total148
#print axioms Circle.Orbit.Batch28W21.total149
#print axioms Circle.Orbit.Batch28W21.total150
#check Circle.Orbit.Batch28W21.total151
#print axioms Circle.Orbit.Batch28W21.total151
#print axioms Circle.Orbit.Batch28W21B.total112
#print axioms Circle.Orbit.Batch28W21B.total113
#print axioms Circle.Orbit.Batch28W21B.total114
#print axioms Circle.Orbit.Batch28W21B.total115
#print axioms Circle.Orbit.Batch28W21B.total116
#print axioms Circle.Orbit.Batch28W21B.total117
#print axioms Circle.Orbit.Batch28W21B.total118
#print axioms Circle.Orbit.Batch28W21B.total119
#print axioms Circle.Orbit.Batch28W21B.total120
#print axioms Circle.Orbit.Batch28W21B.total121
#print axioms Circle.Orbit.Batch28W21B.total122
#print axioms Circle.Orbit.Batch28W21B.total123
#print axioms Circle.Orbit.Batch28W21B.total124
#print axioms Circle.Orbit.Batch28W21B.total125
#print axioms Circle.Orbit.Batch28W21B.total126
#print axioms Circle.Orbit.Batch28W21B.total127
#print axioms Circle.Orbit.Batch28W21B.total128
#print axioms Circle.Orbit.Batch28W21B.total129
#print axioms Circle.Orbit.Batch28W21B.total130
#check Circle.Orbit.Batch28W21B.total131
#print axioms Circle.Orbit.Batch28W21B.total131
#print axioms Circle.Orbit.Batch28W21C.total112
#print axioms Circle.Orbit.Batch28W21C.total113
#print axioms Circle.Orbit.Batch28W21C.total114
#print axioms Circle.Orbit.Batch28W21C.total115
#print axioms Circle.Orbit.Batch28W21C.total116
#print axioms Circle.Orbit.Batch28W21C.total117
#print axioms Circle.Orbit.Batch28W21C.total118
#print axioms Circle.Orbit.Batch28W21C.total119
#print axioms Circle.Orbit.Batch28W21C.total120
#print axioms Circle.Orbit.Batch28W21C.total121
#print axioms Circle.Orbit.Batch28W21C.total122
#print axioms Circle.Orbit.Batch28W21C.total123
#print axioms Circle.Orbit.Batch28W21C.total124
#print axioms Circle.Orbit.Batch28W21C.total125
#print axioms Circle.Orbit.Batch28W21C.total126
#print axioms Circle.Orbit.Batch28W21C.total127
#print axioms Circle.Orbit.Batch28W21C.total128
#print axioms Circle.Orbit.Batch28W21C.total129
#print axioms Circle.Orbit.Batch28W21C.total130
#check Circle.Orbit.Batch28W21C.total131
#print axioms Circle.Orbit.Batch28W21C.total131

#print axioms Circle.Orbit.Batch28W21.total152
#print axioms Circle.Orbit.Batch28W21.total153
#print axioms Circle.Orbit.Batch28W21.total154
#print axioms Circle.Orbit.Batch28W21.total155
#print axioms Circle.Orbit.Batch28W21.total156
#print axioms Circle.Orbit.Batch28W21.total157
#print axioms Circle.Orbit.Batch28W21.total158
#print axioms Circle.Orbit.Batch28W21.total159
#print axioms Circle.Orbit.Batch28W21.total160
#print axioms Circle.Orbit.Batch28W21.total161
#print axioms Circle.Orbit.Batch28W21.total162
#print axioms Circle.Orbit.Batch28W21.total163
#print axioms Circle.Orbit.Batch28W21.total164
#print axioms Circle.Orbit.Batch28W21.total165
#print axioms Circle.Orbit.Batch28W21.total166
#print axioms Circle.Orbit.Batch28W21.total167
#print axioms Circle.Orbit.Batch28W21.total168
#print axioms Circle.Orbit.Batch28W21.total169
#print axioms Circle.Orbit.Batch28W21.total170
#print axioms Circle.Orbit.Batch28W21.total171
#print axioms Circle.Orbit.Batch28W21.total172
#print axioms Circle.Orbit.Batch28W21.total173
#print axioms Circle.Orbit.Batch28W21.total174
#check Circle.Orbit.Batch28W21.total175
#print axioms Circle.Orbit.Batch28W21.total175
#print axioms Circle.Orbit.Batch28W21B.total132
#print axioms Circle.Orbit.Batch28W21B.total133
#print axioms Circle.Orbit.Batch28W21B.total134
#print axioms Circle.Orbit.Batch28W21B.total135
#print axioms Circle.Orbit.Batch28W21B.total136
#print axioms Circle.Orbit.Batch28W21B.total137
#print axioms Circle.Orbit.Batch28W21B.total138
#print axioms Circle.Orbit.Batch28W21B.total139
#print axioms Circle.Orbit.Batch28W21B.total140
#print axioms Circle.Orbit.Batch28W21B.total141
#print axioms Circle.Orbit.Batch28W21B.total142
#print axioms Circle.Orbit.Batch28W21B.total143
#print axioms Circle.Orbit.Batch28W21B.total144
#print axioms Circle.Orbit.Batch28W21B.total145
#print axioms Circle.Orbit.Batch28W21B.total146
#print axioms Circle.Orbit.Batch28W21B.total147
#print axioms Circle.Orbit.Batch28W21B.total148
#print axioms Circle.Orbit.Batch28W21B.total149
#print axioms Circle.Orbit.Batch28W21B.total150
#check Circle.Orbit.Batch28W21B.total151
#print axioms Circle.Orbit.Batch28W21B.total151
#print axioms Circle.Orbit.Batch28W21C.total132
#print axioms Circle.Orbit.Batch28W21C.total133
#print axioms Circle.Orbit.Batch28W21C.total134
#print axioms Circle.Orbit.Batch28W21C.total135
#print axioms Circle.Orbit.Batch28W21C.total136
#print axioms Circle.Orbit.Batch28W21C.total137
#print axioms Circle.Orbit.Batch28W21C.total138
#print axioms Circle.Orbit.Batch28W21C.total139
#print axioms Circle.Orbit.Batch28W21C.total140
#print axioms Circle.Orbit.Batch28W21C.total141
#print axioms Circle.Orbit.Batch28W21C.total142
#print axioms Circle.Orbit.Batch28W21C.total143
#print axioms Circle.Orbit.Batch28W21C.total144
#print axioms Circle.Orbit.Batch28W21C.total145
#print axioms Circle.Orbit.Batch28W21C.total146
#print axioms Circle.Orbit.Batch28W21C.total147
#print axioms Circle.Orbit.Batch28W21C.total148
#print axioms Circle.Orbit.Batch28W21C.total149
#print axioms Circle.Orbit.Batch28W21C.total150
#check Circle.Orbit.Batch28W21C.total151
#print axioms Circle.Orbit.Batch28W21C.total151

#print axioms Circle.Orbit.Batch28W21.total176
#print axioms Circle.Orbit.Batch28W21.total177
#print axioms Circle.Orbit.Batch28W21.total178
#print axioms Circle.Orbit.Batch28W21.total179
#print axioms Circle.Orbit.Batch28W21.total180
#print axioms Circle.Orbit.Batch28W21.total181
#print axioms Circle.Orbit.Batch28W21.total182
#print axioms Circle.Orbit.Batch28W21.total183
#print axioms Circle.Orbit.Batch28W21.total184
#print axioms Circle.Orbit.Batch28W21.total185
#print axioms Circle.Orbit.Batch28W21.total186
#print axioms Circle.Orbit.Batch28W21.total187
#print axioms Circle.Orbit.Batch28W21.total188
#print axioms Circle.Orbit.Batch28W21.total189
#print axioms Circle.Orbit.Batch28W21.total190
#print axioms Circle.Orbit.Batch28W21.total191
#print axioms Circle.Orbit.Batch28W21.total192
#print axioms Circle.Orbit.Batch28W21.total193
#print axioms Circle.Orbit.Batch28W21.total194
#check Circle.Orbit.Batch28W21.total195
#print axioms Circle.Orbit.Batch28W21.total195
#print axioms Circle.Orbit.Batch28W21B.total152
#print axioms Circle.Orbit.Batch28W21B.total153
#print axioms Circle.Orbit.Batch28W21B.total154
#print axioms Circle.Orbit.Batch28W21B.total155
#print axioms Circle.Orbit.Batch28W21B.total156
#print axioms Circle.Orbit.Batch28W21B.total157
#print axioms Circle.Orbit.Batch28W21B.total158
#print axioms Circle.Orbit.Batch28W21B.total159
#print axioms Circle.Orbit.Batch28W21B.total160
#print axioms Circle.Orbit.Batch28W21B.total161
#print axioms Circle.Orbit.Batch28W21B.total162
#print axioms Circle.Orbit.Batch28W21B.total163
#print axioms Circle.Orbit.Batch28W21B.total164
#print axioms Circle.Orbit.Batch28W21B.total165
#print axioms Circle.Orbit.Batch28W21B.total166
#print axioms Circle.Orbit.Batch28W21B.total167
#print axioms Circle.Orbit.Batch28W21B.total168
#print axioms Circle.Orbit.Batch28W21B.total169
#print axioms Circle.Orbit.Batch28W21B.total170
#check Circle.Orbit.Batch28W21B.total171
#print axioms Circle.Orbit.Batch28W21B.total171
#print axioms Circle.Orbit.Batch28W21C.total152
#print axioms Circle.Orbit.Batch28W21C.total153
#print axioms Circle.Orbit.Batch28W21C.total154
#print axioms Circle.Orbit.Batch28W21C.total155
#print axioms Circle.Orbit.Batch28W21C.total156
#print axioms Circle.Orbit.Batch28W21C.total157
#print axioms Circle.Orbit.Batch28W21C.total158
#print axioms Circle.Orbit.Batch28W21C.total159
#print axioms Circle.Orbit.Batch28W21C.total160
#print axioms Circle.Orbit.Batch28W21C.total161
#print axioms Circle.Orbit.Batch28W21C.total162
#print axioms Circle.Orbit.Batch28W21C.total163
#print axioms Circle.Orbit.Batch28W21C.total164
#print axioms Circle.Orbit.Batch28W21C.total165
#print axioms Circle.Orbit.Batch28W21C.total166
#print axioms Circle.Orbit.Batch28W21C.total167
#print axioms Circle.Orbit.Batch28W21C.total168
#print axioms Circle.Orbit.Batch28W21C.total169
#print axioms Circle.Orbit.Batch28W21C.total170
#print axioms Circle.Orbit.Batch28W21C.total171
#print axioms Circle.Orbit.Batch28W21C.total172
#print axioms Circle.Orbit.Batch28W21C.total173
#print axioms Circle.Orbit.Batch28W21C.total174
#check Circle.Orbit.Batch28W21C.total175
#print axioms Circle.Orbit.Batch28W21C.total175

#print axioms Circle.Orbit.Batch28W21.total196
#print axioms Circle.Orbit.Batch28W21.total197
#print axioms Circle.Orbit.Batch28W21.total198
#print axioms Circle.Orbit.Batch28W21.total199
#print axioms Circle.Orbit.Batch28W21.total200
#print axioms Circle.Orbit.Batch28W21.total201
#print axioms Circle.Orbit.Batch28W21.total202
#print axioms Circle.Orbit.Batch28W21.total203
#print axioms Circle.Orbit.Batch28W21.total204
#print axioms Circle.Orbit.Batch28W21.total205
#print axioms Circle.Orbit.Batch28W21.total206
#print axioms Circle.Orbit.Batch28W21.total207
#print axioms Circle.Orbit.Batch28W21.total208
#print axioms Circle.Orbit.Batch28W21.total209
#print axioms Circle.Orbit.Batch28W21.total210
#print axioms Circle.Orbit.Batch28W21.total211
#print axioms Circle.Orbit.Batch28W21.total212
#print axioms Circle.Orbit.Batch28W21.total213
#print axioms Circle.Orbit.Batch28W21.total214
#check Circle.Orbit.Batch28W21.total215
#print axioms Circle.Orbit.Batch28W21.total215
#print axioms Circle.Orbit.Batch28W21B.total172
#print axioms Circle.Orbit.Batch28W21B.total173
#print axioms Circle.Orbit.Batch28W21B.total174
#print axioms Circle.Orbit.Batch28W21B.total175
#print axioms Circle.Orbit.Batch28W21B.total176
#print axioms Circle.Orbit.Batch28W21B.total177
#print axioms Circle.Orbit.Batch28W21B.total178
#print axioms Circle.Orbit.Batch28W21B.total179
#print axioms Circle.Orbit.Batch28W21B.total180
#print axioms Circle.Orbit.Batch28W21B.total181
#print axioms Circle.Orbit.Batch28W21B.total182
#print axioms Circle.Orbit.Batch28W21B.total183
#print axioms Circle.Orbit.Batch28W21B.total184
#print axioms Circle.Orbit.Batch28W21B.total185
#print axioms Circle.Orbit.Batch28W21B.total186
#print axioms Circle.Orbit.Batch28W21B.total187
#print axioms Circle.Orbit.Batch28W21B.total188
#print axioms Circle.Orbit.Batch28W21B.total189
#print axioms Circle.Orbit.Batch28W21B.total190
#print axioms Circle.Orbit.Batch28W21B.total191
#print axioms Circle.Orbit.Batch28W21B.total192
#print axioms Circle.Orbit.Batch28W21B.total193
#print axioms Circle.Orbit.Batch28W21B.total194
#check Circle.Orbit.Batch28W21B.total195
#print axioms Circle.Orbit.Batch28W21B.total195
#print axioms Circle.Orbit.Batch28W21C.total176
#print axioms Circle.Orbit.Batch28W21C.total177
#print axioms Circle.Orbit.Batch28W21C.total178
#print axioms Circle.Orbit.Batch28W21C.total179
#print axioms Circle.Orbit.Batch28W21C.total180
#print axioms Circle.Orbit.Batch28W21C.total181
#print axioms Circle.Orbit.Batch28W21C.total182
#print axioms Circle.Orbit.Batch28W21C.total183
#print axioms Circle.Orbit.Batch28W21C.total184
#print axioms Circle.Orbit.Batch28W21C.total185
#print axioms Circle.Orbit.Batch28W21C.total186
#print axioms Circle.Orbit.Batch28W21C.total187
#print axioms Circle.Orbit.Batch28W21C.total188
#print axioms Circle.Orbit.Batch28W21C.total189
#print axioms Circle.Orbit.Batch28W21C.total190
#print axioms Circle.Orbit.Batch28W21C.total191
#print axioms Circle.Orbit.Batch28W21C.total192
#print axioms Circle.Orbit.Batch28W21C.total193
#print axioms Circle.Orbit.Batch28W21C.total194
#check Circle.Orbit.Batch28W21C.total195
#print axioms Circle.Orbit.Batch28W21C.total195

#print axioms Circle.Orbit.Batch28W21.total216
#print axioms Circle.Orbit.Batch28W21.total217
#print axioms Circle.Orbit.Batch28W21.total218
#print axioms Circle.Orbit.Batch28W21.total219
#print axioms Circle.Orbit.Batch28W21.total220
#print axioms Circle.Orbit.Batch28W21.total221
#print axioms Circle.Orbit.Batch28W21.total222
#print axioms Circle.Orbit.Batch28W21.total223
#print axioms Circle.Orbit.Batch28W21.total224
#print axioms Circle.Orbit.Batch28W21.total225
#print axioms Circle.Orbit.Batch28W21.total226
#print axioms Circle.Orbit.Batch28W21.total227
#print axioms Circle.Orbit.Batch28W21.total228
#print axioms Circle.Orbit.Batch28W21.total229
#print axioms Circle.Orbit.Batch28W21.total230
#print axioms Circle.Orbit.Batch28W21.total231
#print axioms Circle.Orbit.Batch28W21.total232
#print axioms Circle.Orbit.Batch28W21.total233
#print axioms Circle.Orbit.Batch28W21.total234
#print axioms Circle.Orbit.Batch28W21.total235
#print axioms Circle.Orbit.Batch28W21.total236
#print axioms Circle.Orbit.Batch28W21.total237
#print axioms Circle.Orbit.Batch28W21.total238
#check Circle.Orbit.Batch28W21.total239
#print axioms Circle.Orbit.Batch28W21.total239
#print axioms Circle.Orbit.Batch28W21B.total196
#print axioms Circle.Orbit.Batch28W21B.total197
#print axioms Circle.Orbit.Batch28W21B.total198
#print axioms Circle.Orbit.Batch28W21B.total199
#print axioms Circle.Orbit.Batch28W21B.total200
#print axioms Circle.Orbit.Batch28W21B.total201
#print axioms Circle.Orbit.Batch28W21B.total202
#print axioms Circle.Orbit.Batch28W21B.total203
#print axioms Circle.Orbit.Batch28W21B.total204
#print axioms Circle.Orbit.Batch28W21B.total205
#print axioms Circle.Orbit.Batch28W21B.total206
#print axioms Circle.Orbit.Batch28W21B.total207
#print axioms Circle.Orbit.Batch28W21B.total208
#print axioms Circle.Orbit.Batch28W21B.total209
#print axioms Circle.Orbit.Batch28W21B.total210
#print axioms Circle.Orbit.Batch28W21B.total211
#print axioms Circle.Orbit.Batch28W21B.total212
#print axioms Circle.Orbit.Batch28W21B.total213
#print axioms Circle.Orbit.Batch28W21B.total214
#check Circle.Orbit.Batch28W21B.total215
#print axioms Circle.Orbit.Batch28W21B.total215
#print axioms Circle.Orbit.Batch28W21C.total196
#print axioms Circle.Orbit.Batch28W21C.total197
#print axioms Circle.Orbit.Batch28W21C.total198
#print axioms Circle.Orbit.Batch28W21C.total199
#print axioms Circle.Orbit.Batch28W21C.total200
#print axioms Circle.Orbit.Batch28W21C.total201
#print axioms Circle.Orbit.Batch28W21C.total202
#print axioms Circle.Orbit.Batch28W21C.total203
#print axioms Circle.Orbit.Batch28W21C.total204
#print axioms Circle.Orbit.Batch28W21C.total205
#print axioms Circle.Orbit.Batch28W21C.total206
#print axioms Circle.Orbit.Batch28W21C.total207
#print axioms Circle.Orbit.Batch28W21C.total208
#print axioms Circle.Orbit.Batch28W21C.total209
#print axioms Circle.Orbit.Batch28W21C.total210
#print axioms Circle.Orbit.Batch28W21C.total211
#print axioms Circle.Orbit.Batch28W21C.total212
#print axioms Circle.Orbit.Batch28W21C.total213
#print axioms Circle.Orbit.Batch28W21C.total214
#print axioms Circle.Orbit.Batch28W21C.total215
#print axioms Circle.Orbit.Batch28W21C.total216
#print axioms Circle.Orbit.Batch28W21C.total217
#print axioms Circle.Orbit.Batch28W21C.total218
#check Circle.Orbit.Batch28W21C.total219
#print axioms Circle.Orbit.Batch28W21C.total219

#print axioms Circle.Orbit.Batch28W21.total240
#print axioms Circle.Orbit.Batch28W21.total241
#print axioms Circle.Orbit.Batch28W21.total242
#print axioms Circle.Orbit.Batch28W21.total243
#print axioms Circle.Orbit.Batch28W21.total244
#print axioms Circle.Orbit.Batch28W21.total245
#print axioms Circle.Orbit.Batch28W21.total246
#print axioms Circle.Orbit.Batch28W21.total247
#print axioms Circle.Orbit.Batch28W21.total248
#print axioms Circle.Orbit.Batch28W21.total249
#print axioms Circle.Orbit.Batch28W21.total250
#print axioms Circle.Orbit.Batch28W21.total251
#print axioms Circle.Orbit.Batch28W21.total252
#print axioms Circle.Orbit.Batch28W21.total253
#print axioms Circle.Orbit.Batch28W21.total254
#print axioms Circle.Orbit.Batch28W21.total255
#print axioms Circle.Orbit.Batch28W21.total256
#print axioms Circle.Orbit.Batch28W21.total257
#print axioms Circle.Orbit.Batch28W21.total258
#check Circle.Orbit.Batch28W21.total259
#print axioms Circle.Orbit.Batch28W21.total259
#print axioms Circle.Orbit.Batch28W21B.total216
#print axioms Circle.Orbit.Batch28W21B.total217
#print axioms Circle.Orbit.Batch28W21B.total218
#print axioms Circle.Orbit.Batch28W21B.total219
#print axioms Circle.Orbit.Batch28W21B.total220
#print axioms Circle.Orbit.Batch28W21B.total221
#print axioms Circle.Orbit.Batch28W21B.total222
#print axioms Circle.Orbit.Batch28W21B.total223
#print axioms Circle.Orbit.Batch28W21B.total224
#print axioms Circle.Orbit.Batch28W21B.total225
#print axioms Circle.Orbit.Batch28W21B.total226
#print axioms Circle.Orbit.Batch28W21B.total227
#print axioms Circle.Orbit.Batch28W21B.total228
#print axioms Circle.Orbit.Batch28W21B.total229
#print axioms Circle.Orbit.Batch28W21B.total230
#print axioms Circle.Orbit.Batch28W21B.total231
#print axioms Circle.Orbit.Batch28W21B.total232
#print axioms Circle.Orbit.Batch28W21B.total233
#print axioms Circle.Orbit.Batch28W21B.total234
#check Circle.Orbit.Batch28W21B.total235
#print axioms Circle.Orbit.Batch28W21B.total235
#print axioms Circle.Orbit.Batch28W21C.total220
#print axioms Circle.Orbit.Batch28W21C.total221
#print axioms Circle.Orbit.Batch28W21C.total222
#print axioms Circle.Orbit.Batch28W21C.total223
#print axioms Circle.Orbit.Batch28W21C.total224
#print axioms Circle.Orbit.Batch28W21C.total225
#print axioms Circle.Orbit.Batch28W21C.total226
#print axioms Circle.Orbit.Batch28W21C.total227
#print axioms Circle.Orbit.Batch28W21C.total228
#print axioms Circle.Orbit.Batch28W21C.total229
#print axioms Circle.Orbit.Batch28W21C.total230
#print axioms Circle.Orbit.Batch28W21C.total231
#print axioms Circle.Orbit.Batch28W21C.total232
#print axioms Circle.Orbit.Batch28W21C.total233
#print axioms Circle.Orbit.Batch28W21C.total234
#print axioms Circle.Orbit.Batch28W21C.total235
#print axioms Circle.Orbit.Batch28W21C.total236
#print axioms Circle.Orbit.Batch28W21C.total237
#print axioms Circle.Orbit.Batch28W21C.total238
#check Circle.Orbit.Batch28W21C.total239
#print axioms Circle.Orbit.Batch28W21C.total239

#print axioms Circle.Orbit.Batch28W21.total260
#print axioms Circle.Orbit.Batch28W21.total261
#print axioms Circle.Orbit.Batch28W21.total262
#check Circle.Orbit.Batch28W21.total263
#print axioms Circle.Orbit.Batch28W21.total263
#print axioms Circle.Orbit.Batch28W21B.total236
#print axioms Circle.Orbit.Batch28W21B.total237
#print axioms Circle.Orbit.Batch28W21B.total238
#check Circle.Orbit.Batch28W21B.total239
#print axioms Circle.Orbit.Batch28W21B.total239
#print axioms Circle.Orbit.Batch28W21C.total240
#print axioms Circle.Orbit.Batch28W21C.total241
#print axioms Circle.Orbit.Batch28W21C.total242
#print axioms Circle.Orbit.Batch28W21C.total243
#print axioms Circle.Orbit.Batch28W21C.total244
#print axioms Circle.Orbit.Batch28W21C.total245
#print axioms Circle.Orbit.Batch28W21C.total246
#print axioms Circle.Orbit.Batch28W21C.total247
#print axioms Circle.Orbit.Batch28W21C.total248
#print axioms Circle.Orbit.Batch28W21C.total249
#check Circle.Orbit.Batch28W21C.total250
#print axioms Circle.Orbit.Batch28W21C.total250

#check algorithm_poly
#print axioms algorithm_poly
#print axioms Sweep.enough12
#check algorithm_of_short
#print axioms algorithm_of_short

#print algorithm

#print axioms Circle.Orbit.Batch28W21.total264
#print axioms Circle.Orbit.Batch28W21.total265
#print axioms Circle.Orbit.Batch28W21.total266
#check Circle.Orbit.Batch28W21.total267
#print axioms Circle.Orbit.Batch28W21.total267
#print axioms Circle.Orbit.Batch28W21B.total240
#print axioms Circle.Orbit.Batch28W21B.total241
#print axioms Circle.Orbit.Batch28W21B.total242
#check Circle.Orbit.Batch28W21B.total243
#print axioms Circle.Orbit.Batch28W21B.total243

#print axioms Circle.Orbit.Batch28W21.total268
#print axioms Circle.Orbit.Batch28W21.total269
#print axioms Circle.Orbit.Batch28W21.total270
#print axioms Circle.Orbit.Batch28W21.total271
#print axioms Circle.Orbit.Batch28W21.total272
#print axioms Circle.Orbit.Batch28W21.total273
#print axioms Circle.Orbit.Batch28W21.total274
#print axioms Circle.Orbit.Batch28W21.total275
#print axioms Circle.Orbit.Batch28W21.total276
#print axioms Circle.Orbit.Batch28W21.total277
#print axioms Circle.Orbit.Batch28W21.total278
#print axioms Circle.Orbit.Batch28W21.total279
#print axioms Circle.Orbit.Batch28W21.total280
#print axioms Circle.Orbit.Batch28W21.total281
#print axioms Circle.Orbit.Batch28W21.total282
#print axioms Circle.Orbit.Batch28W21.total283
#print axioms Circle.Orbit.Batch28W21.total284
#print axioms Circle.Orbit.Batch28W21.total285
#print axioms Circle.Orbit.Batch28W21.total286
#print axioms Circle.Orbit.Batch28W21.total287
#print axioms Circle.Orbit.Batch28W21.total288
#print axioms Circle.Orbit.Batch28W21.total289
#print axioms Circle.Orbit.Batch28W21.total290
#print axioms Circle.Orbit.Batch28W21.total291
#print axioms Circle.Orbit.Batch28W21.total292
#print axioms Circle.Orbit.Batch28W21.total293
#print axioms Circle.Orbit.Batch28W21.total294
#print axioms Circle.Orbit.Batch28W21.total295
#check Circle.Orbit.Batch28W21.total296
#print axioms Circle.Orbit.Batch28W21.total296
#print axioms Circle.Orbit.Batch28W21B.total244
#print axioms Circle.Orbit.Batch28W21B.total245
#print axioms Circle.Orbit.Batch28W21B.total246
#print axioms Circle.Orbit.Batch28W21B.total247
#print axioms Circle.Orbit.Batch28W21B.total248
#print axioms Circle.Orbit.Batch28W21B.total249
#print axioms Circle.Orbit.Batch28W21B.total250
#print axioms Circle.Orbit.Batch28W21B.total251
#print axioms Circle.Orbit.Batch28W21B.total252
#print axioms Circle.Orbit.Batch28W21B.total253
#print axioms Circle.Orbit.Batch28W21B.total254
#print axioms Circle.Orbit.Batch28W21B.total255
#print axioms Circle.Orbit.Batch28W21B.total256
#print axioms Circle.Orbit.Batch28W21B.total257
#print axioms Circle.Orbit.Batch28W21B.total258
#print axioms Circle.Orbit.Batch28W21B.total259
#print axioms Circle.Orbit.Batch28W21B.total260
#print axioms Circle.Orbit.Batch28W21B.total261
#print axioms Circle.Orbit.Batch28W21B.total262
#print axioms Circle.Orbit.Batch28W21B.total263
#print axioms Circle.Orbit.Batch28W21B.total264
#print axioms Circle.Orbit.Batch28W21B.total265
#print axioms Circle.Orbit.Batch28W21B.total266
#print axioms Circle.Orbit.Batch28W21B.total267
#print axioms Circle.Orbit.Batch28W21B.total268
#print axioms Circle.Orbit.Batch28W21B.total269
#print axioms Circle.Orbit.Batch28W21B.total270
#check Circle.Orbit.Batch28W21B.total271
#print axioms Circle.Orbit.Batch28W21B.total271

#print axioms Circle.Orbit.Batch28W21B.total272
#print axioms Circle.Orbit.Batch28W21B.total273
#print axioms Circle.Orbit.Batch28W21B.total274
#print axioms Circle.Orbit.Batch28W21B.total275
#print axioms Circle.Orbit.Batch28W21B.total276
#print axioms Circle.Orbit.Batch28W21B.total277
#print axioms Circle.Orbit.Batch28W21B.total278
#print axioms Circle.Orbit.Batch28W21B.total279
#print axioms Circle.Orbit.Batch28W21B.total280
#print axioms Circle.Orbit.Batch28W21B.total281
#print axioms Circle.Orbit.Batch28W21B.total282
#print axioms Circle.Orbit.Batch28W21B.total283
#print axioms Circle.Orbit.Batch28W21B.total284
#print axioms Circle.Orbit.Batch28W21B.total285
#print axioms Circle.Orbit.Batch28W21B.total286
#print axioms Circle.Orbit.Batch28W21B.total287
#print axioms Circle.Orbit.Batch28W21B.total288
#print axioms Circle.Orbit.Batch28W21B.total289
#print axioms Circle.Orbit.Batch28W21B.total290
#print axioms Circle.Orbit.Batch28W21B.total291
#print axioms Circle.Orbit.Batch28W21B.total292
#print axioms Circle.Orbit.Batch28W21B.total293
#print axioms Circle.Orbit.Batch28W21B.total294
#print axioms Circle.Orbit.Batch28W21B.total295
#print axioms Circle.Orbit.Batch28W21B.total296
#print axioms Circle.Orbit.Batch28W21B.total297
#print axioms Circle.Orbit.Batch28W21B.total298
#check Circle.Orbit.Batch28W21B.total299
#print axioms Circle.Orbit.Batch28W21B.total299

#print axioms Circle.Orbit.Batch28W21B.total300
#print axioms Circle.Orbit.Batch28W21B.total301
#print axioms Circle.Orbit.Batch28W21B.total302
#print axioms Circle.Orbit.Batch28W21B.total303
#print axioms Circle.Orbit.Batch28W21B.total304
#print axioms Circle.Orbit.Batch28W21B.total305
#print axioms Circle.Orbit.Batch28W21B.total306
#print axioms Circle.Orbit.Batch28W21B.total307
#print axioms Circle.Orbit.Batch28W21B.total308
#print axioms Circle.Orbit.Batch28W21B.total309
#print axioms Circle.Orbit.Batch28W21B.total310
#print axioms Circle.Orbit.Batch28W21B.total311
#print axioms Circle.Orbit.Batch28W21B.total312
#print axioms Circle.Orbit.Batch28W21B.total313
#print axioms Circle.Orbit.Batch28W21B.total314
#print axioms Circle.Orbit.Batch28W21B.total315
#print axioms Circle.Orbit.Batch28W21B.total316
#print axioms Circle.Orbit.Batch28W21B.total317
#print axioms Circle.Orbit.Batch28W21B.total318
#print axioms Circle.Orbit.Batch28W21B.total319
#print axioms Circle.Orbit.Batch28W21B.total320
#print axioms Circle.Orbit.Batch28W21B.total321
#print axioms Circle.Orbit.Batch28W21B.total322
#check Circle.Orbit.Batch28W21B.total323
#print axioms Circle.Orbit.Batch28W21B.total323

#check Circle.Orbit.Batch28W21.covered
#print axioms Circle.Orbit.Batch28W21.covered
#check Circle.Short.through60
#print axioms Circle.Short.through60
#check certified
#print axioms certified
#check binary_guarantee
#print axioms binary_guarantee
#check algorithm_correct
#print axioms algorithm_correct
#check decoded_approximation
#print axioms decoded_approximation
#check beyond_one_third
#print axioms beyond_one_third

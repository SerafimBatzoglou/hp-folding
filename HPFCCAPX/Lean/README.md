# Lean certification of unrestricted FCC HP hardness

**Certified.** [FccHP.apx_hard](FccHP/Hardness.lean) proves a deterministic PTAS-reduction from every binary APX source to one unrestricted FCC HP word. The result covers minimization and maximization sources, free ends, arbitrary self-avoiding folds and unordered nonconsecutive HH contacts. [The certificate guide](CERTIFICATE.md) gives the exact statement, assumptions, proof map and scope. See also the [36-page manuscript](../output/pdf/fcc-hp-hardness.pdf), [written reduction](../REDUCTION.md) and [master handoff](../STATUS.md).

The library contains 1,119 modules under FccHP with 4,023 explicitly named theorems. The transitive axiom audit covers 15,389 declarations. [Statement.lean](Statement.lean) separately restates the transfer by comparison with every competing fold. The detailed notes below follow the proof in construction order. References to assumptions at individual stages describe local interfaces. [The completed machine proof](TIME_PLAN.md) discharges the algorithmic interfaces.

## Independent statement validation

[The Comparator challenge](Comparator/README.md) uses a standalone FCC definition, a proved connection with the library theorem, two negative controls and two kernels. To rebuild and check both exports after setup, run `python3 -B -u Comparator/replay.py` in this directory.

## Replay

Run in HPFCCAPX/Lean, with the committed Lean 4.36.0 toolchain and Lake manifest. In a fresh checkout with elan, use the committed manifest and run `LEAN_NUM_THREADS=2 lake exe cache get` to populate dependencies and fetch the Mathlib cache. Run these checks in order.

    LEAN_NUM_THREADS=2 lake build
    LEAN_NUM_THREADS=2 lake env lean Audit.lean
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true Sanity.lean
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true Statement.lean
    LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DwarningAsError=true Trace.lean
    LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose FccHP

Audit.lean checks the transitive axioms of all local declarations, including private and generated ones, and checks coverage of the source modules. The allowed set is propext, Classical.choice and Quot.sound. [Trace.lean](Trace.lean) also walks the kernel declarations reachable from FccHP.fcc_certified, bypassing the imported axiom summaries. It checks key dependencies in geometry, recovery and complexity.

The sanity tests exercise literal FCC triangles, the empty word, counting each pair once, backbone exclusion, double marks and a loss of 35 for the triangle HPH, a prefix ending at the final letter, a truncated prefix and an internal PP interruption, both ends of a length-four piece, the rejection of a length-three piece under a four-letter minimum, a complete interval traversed backwards from its P end, a violated maximum, an odd interval with two H ends and wraparound on the 216-label cycle. The last command is additional replay by Lean's own kernel. No external long-running verifier is required.

The FCC package stands alone. The initial word and score definitions, bounded-optimum argument, Lake pins and audit harness were adapted from the simple-cubic project at a8bedee. There is no dependency on a checkout of that project. The 12 allowed directions and the even-sum condition are explicit. We do not assume any cubic parity or saturation lemma. The pinned lean-np-complete package supplies machine definitions and verified simulations. It supplies no APX-hardness result for folding.

## What is proved

The first eight modules cover the beginning of [INTERFACES](../INTERFACES.md) and part of the [gap calculation](../REDUCTION.md).

* Model and Optimum define a single list of H and P letters, an arbitrary injective FCC walk with free ends, the number of adjacent HH pairs with increasing indices at distance at least two, and the integral approximation condition. Every word admits a straight walk and an optimal fold.
* Link proves the four common neighbors of an FCC edge, the upper bound of three on the overlap of two closed link neighborhoods, and adjacency in the equality case. The finite part uses kernel reduction at the origin. The result is translated to arbitrary sites.
* Marks and Count identify both ends of every HP backbone step and give a double-counting identity for arbitrary weights on oriented mixed edges. The finite support includes unoccupied neighbors of every H. Only one edge per mark is counted in the word total, at its H end.
* Loss proves nonnegative local accounting without relying on truncated subtraction. The theorem Fold.loss_eq checks that adding back the local credit exactly recovers the raw charge. Fold.Good.covers and Fold.Good.double give the two saturation consequences. Payment proves that the two oriented credits of one mark sum to six and every site outside the finite support is good.
* Boundary counts H runs by their first indices. Fold.budget gives
  \[
      D+4S+6m=20h+4r+3b.
  \]
  Here $D$ sums the local losses, $S$ is the actual contact score, $m$ counts HP steps, $h$ counts H letters, $r$ counts H runs and $b$ counts letters with two HP steps. Fold.bad_score bounds the number of bad sites by $D$. No restrictions on the run lengths, ends or folding geometry enter this result.
* Approx.budget proves the estimate for a returned fold of ratio at most $1+a/b$, with positive denominator, compared with any witness fold on the same word. In this notation $bD_{\rm returned}\le bD_{\rm witness}+24ah$.

## Local geometry in Lean

Tetra proves that the four common neighbors split into two disjoint adjacent pairs. Matching and Balanced give **Fold.no_balanced**. Two marked edges inside a balanced tetrahedron force secondary marks at both ends of a marked edge. Each would force the two remaining common neighbors to have a different color from its own, which is impossible for opposite endpoints. With fewer internal marks an edge with two free endpoints forces the previous case on the other tetrahedron. The resulting exclusion uses one step of margin at each of the four vertices.

Corner proves **Fold.Clear.central**. With two marks, if neither covers the whole opposite set, both must have their other two common neighbors of the opposite color. Translating the original tetrahedron by the vector from its fourth point to the center now gives a forbidden balanced tetrahedron. Types proves **Fold.Clear.types** and **Fold.Clear.bend**. Goodness within two steps suffices for the three profiles, with exactly one, three or five opposite neighbors. If both endpoints have such margins, a singleton opposite set at one endpoint is equivalent to the full five-site fan at the other.

## Finite patches

Frame supplies the four oriented directions of an FCC chart. Bend proves continuation of the five-neighbor profile and the color in either axial direction. Row gives **Fold.Row.advance**, which proves a single height choice over an entire finite axial row. Boxes adapts the max-norm counting argument from the cubic project to the FCC loss and includes unoccupied sites. For radius $r$, the zone discarded around all defects has size at most $D(2r+1)^3$.

Patch combines these facts in **Fold.outside_zone_patch**. Around the five-neighbor end of a bend, a clean cube of radius $3n+2$ suffices to obtain two triangular arrays sharing a central row of $2n+1$ pairs. On moving to either neighboring row one position is lost and the new row's origin shifts by one of two allowed steps. Every site is paired by the same translation $d$. Seal gives **Fold.Row.interior**. Away from the ends of a row, all mixed edges incident to the pair must be the pairing edge itself or go to one of its four common neighbors. A putative different center direction of a five-site profile would see an axial neighbor of the wrong color.

## Uniform pairing and charts

Cells locates the six possible neighbors on the two half sheets. Projection proves that the two row indices can be recovered by dot products. Thus if the physical site is in the inner box then the cell is interior, even for a path that winds through the same small region many times. Component uses induction on mixed paths to show that none can escape the patch within that box.

Interface proves **Fold.interface**, the uniform translation assertion of [INTERFACES](../INTERFACES.md). If the opposite neighbors at each reachable site form a clique, reflect the selected edge across each mixed step. Otherwise there is an accessible five-neighbor site. Recenter there and apply the patch argument. A clean Cartesian box of radius $25r+5$ suffices to pair the entire component in the box of radius $r$. The separate scalar corollary for individual alternating pieces is outside the reduction and has not been formalized.

Partner proves that on encountering a bend the singleton end forces the selected direction, and that an axial step stays on the same component. Anchor obtains **Fold.anchor** and **Fold.chart_at**. One may start at any H boundary point. For some normal all frames with that normal work. Clean radius $300r+130$ gives a two-sided chart with $4r+1$ rows on each side that contains every mixed path in the radius-$r$ box.

## Alignment with an explicit exceptional set

**Fold.fronts** in Fronts proves the [alignment theorem](../FRONTS.md) for arbitrary folds. See the [human-readable argument](FRONT_PROOF.md) for the geometric choices, constants and the injection used to count sparse bends. For Cartesian radius $R$ and $T\ge6(R+1)$, the exceptional set has size at most
\[
 D(200T+211)^3+288h(12R+13)/(T+1)
\]
where $D$ now counts bad sites and is at most the total incidence loss. The shared axis covers every mixed component intersecting the inner box, including contact only at a white site. The conclusion provides actual charts of depth $T$ at nearby black boundary points.

Nearby proves **Fold.stripZone_bound** and **Fold.nearby_parallel**. Discard the radius-$R$ neighborhood of the sparse set and the radius-$(R+100T+105)$ neighborhood of defects and arbitrary seam seeds. This costs $O(R^4h/T+T^3(\text{loss}+\#\text{seeds}))$ for $T\ge6(2R+1)$. If a bend occurs in the radius-$R$ box about a surviving site, its normal works up to sign at every boundary point of that box.

## The first width theorem

See the [width proof](WIDTH_PROOF.md) for the argument and the exact exceptional set bound. Flat, Plane and FlatRegion exclude nonparallel triangular interfaces in bend-free boxes. Prefixes uses the actual word and distinguishes unmarked H indices with a rightward alternating prefix of length 512 from explicit seeds. Levels and ForceBend prove **Fold.bend_near** by comparing the necessary $512^3$ sites with the capacity of a flat region. This replaces the full-piece count in the opening of STRIPS with a fixed prefix. NormalLine and Width prove **Fold.width**. With $R\ge15390$ and $T\ge6(2R+1)$, outside the indicated exceptional set every unmarked H has a common axis in its neighborhood and a black run of exactly three or four sites in the normal direction with white sites at both ends. This result uses no pre-existing slab assumption.

## Local slab and cuts

[Fold.local_slab](FccHP/Slab.lean) gives a simultaneous square of normal lines for $3N+4\le R$. The [slab proof](SLAB_PROOF.md) describes the grid and the proof that the two faces enclose one black run throughout. Panel, Gates and Extrema give the crossing rule in Section 3 of STRIPS. Every mixed step has one of the listed destinations, and the colors on an inter-row crossing are fixed by the slope. At a local maximum the white site has exactly one marked neighbor. These results apply before the remaining restrictions on the binary word have been imposed.

## Capacity and marker isolation

[Fold.marker_patch](FccHP/Markers.lean) proves the marker conclusion for every word, using explicitly defined local word tests and a quantitative exceptional set. The [marker proof](MARKER_PROOF.md) gives the proof and scope. It checks disjointness at both ends of a piece, counts the capacity of a two-face window, relates the counted rows to distinct word indices and uses a single forced upper peak to exclude two nearby interior heights. Taking $k=L/2$ gives the $L/400$ separation in STRIPS. This proves isolation before any bound on maximum piece length is needed.

## Bends and orientation

[Fold.oriented_patch](FccHP/OrientedPatch.lean) proves the two height recurrences of Section 4. The named exceptional set now includes H tips that have no neighboring center along the word. [Fold.Rising.launches](FccHP/Launch.lean) constructs the four families of tip prefixes and proves which adjacent row each must enter. See the [orientation proof](ORIENTATION_PROOF.md) for the barrier argument, common slope and coordinate reversal.

## Segment incidences and the strip clock

[Rising.segment](FccHP/Segment.lean) bounds the number of nonmandatory H tips of any segment of centers by two. [Rising.top_span and Rising.bottom_span](FccHP/Span.lean) give the lower bound $2(t-z)$ between successive markers. [Confine](FccHP/Confine.lean) proves confinement of paths launched from the P tips. [Exact](FccHP/Exact.lean) identifies a single normal pair on each successive row at equality. The [proof note](STRIP_CLOCK.md) gives the clock function and the hypotheses used in these results.

## Complete intervals and window counts

[Piece](FccHP/Piece.lean) and [Complete](FccHP/Complete.lean) define the bounded maximal alternating intervals starting at P tips, prove disjointness and give the explicit seed set. [Fold.bounded_patch](FccHP/Density.lean) gives successive markers on both sides of the center with gaps at most $2M+1$. [The two window theorems](FccHP/Windows.lean) give at most four misses among $J$ starts on either face, total spanning excess at most $D(M+4)$ and $D\le M$ as soon as $J\ge 5$, where $D$ is twice the marker gap. The [proof note](PIECE_COUNT.md) details the window and margins.

## Global length comparison

[Fold.length_theorem](FccHP/Length.lean) proves the length comparison in STRIPS for every word and fold at the manuscript scales. The [proof note](LENGTH_PROOF.md) explains the transfer to incident H tips, the unequal-length condition, the 12 directions and the averaging argument. With $J=\lfloor R/1000\rfloor$ the additional cost is at most $12h(2M^2+12M+10)/(2J+1)$. The local conclusion [Clocked](FccHP/Clocked.lean) supplies a witness chart, possibly centered up to $2J$ axial steps away, and the two possible lengths at each surviving center. [Both](FccHP/TwoArms.lean) recovers an unordered pair of actual traversals on opposite faces under the word predicate Unequal.

## Common coordinates in a slab

[Fold.common_length](FccHP/Observe.lean) adds a universal conclusion to the existential clock witness, with the same exceptional sets. The actual incident pieces transfer to every bounded patch that sees the center and the two neighboring markers. [The comparison proof](COMMON_CLOCK.md) recovers the axes from interior neighbors, fixes the forward direction by two color tests and compares strip widths and actual traversals.

## The PP offset theorem

[Fold.pp_length](FccHP/PP.lean) gives the gate positions of the actual pieces at surviving centers. [Fold.Ready.join](FccHP/PP.lean) then restricts PP steps to two axial or five opposite-facing options. [The proof note](PP_PROOF.md) gives the hypotheses and the independent finite color check. Run `python3 -B pp_colors.py` to reproduce that check.

## Neighboring layers

[Fold.run_order](FccHP/RunOrder.lean) retains the full chart of the HHH at every good arm. [Dock.physical_join](FccHP/RunOrder.lean) forces the compatible slope at a crossing. [Facing.adjacent](FccHP/Spacing.lean) excludes an intervening layer through the next lower marker. [Dock.consecutive](FccHP/Consecutive.lean) identifies the exact second landing marker when both crossings occur and the first opposite HHH has unequal lengths. See [the order proof](ORDER_PROOF.md) for the finite margins and length range.

## Clock labels

[GateSources](FccHP/GateSources.lean) identifies the source rows in common coordinates. [Alphabet.seven](FccHP/Alphabet.lean) supplies the widths and designated arms in the paper for every positive packet bit count. [Leg.join](FccHP/Program.lean) forces every normal program join between surviving arms to cross. [Guard.no_flip](FccHP/NoFlip.lean) and Guard.phase prove the clock constraints conditional on the indicated row comparisons. The [proof note](LABEL_PROOF.md) gives a two-layer shortcut and an independent test, reproducible with `python3 -B clock_pairs.py`.

## Physical synchronization

[Fold.sync](FccHP/Sync.lean) proves the clock direction and classifies actual PP joins in arbitrary folds outside the quantified exceptional set. The local box may have any radius $n$ at least $16M$. [Post.reversal_iff](FccHP/Reversals.lean) equates program reversals with same-row turns. [Link.translate](FccHP/TranslatedPair.lean) carries the crossing offset one marker forward even when the translated P sites do not bond to each other. The [proof note](SYNC_PROOF.md) explains how to supply both row comparisons by following compulsory joins from either side.

## Matching windows

[Fold.row_windows](FccHP/WindowsSync.lean) supplies a window on two facing PP rows for every incident piece at each surviving center. [Cut.count](FccHP/GapCount.lean) gives the gap size and exact pairing between successive throughs. [Cut.skew](FccHP/TurnMatch.lean) and [Cut.straight_match](FccHP/AlignedTurns.lean) handle the two possible alignments without boundary assumptions. The [proof note](TURN_PROOF.md) describes the physical row exclusion and the two pairing conventions. Run `python3 -B turn_windows.py` for an independent check with open ends.

## Packet channels

[Fold.packet_channels](FccHP/PacketScale.lean) obtains the clean radius, actual channel and exception counts at the parameters of [REDUCTION](../REDUCTION.md). [Post.translation](FccHP/Translation.lean) identifies axial offsets at middles with those at tips. [Transition.count](FccHP/CenterGaps.lean) counts the deleted pairs between successive throughs directly at HHH sections. [Transition.rigid](FccHP/CenterGaps.lean) preserves the separation of any two throughs. The [proof note](CHANNEL_PROOF.md) gives the details. Run `python3 -B channel_windows.py` for the end-coverage and shift checks.

## Excursions and block order

[ChannelsAt.packet](FccHP/PacketOrder.lean) equips a surviving arm with the whole calendar and both boundary cuts. [Channel.excursion](FccHP/Contiguous.lean) proves contiguity and one constant orientation, even with other turns inside the span. [Channel.track](FccHP/Track.lean) locates a packet from an arbitrary visit. [Channel.persists](FccHP/Persistent.lean) and [Channel.one_right and one_left](FccHP/Touching.lean) give persistent order and uniqueness of an immediate neighbor on each side among disjoint strands. [Packet.reference](FccHP/Visible.lean) bounds distances of references. See the [proof note](EXCURSION_PROOF.md) and run `python3 -B excursion_windows.py` for the independent test. [Alphabet.Strand](FccHP/Strand.lean) is a pure word specification to be proved for the compiler. It assumes no arrangement in the fold.

## Recovering the three comparisons

[Fold.compare_packets](FccHP/ComparePackets.lean) derives the three full bit-string equalities, payments and reference distances outside the exceptional sets. [Schedule.no_reuse](FccHP/NoReuse.lean) excludes reuse by two disjoint centers. The [proof note](DONATION_PROOF.md) explains the intrinsic decoder using a single known through and a PP displacement. [Schedule](FccHP/BitSchedule.lean) and [DonorsAt](FccHP/LocalRole.lean) state the precise obligations on the compiler. No assumption chooses the opposing packet. Run `python3 -B probe_checks.py` for the independent turn and bit checks.

## Binary word and seeds

[Alphabet.visit](FccHP/Visit.lean), [Alphabet.strand](FccHP/WriteStrand.lean) and [Seven.write](FccHP/WordBounds.lean) generate a single H/P word from signed visit lists, with the exact FINITE spacer length. [VisitAt.edge_iff](FccHP/VisitJoins.lean) characterizes possible joins. [Seven.statistics](FccHP/WordBounds.lean) bounds total length, H count, piece seeds and program seeds under the stated legality and size tests. The [proof note](WORD_PROOF.md) describes the checks at each letter. Run `python3 -B word_checks.py` for the independent reconstruction.

## Actual scheduled word

[Family.word and Family.bounds](FccHP/EdgeWords.lean) construct one word from the endpoint bit strings and prove the quantitative bounds without additional list hypotheses. [Family.comparisons](FccHP/CompiledBounds.lean) specializes the geometric exception counts to every fold of this word. The [proof note](SCHEDULE_WRITER.md) gives the exact order and the distinction between list legality and the required occurrence-level Schedule predicate. Run `python3 -B compiler_check.py` to test the Lean writer against an independent interval scan.

## Reading the emitted packet

[Seven.read_packet](FccHP/PacketRecord.lean) constructs row sets and the actual indices for all tests of any guarded packet occurrence. [Record.strand](FccHP/PacketRecord.lean) proves the complete single and three-pass descriptions. [TestData](FccHP/TestLaw.lean) classifies equal-tag joins even when the candidate partner can be anywhere in the full word. The [proof note](PACKET_RECORD.md) explains the use of absolute intervals and cyclic labels.

## Matching on the whole word

[Family.matching](FccHP/MatchBound.lean) gives disjoint matches of AC packets to AB and BC packets with three equal endpoint bit strings and nearby first middles. The only hypotheses beyond the arrays, their positive bit count and the fold are the two inequalities on analysis scales. [The proof](WHOLE_WORD.md) also gives the exact loss bound. No schedule is supplied as a hypothesis.

## Computing the partners

[Family.recovery](FccHP/PacketRecovery.lean) proves that the executable first-bit A and C searches recover the matching with the same loss bound. [The lookup proof](LOOKUP_PROOF.md) describes the three input tips and the predicted site. Run `python3 -B lookup_check.py` for the independent coordinate fixture.

## Graph decoding

[Tripartite.deficit_to_packing](FccHP/PackingDecoder.lean) constructs a packing and bounds its loss by three times the sum of geometric losses and local coding flags, averaged over phases. [The decoder proof](PACKING_DECODER.md) gives the details, including the precise remaining hypothesis on the flags. Run `python3 -B packing_check.py` to test the graph stage independently.

## Local codes

[Tripartite.coded_packing](FccHP/CodedPacking.lean) bounds the decoder loss at any recursion depth under the stated expansion, multiplicity and naming assumptions. The [coding proof](CODE_PROOF.md) uses translated boxes and gives a coefficient of 192 for the flag count. Run `python3 -B code_check.py` for an independent check of the address and collision logic.

[Tripartite.graph_packing](FccHP/GraphPacking.lean) supplies the names and proves the expansion for the actual binary-exponent generator. The [finite-field proof](EXPANSION_PROOF.md) includes the exact hypotheses, existence of the required fields and explicit word-length estimate for fixed precision. Run `python3 -B expansion_check.py` for the small-field checks and negative controls.

## Finite realization

[Route.Leads.spacers](FccHP/RouteSpacers.lean) joins the two planes of distinct exits by mutually disjoint self-avoiding paths. It includes the short initial paths as inputs and proves the exact spacer lengths of the binary compiler. See the [routing proof](ROUTING_PROOF.md) and run `python3 -B routing_check.py` for a site enumeration with independent permutations of both sets of tips.

[Stack.stripe_loss](FccHP/StripeLoss.lean) bounds the deficit by 24 times the number of H sites outside a disjoint collection of complete visits. The [direct count](STRIPE_PROOF.md) uses black neighbor counts and the endpoints of HP backbone edges. Run `python3 -B stripe_check.py` for a comparison with explicit Cartesian sites.

[Stack.Grid.cost](FccHP/StackBound.lean) applies the interior estimate to the [actual grid of visits](STACK_GRID.md). It uses nine filled visits and the HP pairs of the central one. All visit site sets are disjoint, and through and turn bonds are adjacent in the FCC lattice. Run `python3 -B grid_check.py` to compare the chart with the original infinite passages.

[Grid.Traced](FccHP/GridTrace.lean) realizes the [signed visits](SIGNED_WALKS.md) with both site sets exact and preserves the specified HP marks through reversal and concatenation. Run `python3 -B visit_check.py` for a full-width comparison with the older stack implementation.

[Stack.triangle](FccHP/TrioStream.lean) and [Trio.split](FccHP/TrioKeys.lean) give the [exact seven-lane assignment](LANE_PROOF.md) of three graph strand words across all packets. Run `python3 -B lane_check.py` to check the assignments against the original lane signs.

[Stack.Plan.loss](FccHP/PlanLoss.lean) proves a score bound for a [single fold of all scheduled and unused strands](PLAN_PROOF.md), with the compiler's exact spacer lengths. Run `python3 -B straight_check.py` for an endpoint check against the entire occupied stack.

[Tripartite.realization](FccHP/FiniteRealization.lean) and [Tripartite.reduction_word](FccHP/ReductionWord.lean) prove the [finite bound and same-word comparison](FINITE_PROOF.md). The absolute constant is 200000. Run `python3 -B boundary_check.py` for direct enumeration of the required neighboring visits.

[Tripartite.graded_word](FccHP/GradedWord.lean) and [Tripartite.threshold_word](FccHP/ThresholdWord.lean) prove the [graded estimate](GRADED_PROOF.md) directly with natural numbers. Run `python3 -B graded_check.py` for an exact integer check on the original loss formulas and rounded copy counts.

[Tripartite.graph_family](FccHP/GraphFamily.lean) proves [simultaneous recovery of near-perfect packings](GRAPH_FAMILY.md) for every perfectly packable prefix of a family of graphs. Run `python3 -B batch_check.py` to test the Lean numberings, triangle membership and packing projections.

## Witness source

[Torus.switch](FccHP/TorusSwitch.lean) proves the [two uniform face selections](TORUS_PHASE.md) for the 18 by 18 torus incidence system. Run `python3 -B torus_check.py` to compare with a direct enumeration of triangles on the punctured graph.

[Torus.graph](FccHP/TorusGraph.lean) builds the [glued graph](TORUS_GRAPH.md) with proved simplicity and a bound of 36 on endpoint occurrences. Run `python3 -B glue_check.py` to compare the three emitted arrays and every triangle with the original adjacency construction.

[Torus.matching_family](FccHP/TorusFamily.lean) proves [perfect completeness and matching recovery](TORUS_RECOVERY.md). All projected matchings are legal and every eligible index has a copy with relative deficit below 1/K for positive K. Run `python3 -B recovery_check.py` to project eight independent packings.

[Clause.formula_family](FccHP/ClauseFamily.lean) gives the [bounded formula guarantee](CLAUSE_PROOF.md) with a single assignment returned at each threshold. Run `python3 -B clause_check.py` for independent table, forward matching and recovery checks.

[Clause.Split.from_powers](FccHP/SplitPowers.lean) proves the [occurrence splitting and rounding theorem](SPLIT_PROOF.md) with an explicit cut hypothesis. Run `python3 -B split_check.py` for the small complete-graph test.

[Clause.Split.unrestricted_family](FccHP/SplitUnbounded.lean) removes the occurrence and cut hypotheses for three-literal formulas. See the [expander proof](EXPANDER_PROOF.md) and run `python3 -B expander_check.py` to check the actual graph permutations and inverses.

[Test.Symbols.symbol_family](FccHP/TestSymbolFamily.lean) reaches [fixed-width test systems](TEST_PROOF.md), with explicit encodings and exact loss for arbitrary assignments. Run `python3 -B test_check.py` to check the emitted formulas, flag minima and mixed-alphabet recovery.

[Protect.receive_send](FccHP/ProtectCode.lean) and [Protect.from_testers](FccHP/ProtectFamily.lean) prove [witness correction and conditional witness recovery](PROTECTION_PROOF.md). Run `python3 -B protect_check.py` for independent prime-field encodings and adversarial corruptions. This executable test can take several minutes. Run `python3 -B tester_plan_check.py` to test two counting arguments in the research plan.

[Table.unique_near](FccHP/TableEvaluation.lean) and [Table.Locations.violated](FccHP/TableCount.lean) prove the [four-query local test](TABLE_PROOF.md). Run `python3 -B table_check.py` to compare the emitted addresses and decoded endpoint labels with independent mask arithmetic.

[Table.Network.reduce_sound](FccHP/TableReduce.lean) gives [graph alphabet reduction](NETWORK_PROOF.md) with preserved visible bits and a factor 3,072. Run `python3 -B network_check.py` to check all four tuple constraints against direct mask and address calculations.

[Mix.mixing](FccHP/MixRegular.lean) and [Mix.full_energy](FccHP/MixEstimate.lean) prove [mixing and the stationary walk moment bound](MIXING_PROOF.md). Run `python3 -B mix_check.py` for the independent path and moment tests. Run `python3 -B opinion_check.py` for independent finite enumeration of the first moment.

[Power.amplify](FccHP/PowerAmplify.lean) proves [walk amplification](POWER_PROOF.md) for arbitrary reports, with the exact indexed graph and no residual first-moment hypothesis. Run `python3 -B power_check.py` for an executable comparison.

[Normalize.rate_cost and Normalize.marker_cost](FccHP/NormalizeFraction.lean) bound [the two errors after normalization](NORMALIZATION_PROOF.md). Run `python3 -B normalize_check.py` for independent positions and tagged port checks at the full degree.

[Compare.round](FccHP/CompareRound.lean) proves [one complete proximity amplification step](COMPARISON_PROOF.md). Run `python3 -B compare_check.py` for the real-degree comparisons and the arithmetic tests.

[Iterate.amplify](FccHP/IteratePolynomial.lean) and [Iterate.fixed](FccHP/IterateFamily.lean) prove [iteration and recovery](ITERATION_PROOF.md) from exact protected presentations. Run `python3 -B iteration_check.py` for independent numbering, arithmetic and size checks.

[Verifier.output](FccHP/VerifierFamily.lean) and [Verifier.circuit_word](FccHP/VerifierRecovery.lean) prove [one-word recovery from arbitrary verification circuits](VERIFIER_PROOF.md). Run `python3 -B verifier_check.py` for the independent circuit, encoder and graph comparisons.

[Threshold.Problem.Plan.ratio](FccHP/ThresholdMain.lean) proves [the rational approximation transfer](THRESHOLD_PROOF.md) for supplied threshold circuits. Run `python3 -B threshold_check.py` for the exact interpolation, comparison and adversarial selection tests.

[Tape.encode](FccHP/TapeEncoder.lean) implements [the packet fields and moduli](TOWER_PROOF.md). [Verifier.verified](FccHP/VerifierRecovery.lean) and [Plan.correct](FccHP/ThresholdMain.lean) verify the actual word and decoder functions. Run `python3 -B tower_check.py` for arithmetic comparisons.

[Valuation.Objective.encoded](FccHP/ValuationEncoded.lean) proves [the circuit-level reduction and finite certificate bound](VALUE_PROOF.md). Run `python3 -B valuation_check.py`, `python3 -B step_code_check.py` and `python3 -B materialize_check.py` to check the generated gates, exact scores and intermediate graph tables.

[Format.factor](FccHP/FormatFactor.lean) and [Format.sizes](FccHP/FormatProgram.lean) prove [competitor comparisons and sizes on bit strings](FORMAT_PROOF.md). Run `python3 -B format_check.py` for parser and baseline comparisons.

[Scan.Program.resources](FccHP/ScanMain.lean) proves [correctness and polynomial charge for the FCC checker](SCAN_PROOF.md). Run `python3 -B scan_check.py` to check the expression interpreter on small strings.

[Machine.fcc](FccHP/RamFCC.lean) proves [polynomial-time FCC verification on a single tape](MACHINE_PROOF.md). Run `python3 -B ram_check.py` for independent interpretation of the register programs.

[Source.Algorithm.finite](FccHP/SourceMain.lean) gives [the finite reduction from machine-defined APX sources](SOURCE_PROOF.md). Run `python3 -B source_check.py` to compare the emitted gates with direct tape dynamics.

[Effective.effective](FccHP/EffectiveMain.lean) proves [primitive recursiveness of the rational maps in both directions](EFFECTIVE_PROOF.md). Run `python3 -B effective_check.py` on smaller breakpoints.

[Stream.Spec.machine](FccHP/StreamMachine.lean) supplies the [raw string compiler](STREAM_PROOF.md). [Stream.easy](FccHP/StreamRealize.lean) verifies both maps on single-tape machines for ratios at least the baseline guarantee. [Stream.final_pass](FccHP/StreamRestore.lean) verifies the last decoding step for any ratio. Run `python3 -B stream_check.py` for register and tape tests.

[Layout.ends](FccHP/LayoutMain.lean) and [Layout.value](FccHP/LayoutOutput.lean) give [exact dimensions, serialized output pins and separate header and padding machines](LAYOUT_PROOF.md). The stream and source tests above include layout checks.

[Flat.program](FccHP/FlatMain.lean) connects the [explicit gate lists](FLAT_PROOF.md) to both binary maps. Run `python3 -B flat_check.py` to check sparse tape dynamics, gate ordering and the complete serialization of two instances.

[Series.machine](FccHP/SeriesEach.lean) and [Net.choices](FccHP/NetChoice.lean) compile [variable-length words and gate columns](SERIES_PROOF.md). Series.ends produces the two outer sections and Series.factor checks the exact decomposition.

[Net.machine and Net.correct](FccHP/NetWriter.lean) give a polynomial-time single-tape machine for the [complete circuit description](NET_PROOF.md) given the instance and baseline.

[Keep.source and Keep.withFold](FccHP/KeepSource.lean) compute the [source circuit and baseline from the raw instance](KEEP_PROOF.md), optionally retaining the proposed fold. Run `python3 -B keep_check.py` for independent two-way tape tests. Keep.endPoints identifies the two transducers needed for the word and solution maps.

[Orbit.Plan.machine](FccHP/OrbitPlan.lean) realizes [bounded table iteration](ORBIT_PROOF.md). [GraphTape.machine](FccHP/GraphTapeMachine.lean) takes a single graph step as input. Run `python3 -B orbit_check.py` for the counter and controller tests.

[GraphRow.amplification](FccHP/GraphRowQueries.lean) needs [four slot addresses and sixteen mask bits](GRAPH_ROW_PROOF.md) per query group. [Template.loc and Template.accepts](FccHP/TemplateStep.lean) reduce the queries to one test and two formal endpoints. Run `python3 -B graph_row_check.py` for the independent checks.

[Indexed graph access and expander rotations](ROTATION_PROOF.md) are proved. Access.readers covers all five arrays. Occurrence.ranked and select_eq implement the exact numbering inside each fiber. [Rotation.certified](FccHP/RotationGlobal.lean) and [Rotation.equality_exact](FccHP/RotationEquality.lean) give both directions of the global and local permutations including actual seed generation, iteration bounds and padding. The fixed seed is built into the transducer as a constant table. No polynomial-time assumption about a supplied rotation remains.

[The full proximity amplifier](AMPLIFICATION_PROOF.md) now has a total polynomial-time machine. [Motion.machine](FccHP/MotionMove.lean) computes the normalized step, [Issue.writers](FccHP/IssueCompile.lean) computes the two query arrays, and [Limit.total](FccHP/LimitAmplify.lean) works on arbitrary bit strings. [Limit.tester](FccHP/LimitTester.lean) takes the encoded protected graph of a verifier circuit to the exact amplified tester. [Column.circuit](FccHP/ColumnNet.lean) also supplies the input graph writer given the costs of the numbered Boolean rules. Run `python3 -B amplify_check.py` for the small independent comparisons.

[GateTape.machine](FccHP/GateTapeAmplifier.lean) now computes the [protected verifier and amplified graph](PROTECTED_TIME_PROOF.md) from the serialized circuit. [CompareCost.planned](FccHP/CompareCostFamily.lean) starts from the raw source and a bounded query index, computing the [exact amplified threshold system](THRESHOLD_TIME_PROOF.md) with both rounding modes and overflow. Run `python3 -B protected_time_check.py` for the independent field, digit and packet checks.

[RepeatCost.planned](FccHP/RepeatCostSource.lean) generates [the complete repeated graph](GRAPH_TIME_PROOF.md) from the source, including occurrence splitting, matching triples, six graph columns and all copy indices. Run `python3 -B repeat_cost_check.py` to check occurrence order, empty levels and global endpoint numbers.

[HeightCost.shape](FccHP/HeightCostPackets.lean) computes the code tree dimensions. [WordPrint.word](FccHP/WordPrintWord.lean) serializes the exact binary instance given code bit access. [PathCost.encoder](FccHP/PathCostForward.lean) reduces the [entire forward time bound](PATH_TIME_PROOF.md) to a uniform one-level field calculation. PolyCost.stage now proves that hypothesis. Run `python3 -B path_cost_check.py` for height jumps and the path calculation.

[FieldTable.internal](FccHP/FieldTableInternal.lean) supplies [the exact field operations](FIELD_TABLE_PROOF.md) and port numbering at any internal code level by materializing both arithmetic tables. Run `python3 -B field_table_check.py` for comparison with the independent recursive implementation.

[PolyCost.encoder](FccHP/PolyCostForward.lean) gives a [total polynomial-time transducer for the entire instance map](POLYNOMIAL_TIME_PROOF.md) on valid sources. Run `python3 -B poly_cost_check.py` for the small coefficient and packet tests.

[ProbeCost.realize](FccHP/ProbeCostReadback.lean) reduces [the reverse time proof](RECOVERY_TIME_PROOF.md) to the exact witness vector, using the original circuit tape and polynomial-time point queries. Run `python3 -B recover_cost_check.py` to check the scan, comparison and coordinate conventions.

[Physical.actual](FccHP/PhysicalGraph.lean) gives [the decoded packing in polynomial time](PHYSICAL_TIME_PROOF.md). Run `python3 -B lookup_check.py` and `python3 -B packing_check.py` to compare probes, pruning and phase selection.

[CorrectCost.correction](FccHP/CorrectCostReceive.lean) proves [polynomial time for protected witness decoding](CORRECTION_TIME_PROOF.md). Run `python3 -B correct_cost_check.py` and `python3 -B protect_check.py` for independent comparisons.

[ProjectCost.projection](FccHP/ProjectCostProjection.lean) computes [the protected bits of the recovered packing](PROJECTION_TIME_PROOF.md). ProjectCost.realize gives both total machines at every fixed rational ratio above one, with exact agreement for all proposals on valid source instances.

## End-to-end result

[FccHP.apx_hard](FccHP/Hardness.lean) composes these realizations, output bounds, approximation transfer and effective factors. FccHP.fcc_certified includes the target verifier. FccHP.ptas_transfer proves that composing a hypothetical FCC scheme with the two transducers gives a source scheme. See [the certificate](CERTIFICATE.md) for the trust boundary.

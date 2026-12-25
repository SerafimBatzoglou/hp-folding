# Lean certification of unrestricted simple-cubic HP folding

**Certified.** [APXHardness.lean](CubicHP/APXHardness.lean) proves deterministic APX-hardness under PTAS reductions for one binary HP word on the unrestricted simple cubic lattice. The [certificate guide](CERTIFICATE.md) states the theorem directly on physical walks, traces the machine and mathematical proofs, and compares them with [the research manuscript](../CAMPAIGN.md). See the [master handoff](../STATUS.md) for the full history.

**Comparator accepted both [independent questions](Review/Statement.lean).** The [multi-kernel verification guide](Review/README.md) includes the four verdicts, the negative controls and instructions to reproduce them. See the [statement audit](Review/STATEMENT_AUDIT.md) to review the model separately from the proof.

## Replay

Use Lean 4.36.0 with the committed Lake manifest. Run from HPAPX/Lean. For a new checkout obtain the pinned packages and Mathlib cache with Lake. The normal checks are

    LEAN_NUM_THREADS=2 lake build
    LEAN_NUM_THREADS=2 lake env lean Audit.lean
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true Sanity.lean
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true Trace.lean
    LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose CubicHP

Audit.lean collects transitive axioms for all declarations originating in the imported CubicHP modules, including private and generated declarations. It also checks that each Lean source file directly under CubicHP contributes declarations to the root import. Only propext, Classical.choice and Quot.sound are accepted. Trace.lean follows local dependencies from the final theorems and checks the proof path. The last command replays the root and its dependency closure in a fresh Lean kernel. It is an additional replay using Lean's own kernel. No external checker is required. Parallel per-module replay exited with signal 11 in this checkout. Use one worker and the fresh option for replay. Sanity.lean checks literal examples of the walk, score, emitted word and traversal length, and prints the public definitions.

For an additional finite check with Python 3.10 or later, stream actual emitted single-strand words into a separate parser.

    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitPackets.lean | python3 -B check_packets.py

The parser reads the binary strings and reconstructs all three passes from run lengths. It checks the recovered requests against the input names and the two data words. It also checks that every name triple occurs exactly once for each of the four small parameter pairs. The 5,128 cases include 157,776 logical gates and 77,856 events. This checks single-strand semantics separately from the theorem proofs. It does not test the geometry of a fold.

Test witness correction on 72 inner blocks and 624 outer systems with

    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run TestWitness.lean

Cross-check both directions of a small instance of the [ratio interpolation](RATIOS.md) with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitRatios.lean | python3 -B check_ratios.py

Check the [binary source construction](BINARY.md) on mixed predicates, different occurrence counts and padded candidate strings with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitSource.lean | python3 -B check_source.py

Cross-check the [recursive expander construction](EXPANDERS.md) and the actual large constants with

    python3 -B check_expanders.py
    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitPorts.lean | python3 -B check_ports.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitExpanders.lean | python3 -B check_recursive.py

Cross-check the [bounded-occurrence conversion](BOUNDED_MACHINES.md) with the actual port count and adversarial decoder inputs.

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitBounded.lean | python3 -B check_bounded.py

Cross-check the actual field towers, label bits and concatenated witness decoder with

    set -o pipefail
    samples=$(mktemp)
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitTower.lean > "$samples"
    python3 -B check_tower_codes.py < "$samples"
    python3 -B check_tower_path.py < "$samples"
    rm "$samples"
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitTowerOps.lean | python3 -B check_tower_path.py arithmetic

The [tower proof](HOMOGENEOUS.md) uses homogeneous evaluation in place of a modulus search. The independent check uses Gaussian elimination to recover polynomial coefficients. The [path prototype](TOWER_PATH.md) uses generator operations on binary coordinates and sums the branches of the homogeneous expression.

Check the [circuit compiler and amplification step](AMPLIFICATION.md), [flat layouts](LAYOUT.md) and stack algorithms with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitCircuits.lean | python3 -B check_circuits.py
    python3 -B check_amplification.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitGameRows.lean | python3 -B check_gamerows.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitRounds.lean | python3 -B check_rounds.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitThresholds.lean | python3 -B check_thresholds.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitPins.lean layers | python3 -B check_layers.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitPins.lean | python3 -B check_pins.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitRecords.lean | python3 -B check_records.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitLayout.lean | python3 -B check_layout.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitMachine.lean layout | python3 -B check_layout.py machine
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitScale.lean | python3 -B check_scale.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitBest.lean | python3 -B check_best.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitRequests.lean | python3 -B check_requests.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitTape.lean | python3 -B check_tape.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitStack.lean | python3 -B check_stack.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitComparison.lean | python3 -B check_comparison.py
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitMachine.lean | python3 -B check_machine.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitFolds.lean | python3 -B check_folds.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitVerified.lean | python3 -B check_verified.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitNormalize.lean | python3 -B check_normalize.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitWalk.lean | python3 -B check_walk.py
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitGame.lean | python3 -B check_game.py

Run the decoder regression with

    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run TestDecoder.lean

The test uses actual compiled words of 1,051,078 letters. The bent and straight walks have proofs of self-avoidance and unit steps. Deliberately colliding names demonstrate why local equality alone cannot certify a triangle. The same positions with distinct B bits must fail the comparison.

Check [the slice decoder](SLICE_MACHINES.md) on 50 folds, all 65,536 search predicates on 16 pairs and all 4,096 four-slice lists on three elements with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitSlices.lean | python3 -B check_slices.py

Check [word generation and absolute addresses](WORD_MACHINES.md) on 21,845 supply traversals and eight complete instances with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitWoven.lean | python3 -B check_woven.py

Check [the code dimensions, first occurrences and path calculation](CASCADE_MACHINES.md) with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitCascade.lean | python3 -B check_cascade.py

Check [the tower arithmetic programs](FIELD_MACHINES.md) and full product layers with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitTowerBits.lean | python3 -B check_tower_bits.py

Check the [complete symbol and homogeneous evaluation programs](SYMBOL_MACHINES.md) by power-basis elimination and direct evaluation with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitForms.lean | python3 -B check_forms.py

Check the actual exterior connectors with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitRoutes.lean | python3 -B check_routes.py

The independent interval checker covers 4,319,910 P sites from all 36 ordered pairs of six strands, including self-joins. It checks the 450 pairs that may be simultaneous and rejects a planted revisit that preserves length and endpoints.

Cross-check the assembled threshold graphs and the actual packing restrictions with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitUnion.lean | python3 -B check_union.py

This checks every candidate triangle on a deliberately small union of 21 copies with 35 edges per type. It also tests a corrupted vertex tag.

Check the [weighted union machines](UNION_MACHINES.md) on complete binary tapes and large integer counts with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitWeighted.lean | python3 -B check_weighted.py

Verify regeneration and independently reconstruct the finite matching gadgets with

    set -o pipefail
    python3 -B make_patch.py | cmp - CubicHP/Torus.lean
    python3 -B make_patch.py tree | cmp - CubicHP/FaceTree.lean
    python3 -B check_patch.py

The three examples include repeated triples and 1,101 single-triangle deletions. Lean checks the tables and spanning tree from their definitions without relying on Python.

Check the actual matching triples on repeated literals and longer occurrence cycles with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitClauses.lean | python3 -B check_clauses.py

Parse the [matching tables](MATCHING_MACHINES.md) and check the decoder on arbitrary selections, including valid partial and perfect matchings. The optional `--patch` check feeds the perfect matchings to the graph checker and removes each triangle in turn.

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitMatching.lean | python3 -B check_matching.py --patch

Check the [glued graph machines](GRAPH_MACHINES.md) with two owner choices, repeated triples, complete masks and deletions with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -s 65536 -DautoImplicit=false -DwarningAsError=true --run EmitGlued.lean | python3 -B check_glued.py

Recover truth tables from the predicates compiled to clauses and verify implication counts and majority rounding with

    set -o pipefail
    LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false -DwarningAsError=true --run EmitTests.lean | python3 -B check_tests.py

Run the finite algebra check with

    python3 -B check_code.py
    python3 -B check_tower.py

The first script checks 105,158 small-field input sets and 40 evaluation matrix ranks using an independent Python implementation. A deliberate omission of the port must fail the lower bound on the zero input alone. The second script checks the [proposed explicit field moduli](TOWER.md), including all powers of two through degree 1024 over the binary field.

## Verified scope

* Model and Deficit define a binary list and an unrestricted injective walk in integer triples with six possible steps. Score counts ordered indices with a separation of at least two and the earlier index first. The incidence sum is twice that score. For a P-capped word, the defect is a sum of nonnegative local losses. The number of deficient sites is bounded by the defect.
* Syntax, Runs and Word prove the local word rules for the actual list compiler, including terminal padding and arbitrarily many long internal separators. The compiler accepts arbitrary lists of dimer counts. The result is P-capped, every P has at most one backbone H neighbor, every H has a backbone H neighbor, and a middle's two neighbors are terminals. Span and join lengths are checked.
* Slots encodes the six Boolean requests, clock, data, supply and idle programs. The six-slot partition is equivalent to the correct bit comparisons in either data order. The triple visit counts agree with the manuscript. Alignment across physical layers remains a separate obligation.
* Boxes bounds the number of lattice sites within max-coordinate distance r of a deficient H by the defect times (2r+1) cubed. A clean box only assumes saturation of its H sites.
* Face and Straight give a local proof of the triple rule in Section 1.4. If a saturated H exposes a direction, its other five neighbors are H. A lateral step preserves an exposed face because no missing neighbor can be shared. A terminal next to a middle points away from it, since any transverse normal would propagate to the middle. Two nonopposite outward normals would propagate to the same corner and contradict uniqueness. Hence the two terminal bonds of a clean middle are opposite. The converse identifying a neighboring radial terminal as a backbone neighbor is also checked. This local argument replaces sorting arbitrarily long paths in a box and needs only radius three.
* Slab and Passage classify every exposed column as thickness two or three, propagate to a transverse neighbor and identify the backbone passage. Bridge and Join prove the three-P route by excluding every lateral alternative with reservations on neighboring lanes. An HPPPH segment is witnessed with five word indices. The central P has no covalent H neighbor, distinguishing it from each outer P. Only word joins inside the clean margin are assumed ordinary.
* Links and Exceptions discharge this last condition away from the two end contacts per strand. Consecutive H positions are linked if adjacent or separated by precisely three P letters. Prefixing a run repairs the leading missing link, unless the join is a connector. Each connector introduces at most two exceptional H sites. Stack combines the proofs in **Spell.rigidity** for all compiled words and unrestricted folds. The zone has size at most (defect + twice the number of strands) times 9 cubed for the local rule. This count marks individual exceptional sites. Any use of entire end runs requires the corresponding enlargement of the margin.
* Instance and Size define **Graph.word** and give the count and length bounds for every balanced tripartite graph with supplied name streams. With g edges per type and m gates per nominal strand, the proof gives gm through 1000gm H letters for positive packet counts. The word length is at most 1 + 6g times (78(m+1) + 10000(g+m+10) + 1). The seed zone of radius r has volume at most (defect + 12g) times (2r+1) cubed.
* Gates and Mirror give the discrete slab trace classifications and a general contradiction for neighboring intervals with false passes. The trace lemma has a physical application. The physical interval proof uses the same comparison directly on finite tracks.
* Motion, Ray, Index and Width start from word indices and clean neighborhoods and derive signed walks through physical slabs. Finite observations let the proof handle a reversal before the far triple becomes visible. Direct and Detour force the lane displacements. The latter uses actual covalent dimer pairs to prove that the first and last lanes differ.
* Offsets, Locate and Physical assemble these results in **Graph.physical**. The statement quantifies over all the compiled gates of every graph word in both reading directions. Read [the physical proof](PHYSICAL.md) for the exact interpretation and the radius-50 loss. Parity checks the global coloring and the strand spans and offset parities.
* ReverseLocate, Address and Incident prove the converse **Spell.face_read**. Every ready physical triple face yields a gate occurrence in the actual list. The address of any middle is unique. Intervals, Turns, Roles and Interior recover both turns of its supply interval when the gate has one dimer, prove the bound of 2K levels and determine its parity and surrounding twos for positive bit width. See [the proof note](PHYSICAL.md).
* Track, PairedTurns, Pose, StraightTrack, SupplyWindow, Lane and Forced prove **Graph.exact_gates**. The proof excludes width one and width four in the actual walk away from a single seed zone of radius 100K+101. It proves a width for every triple face and all dimer bonds for each directed gate. The four-dimer switch includes the two inner lateral pairs.
* Twin, Early, EarlyPosition and Inner recover an actual directed four-dimer switch from a lateral bond on an inner face. Lateral, Centers and Persistence prove **Graph.persistence** outside a zone of radius 100K+130. Visit and Returns prove **Graph.center_iff_return** for every triple occurrence without any neighborhood assumption. See the [proof from an arbitrary dimer](PHYSICAL.md#recovering-an-arbitrary-inner-bond).
* Census, Catalog and Roster prove the exact four-to-one count on absolute middle indices, including at defects. Incidence bounds the number of black triples with multiple owners by the number with none. Wait, Beside and Coverage prove **Graph.coverage** for all black triples ready at radius 164K+132 and **Graph.multiple_bound** for all folds.
* Clear, Cross, Transit, Pivot, LeafAction and FiveLane prove **Graph.five_lane**. Every clear center has four uniquely owned transverse leaves. At each gate all five lanes go straight or one data switch forces the two outer reflections and two straight leaves. **Graph.two_box_cost** bounds the second marked volume plus four end packets per supply strand. The proof note [gives the details](PHYSICAL.md#exclusive-ownership-and-switches).
* ClockPattern, PacketIndex, ClockRead and Decode prove **Compares.decode** for every positive bit width. Actual list reads with matching widths and exact hit partitions force forward packet boundaries and all three bit string comparisons.
* Layout, Sheet, RowAddress, Occurrence, Reference, Survival and Reuse locate actual supply returns and prove **Graph.survival** and **Graph.UsesStart.unique**. The loss bound now counts packets. A data packet start beside a clear return is exclusive to its supply packet. See [the packet proof](PACKETS.md) for the proof.
* Reflect, Wings, RowOffsets, RowRange, Spoke and RowFrame locate both supply leaves beside their common return. Outer, Exclusive, FourLeaves, Provenance and PacketRows prove **Graph.packet_rows** with two actual data occurrences at every level of every surviving packet. The [geometric argument](PACKETS.md#geometry-at-every-level) includes the extra clearance for an arbitrary competing supply.
* Step, Anchor, Transfer, Advance and Corridor prove **Graph.packet_path**. The center advances in a fixed direction through all K prescribed gates, with an exchange exactly at each supply hit. The [packet proof](PACKETS.md#one-path-across-all-k-gates) covers the change of interval.
* Travel, Seat, PivotSeat, SplitGate, Reader, Carry and Follow prove contiguous reads on fixed edge occurrences in either direction. Comparison and LocalDecoder prove **Graph.local_decoder** for the actual single word, with both injections and all three packet equalities. See [the local comparison theorem](PACKETS.md#local-comparison-theorem). The witness selection uses classical choice.
* Indices, Scan, ReturnScan and PacketId compute canonical word indices. Extract and Extraction prove the same loss bound for the actual finite function **Graph.extract**. Locations and Locality prove the injection and spatial bounds for the coding references. See [the extraction proof](EXTRACTION.md).
* Packing, BestSlice, Flags and Recovery prove that **Graph.recover** always gives an edge-disjoint triangle packing, even with arbitrary names. **Graph.recovery** and **Graph.recovery_scaled** bound its loss under explicit separation and flag hypotheses. See [the averaging proof](EXTRACTION.md#from-decoded-packets-to-actual-edge-disjoint-triangles).
* Collision, Lift, BoxCount, NearCollision, Separation and Budget prove **Code.Certified.step** for an arbitrary expanding symbol map. The [local counting proof](CODING.md) gives the exact loss, multiplicity, volume and scale hypotheses.
* Streams, Numbering, Rename and Blocks instantiate the descent on the actual fold. Chain and CodedRecovery prove **Code.Chain.flags** and **Code.Chain.recovery**, giving the bound with 192 in place of 648 for any [valid code chain](CODING.md#from-the-roots-to-the-word).
* Exponential, Scales, ScaleGap, Cascade, Height, CodeSize, Names, ExpansionLoss and CodedWord instantiate the hierarchy, prove the scale and size bounds and compute the root labels and expansions. **Graph.coded_recovery** requires only the raw image inequality about the supplied symbol maps, the degree bound and a sufficiently large parameter. See [the numerical proof](CODING.md#scale-selection-labels-and-the-actual-encoder).
* Specialize, FieldTests, ImageCount, Mask, PowerTable, Residues and PolynomialCode prove **Code.polynomial_image** over finite fields by a Vandermonde determinant and interpolation. FiniteMaps and CodeExistence prove **Code.local_codes** and **Code.recovery_exists**, with a single family chosen before all graphs and unrestricted folds. [The proof](CODING.md#the-polynomial-image-theorem) uses classical choices of finite-field data. It proves mathematical existence without a uniform runtime guarantee.
* Core, Trace, Bar, Connect, Strips and Shuttle prove the exact labeled paths and partition of a switch. Program, Requests, Crew, Event, Board, Install and Assemble join arbitrary intervals from the compiler. Rows, Footprint, TriangleWalk, FreeTips and CrossWalk prove **Graph.cross_walk** for every matched triangle, including joint self-avoidance and clear rays for the exposed tips. See [the forward proof](FORWARD.md).
* Tile, Neighbors, Margin, Patch and Protected prove the patch boundary estimate. Mass, ConstantCost, TotalMass and AllMiddles count H letters and bound the number of HHH middles. Hydrophobic, ContactBudget, Planes, Profile, Filled, StackScore and PatchDeficit prove **Graph.loaded_deficit** conditional on H occupancy in the matched tiles. See [the quantitative argument](FORWARD.md#counting-the-actual-nonconsecutive-contacts).
* Park through Placement prove **Graph.placement**, a disjoint placement of all six strand groups for any packing, in compiler order. ToFold, Tips, Spaced, Wiring, ChainWalk and Threaded prove **Graph.forward_of_routing**. See [strand placement and assembly](FORWARD.md#from-a-packing-to-all-strand-interiors).
* Segment, Arm, Wing, ArmOrder, Overpass, OverpassApart, RailRank, Slack, Link, LinkApart, PaddedBox and LinkClear prove [exterior routing](FORWARD.md#routing-the-exterior-connectors). Forward proves **Build.canRoute** and **Graph.forward** for the actual single word, with no outstanding geometric hypotheses.
* Optimum proves feasibility and attainment for every word. **Approx.budget** gives the exact first deficiency comparison in manuscript Section 5.3 for rational ratios, with an arbitrary feasible comparison fold.
* FoldLoss, PackingLoss and GraphTransfer establish [the quantitative transfer](FORWARD.md#approximate-folds-and-the-recovered-packing). **Code.transfer_exists** uses one family for all graphs and folds. The decoder misses a fraction at most $(10^{50}+192\Delta)r^{28}(2^{-r}+j/g)$, where the comparison packing misses $j$ triangles.
* Calibrate, Squeeze, Weights and ComponentMass prove the explicit size and accuracy estimates. UnionGraph through GoodCopy construct the disjoint union, prove additive losses and find a copy with sufficiently small loss. ThresholdWord proves **Threshold.at_threshold** for the single word. Graded through ThresholdGuarantee give [conditional solution transfer](THRESHOLDS.md) for maximization and minimization. **Threshold.guarantee** requires a source with recovery for each test.
* Torus through MatchingSource prove **Patch.source**. The [glued graph construction](MATCHING.md) reduces the remaining graph hypothesis to bounded three-dimensional matching with solution recovery. A smaller patch and a one-part count give $g\le168n$ and $a\le4j$.
* Clauses through FormulaReduction prove **Clause.guarantee**, including the computed occurrence permutation, perfect matching, degree and rounding with $f\le Ba$. The [clause proof](CLAUSES.md) now takes only the formulas with recovery as the source hypothesis.
* SplitData through ThreeReduction prove occurrence splitting, exact padded implications, majority rounding and extraction with local expansion assumptions. Predicates through TestReduction prove the Boolean constraint conversion. Tester, TesterSource and TesterReduction prove **Constraint.from_tester**. [The tester proof](TESTER.md) explains each external hypothesis, both coding tasks and the quantitative composition.
* InnerCode through WitnessReduction supply the [witness code](WITNESS.md) in **Witness.from_tests**. The radius is strictly below $1/32$ with length less than $64d^2$. The inner scan and the two linear solves are executable given field operations and binary labels.
* Interpolate through RatioReduction prove **Ratios.guarantee** for [one invertible function](RATIOS.md) of rational factors greater than one. The order isomorphism **Ratios.ratioIso** is fixed before the requested ratio or instance.
* Alphabet through BinaryReduction give **BinarySource.guarantee** for [bounded binary candidates](BINARY.md). The input assumptions now use one expander family on all sizes and tests with finite-alphabet auxiliary variables. The actual reduction constructs Boolean tests, the occurrence edge lists and witness representations.
* MeanSquare through ExpanderReduction prove **Mix.family_ok** for the [explicit expanders](EXPANDERS.md). **BinarySource.from_assignment_tests** no longer requires an expander family as a hypothesis.
* QuadraticStep through ExplicitReduction prove **Tower.guarantee** with [uniform field arithmetic](HOMOGENEOUS.md), given finite-alphabet assignment tests for the stated threshold predicate. The word and solution functions now name the actual field codes. The construction uses pair coordinates and homogeneous polynomials, bypassing the optional modulus formula in [TOWER](TOWER.md).
* Amplifier through AmplifyConstants prove **Amplify.guarantee** for a [second route](AMPLIFICATION.md). It takes threshold circuits and a constructive one-step amplifier. Iterating to exact recovery and translating gate circuits are proved. The specialized theorem below supplies that amplifier.
* BitCost through GameCompiler prove **LongCode.Game.compiled_error** and **LongCode.Game.complete_compile**. The [ten-query reduction](AMPLIFICATION.md#step-3-a-ten-query-test-for-an-arbitrary-two-label-relation) converts every nonempty family of binary constraints to ternary Boolean tests. The loss multiplier is independent of the alphabet.
* PortGraph through Normalizer prove **PortWalk.System.sound** and **Amplify.Normalizer.amplifier**. [Variable-length amplification](AMPLIFICATION.md#lean-proof-of-step-2) uses the exact incoming ports, independent lengths, plurality and a conditional variance recurrence. The resulting constructive amplifier uses the occurrence normalization proved next.
* FullPorts through NormalizeFixed supply the occurrence port permutation, symmetrization, contraction, averaging and rounding of [step 1](AMPLIFICATION.md#lean-proof-of-step-1). **CircuitTransfer.recovery** gives exact witness recovery for arbitrary satisfiable ternary systems. **CircuitTransfer.guarantee** gives the geometric transfer. It takes a bounded source approximation, bounded candidates and exact threshold circuits. All error amplification, coding and geometry are proved internally.
* DirectionBits through BitTransfer prove **Direction.guarantee** on binary inputs and binary solutions. TransferWidth and TransferPolynomial exhibit one polynomial for all target word and solution lengths at a fixed number of thresholds. See [the binary HP proof](BINARY_HP.md).

* MachineTask through CheckTransfer define **Machine.APXHard** using finite-support Turing machines and prove the [bounded simulation](MACHINES.md). The circuit builder uses the actual TM0 transition function, a shrinking tape window and a quadratic gate bound. **Machine.correct** and **Machine.lengths** assume polynomial machines for the padded threshold tests. **Machine.threshold_implication** also requires the effectiveness proofs for the maps.
* WireSplice through SourceTransfer prove **Machine.Hardware.transfer**. The [direct circuit compiler](MACHINES.md#direct-simulation-of-the-original-apx-machines) uses the source feasibility and value machines, handles every length flag and proves one polynomial bound on gate count. Correctness and polynomial output lengths now require just the APX witness.

* TrimMarker through StackReduction prove [a compiler for timed stack programs](STACKS.md). **Machine.Stack.effective** discharges all six machine fields given four programs, including uniformity on variable ratios and polynomial time for each fixed ratio. The two ratio programs are now proved below.

* StackSplit through StackSource prove the [stack computation rules](STACKS.md#pairing-conditional-calls-and-iteration), both **Machine.Stack.poly_iff** and **Machine.Stack.computes_iff**, and calls to the three source algorithms on their valid input domains. The value algorithm can be partial off the feasible domain.

* StackUnary through StackPrograms prove [both ratio machines](RATIO_MACHINES.md), including the inverse search and canonical binary output. **Machine.Stack.transfer** adds these machines to the correct maps and size bounds. **Machine.Stack.of_programs** reduces the outstanding theorem to the word and solution programs.

* StackIndex through StackAccessors prove [binary comparison, ordered selection and the reduction to two indexed computations](INDEXED.md). **Machine.Stack.of_accessors** assumes programs for one HP letter and one recovered candidate, each with a presence bit. The full candidate count is bounded by the existing output polynomial.

* StackCarry through StackSetup prove [the scaled cutoffs and arithmetic inputs to the circuit generator](SCALED_SCORES.md). **Machine.Stack.Scale.setup** keeps the source seed score and the scaled quotient in binary. **Machine.Stack.Scale.advance_gate** and **interpret_gate** provide the comparison truth tables.

* WireLayout through LayoutThreshold prove [exact layout of the direct threshold circuits](LAYOUT.md). **Wires.Layout.family** identifies every gate and the output, **budget** gives the gate count bound and **constraints** gives the three addresses and predicate of every compiled row.

* StackRecords through StackCompileSource prove [binary table generation, constraint compilation and assignment projection](TABLES.md). **Machine.Stack.Layout.compile_machine** and **projection_machine** run in polynomial time on arbitrary encoded circuits and their assignments. **threshold_compile** separates the remaining flat block generation from the proved compiler.

* LayoutPosition through StackFamilyRows prove [the exact size and wire number formulas](PINS.md). **Machine.Stack.Pins.row_count** and **result** compute the complete circuit metadata. **Machine.Stack.Pins.all_thresholds** gives all unamplified ternary systems given the single indexed gate program.

* StackFlatten through StackDevice prove [generation of complete bounded simulation circuits](SIMULATION_GATES.md). **Machine.Stack.Pins.simulate** covers the actual paired source tape, variable prefix, initial and transition layers, and output symbol at every valid cell.

* LayoutSeries through StackRetrieval prove [generation of all unamplified threshold systems and recovery from an arbitrary assignment](THRESHOLD_MACHINES.md). **Machine.Stack.Pins.table_fast** and **candidate_fast** supply the actual source algorithms in both directions. **Pins.reader** discharges the gate hypothesis.

* StackCeiling through StackAllSizes prove [the amplification runtime reduction and the actual dimension machines](ROUND_MACHINES.md). **Rounds.full_shape** and **source_shape** compute both counts after all rounds. **Rounds.iterate** and **Pins.fixed_programs** require polynomial machines for a single round including its assignment map.

* StackFinite through StackFixedRound prove [long-code compilation and decoding, walk algorithms and occurrence voting](GAME_MACHINES.md). **Games.compile_machine** and **Games.decode_machine** are unconditional on encoded two-query games. **Rounds.fixed_step** and **Rounds.all_rounds** reduce both directions for the actual amplifier to **Rounds.Local Normalize.fixed**.

* StackLocate through StackAmplifiedFamily prove [the actual deterministic amplification machines](AMPLIFIER_MACHINES.md). **Rounds.lookup** supplies normalized port access and **Rounds.amplification** combines both polynomial-time machines with the exact recovery theorem. **Pins.source_machines** includes every amplified threshold system and the reverse source candidate program for all APX witnesses.

* StackForms through StackBoundedFamily prove [bounded-occurrence compilation and arbitrary-assignment decoding](BOUNDED_MACHINES.md). **Forms.reduction** includes both machines, the occurrence bound, completeness and the bound on failed predicates. **Pins.signed** provides the exact signed formula for the matching construction and **Pins.bounded_source** gives the forward and reverse programs on the original source inputs.

* StackOccurrenceOrder through StackMatchingFamily prove [the matching machines](MATCHING_MACHINES.md). **Triples.reduction** combines polynomial-time generation and decoding, degree six, completeness and the bound on failed ternary tests. **Pins.matching_source** generates all balanced matching systems and recovers a source candidate from any selection for one of them.

* StackPatchPlace through StackGraphRecovery prove [the glued graph machines](GRAPH_MACHINES.md). **Patches.reduction** combines both polynomial-time programs, the size and degree bounds, perfect completeness and the matching deficit bound. **Pins.graph_source** generates the exact threshold graphs and recovers the original candidate from any triangle mask for one graph.

* StackCounts through StackUnionBridge prove [the weighted union machines](UNION_MACHINES.md). **Pins.union_source** gives the single graph and the complete candidate table from an arbitrary union mask. **Pins.of_graph_programs** reduces APX-hardness to the uniform graph word and extraction programs in **Coded.Programs**.

* StackSigned through StackCheckedFold give [the HP verifier](WALK_VERIFIER.md). **Walks.verification** proves polynomial-time feasibility and value on the machine task. **Walks.access** supplies signed coordinates of accepted walks. **Coded.of_checked** reduces APX-hardness to word generation and extraction from valid folds.

* StackMaskCard through StackSliceBridge prove [geometric extraction from the layout](SLICE_MACHINES.md). **Slices.recovery** computes the exact mask including first-match order and tie handling. **Coded.of_layout** reduces APX-hardness to emitting the word and computing its layout.

* StackRowLists through StackTagBridge prove [the word and address machines](WORD_MACHINES.md). **Weave.generate** and **Weave.layout** construct the single binary word and calculate the exact data and return indices from the dimensions and endpoint bits. **Coded.of_tags** leaves the explicit code computations.

* StackCodeHeight through StackSymbolBridge prove [the dimension, root and path programs](CASCADE_MACHINES.md). **Coding.dimensions** computes the packet count and width. **Coding.name_eq** identifies the single-path algorithm with the full expansion. **Coding.of_symbols** leaves the local field calculation.

* StackTowerPairs through StackTowerIterates prove [the field programs](FIELD_MACHINES.md). **Quad.compute** gives uniform evaluation for bounded four-child recursion. **BinaryTower.multiply**, **extension_law** and **powerFast** cover the actual binary tower product and repeated squaring. **adjusted** relates division in the homogeneous expression to the inverse generator loop.

* StackFormBits through StackTowerSymbolProgram prove [the complete symbol program](SYMBOL_MACHINES.md). **BinaryTower.evalBits** identifies the tape recursion with the homogeneous chart. **BinaryTower.symbols** supplies all port, evaluation, padding and level computations for **Coding.of_symbols**.

* [APXHardness](CubicHP/APXHardness.lean) concludes **Machine.unrestricted_cubic_hp_apx_hard**. **Machine.unrestricted_cubic_hp_certificate** includes the target verifier. **Machine.unrestricted_walk_transfer** makes the implication on unrestricted physical walks explicit.

## Scope of the result

The APX-hardness proof is complete in the stated [machine model](MACHINES.md). Some intermediate theorems above describe conditional interfaces, with their inputs supplied in later modules. The separate [fixed NP-hard gap](../GAP.md) uses a PCP theorem and remains outside this certificate. The conditional assignment-tester construction and its witness verifier are unused in the certified route. Independent expert review is pending.

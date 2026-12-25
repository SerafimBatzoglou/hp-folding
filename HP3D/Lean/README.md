# Lean verification of the FCC three-quarter approximation

**Proved in Lean and independently checked by [Nanoda](NANODA.md).**
[HP3D.three_quarters](HP3D/ThreeQuarters.lean)
proves [HP3D.ThreeQuarters](HP3D/Target.lean) with no hypotheses.
It gives a single algorithm valid at all lengths. The
[fixed-block proof](FIXED_BLOCKS.md) adapts the
[mathematical argument](../THREE_QUARTERS.md) to use two
bounded-run searches.

The [proof summary and verification record](VERIFIED.md) describes
the two searches and the audit. The formal theorem establishes
existence in a specific computation model. The Python solver
uses a different search over scales and was tested separately.

## Statement

The input has one bit per residue. The output has four bits per
nearest-neighbor move. The first two bits detect zero in coordinates
one and two, and the other two specify the signs in increasing order
of the two nonzero coordinates. The initial position can be set to
zero by translation. [Encoding](HP3D/Encoding.lean) proves that equal
outputs have identical position differences and scores. The
[model](FccHP/Model.lean) allows any initial position on the even-sum
lattice. It requires injectivity and all backbone steps, and counts
each nonconsecutive nearest-neighbor H pair once.

The time requirement is a deterministic finite-support single-tape
TM0 with a polynomial step bound in the input bit length, using
the pinned lean-np-complete definition. This rules out hardwiring
an answer for every length or freely querying an optimizer.
The score requirement is the integer inequality
`3 * other.score ≤ 4 * (solve w).score` for every competing
fold of the same word, including words with zero optimum.

[Paper.Statement](HP3D/Paper.lean) restates these requirements
using a finite state type, a halt tape, squared Euclidean distances
and one set of index pairs. [The equivalence proof](STATEMENT.md)
covers both directions. In particular it removes the unrestricted
ambient state type allowed by the finite-support interface,
preserving the exact number of steps. It also proves that the
output fixes the positions once the first site is set to zero.

## Reproduction

Run in HP3D/Lean with elan and the [pinned Lean version](lean-toolchain).
On a new checkout run `lake exe cache get` for the mathlib cache.
The local proof sources include the certificates. Verification
does not require Python, C++ or the original discovery programs.

```sh
export LEAN_NUM_THREADS=2
lake build
lake env lean -j2 Audit.lean
```

Expect a long first build. Lake can reuse completed modules if
interrupted. Rerun the same commands with the build directory
intact. For the statement alone, `lake build HP3D.Paper` checks
the equivalent formulations without building the strip certificates.

The package treats warnings as errors. [Audit](Audit.lean) checks
the axiom dependencies of every local declaration and requires
coverage of the local source files. A second check walks the actual
kernel dependencies from every local declaration, independently of
cached axiom lists. Only propext, Classical.choice and Quot.sound
are allowed. The traversal starts at `HP3D.three_quarters_machine` and checks
that all 113,974 individual strip links occur in its dependency
graph. It then adds every other local declaration, including
earlier milestones and alternative proofs.

The [Nanoda replay](NANODA.md) accepted all four public roots and
all 555,567 exported declarations on 2026-12-23. The unmodified
Nanoda 0.4.33 library ran with a resumable dispatcher. For twelve
checks it [adjusted the unfolding order](NANODA.md#recovery-from-stack-overflow)
of transparent definitions. The [acceptance receipt](NANODA_ACCEPTED.json)
and [final checkpoint](NANODA_PROGRESS.json) cover all 113,974 links.

## Proof map

1. [Windows](HP3D/Windows.lean) and [Counts](HP3D/Counts.lean)
   turn the physical FCC boundary identity into sums of local
   counts. [Gaps](HP3D/Gaps.lean) proves the exact identity on
   words starting and ending in H. [Segment](HP3D/Segment.lean)
   restricts arbitrary folds and proves invariance under deleting
   P tails. [Charged](HP3D/Charged.lean) proves the parse and print
   functions inverse and [CHARGED (1)](../CHARGED.md) for all words.
2. [Fixed blocks](FIXED_BLOCKS.md) proves that uniform local
   estimates suffice for a fixed-size search. The
   [reduction](HP3D/Reduction.lean) joins both branches and
   proves the target conditional on four results.
3. [Enumeration](HP3D/Enumerate.lean) and [selection](HP3D/Select.lean)
   give deterministic optimizers for both bounded-turn classes.
   For input length n and fixed budget b, try all
   `(12*(n+1))^b` integers. The low digit picks a direction,
   the next a length between zero and n. Repeat b times.
   An empty run provides padding and may use any valid direction.
   Hence the lists of length b cover every eligible path. Check
   length, self-avoidance and, in bridge mode, slab membership.
   Rank invalid paths at zero and valid paths at one plus score.
   A straight line is always eligible. Keep the last maximum.
4. [Optimizer time](HP3D/ScoreTime.lean) proves a single-tape
   polynomial bound for the actual output of each search. The
   [compiler rules](HP3D/Cost.lean) use one fixed parameter value.
   [Tabulation](HP3D/Tabulate.lean) bounds the length of every
   intermediate concatenation by the iteration count times the
   largest piece. Each piece has a polynomial bound in the source
   and unary index lengths. [Decoding](HP3D/Motion.lean) emits the
   path with arbitrary fixed codes for the steps. Choosing coordinate
   sign bits yields [positions](HP3D/Coordinates.lean) by subtracting
   counts. The resulting [tests](HP3D/Feasible.lean) cover collisions,
   heights and the twelve neighbors. Enumerate both H indices in
   the physical score, and rank by the checked merit. The winner
   index fits in the search count. The final output omits the
   virtual first step.
5. [SearchTime](HP3D/SearchTime.lean) is proved. For rank j
   [count](HP3D/Cuts.lean) the positions with at most j H's
   through that position and at least one H at or after it.
   This locates the start of the next H, or the end of the
   core if no next H exists. [Assembly](HP3D/Assembly.lean)
   proves the slices reproduce the recursive stack. The timing
   proof covers the small-H branch and the choice between the two
   branches. Thus `geometric_reduction` needs only three hypotheses.
6. [BoundedTurns](HP3D/Turns.lean) is proved. The
   [routing proof map](ROUTING.md) explains the exact fallback,
   following [SHELLS](../SHELLS.md) with shifted tilings. The
   endpoint here is `HP3D.two_estimates`.
7. [Halo](HP3D/Halo.lean), the signed k = 11 instance of
   [HALO](../HALO.md), is proved. The [specialized certificate](K11.md)
   includes all cell and site tests. The eight Stars modules use
   kernel reduction and can take several minutes on first build.
   This gives `HP3D.after_upper : Homogeneous → ThreeQuarters`.
8. [Constructive bound](LOWER.md). The geometric edge accounting,
   movable-layer layouts and CORE_BAND rates 33 and 34 are proved.
   [LayerOffers](HP3D/LayerOffers.lean) includes a local gain
   for at least two-thirds positive gaps. The [limit argument](LIMIT.md)
   reduces Homogeneous to excluding a single limiting profile.
   [SlideAll](HP3D/SlideAll.lean) proves the two-scan SLIDE
   polynomial including all three families of repair credits.
   [Payments](PAYMENTS.md) derives the cancellation and edge
   accounting through VACANCY, the additional SPAN diagonal,
   FORCED edge credits and the ENDCAP physical changes.
   [EndPrice](HP3D/EndPrice.lean) proves the ENDCAP polynomial.
   [SideRatesFull](HP3D/SideRatesFull.lean) finishes the full sheet
   bound through exchanges, even streaks, transfer chains, shifted
   bypasses and side repairs.
9. [Graph](GRAPH.md) proves the 346-term sheet estimate and
   identifies the eleven affine inputs on the joint circulation
   with 784 vertices and 2,621 arcs. At this step
   [Compact.conclude](HP3D/CompactGoal.lean) needs the remaining
   affine layouts and a score comparison on these circulations.
10. The [run estimates](RUNS.md), [depth family](DEPTH.md) and
    [skew layouts](SKEW.md) reduce the run offers to two strip
    inequalities. The [strip proof map](STRIP.md) covers the
    physical row catalogue, its gap patterns, and the cost of
    joining neighboring layouts. Its row modules build in order
    to keep memory use bounded. [StripSixProof](HP3D/StripSixProof.lean)
    proves 36 and 37. A second [six-class calculation](REFINED_SIX.md)
    proves 35. [RefinedGoal](HP3D/RefinedGoal.lean) joins all three
    to the limiting comparison. [CompactResidual](HP3D/CompactResidual.lean)
    collects necessary conditions for a deficient limit. The
    [merge estimate](HP3D/CompactMergeGoal.lean) covers at least 1/8
    matches per H. A [quadratic correction](HP3D/CompactAdjustedGoal.lean)
    recovers the 37 original shortfalls above 1/20. The
    [slot comparison](HP3D/CompactSlotGoal.lean) lowers the cutoff to
    1/10. The [paired cubic](HP3D/CompactPairedGoal.lean) lowers
    it to 3/40. The [four interval proofs](HP3D/CompactFourGoal.lean)
    lower it to 1/20. [ClearGoal](HP3D/CompactClearGoal.lean)
    confines the exception for offer 32 to G < .204 and
    [ClearLower](HP3D/CompactClearLower.lean) includes all 132
    slot products. [MiddleGoal](HP3D/CompactMiddleGoal.lean) removes
    .190 ≤ G ≤ .325 on the original shortfall branch.
    [NarrowGoal](HP3D/CompactNarrowGoal.lean) eliminates the entire
    [exception](GRAPH.md#l186-two-new-certificates-for-the-exception)
    for offer 32. [SixPlans](HP3D/CompactSixPlans.lean) proves the
    342-product estimate on all seven remaining bands, for
    both the full and short versions of the estimate.
    [SidesGoal](HP3D/CompactSidesGoal.lean) covers both short shifts,
    making the excluded interval [.187,.335].
    [ScanMass](HP3D/CompactScanMass.lean) proves the joint 67-pattern
    decomposition with all seven run constraints on arbitrary flows.
    [ScanRecover](HP3D/CompactScanRecover.lean) reconstructs the
    26 score coordinates from ten common masses and fifteen
    deviations. [ScanTables](HP3D/CompactScanTables.lean) verifies
    the signed prices and individual pattern comparisons for
    all six small-match tables. [Scan.Band.compare](HP3D/CompactScanBands.lean)
    supplies the six final cubic bounds. All six [signed matrix
    comparisons](GRAPH.md#l205-converting-the-graph-bounds-to-the-signed-matrix)
    are checked. The [polarization proof](GRAPH.md#l207-comparing-cubics-in-the-original-flow-variables)
    gives [VertexA.complete](HP3D/CompactVertexAComplete.lean)
    together with [VertexC.complete](HP3D/CompactVertexCComplete.lean),
    [VertexD.complete](HP3D/CompactVertexDComplete.lean),
    [VertexE.complete](HP3D/CompactVertexEComplete.lean),
    [VertexF.complete](HP3D/CompactVertexFComplete.lean) and
    [VertexG.complete](HP3D/CompactVertexGComplete.lean),
    including comparison with the original sheet estimate.
    All six expansions are nonnegative.
    [Pattern.close](HP3D/CompactPatternTable.lean) reduces the
    eight larger-match tables to explicit hypotheses. The two
    [group cubics on A](GRAPH.md#l212-valid-factors-and-both-group-cubics-on-a),
    the [three cubics on C and D](GRAPH.md#l214-three-more-cubics-and-the-symmetric-pair-checker)
    and the cubics on [E](HP3D/CompactFullEValid.lean),
    [F](HP3D/CompactFullFValid.lean) and
    [G](HP3D/CompactFullGValid.lean) pass their final coefficient
    and factor checks. [Individual and pattern prices](GRAPH.md#l217-individual-prices-and-the-pattern-inequalities)
    have general integer tests. [FullA.complete](HP3D/CompactFullAComplete.lean)
    proves the larger-match score comparison on A from the
    two tables meeting at .015. [Reproduction](GRAPH.md#l218-exact-larger-match-comparison-on-a)
    includes independent checks of all prices and graph arcs.
    The larger-match comparison also holds on
    [C](HP3D/CompactFullCComplete.lean), [D](HP3D/CompactFullDComplete.lean)
    [E](HP3D/CompactFullEComplete.lean), [F](HP3D/CompactFullFComplete.lean)
    and [G](HP3D/CompactFullGComplete.lean).
    [Scan.after_acdefg](HP3D/CompactScanThroughG.lean) finishes the
    comparison for every profile. Its only remaining assumptions
    are the two base strip tests and six binary strip tests.
    [Train.eight](HP3D/StripEight.lean) reduces these to a
    [common finite proof format](STRIP.md#l225-a-common-finite-proof-format-for-the-eight-remaining-tests)
    with one five-flag charge for each test.
    [Ordinary-row BURST](BURST.md) proves offer 3.
    [Burst.Witness.paid](HP3D/StripBurstPaid.lean) checks all
    1,082 blocks and the 256 restart references.
11. The [seven additional strip estimates](FLEX.md) use extended
    physical moves. [Packed.finish](HP3D/StripFlexTarget.lean)
    proves that their seven graph certificates and the BURST
    payment suffice for the full statement.
    [Packed.after_burst](HP3D/StripFlexAfterBurst.lean) uses
    the payment, leaving seven graph hypotheses. That file
    also gives a standalone finite score theorem for offer 3.
    [Packed.after_7](HP3D/StripFlexAfter7.lean) uses all 637
    links for offer 7. [Packed.after_19](HP3D/StripFlexAfter19.lean)
    uses all 1,107 links for 19. [Packed.after_6](HP3D/StripFlexAfter6.lean)
    includes all 8,496 links for 6. [Packed.after_5](HP3D/StripFlexAfter5.lean)
    includes all 10,890 links for 5. [Packed.after_2](HP3D/StripFlexAfter2.lean)
    uses all 15,335 links for PLAIN. [The base score formulas](HP3D/StripFlexBase.lean)
    also express the two basic estimates directly in terms of gap
    counts and adjacent pairs. [Packed.after_20](HP3D/StripFlexAfter20.lean)
    uses all 15,907 links for 20. [Packed.after_1](HP3D/StripFlexAfter1.lean)
    uses the [79 parts of STEEP](HP3D/StripFlex1Paid.lean), covering
    60,520 links. In each graph the proof checks the start table,
    closure at all 256 roots and every numerical link between blocks.
    This discharges all hypotheses.
12. [ThreeQuarters](HP3D/ThreeQuarters.lean) exposes the result
    against every competitor and against the attained optimum.
    Applying [Paper.statement_iff](HP3D/Paper.lean) proves the
    formulation with explicit coordinates, a finite control
    state set and the output tape at halt.

## Provenance

The eight files in FccHP are unchanged from HPFCCAPX/Lean/FccHP
in the same project's FCC hardness branch at
`1ba1a8de02489840e5e240553fde508ae0712c08`. They provide only
geometry, incidence counting and existence of an optimal fold.
The audit is adapted from that project's Audit and Trace files.
The CubicHP files come from HPAPX/Lean/CubicHP in the same
repository at `e4ea5a328c88efc0b630b76530c2d205c5da072e`.
MachineTask and StackReduction keep only the generic tape, machine
and constant-prefix definitions and lemmas. TrimMarker, StackMap
and StackUnary skip intermediate application-specific imports.
These sources prove generic four-stack programs compile to TM0
with polynomial overhead and give operations through unary arithmetic.
The build uses the local sources and pinned Lake dependencies.
No other project checkout is needed.

[Low match rates](LOW_MATCH.md) gives a conditional route around offer 32.
[Run comparison](RUNS.md) links the counts in the graph to the full
run sums, the availability bands and the weighted price test.

The 621 comparisons and all 43 pairs of positive-return prices
are now checked. [RunLayouts](HP3D/RunLayouts.lean) isolates
their geometric hypotheses. [ReturnCredit](HP3D/ReturnCredit.lean)
also gives an error estimate for nonuniform row probabilities.

[SixEarns](HP3D/SixEarns.lean) proves every allowed six-level
bid by a physical construction. [Variable depth](DEPTH.md)
proves all twelve variable-depth bids through [DepthEarns](HP3D/DepthEarns.lean).
[Skew rows](SKEW.md) proves offer 4 and the skew bid through
[SkewEarns](HP3D/SkewEarns.lean). The steep and ordinary strip
constructions complete the run comparison in step 11.

[Folded strip](STRIP.md) covers the common geometric accounting
for those two bids and the other strip estimates.

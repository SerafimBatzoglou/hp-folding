# 2D triangular approximation handoff

21 December 2026. Work on branch `codex/hp2d-triangular-ratio` in
`~/Developer/hp-triangular-ratio/HP2DTri`. The 3D verification uses
a different worktree. [Proof and replay instructions](README.md).

## L16. Actual solver folds on 21 December 2026

The [revised paper](Paper/output/pdf/triangular-hp.pdf) has 21 pages.
[Figure 4](Paper/figures/folds.pdf) on page 9 shows three output walks,
including two that keep the same 18 hydrophobic positions and 28 contacts
when three polar gaps grow from (2, 2, 2) to (6, 5, 7). Both win in the
reverse orientation by one contact. The 25-letter alternating example
scores 20, including every one of its 12 HPH triples.

[Figure checks](Paper/fold_examples.py) compare all coordinates with the
constructor up to translation and recount the exact contacts. They are
also included in [paper_checks.py](Paper/paper_checks.py). The solver,
certificates and formal statements are unchanged.

## L15. Complete mathematical manuscript on 20 December 2026

The [20-page paper](Paper/output/pdf/triangular-hp.pdf) proves both
guarantees for one polynomial-time construction. [Editable source](Paper/triangular-hp.tex)
and [build and replay instructions](Paper/README.md) accompany it.
The manuscript leaves the byline and affiliations open. No submission
has been made. Sections 2–7 are the mathematical argument, Section 8
reconstructs the five finite checks and Section 9 explains the scope of
Lean and Nanoda. The formal solver can choose a sufficient move even
when the executable chooses a different maximizing move.

A clean serial replay from `6376bc05` reproduced [the transcript](MOBILE_REPLAY.txt)
byte for byte. [Paper checks](Paper/paper_checks.py) reproduced Table 1,
the 247,036 offers, the layer-three merge, the layer-six join and the
worked examples. Of 41,754 individual words, the component estimate
improves both simpler bounds on 2,136 and reduces the integer contact
target on 1,518. These are statistics of the replay. The theorem is
independently covered by the existing Lean audit and Nanoda receipt.
No solver, witness or formal proof files were changed for the manuscript.

All pages were rendered for review. The final build has embedded fonts,
resolved references and no LaTeX warnings. The supplement can be exported
with the command in the [paper guide](Paper/README.md#export-the-supplement).

## L14. Nanoda accepted the full T13 proof on 19 December 2026

Stock Nanoda from Lean 4.36.0 accepted the exported proofs of
`Ratio.twoThirds` and `Ratio.t13` and their dependencies from `4e302cc`.
See the [acceptance receipt](Lean/NANODA_ACCEPTED.json),
[export inventory](Lean/NANODA_INPUT.json) and
[replay instructions](Lean/README.md#independent-nanoda-replay).

The single-worker run took 18,772 seconds including export. The exporter
and checker each exited with code zero. All 1,654,829,578 bytes delivered
matched the saved proof. The stream contains 244,261 declarations
including dependencies, with only propext, Classical.choice and Quot.sound
as axioms. A valid control passed. Both a malformed proof and a forbidden
axiom were rejected. A separate pilot checked Ratio.Band.Links.identity_okllll.

The launch service attempted to run the wrapper again after completion.
Its receipt guard refused all 261 retries before launching another checker.
The service was removed. The saved receipt, input hash, theorem inventory
and controls were rechecked. No Nanoda job remains.

## L13. Full T13 verification complete

[Ratio.twoThirds and Ratio.t13](Lean/Ratio/Final.lean) prove the all-length
guarantee including polynomial running time for the same solver.
[Replay and scope](Lean/README.md) · [Audit output](Lean/VERIFICATION.txt).
Run `cd Lean && ./verify.sh`.

The kernel accepted all 71 finite transfers, all 34 prefix layers,
the 37 remaining direct layers and the full coverage induction.
The staged build and sanity suite passed. The audit covered 232,324
declarations across 755 modules, including the generated certificates.
Both final theorems use only propext, Classical.choice and Quot.sound.
The proof has no external certificate or algorithm hypotheses. It
establishes existence of a polynomial-time solver. Equivalence to the
separate C++ and Python programs is outside the claim.

The entries below are earlier checkpoints.

## L12. Concrete coverage checked through nine gaps

The kernel accepted `Ratio.Band.complete9`, covering all nonempty flag
words of length at most nine. The partial audit with Chain9 imported
passed on 100,997 declarations across 416 modules. This includes the
largest prefix layer with 459,031 requests. [check-b.sh](Lean/check-b.sh)
can replay this checkpoint with argument 9. Isolated regeneration from
the listed repository inputs produced byte-identical copies of all 519
candidate modules. The direct and referred root tests reject shortfalls
of one point, and direct comparisons require equality of words.

The full 71-gap coverage proof and final axiom audit are still in
progress. To continue, run `./check-b.sh 71` in the Lean directory.
Lake reuses individual finished modules. Join the final proof with
`Ratio.Band.exact_of_71` and run the all-module audit.

## L11. Prefix dictionary checked, implication to T13 verified

19 December 2026. [Roots](Lean/Ratio/Roots.lean) proves the full
all-length theorem assuming the last of 71 finite coverage invariants.
The generic build and sanity checks passed, including rejection of
altered scores, flags, back-references and invalid edges. The audit
visited 18,817 declarations in 235 modules. A separate kernel run
completed all 506,587 records in the generated prefix dictionary.

Concrete transfer and coverage verification is still running. The
dictionary alone does not establish coverage. Use [the Lean guide](Lean/README.md)
to regenerate candidate certificates. The remaining checks are the
layer and prefix proofs, their chained application through 71 gaps,
then the audit of the unconditional theorem.

## L10. Every individual finite comparison checked by Lean

[case_plan](Lean/Ratio/Individuals.lean) covers all 41,754 recorded
entries, including the 1,008 catalog references, using their actual
flag words. [BandPay](Lean/Ratio/BandPay.lean) proves the finite
transfer rule on checked layers. The build, sanity tests and audit
passed with 18,574 declarations in 230 modules. See the
[Lean guide](Lean/README.md) for replay instructions.

The exact bound on 2–72 H letters still needs **coverage**. A separate
staged build of the 71 concrete transfers has started. Its generated
files are reproducible from committed generators. The prefix program
then needs to prove the comparisons for each family, including the link
to each recorded individual word. The generator retained 51,654,793
non-base claims and 151,901,613 payments. It found 252,288 distinct
prefix paths among 2,698,802 prefix and root payments, 430,841 splits
and 41,754 individual calls. These are generation counts, not a
verification of coverage.

## L9. Unconditional timed solver from 73 H letters, certificate A complete

[large_unconditional](Lean/Ratio/Asymptotic.lean) is a closed Lean
theorem. A single polynomial-time machine outputs a legal fold of
score S for every binary word and satisfies 5T ≤ 7S + 39 against every
other score T, and 2T ≤ 3S whenever the word contains at least 73 H's.
The build, negative tests and axiom audit passed with 13,268 declarations
in 192 modules. [Lean guide and regeneration instructions](Lean/README.md).

[AllRate](Lean/Ratio/AllRate.lean) proves the universal profile instance
using 4,442 profiles padded to 8,192 slots, 6,194 active classes and
80,387 sufficient offers. All 7,227 class columns pass. The theorem
`Ratio.Lanes.remains` needs only certificate B for the exact finite
guarantee. The open case is 2–72 H letters, with arbitrary P lengths.
The C++ replay already covers those words. Its profile transfers, prefix
family comparisons and direct word assignments still need to be checked
in Lean. The 519 geometric layouts are checked separately.

## L8. Concrete graph lift verified in Lean

[Mobile](Lean/Ratio/Mobile.lean) verifies all 247,036 uniform offers of
the 7,227-class graph using 281,266 physical witnesses across 8,431
geometric states. All 10,652 spatial and 52,576 H/credit records,
all start and terminal obligations, and all per-variant choices were
checked by the kernel. Re-exporting from C++ reproduced the data exactly.
The build, positive and negative tests and axiom audit passed with
10,095 declarations in 134 modules. [Lean guide](Lean/README.md).

[mobile_suffices](Lean/Ratio/MobileGoal.lean) reduces the full theorem
to two remaining score certificates, A and B, on this concrete graph.
A needs the universal profile transfers. B needs layer transfers,
prefix-family coverage and all direct leaf links, including the
catalog links. [Network](Lean/Ratio/Network.lean) and
[Compare](Lean/Ratio/Compare.lean) are kernel-checked building blocks
for simultaneous comparisons across profiles. No closed proof of
`Ratio.TwoThirds` yet.

## L7. Conditional end-to-end Lean reduction

[compile_profiles](Lean/Ratio/Compile.lean) now reduces the full target
including the single-tape time bound to geometric lift, universal profiles
and finite coverage. No solver or complexity hypothesis remains. Build,
sanity tests and audit passed with 2,150 declarations in 92 modules.
**The closed result is still open.** Verify a concrete instance of
these data without trusting the original replay. The large graph and
the number of profile comparisons are the main outstanding work.

## L6. The output of a suffix-guided policy

[Select](Lean/Ratio/Select.lean) extracts a valid plan with the rate
guarantee from a universal profile certificate and a geometric lift.
[Policy](Lean/Ratio/Policy.lean) proves the polynomial running time for
emitting the actual path of any such finite policy. Fixed plans and
reverse traversal are covered too. Build, tests and audit passed with
2,108 declarations in 88 modules. Next combine the finite and long
cases and check the concrete certificates.

## L5. Polynomial-time parsing and finite-state selection

19 December 2026. [GapsTime](Lean/Ratio/GapsTime.lean) and
[StateTime](Lean/Ratio/StateTime.lean) formalize reading a word as
tails and H-to-H gaps and selecting moves using suffix profiles.
The complete build, sanity tests and audit passed for 1,997
declarations in 81 modules. Still open are rendering timed paths,
the graph and both profile instances, and closing the solver proof.
See the [Lean guide](Lean/README.md).

## L4. All 519 exceptional layouts verified by the Lean kernel

[Catalog.valid](Lean/Ratio/Catalog.lean) covers both reading directions
and every choice of compatible P run lengths. [Window.test_ok](Lean/Ratio/CheckMove.lean)
certifies the local test for arbitrary graph edges. Build, positive
and negative checks, and the audit passed, with 1,491 declarations
in 47 modules. Remaining work is to validate a sufficient graph, the
profile tables and all links to individual cases, and the timed solver.
The generator and proof details are in the [Lean guide](Lean/README.md).

## L3. Realization and arbitrary gap lengths

[Lean guide](Lean/README.md). The path construction, self-avoidance,
contact credit, reversing the word and arbitrary-length tails and gaps
are proved for plans and graphs satisfying local geometric conditions.
The build, sanity checks and axiom audit passed, 1,092 declarations in
36 modules. Work next on the concrete table of extra walks and the
geometric certificates for the graph. Neither the two profile instances
nor the machine implementation is verified yet.

## L2. Both upper bounds checked in Lean

[Fold.upper_bound](Lean/Ratio/Upper.lean) bounds every competing
fold. The component table covers all sizes through 35 H sites and
its certificate has no axiom dependencies. The conflict bound applies
at all sizes. All 26 modules passed the build, examples and axiom
audit of 753 declarations. Work next on the physical walk construction.
The actual graph and profile certificates and time proof remain open.
See [the Lean guide](Lean/README.md).

## Lean verification in progress, 19 December 2026

**L1.** See [the verification guide](Lean/README.md) and [target](Lean/Ratio/Target.lean).
The first 15 Lean modules build, pass the sanity tests and pass the
axiom audit (553 declarations). Lean proves the conflict bound for arbitrary
folds with both tails, the soundness of the profile and family arguments,
and the 72-gap cutoff. The reduction [via_profiles](Lean/Ratio/Cover.lean)
is conditional. The component inequality, physical realizations,
actual finite certificates and polynomial-time implementation remain open.
Run `cd Lean && ./verify.sh` from this directory. The results below
describe the computer-assisted proof before this formalization.

## T13. Two thirds for every length

**Goal reached by a computer-assisted proof.** [Theorem and full
argument](THEOREM.md), [constructor](mobile.py), [verification
script](replay_mobile.sh), [saved replay](MOBILE_REPLAY.txt).
The score S satisfies 3S ≥ 2 OPT and 7S ≥ 5 OPT − 39 on every finite
linear input. There is no unresolved range of H counts or P lengths.
The first milestone, [five eighths](FIVE.md), was T9.

The window follows the last H horizontally and vertically. It
overestimates occupied space while remembering an exact subset
of H sites. The two graph orientations and 519 additional walks
yield the construction. Reserve rays before expanding the P runs.
The induction uses 4,442 profiles and covers the target from 72
gaps onward. The finite partition covers 1 through 71 gaps, with
407,055 links and 41,754 individual comparisons. The algorithm
needs neither proof search at run time nor an oracle for OPT.

Run `./replay_mobile.sh` here with C++20 and Python 3.10+ and
assertions enabled. The serial replay passed, including coordinate
checks of 4,779,769 physical moves and a separate calculation of
all individual upper bounds with actual fold reconstruction.
`python3 -B mobile_exact.py` also passed all 2,047 exact comparisons
through input length ten. These are local checks with separate
implementations of several tests. No proof assistant or external
review is claimed.

## Historical checkpoints

Open ranges and suggested next steps below describe the state at
each earlier checkpoint. T13 supersedes them.

**T12.** [Fixed-length estimates](LAYERS.md). The 2/3 goal
now holds through 19 H's, at 81 H's and from 83 H's onward.
The only H counts still to resolve are 20–80 and 82, with
unrestricted P lengths. The shortfall is at most three contacts
everywhere, two from h = 45 and one from h = 63. For h ≥ 76
a shortfall requires 2 OPT − 3S = 1. [The table](layers.txt)
contains diagnostics for the weakest profiles, not counterexamples.
The worst conflict comparisons near the cutoff have dense H ends
and stretches of long gaps. Next exploit end geometry and line
or component bounds in the profile comparison. The T9 regression
was repeated after factoring out the component bound and matched
the earlier log exactly.

**T11. Two thirds through 19 H's.** [Proof and replay](SHORT.md).
The finite checker passed all N = 1 through 18. The last 303
flag words use 153 layouts checked in both orientations. The
current open range for 2/3 is h = 20 through 90 (N = 19 through
89). The [combined constructor](best.py) also preserves T9 and
T10. Work next on a profile cover of the middle lengths. Dense
runs at the ends with long gaps in between remain the most
important cases for the conflict comparison.

**T10. Two thirds for at least 91 H's, asymptotic 7/10.**
[Proof and replay](FLEX.md), [combined constructor](best.py).
Flexible rays and a repeatable dense block give
18S ≥ 6B + N − 53 and 20S ≥ 7B − 61. Both final profile
checks passed, as did 10,541 physical walks. T9 still gives
5/8 for every length. It remains to certify 2/3 below 91 H's.
First target the concrete exceptions through 19 H's, then
develop stronger grouped tests for the middle range.

**T9. Five eighths proved for every length.** [Proof and
replay](FIVE.md), [fold constructor](five.py). The finite checker
passed N = 1 through 70, including 107 explicit wide cases.
T7 handles the remaining lengths. This supersedes the open 5/8
items below. The current goal remains 3S ≥ 2 OPT with zero loss.
Next identify the critical families of the frontier graph and
look for end corrections or stronger interior moves.

**T8.** [Component upper bound](PORTS.md) proved and checked on
2,047 exact optima. It counts the distinct P sites incident to H
along the chain, handling disconnected H sets. Used with T7 and
the earlier caps, this resolves several families in the short range.
The 5/8 and 2/3 all-length goals are still open.

**Goal set after T7.** Two thirds for every finite linear HP string with
no additive loss. First milestone is all-length 5/8.

**T7.** [Two-column backtracking](FRONTIER.md) proves
3S ≥ 2 OPT − 14 with the new algorithm. In particular 5/8 now
holds for h ≥ 72. The finite invariant and physical replay passed.
The earlier [T5 proof](ENDS.md) still gives all-length 3/5.
Next combine richer end layouts with the new graph and tighten
the upper bound on long P runs.

**T6.** [Sharper bound and two limitations](RATE.md).
The existing algorithm achieves 12/19 asymptotically and 5/8
without additive loss for h ≥ 413. The periodic block
`000LLL0000000LSL` makes 12/19 sharp for the current payment
and upper-bound comparison. The all-length 5/8 target remains
open. Focus first on the two ends and a sharper upper bound.
Two thirds needs a change to the periodic comparison as well.

**T5. Goal reached by a computer-assisted proof.** [Theorem,
proof and replay instructions](ENDS.md). [Algorithm](algorithm.py)
uses the directional strip with two end layouts. [Finite checker](finite.cpp)
covered N = 1..101 with 850,944 direct tests on 18 December.
T4 covers all N ≥ 102 and h ≤ 1 is trivial. All 793 cap layouts,
21,762 end offers and the independent geometric regressions passed.
No additive loss or P length cutoff. No proof assistant used.

**Audit.** [Second pass](crosscheck.cpp) verified 7,583,286
profile inclusions without clipping and reproduced all 850,944
concrete tests with a backward calculation. The main finite checker
also passed under UBSan. [Worked example](ENDS.md#an-example-where-the-two-ends-matter)
for two nine-H runs and 13 long gaps. Replay commands and exact
counts are in [ENDS.md](ENDS.md#replay).

The notes below record earlier stages in reverse chronological order.

**T4.** [Exact 3/5 for h ≥ 103](DEEP.md). The directional
strip has a positive linear surplus. All 51,906 inclusions
verified with the two sides ordered. T3 also replayed. The open
part is h ≤ 102 with HH and arbitrarily long gaps or tails.
Next try richer ends and more precise contact upper bounds.

**T3.** [Every input within four contacts](STRIP.md).
`strip.solve` achieves 5S ≥ 3 OPT − 20. The two checker commands
pass. The corrected finite invariant has 7,842 entries and 27 seeds.
The main remaining problem is removing the additive loss. Try
endpoint constructions and sharper upper bounds, or prove strict
linear slack with additional layouts and handle bounded H counts.

**T2.** [Three fifths for all words without HH](PROMOTE.md).
The opening rhombus gains an extra contact at the fifth H, then
ten local rules place selected H sites on the tips of triangles.
The finite checker and physical tests in `promotion_check.py`
passed. Next incorporate zero gaps and longer H runs. A zero may
save a ray but the covalent edge must be deducted. Runs of three
or more need additional packing options.

**T1.** Two deterministic constructions, proved by hand. The better
score is at least 4/7 of optimum for every finite word with isolated
H letters. The two-thirds cases include at most one singleton
internal gap in that class and the alternating family in the note.
The code also constructs valid folds for words containing HH.
The unrestricted ratio has not been improved here. No Lean proof
or external referee review has been performed for this result.

**Checks.** `python3 -B checks.py` passed. The exact optimizer tests
all words through length ten. The other checks test physical validity,
score, bounds and the specialized guarantees independently of the
path construction. They include arbitrary tail choices from fixed
test sets and polar runs up to length 2,002.

**Planning.** First target 3/5 for all words, then 2/3. At isolated
H's with half the gaps long, the two lower estimates give roughly
h contacts against an upper bound of 7h/4. The first target needs
one extra contact per twenty H's there, or a stronger upper bound.
Use the alignment of vacant sites as a starting point. For runs of
consecutive H's we also need a denser construction. Try small
rectangular strips that turn at the runs and keep disjoint exit
paths for arbitrary polar lengths. Test short patterns against
the exact contact maps before claiming a global bound.

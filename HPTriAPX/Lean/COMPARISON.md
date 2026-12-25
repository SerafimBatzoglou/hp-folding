# Independent statement and kernel comparison

The [statement](HPStatement.lean) is a separate specification for the two results of
[THEOREM.md](../THEOREM.md). It imports the pinned single-tape machine model and
mathlib. Neither HP proof library is in its import chain. I wrote this specification
with knowledge of the existing proof. Independence here refers to definitions,
imports and separate checking. There has been no independent human referee review.

## Result on 18 December 2026

**Passed.** The sandboxed `lake comparator --paranoid` run matched both claims,
checked their axiom dependencies and exited 0 in 6 minutes 3.73 seconds.
[Selected output and SHA-256 hashes](COMPARISON-RESULTS.txt) identify
the exact inputs and the verdict from each checker. The Linux and macOS
exports of both the challenge and the solution matched byte for byte.

| Check on HPClaim.apx and HPClaim.gap | Result |
| --- | --- |
| Statement and definition comparison | Passed |
| Lean paranoid | Accepted |
| Lean4Lean | Accepted, 32,871 declarations |
| Nanoda | Accepted |
| Con-Leche | Accepted, 32,870 declarations in verified mode |
| Con-Ron | Accepted, 32,870 declarations in verified mode |
| Lean default | Accepted |
| Deliberately invalid inputs | All five rejected as expected |
| Fresh Lean replay of HPSolution and imports | Passed in 317.80 seconds |

These are two Lean modes and four external checkers. The counts are those
reported by the individual checkers on the same file. The separate dependency
counts below come from walking Lean's environment, so they measure a
different set of objects.

## Review the problem before reviewing the proof

* A word is a list of bits, with H equal to 1. A placement gives an integer pair for
  each bit. The predicate `legal` checks distinct positions and a step of distance one
  between successive indices. The distance is the maximum of the absolute changes
  in $x$, $y$ and $x-y$. There is no origin, final point or turn constraint.
* `contacts` counts pairs from all positions with $i+1<j$, two H labels and distance
  one. The three-bit encoding uses horizontal, vertical or diagonal followed by
  the sign. The encoding omits translation. The converter must work on the encoding
  of every sufficiently good placement and return a feasible witness on every tape.
* `Problem.inAPX` specifies the polynomial bound, feasibility, objective and
  constant-factor seed directly. Both minimization and maximization use comparison
  with every feasible solution. No division by the optimum occurs. The binary input
  need only satisfy the source problem's domain predicate.
* `Problem.reduces` requires a computable order isomorphism on rational ratios
  above 1, its computable inverse, and uniform instance and solution machines.
  Both maps must be polynomial-time for each fixed requested ratio. The ratio
  precedes the instance quantifier. The converter gets only the request,
  source input and direction bits. The target is one word.
* `fixedGap` has one $k>1$ before all NP languages. The threshold is positive
  and determined by $2U+r=4h$, with $h$ H letters and $r$ H letters having no H
  two positions earlier. All folds have score at most $U$. Some fold attains
  $U$ on a YES instance. On a NO instance every fold has score at most
  $(1-1/k)U$. Both reductions produce words with isolated H letters and polar ends.
* The shared [TM0 foundation](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/TM0.lean)
  requires finite support, halting with the exact output tape, and for polynomial time,
  a polynomial in the input tape length. The blank symbol is distinct from both bits.
  The specification spells out NP verification and the pairing of tapes.

### Reading the quantifiers

In `HPClaim.apx` the order is $P$, then $(g,\mathrm{word},\mathrm{convert})$,
then the requested ratio $r$, input $x$ and candidate walk $p$. For example,
when $P$ is a minimization problem with optimum zero, one of the feasible
competitors $y$ has value zero. The conclusion forces the converted answer
to have value at most $r\cdot 0 = 0$. For the word, comparison with all
legal walks is equivalent to comparison with its optimum because a maximizing
walk exists. The bridge uses that maximizing walk explicitly. The map $g$
takes every rational request above one to a target factor, and its order
isomorphism property gives arbitrarily close approaches to one.

In `HPClaim.gap` the order is $k$, then the language and its encoding, then
one polynomial-time word map, then the input. For a fixed input the equation
determines $U$ uniquely. Positivity of $U$ and $k>1$ make the YES and NO
conditions disjoint. With $\eta=1/k$ this is the
[fixed-gap corollary](../THEOREM.md#a-fixed-gap-at-saturation).
The result supplies an existential constant. It does not certify a particular
numerical gap from the paper.

## What is being checked

[HPChallenge](HPChallenge.lean) contains only the two requested theorem statements
with the standard Comparator prompt holes. These are the only expected `sorry`
warnings. This prompt is separate from both the default library and the
[solution](HPSolution.lean). The [configuration](comparator.json) permits only
`propext`, `Classical.choice` and `Quot.sound`, with no definition holes.
Comparator must match the statements and their referenced definitions, check
the solution's axiom dependencies, and obtain the configured kernel verdicts.

The solution proves the six directions equivalent to the distance formula,
converts placements in both directions, proves contact cardinality by an index
bijection, and proves equality of every direction triple on legal moves.
It transfers the verifier, the time bounds and the approximation guarantee using
[Binary.unrestricted](TriAPX/Hardness.lean). For the gap it uses
`TriAPX.hardness.2` and also proves the threshold upper bound on every placement.

[ComparisonAudit](ComparisonAudit.lean) checks examples and walks the two
statement closures separately from their proofs. A statement dependency on
TriAPX, CubicHP or HPSolution fails the test. The solution must not import
HPChallenge. At the [proof checkpoint](https://github.com/SerafimBatzoglou/ai-math-papers/commit/524f62d10279becaf92ada34e4c6506e7091d441)
the counts were

| Claim | Statement closure | Including proof |
| --- | ---: | ---: |
| HPClaim.apx | 4,407 | 33,846 |
| HPClaim.gap | 3,899 | 33,937 |

Both paths to both claims yielded only the three standard axioms.

## Reproduction

From this directory with Lean 4.36.0 and the pinned dependencies, run

    sh prepare-comparison.sh
    lake build HPChallenge HPSolution
    lake env lean -DautoImplicit=false -DwarningAsError=true ComparisonAudit.lean

To repeat the library audits and the separate replay of the solution
and all imports in an empty Lean environment, also run

    sh verify.sh
    LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 lake env leanchecker --fresh HPSolution

[Preparation](prepare-comparison.sh) checks the exact git revision and source
hash before applying the one-file proof patch to Lake's local cubic_hp checkout.
Lake will report this change. Use `sh prepare-comparison.sh restore` to reverse
it. Both commands reject unknown file contents. The original Lean proof works
with the unmodified dependency. The comparison runs use the proof change.

For the full built-in comparison on Linux with working bubblewrap namespaces,
use the official release toolchain with its bundled checkers and run

    lake comparator --paranoid

The [optional export script](export-comparison.sh) generates both NDJSON files
for separate checking. The built-in source comparison does its own exports.
When using pre-generated exports, provenance of those files must be checked
separately. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

### How the recorded run was staged

The build host was an Apple silicon Mac. Comparator needs Linux namespaces
for its sandbox. A disposable arm64 Linux guest used four virtual CPUs,
a 14 GiB memory limit, bubblewrap 0.12.0 and the official
[Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
It had no network adapter. Two read-only shares supplied the toolchain and
the inputs. The command used no sandbox bypass, extra checkers, custom fuel
limit or replacement kernel.

The guest had a temporary Lake project with the three comparison targets
and the same Lean options. It linked precompiled imports from the host in
its library directory. The imports came from the completed Lake build
at the proof commit with the companion patch applied. All three comparison
modules were built from their Lean sources inside the guest. Comparator made
its own exports and replayed the solution's dependencies from those exports.
This run used a library cache, so it
does not demonstrate a cold build of every dependency inside Linux.
The ordinary checkout and the commands above are sufficient for replay
on Linux without the Mac-specific staging.

An earlier successful comparison used a snapshot from the incremental
rebuild. Its solution export differed from the finished build on exactly
two of 6,877,540 lines. Both were names of private auxiliary proofs in
`TriAPX.TestBox`. No expression or statement changed. The recorded rerun
uses the completed build. Compiler-generated names can affect file hashes.

The file hashes tie together the reviewed inputs, the Linux exports and
the host exports. These hashes and the console transcript are a record
of the run. To independently check the proof, rerun Comparator with a
trusted release and sources. Keeping the specification and configuration
fixed matters because Comparator cannot decide whether the prompt captures
the intended mathematical problem. With the full git history, check that
the inputs have remained unchanged since the initial comparison checkpoint.

    git diff --exit-code 1b07b9e -- HPStatement.lean HPChallenge.lean HPSolution.lean comparator.json

## Negative controls

Run `sh export-comparison.sh` and then `sh compare-controls.sh`. The
[control script](compare-controls.sh) edits disposable copies of the specification.
On separate build and Linux hosts, use `sh compare-controls.sh prepare`, copy
the six NDJSON files under `.lake/comparison`, then run `sh compare-controls.sh check`.
Each case must exit 1 and identify the specific reason.

| Change | Required rejection |
| --- | --- |
| Supply the prompt as its own proof | Illegal axiom `sorryAx` |
| Count consecutive H pairs | Definition mismatch at `HPClaim.contacts` |
| Allow revisiting a lattice site | Definition mismatch at `HPClaim.legal` |
| Reverse the source approximation inequalities | Definition mismatch at `HPClaim.Problem.reduces` |
| Change $2U+r=4h$ to $3U+r=4h$ | Definition mismatch at `HPClaim.fixedGap` |

The four altered prompts have the original theorem names and types.
Detecting these changes requires checking the referenced definitions.
All five tests passed in the sandbox on the initial and final exports.

## Making the proofs practical to check

The first full Linux trial of [1b07b9e](https://github.com/SerafimBatzoglou/ai-math-papers/commit/1b07b9e9832aa751d96923f10cf20e79e7140c7c)
matched both statements and passed Lean, Lean paranoid and Lean4Lean. The
combined command failed. Nanoda overflowed its stack and Con-Leche and
Con-Ron exhausted their reduction budget in the same marker-spacing proof.
Increasing the stack alone in a separate Nanoda trial led to memory exhaustion
in a 9 GiB guest. The solution was to simplify proof terms. The challenge,
solution bridge, whitelist and checkers stayed fixed.

* [AnchorPairs](TriAPX/AnchorPairs.lean) separates the four Boolean cases
  for the two marker positions. The identity $a+c+6+3=a+c+9$ is used on
  variables before substituting the positions. The mirror translates both
  positions by the same offset and preserves their separation.
* [SupplyBuild](TriAPX/SupplyBuild.lean) applies the equality
  $(s+u)-t=(s-t)+u$ to an arbitrary appended route before specializing to the
  marker positions. This avoids expanding the path to compare its times.
* [ReleasePlug](TriAPX/ReleasePlug.lean) first proves that reversing both
  routes and applying the same injection preserves agreement of their ports
  and lengths. [DiskRuns](TriAPX/DiskRuns.lean) selects between the original
  and replacement as abstract routes before substituting the two drawings.
* [FillInsert](TriAPX/FillInsert.lean) identifies the timing window and sweep
  with the chosen rectangle before projecting the path length. The start
  offset then follows from the general clock identity. [GapTime](TriAPX/GapTime.lean)
  proves the sweep length computable for that same timing window by
  congruence. This gives both the schedule and the offset in
  [GroupTime](TriAPX/GroupTime.lean).
* [FrontScene](TriAPX/FrontScene.lean) reads the old trace at time $n-1+i$
  in a path with a prefix of length $d$. First prove $n-1+i \ge 0$ and
  $(d+n)-1+i=d+(n-1+i)$ for abstract routes. The suffix reading identity
  gives the same point on the enlarged path. The start-time function
  is identified separately when assembling the two earlier traces.
  [FrontDrawing](TriAPX/FrontDrawing.lean) applies the same argument to
  each unreleased disk using its start time $n$ and the time $n+t$ of a visit.
* The [companion proof change](expander-proof.patch) proves the routing
  lemma for any degree $d>1$ given the padded step bound. Split the incoming
  port into a pair of base-$d$ digits. Join the first to the vertex index,
  use the second to select a padded permutation, then split the output index
  to recover the new vertex and incoming port. The original theorem follows
  by applying this lemma with $d=257^8$ and the already proved padded step bound.
  This keeps that large constant out of the reductions on finite indices.

A diagnostic build of Nanoda printed declaration names to locate expensive
terms. Its output is excluded from the verification results. All certification
runs use the distributed checkers.

# Independent challenge for square HP

The [verification record](RESULTS.md) identifies the exact statement, streams and toolchain.

The challenge was written against the opening paragraphs of [APX.md](../../APX.md). [Spec.lean](Spec.lean) uses only Mathlib and the single-tape model in NPComplete. It imports neither square nor cubic HP. The [challenge header](Challenge.lean.in) fixes the quantifiers. The evaluator supplies a placeholder in a temporary challenge module. The theorem to be judged is proved in a separate module. The solution does not import the placeholder. There are no definition holes.

## Statement review

* A target is one binary string. A walk is an injection from all its indices to integer pairs, with each successive Manhattan distance one. There is no restriction on endpoints, direction or placement, including for an empty word.
* A score is the cardinality of the set of pairs of H indices at distance one with the second index strictly more than one greater than the first. Thus each unordered contact appears once. Pairs along the chain are excluded. The comparison quantifies over all legal walks.
* Encoding gives three bits per consecutive difference. On a legal walk exactly one coordinate changes by one, so these four cases encode every step without needing to transmit a translation. The physical conclusion quantifies over the walks themselves.
* The source ranges over binary optimization problems, with natural-valued objectives of either orientation. The input predicate permits promise domains. A polynomial length bound, deterministic polynomial feasibility and value programs, and a constant-factor polynomial-time algorithm are the APX premise. All polynomials are evaluated on actual input lengths in the imported machine model.
* Each request is a rational strictly greater than one. One computable map on requests suffices for the target accuracy. A single pair of uniform machines generates the word and converts answers. Both maps also have polynomial running time for each fixed request. Recovery must be feasible on every answer string. For every qualifying physical walk it must compare to every feasible source candidate, including at zero optimum.

This is an independent **formulation** by the same verifier. It does not constitute external mathematical review.

## From the mathematical claim to the check

The statement frozen in commit `077f121cf48423c61fccad138a0c3bc645218367` is

```lean
theorem SquareChallenge.squareHP :
    ∀ U : SquareChallenge.Problem, U.APX → U.reduces
```

Here `U.APX` asks for a positive integer baseline factor. Any fixed real constant approximation bound may be rounded up to such an integer. The positive rational tolerances in [APX.md](../../APX.md) correspond to the factors `r = 1 + α` and `ratio r = 1 + β`. For maximization the recovered value multiplied by `r` must dominate every feasible value. For minimization the recovered value must be bounded by `r` times every feasible value. The formula uses no division by a score. A source instance can be any member of the given domain. No algorithm for deciding that predicate is an assumption. This includes standard problems on all binary strings.

I checked the inherited machine conventions against the pinned sources.

* [Classes.lean](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/Classes.lean) defines `pairBits x y` by doubling every bit of `x` with a leading one, inserting a zero, and appending `y`. Length is `2|x| + 1 + |y|` and the split is unique. [Encoding.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Encoding.lean) writes naturals in binary. Requests pair the positive reduced numerator and denominator.
* [TM0.lean](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/TM0.lean) requires actual transitions to a halting output tape. Its time bound is a polynomial evaluated at the encoded input length. Blank is separate from the two data bits. The [finite support condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/PostTuringMachine.lean) contains the initial state and closes under transitions. The syntactic state type itself can be infinite.
* The uniform programs receive the precision as data. Separate polynomial bounds hold for the same functions at every fixed precision. In particular, recovery time is measured on the actual instance and answer, and a physical answer costs exactly `3 max(n−1,0)` bits. No fold-dependent auxiliary witness is available.

[Review.lean](Review.lean) imports just the specification and a Mathlib lemma library. It proves that there is always a legal walk satisfying the requested target ratio. A straight line is legal, and all attainable scores are natural numbers bounded by the cardinality of the set of ordered H pairs. The greatest attainable score is realized even though infinitely many translations are legal. Other checks cover zero optimum, a straight zero-score walk on HHHH that fails every finite request, answer length, empty and singleton words, the four directions, backbone exclusion, the free-end contact around a unit square, mixed labels, a repeated point and a diagonal. These are separate Lean checks, outside the compared proof.

[Solution.lean](Solution.lean), added in `d946c656f79574abf153c3661c23f41c59cfb030`, imports the specification and [Scope.lean](../Scope.lean). The index equivalence preserves H membership and gives a bijection on the counted pairs. Pulling a competing walk back along the inverse equivalence transfers the all-walk ratio. On unit steps the actual answer tape is exactly the sequence specified by the challenge. Applying `Scope.explicit` gives the claimed maps. Its additional computable inverse accuracy map is unnecessary for this challenge. The public library also proves a target verifier. This challenge asks specifically for the hardness implication.

## Replay

Start at the recorded revision in `HPSquare/Lean`, with Git, Python 3.9 or later, the pinned Lean release and its bundled tools. On a fresh checkout obtain the dependencies and Mathlib cache with `LEAN_NUM_THREADS=1 lake exe cache get`.

```sh
python3 -B -u Validation/replay.py all
python3 -B Validation/record.py
```

The first command runs the stages below in order. To repeat or resume at a stage, substitute its name for `all`. Run one stage at a time in a given checkout. The second command gathers logs, checks stream inventories and writes `.lake/comparator-run/evidence.json`. It leaves the committed [reference record](evidence.json) intact. Run the checks to establish a result. The JSON is a record of a run, with platform-specific binary hashes and timings.

| Stage | What runs |
| --- | --- |
| `prepare` | Build SquareHP and check all manifest revisions and tracked dependency files. Compile Spec, Scope and Solution with warnings as errors. Generate and compile a separate question module. Export both via Lean's `leanexport` with the roots used by Lake. |
| `review` | Compile the independent nonvacuity, encoding and example checks. |
| `controls` | Check the six intentionally wrong comparisons. Require exit 1 and the specific diagnostic in every case. |
| `judge` | Invoke the bundled `lake comparator` on the two exports, including verified con-ron with two workers and the Lean kernel. Require both acceptance messages, the Comparator success message and exit 0. |
| `leche` | Run the bundled con-leche checker separately on the identical solution with `--verified --jobs=1`. Sample resident memory every second and stop above 4 GiB. |

The challenge file under `.lake/comparator-run/Validation` intentionally has a `by sorry` proof. Lake requires a theorem declaration of the same kind in both streams. Only the question receives that placeholder. Solution imports the specification containing the definitions, never the question. The comparison declares **no definition holes**. Lake compares the named theorem type and recursively compares constants reached by the statement, then checks solution axioms and runs the kernels. See the pinned [comparison](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Check/Compare.lean) and [driver](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean).

The full streams, controls and temporary build products stay under the ignored `.lake` directory. Source hashes, dependency revisions and export hashes guard stage reuse. The library digest hashes lines of the form `sha256  relative-path` with a final newline per entry, root `SquareHP.lean` first, then sorted `SquareHP/*.lean`. The script checks staged inputs for accidental changes. Use a clean checkout and trusted build environment for independent reproduction.

## What the controls distinguish

Each comparison uses the same Comparator policy as the positive check. The first control submits the question as the answer. All other controls leave the actual solution untouched and regenerate a modified question in an isolated directory.

| Perturbation | Required rejection |
| --- | --- |
| Placeholder offered as a proof | Illegal axiom `sorryAx` |
| Replace the conclusion by True | Statement mismatch on `SquareChallenge.squareHP` |
| Count consecutive HH neighbors too | Definition mismatch on `SquareChallenge.contacts` |
| Reverse the target approximation inequality | Definition mismatch on `SquareChallenge.approximates` |
| Drop the fixed-request polynomial bound on the generator | Definition mismatch on `SquareChallenge.Problem.reduces` |
| Restrict the source algorithm to factor one | Definition mismatch on `SquareChallenge.Problem.APX` |

The last four keep the header identical. This tests whether the comparison reaches the mathematical content hidden behind the two predicate names. Agreement with a frozen specification is useful only to the extent that the specification captures the intended result.

## Scope and trust

The export closes over the challenge theorem's actual proof dependencies and Lake's standard primitive roots. It includes the original reduction and APX-hardness results. Independent kernels see the same serialized proof. They give no direct evidence about unused declarations, the research manuscript's distinct intermediate construction, an explicit polynomial degree, or a P versus NP consequence. For whole-library checks see the [standard Lean record](../STATUS.md).

The measured run used macOS on Apple silicon. Lake's built-in Linux sandbox was unavailable and the export-only invocation passed `--inadvisably-no-sandbox`. Lake printed “WARNING: Sandbox disabled, this run is not trustworthy.” The complete warning remains in the evidence. For this trusted local project the driver separately used `/usr/bin/sandbox-exec` with [compare.sb](compare.sb), a cleared environment and absolute input paths for Comparator and its children, and for the direct con-leche run. The profile denies network access, restricts file writes to the judge scratch directory and `/dev/null`, limits executable paths and restricts user file data reads with explicit exceptions. It allows other operations by default. The source builds, initial exports and evidence collection run outside that profile.

This is a check of trusted local exports. It assumes correct source selection, build tools, serialization, the comparison and kernel implementations, their primitive rules, the platform, and the interpretation of the specification. The macOS restrictions offer no claim of equivalence to Lake's Linux isolation or safety against a malicious project. The Linux command path retains Lake's native sandbox and was not exercised in this run. The result makes no claim of independent human peer review.

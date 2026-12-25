# What the triangular HP proof certifies

The combined theorem in [Hardness.lean](TriAPX/Hardness.lean) is

```lean
theorem TriAPX.hardness :
    TriAPX.Binary.APXHard ∧ TriAPX.Decision.FixedGapHard
```

It has no parameters or premises. The [manuscript](../THEOREM.md) gives
the human argument. The Lean proof establishes both conclusions, with
some changes of method and constants detailed below.

## What to inspect first

| Issue | Formal check |
| --- | --- |
| Could the target have hidden geometry or advice? | [Binary.Maps](TriAPX/BinaryMaps.lean) outputs one list of bits. Its converter gets the ratio, original instance and candidate direction string. |
| Does a fold have to follow the planned layout? | [Fold](TriAPX/Model.lean) requires only injectivity and the six unit steps. [Binary.unrestricted](TriAPX/Hardness.lean) quantifies over every such fold. |
| Does the encoding pin the first site? | [TranslateMoves](TriAPX/TranslateMoves.lean) and [DecodeMoves](TriAPX/DecodeMoves.lean) reconstruct a translate with exactly the same contacts. |
| Are adjacent H letters counted? | [Fold.mem_contacts](TriAPX/Model.lean) requires both H labels, geometric adjacency and $i+1<j$. Each pair has one permitted ordering. The generated words have isolated H letters and polar ends. |
| Can the output omit long P runs? | [Program.Scan.write](TriAPX/SpellTime.lean) writes every bit. [Binary.targetPoly](TriAPX/TargetTime.lean) bounds time on this exact encoding. |
| Can it use the optimum, last satisfiable threshold or a hidden assignment? | [ReadTime](TriAPX/ReadTime.lean) checks the list of candidates from all copies. The geometric [query algorithm](TRANSFER.md#the-geometric-reader) depends on the word and walk. |
| What if the objective is zero? | [Check.everyWalk](Sanity.lean) compares against each feasible solution by multiplication. A zero competitor in minimization forces a zero result. There is no positivity premise on the source optimum. |
| What happens to arbitrary candidate tapes? | [ReturnTime](TriAPX/ReturnTime.lean) handles rejected strings through the seed. The output is feasible on every string. |
| Is the value gap uniform? | [Check.binaryGap](Sanity.lean) places the integer $K>1$ before the language and input. A YES fold attains $U$ and every NO fold satisfies $K S\le(K-1)U$. |

## Complexity conventions

The [source task](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/CubicHP/MachineTask.lean)
has valid binary instances, polynomially bounded feasible binary witnesses,
a polynomial-time feasibility test and a polynomial-time natural-valued
objective on feasible pairs. It can maximize or minimize. An APX witness
provides a polynomial-time feasible seed and a fixed positive integer
factor bounding its performance. Any finite constant approximation factor
can be rounded up to such an integer. The reduction is required on the
valid instances of that task. It does not need to recognize their domain.

The ratio is a rational greater than one. One computable order isomorphism
of these factors, with computable inverse, works across all instances of
the fixed source task. The instance and solution maps are uniformly
computable and polynomial in input length for each fixed factor.
The exponents and constants can be enormous. No practical algorithm or
polynomial dependence on the requested precision is asserted.

[Check.everyWalk](Sanity.lean) restates the reduction without the local
APX-hardness predicate. It spells out the four uniform machines, the two
fixed-factor time bounds, the shape of the output and comparison with all
folds and all feasible competitors. [Check.binaryGap](Sanity.lean) restates
the other conclusion with separate YES and NO fold quantifiers.
These are additional checks on the meaning of the conclusions. They use
the same proof terms and are not an independent derivation.

The pinned [NP definition](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/Classes.lean)
uses polynomially bounded certificates and a deterministic verifier.
The underlying [TM0 model](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/TM0.lean)
uses finite control support and an explicit tape. The polynomial bounds
count machine steps through halting with the output on that tape.

## Relation to the manuscript

* The geometric proof follows the constructed word, release drawing and
  unrestricted converse. It uses an [elementary contact bound](BOUND.md)
  and a [discrete proof of the page argument](PAGES.md).
* A [proved deterministic label construction](SYNC.md) supplies the
  synchronization estimate and its running time.
* A [direct gap amplifier](AMPLIFIER.md) supplies soundness and constructive
  witness recovery. This avoids using external PCP and assignment-tester
  results as axioms. The seven-clause packets handle repeated variables.
* The [integer weights](WEIGHTS.md) and [ratio calibration](TRANSFER.md)
  give sufficient constants for the same conclusions. The fixed gap is
  existential. This does not certify a particular numerical factor from
  the prose proof.
* The companion cubic project supplies reusable complexity, circuit and
  amplification proofs pinned by [Lake](lake-manifest.json). The triangular
  lattice model, geometric reduction and decoder are proved in this project.

## Trust and replay

### Comparator and separate formalization

The [comparison guide](COMPARISON.md) describes the independently written
[specification](HPStatement.lean), proof of both statements, five rejection tests
and sandboxed multi-kernel replay. The two expected prompt holes in
[HPChallenge](HPChallenge.lean) are outside both proof libraries. The
[solution](HPSolution.lean) imports the specification and the library proof,
never the prompt.

At [524f62d](https://github.com/SerafimBatzoglou/ai-math-papers/commit/524f62d10279becaf92ada34e4c6506e7091d441),
nine triangular proof files and one local companion proof had been simplified
for external checking. No change was made to the two conclusions, the new
specification, the solution bridge or the three permitted axioms. The
[preparation script](prepare-comparison.sh) applies the companion proof change
to the exact pinned source. With that change, the audit covered 15,913
declarations in 641 triangular modules and 9,061 in 599 imported companion
modules. The combined theorem reached 33,888 constants, including 12,101
triangular and 2,537 companion declarations. A single-worker
`lake env leanchecker --fresh HPSolution` replayed the comparison solution
and its imports in an empty Lean kernel environment in 317.80 seconds.
[Selected output](COMPARISON-RESULTS.txt) records the source and export
hashes, checker results, rejection tests and axiom dependencies.

### Original Lean checkpoint

Proof commit [86fb5e5](https://github.com/SerafimBatzoglou/ai-math-papers/commit/86fb5e51f5b97019df8df29c41c6e2c9723144c4)
passed the build, sanity checks and both dependency audits on Lean 4.36.0.
The single-worker `lake env leanchecker --fresh TriAPX` replay of the
combined theorem, library and all imports exited successfully in 5 minutes
27 seconds. This is the replay time alone on the verification machine.

Run [the verification script](verify.sh) as described in the
[replay instructions](README.md#replaying-the-proofs). The proof files
do not import any test script. No output of the historical Python checks
is a hypothesis of the Lean theorem.

The following counts refer to that original checkpoint.

* [Audit.lean](Audit.lean) checks the transitive axiom sets of all 15,900
  declarations across the 641 triangular library modules and all 9,060
  declarations in 599 imported companion modules. This includes private
  and generated declarations. Each project source module must appear.
* [Closure.lean](Closure.lean) traverses the final theorem's types and
  proof terms directly, separately from the axiom summaries. It reaches
  33,874 constants including 12,088 local and 2,536 companion declarations.
  The two counts have different scopes. This traversal also checks the
  presence of the expected lattice, decoder, recovery and machine constants.
* Both paths yield only `propext`, `Classical.choice` and `Quot.sound`.
  The trust boundary includes the Lean kernel. The fresh replay loads the
  proof and imported constants and rechecks them in an empty kernel
  environment. It uses the same kernel implementation as Lean.
* The local build reused cached companion artifacts after comparing the
  corresponding sources to the pinned revision. A fresh replay of the
  companion import also passed separately. A new checkout can build the
  dependency from that revision.

The formal claims above concern the stated problem and reduction.
Independent referee review of the manuscript is separate.

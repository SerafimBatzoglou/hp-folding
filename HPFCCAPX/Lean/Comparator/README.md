# Comparator validation of FCC HP APX-hardness

The target is `FCCSpec.certified : FCCSpec.Claim`. [FCCSpec.lean](FCCSpec.lean) is the trusted statement. Read it first. It imports mathematics, bit encodings and the single-tape machine definitions. It imports no folding code. The [original theorem](../FccHP/Hardness.lean) enters through [FCCBridge.lean](FCCBridge.lean) and [FCCSolution.lean](FCCSolution.lean).

**Comparator accepted the proof** with Lean 4.36.0 and con-ron in verified mode on macOS arm64. The [run record](evidence/README.md) documents the acceptance and rejection controls, including the sandbox warning. The original proof library has no changes.

## Statement review

The statement specifies the problem directly in terms of lists of bits. A walk is an injection into even-sum integer triples, with no designated origin or endpoints. Consecutive sites have squared Euclidean distance two. Contacts are the cardinality of a set of index pairs with two true bits, squared distance two, and at least one intervening index. The H/P word alone is the target instance.

The target clause requires a legal fold of every word and a certificate for **every** legal fold. Its polynomial-time evaluator must return score $k$ on a given word and certificate exactly when that particular certificate represents a legal walk with $k$ contacts. This handles malformed certificates, zero scores, the empty word and singleton words. A separate polynomial-time feasibility test, the certificate length bound and the score bound are included.

The hardness clause quantifies over binary domains, natural-valued partial objectives, both optimization directions, polynomially bounded witnesses, polynomial-time evaluators and a constant-factor baseline. It requires a strictly increasing rational factor bijection and inverse, primitive recursive on rational names. For each fixed rational $r>1$ the two output functions have deterministic polynomial-time single-tape machines and polynomial length bounds. Every proposal must yield a feasible source witness on valid inputs. Given an arbitrary legal walk and any bits representing it, the approximation implication compares it with **every** competing walk. The source conclusion compares the recovered value with every feasible source value. No division by an objective value is used. See [the original certificate](../CERTIFICATE.md) for the precision convention and scope.

## Why this follows from the original theorem

* **Geometry.** If $x^2+y^2+z^2=2$, each integer coordinate lies between $-1$ and $1$. Checking those possibilities gives exactly the twelve library directions, and every library direction has that norm. The index bijection preserves the positions of H letters. Expanding the independent count over pairs into two sums gives the original score, with each H filter accounted for separately.
* **Certificates.** Read each four-bit block as a little-endian integer. Its high bits specify the plane and its low bits specify the signs. The last four labels give zero and are excluded by the step rule. A direct sixteen-case proof identifies these displacements with the library's step table. Every accepted string gives the traced walk. Conversely, each bond of any represented walk determines its label uniquely among the twelve legal labels. Reading all blocks recovers the recorded steps, and invertibility of the four-bit encoding then recovers the exact input string. This proves `exact_check` in both directions.
* **Reduction.** The bridge uses both projections of `FccHP.fcc_certified`. It constructs the source record from the independently listed hypotheses. Its Boolean choice of optimization direction gives the same inequalities in each case. To invoke the library's binary approximation guarantee, use the certificate equivalence once for the returned walk and once for every competing certificate. The quantified comparison of geometric scores supplies the required bound. The resulting witness and the very same machines meet the independent specification.

[SpecChecks.lean](SpecChecks.lean) imports only the trusted specification. It tests a translated triangle, both HPH and HHH scores, a hydrophobic backbone edge with no contact, self-intersection, reserved codes, trailing bits and the distinction between zero and rejection.

## Reproduce

Use the committed Lean 4.36.0 toolchain and Lake manifest. Follow [the setup instructions](../README.md#replay) for a fresh checkout and run the following from `HPFCCAPX/Lean`.

~~~sh
python3 -B -u Comparator/replay.py
~~~

[The runner](replay.py) uses only the Python standard library and tools from the selected Lean distribution. The compiler uses two threads. [The configuration](comparator.json) specifies the bundled Rust [con-ron](https://github.com/leanprover/con-ron) in verified mode with two workers. [Lake Comparator](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean) invokes the Lean default kernel as well. Both must accept the same solution export. Each run creates a fresh directory under `.lake/fcc-comparator` with the input exports, compiler outputs, comparison logs and a receipt of SHA-256 digests. To run only the two rejection tests use `--controls-only`. That mode gives no positive verdict.

1. Build the library, then compile the trusted specification with a search path restricted to the pinned dependencies and the question directory. Export a theorem shell under the challenge name. Comparator needs an unproved question with the same declaration kind as the answer. Only the temporary question and its negative-control variant receive a generated placeholder. Their warnings are expected.
2. Compile the specification again in a different directory alongside the bridge and solution. The question module is absent from this search path. The runner uses the pinned exporter with the same primitive roots as Lean 4.36.0's Comparator. There are no definition holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
3. Require two negative controls to fail for specific reasons. Submitting the question as its own answer must fail for `sorryAx`. Changing the gap test to count consecutive HH pairs must fail at `FCCSpec.contacts`, even though the outer theorem has exactly the same type text. An infrastructure failure cannot pass either control.
4. Compare the original challenge with the real proof. Require exit zero and both kernel acceptance messages. Recheck export hashes. The diagnostic `#print axioms` in the solution is supplementary.

## Trust boundary

The Lean distribution, pinned machine library and mathematical dependencies, local build and trusted statement are part of this validation. The script builds the inputs locally and uses Comparator's two export flags. Comparator judges those exports. The runner regenerates them from source and records their hashes. Review the specification against the intended theorem independently of the bridge. A passing comparison cannot establish that a human intended a given definition.

On Linux the comparison uses Lake's built-in bubblewrap sandbox and requires a working `bwrap`. On macOS the runner launches Comparator under [sandbox-exec](macos.sb). It disables Lake's Linux-only inner sandbox, so Lake prints its generic warning. The outer profile denies network activity, restricts home-directory data reads to the toolchain, inputs, configuration and scratch space, and confines ordinary file writes to the temporary subdirectory. Source compilation and export are trusted local steps outside the comparison sandbox. This workflow is for the reviewed checkout. It is unsuitable for building arbitrary untrusted submissions. The Linux path has not been exercised on this Mac.

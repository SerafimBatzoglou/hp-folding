# Lean certificate for FCC HP APX-hardness

The main theorem is [FccHP.apx_hard](FccHP/Hardness.lean).

~~~lean
theorem apx_hard : ∀ P : Source.Problem, APX P → PTASReduction P
~~~

**FccHP.fcc_certified** also includes the polynomial-time target verifier, score computation, witness length and score bounds, and equality of the sets of attainable scores on binary strings and unrestricted folds. **FccHP.ptas_transfer** composes the machines with a hypothetical target scheme to give a source scheme. Only this last corollary has a scheme hypothesis.

[Statement.lean](Statement.lean) checks a second formulation. It lists the domain, evaluator, witness bound and baseline assumptions individually, gives one pair of functions indexed by the rational parameter, and uses the scores of every competing fold in the approximation premise. This is an alternate statement of the same proof.

[Comparator validation](Comparator/README.md) adds a separate trusted statement without any folding-library imports. Its [solution](Comparator/FCCSolution.lean) proves the certificate equivalence for each step string and transfers the theorem to a formulation using squared distances and direct pair counts.

## Exact problem and approximation convention

* [Model.lean](FccHP/Model.lean) defines a walk by an injective map into integer triples with even coordinate sum. Consecutive differences must be among the twelve signed permutations of $(1,1,0)$. Both ends are free. The score sums adjacent H pairs with $i+1<j$, counting each contact once.
* [FormatTarget.lean](FccHP/FormatTarget.lean) maps each true bit to H and each false bit to P. One word is the entire target instance. The solution representation uses four bits per step, with length $4\max(0,|w|-1)$. Every actual fold yields a valid certificate with the same score. Every accepted certificate realizes a fold. [Machine.fcc](FccHP/RamFCC.lean) includes a score bound of $6|w|$.
* [SourceProblem.lean](FccHP/SourceProblem.lean) specifies binary instances and witnesses, a domain in P, a polynomial witness bound, a polynomial-time evaluator returning infeasibility or a natural objective in binary, and a polynomial-time baseline of integer factor $b\ge2$. Any larger integer factor suffices. The mode selects maximization or minimization. The source supplies no graph, circuit, packing, decoding or gap theorem.
* Following [Definitions 8 and 10 of the approximation compendium](https://www.csc.kth.se/~viggo/wwwcompendium/node5.html), the parameter is a fixed rational $R>1$. A single strictly increasing ratio bijection $h$ and its inverse work across the source instances. Both algorithms on rational names are primitive recursive. For each $R$, the encoder and decoder have polynomial running times in the bit lengths of their respective inputs. The parameters and polynomial bounds can depend on $R$. This statement does not bound the cost as precision increases or provide a uniform machine generator from a ratio code.

On valid input $x$ the encoder emits $w$. The decoder on $(x,a)$ returns a feasible witness even if $a$ is malformed. If an arbitrary fold $f$ satisfies

$$\operatorname{OPT}_{\rm FCC}(w)\ \le\ h(R)\,\operatorname{score}(f),$$

the recovered value $v$ satisfies $z\le Rv$ for maximization or $v\le Rz$ for minimization for **every** feasible source value $z$. Cross multiplication covers zero values without dividing by them. The transfer is proved both for all qualifying binary strings and directly for every such $f$. Only the source validity and the displayed score condition are required for this geometric conclusion.

## How the proof closes

1. [The source compiler](SOURCE_PROOF.md) converts a bounded evaluator run into one Boolean validity and value circuit. Padding covers variable witness length. The [tape construction](KEEP_PROOF.md) generates the circuit together with the actual baseline and can keep a proposed fold during recomputation.
2. [Thresholds](THRESHOLD_PROOF.md) compare a candidate with powers of $R$ times the baseline in the appropriate direction. A satisfiable threshold implies satisfiability at all earlier indices. If $R\ge b$, the map emits HPPH and the decoder returns the baseline. The [effective factor proof](EFFECTIVE_PROOF.md) handles both branches and fixes the interval endpoints.
3. [Verifier.circuit_word](VERIFIER_PROOF.md) protects accepting witnesses and implements proximity amplification. [Local tests](TEST_PROOF.md), [bounded occurrences](SPLIT_PROOF.md), [matching](CLAUSE_PROOF.md) and [the torus construction](TORUS_RECOVERY.md) turn this into recoverable triangle packings. The Lean implementation proves the tester and expansion estimates internally. For the protected witness it uses a [bounded prime-field variant](PROTECTION_PROOF.md) with the stated binary length and correction guarantee.
4. [Graded repetition](GRAPH_FAMILY.md) combines all thresholds before knowing which are satisfiable. The [finite folding construction](FINITE_PROOF.md) supplies comparison folds. In the reverse direction, [the geometry of the compiled word](WHOLE_WORD.md), [local codes](CODE_PROOF.md), [packing recovery](PACKING_DECODER.md) and [the graded inequality](GRADED_PROOF.md) apply to every unrestricted fold. The analysis may use different scales for different thresholds. The decoder never receives those scales or the comparison packings.
5. [Source.Algorithm.finite](FccHP/SourceMain.lean) proves feasibility, polynomial output lengths and approximation transfer. Separately [ProjectCost.realize](FccHP/ProjectCostProjection.lean) proves that two finite-support deterministic single-tape machines agree with the specified maps on every valid input and every proposed solution. The [forward machine](POLYNOMIAL_TIME_PROOF.md) emits the word. [Physical decoding](PHYSICAL_TIME_PROOF.md), [Boolean projection](PROJECTION_TIME_PROOF.md), [error correction](CORRECTION_TIME_PROOF.md) and [candidate selection](RECOVERY_TIME_PROOF.md) finish the reverse machine.
6. [FccHP.reduction](FccHP/Hardness.lean) rewrites the machine outputs by these two agreement equalities and invokes the finite theorem. It supplies the factor pair, both polynomial-time transducers and both output bounds. No intermediate realization or mathematical bridge is an assumption of the conclusion. The scheme corollary composes the encoder with the hypothetical solver, retains the original instance and then runs the decoder.

## Verification and scope

See [replay commands](README.md#replay) and the [machine proof map](TIME_PLAN.md). The pinned toolchain is Lean 4.36.0. The manifest pins Mathlib and lean-np-complete, including the single-tape definitions and the proved simulation of bounded register computations. The imported complexity library supplies machine infrastructure. No hardness assertion for HP folding is imported.

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every declaration in the local library and fails on missing module coverage. The only allowed axioms are propext, Classical.choice and Quot.sound. [Trace.lean](Trace.lean) starts at FccHP.fcc_certified and reads types and bodies directly from the kernel environment. This second check bypasses precomputed axiom summaries. It reached 57,445 declarations in total, including 12,271 project declarations across 1,107 modules. This count excludes imported results unused by the final theorem. The full audit covers all 15,389 declarations in all 1,119 local modules. Both checks found exactly the three allowed axioms.

The full library at e05ee84 passed fresh replay from an empty environment using Lean's own kernel. The Python tests provide separate finite checks of conventions and implementations. They do not enter the proof.

The machine theorems establish existence and correctness with a polynomial clock. Some Lean specifications use classical choices of finite numberings. This certificate includes neither an extracted practical solver nor an execution of a full instance at the theoretical constants. The theorem concerns APX-hardness. Membership of FCC HP in APX and a separation of complexity classes are outside its scope.

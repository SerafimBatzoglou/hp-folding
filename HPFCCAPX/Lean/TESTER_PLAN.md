# Assignment tester work plan

**Mathematical tester proved in Lean.** The local relation test, graph alphabet reduction, mixing and walk powering are proved in Lean. Constraint normalization and designated comparison are also proved. The [iteration proof](ITERATION_PROOF.md) constructs [Protect.Tester](FccHP/ProtectProximity.lean) given an exact presentation. The [protected circuit presentation](VERIFIER_PROOF.md) now supplies that input from any verification circuit on a positive number of bits. This plan follows the amplification, input comparison and alphabet reduction framework in [Dinur, The PCP Theorem by Gap Amplification, Sections 6–9](https://www.cs.umd.edu/users/gasarch/TOPICS/pcp/dinur.pdf). The random-length test and its analysis are developed in [the powering proof](POWER_PROOF.md). All sampling describes **weights**. The deterministic reduction must enumerate constant-sized local choices and prove the actual counts.

For an accepting verifier input length $t>0$, write $N$ for the length of the protected word. Given the Boolean circuit for the protected verifier, construct a constant-arity test system with an absolute alphabet bound, explicit designated variables and readings for its $N$ inputs. Every accepting input must extend perfectly. On a satisfiable instance the fraction of failed tests must bound the relative distance of the designated inputs to an accepted codeword up to an absolute factor $L$. Ordinary decision-gap soundness alone does not give this last property.

## Proved local test

See the [four-query proof](TABLE_PROOF.md). The implementation uses a private table on every pair of labels and tests membership with a random offset. There are twelve equally weighted types. [Locations.violated](FccHP/TableCount.lean) proves a fraction at least 1/768 of failed queries on every violated decoded relation. The schedule also covers empty relations. A single vertex table supplies a consistent label to every incident edge.

[Graph alphabet reduction](NETWORK_PROOF.md) is also proved. Each designated vertex can use a visible bit with a specified map to a label. Four binary constraints per query give the fixed alphabet of size 16. The failure fraction of the projected assignment is at most 3,072 times the new failure fraction. Output size is linear for a fixed incoming alphabet. The powering and comparison stages supply the graph and pins and preserve the interpretation of the designated bits.

## Walk amplification with path-indexed opinions

[Mixing and the walk second moment](MIXING_PROOF.md) are now proved. Use Mix.regular with one port permutation for the original paired incidences replicated over all port labels and one for the equality checks. The wrapper uses 16 times the base degree. It guarantees reversible ports and fixed contraction on every positive order, independently of the two supplied permutations. Write $K=64\cdot449^8$. For $Z$ the number of marked directed ports traversed on a stationary length-$2T$ walk, [Mix.full_energy](FccHP/MixEstimate.lean) bounds its second moment by $(1+2K)2T\delta+(2T\delta)^2$ for marking density $\delta$.

[Power.amplify](FccHP/PowerAmplify.lean) now proves the actual amplification bound for arbitrary endpoint reports. For a length uniform in 1 through $2T-1$, the first moment is at least $T^2\delta/((2T-1)s^2)$, with alphabet size $s$. The powered graph has $n d^{2T}(2T-1)$ indexed constraints. Its failed fraction is at least $\min(1,T\delta)/(4s^4(6+4K))$. See the [full proof](POWER_PROOF.md) for the exact statement, reversal argument, and transparent bijection used in the count.

## Proved normalization and comparison

[Normalization](NORMALIZATION_PROOF.md) is proved. With $0<N\le m$ designated inputs and $m$ edges, use two occurrences per edge and $R=1+\lfloor m/N\rfloor$ dedicated positions per input. At degree $d=16\cdot449^{12}$, both the decoded violation fraction and the fraction of dedicated readings changed by rounding are bounded by $12d$ times the normalized violation fraction.

[Compare.round](COMPARISON_PROOF.md) proves the one-round bound for each reference word, using all outward walks and prefixes of lengths below $T$. The pinned output bits survive graph alphabet reduction. The gain is $\min(2\alpha,1/T)$ at the fixed scale in the proof.

## Designated bits and iteration

[Iterate.amplify](FccHP/IteratePolynomial.lean) reaches a constant proximity coefficient from an exact graph presentation by a ceiling logarithm of the original test count many rounds. The explicit numberings, polynomial size and recovery guarantee are proved. See [the iteration proof](ITERATION_PROOF.md).

## Protected verifier

[Verifier.Circuit.tester](FccHP/VerifierProtected.lean) uses existential auxiliary witness bits, local gate predicates, and exact codeword checks by prefix sums. Satisfying assignments project to precisely the protected inputs. The graph has polynomial size. [The protected verifier time proof](PROTECTED_TIME_PROOF.md) gives the uniform construction and cost analysis.

## Small checks of the plan

Run `python3 -B tester_plan_check.py`. It exhausts 256 Boolean tables on the subsets of a three-element alphabet and checks the stated minority, linearity, bilinear defect and dictator conclusions. On a looped four-cycle with three labels and $T=3$, it separately enumerates paths of every length from one through five. For 60 sampled endpoint tables and marked directed edge sets it checks the exact first-moment factorization into popularity counts. The script does not test general mixing, prove second moments or construct a tester.

Run `python3 -B opinion_check.py` for a second check of the first-moment step. It pairs ports with arbitrary reverse labels, includes fixed ports, and generates perfect, constantly rejecting and arbitrary predicates. It exhausts every padded walk and length choice with $T=1,2,3$ on each of the corresponding graphs. In 374,112 samples over 72 instances it checks path reversal, exact factorization of the first moment, the lower bound from plurality, domination by the full bad count and support on rejected samples. The general identity is now proved in Lean. Run `python3 -B power_check.py` to compare the actual Lean decoder and query predicate with independent walk calculations.

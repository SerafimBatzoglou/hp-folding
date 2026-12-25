# The 199/500 theorem for simple cubic HP folding

The theorem is proved for **every finite linear HP word**. A single
deterministic machine produces a valid fold in polynomial time and
earns at least 39.8% of the optimal number of contacts. There is no
promise on the endpoints, length, composition or parity balance.
The bound has no additive loss.

## Read the statement

The two results in [Verified.lean](CubicHP/Verified.lean) are

* `CubicHP.Ratio.cubic_199_500`, against every legal competing fold
* `CubicHP.Ratio.cubic_199_500_optimum`, against the exact maximum

[CheckStatement.lean](CheckStatement.lean) makes the quantifiers
and geometry explicit. There is one machine with finite support
and one polynomial. For every word of length n it outputs the steps
of an injective placement of its n positions in \(\mathbb Z^3\).
Successive points have Manhattan distance one. A contact is a pair
\(i+1<j\) of H positions at Manhattan distance one. Each pair counts
once. The machine reads one bit per residue and outputs three bits
per step. The steps determine the walk up to translation and thus
determine its score. The time bound uses the original word length.

## Why the additive loss disappears

Write \(k\) for the smaller count of H's in the two index parities.
Every lattice edge changes parity. Each internal H uses two of its
six neighbors for backbone steps. The two ends together can supply
at most two more contacts. Counting from the minority parity gives
\(\mathrm{OPT}\le 4k+2\). For \(k=0\) the optimum is zero.

The [mixed](CubicHP/TipMachine.lean) and
[circular](CubicHP/TrackNarrowTime.lean) constructions yield two
valid walks. The solver compares their actual scores. For
\(k\ge25{,}000{,}000\), the price comparison and
[integer reduction](CubicHP/Reduction.lean) give the higher score S
the bound \(10000(S+2427)\ge15921k\). Since
\(15921/10000-4(199/500)=1/10000\), the surplus is at least
2500. This exceeds \(2427+2(199/500)\), so \(500S\ge199\,\mathrm{OPT}\).

For positive k below the cutoff, the solver accepts the geometric
answer if \(500S\ge199(4k+2)\). Otherwise it uses the
[exact fallback](EXACT.md). For any optimal fold, marking the
minority H's and their contact partners preserves the entire
score with at most \(5k+2\) marked positions. A parity-preserving
routing theorem bounds the number of straight runs needed to realize
at least these contacts by a function only of the number of marks.
The search enumerates walks within that fixed run budget. It is
polynomial in n because the cutoff is fixed, even when the majority
count and word length are arbitrarily large. Its constants and degree
make the fallback impractical.

[Combined.lean](CubicHP/Combined.lean) proves the time bound for
choosing by score and switching to exact search. The final argument
uses the program with its score and output routines, so the dependency
audit requires `small_program` and `exact_of_marked` directly.

## Verify from the repository

Use the pinned Lean toolchain in `HPCubic/Lean`. On first setup,
fetch the dependencies and mathlib cache with `lake exe cache get`.

~~~sh
export LEAN_NUM_THREADS=2
lake build
lake env lean -j2 Audit.lean
lake env lean -j2 CheckStatement.lean
~~~

The [audit](Audit.lean) checks every local module. Starting from
the optimum theorem, it reaches the 646 numerical trial proofs,
406 extra path certificates and 971 graph batches covering 3,875
states. All three groups enter the actual closed theorem. Its only
axioms are `propext`, `Classical.choice` and `Quot.sound`.

For an additional check, [ReplayTheorem.lean](ReplayTheorem.lean)
collects the dependencies of the optimum theorem and submits them
to an empty Lean kernel environment. It rejects unexpected axioms,
unsafe or partial declarations and any mismatch after replay.

~~~sh
lake env lean -j2 ReplayTheorem.lean
~~~

The replay passed for all 31,077 declarations at the theorem checkpoint
`5cb29404`. It took about 24 minutes on the development machine.
This uses the same Lean 4.36.0 kernel a second time. It is optional
for a standard build.

[Nanoda 0.4.33](NANODA.md) also independently checked the full proof.
It accepted all 31,077 declarations reachable from the optimum theorem
and 574 additional recursors in the export. The [acceptance record](NANODA_RESULT.json)
includes the audit of both theorem statements and the time guarantee.

For adversarial controls, run

~~~sh
lake env lean -j2 CheckPacked.lean
lake env lean -j2 CheckElastic.lean
python3 -B make_trials.py --negative
~~~

These tests reject ten damaged graph certificates, five invalid path
or contact claims, and one incorrect numerical premise. One altered
detour agrees with the original at minimum length but collides after
stretching. The checker rejects it.

The [full verification guide](README.md) lists the proofs and
reproduction tests. The theorem certifies the mathematical algorithm.
The code comparisons check Python on samples. The theorem makes no
claim that an arbitrary execution of the Python program is formally
verified or that 39.8% is the best achievable approximation ratio.

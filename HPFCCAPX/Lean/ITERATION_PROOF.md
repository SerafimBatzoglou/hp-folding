# From exact constraints to recovery from a fold

[Iterate.fixed](FccHP/IterateFamily.lean) supplies all the proximity testers needed in [Protect.from_testers](FccHP/ProtectFamily.lean), given exact presentations of the protected verifier predicates. An exact presentation is a graph whose satisfying labelings project to **exactly** the desired words. It need not have any gap. In particular the presentation can use existential auxiliary labels.

## Iterating the step

Use graphs with $v$ vertices, $m$ directed constraints, four bits per label, and $0<N\le m$ designated readings. The initial readings can use any Boolean function of a label. [Number](FccHP/IterateNumber.lean) provides explicit maps in both directions between each of the intermediate index types and a consecutive range. For the report alphabet first concatenate the arrays of paths in increasing order of length, then number the functions on that concatenation as mixed-radix integers. This works also for length zero and does not identify distinct paths that terminate at the same vertex. Reindex both endpoints, the constraint predicate and the designated positions. [The reindexing identity](FccHP/IterateIndexed.lean) preserves the exact bad fraction including loops and repeated constraints.

Write $W$ for the accepted words. On satisfiable instances require, for each labeling with bad fraction $u$ and readings $y$, an $x\in W$ with $\alpha\,\mathrm{dist}(x,y)\le u$, using relative Hamming distance. Also require that every accepted word extend perfectly. [Exact.start](FccHP/IterateGood.lean) gives this for $\alpha=1/m$. For a satisfying labeling choose its readings. Otherwise at least one test fails, and any accepted word suffices. On an unsatisfiable instance the proximity condition is vacuous.

The [one-round result](COMPARISON_PROOF.md) applies at fixed $T\ge\mathrm{target}(16)$. Recover the original labeling, choose the reference $x$ for **that** labeling, then apply the pointwise bound. Completeness is preserved by lifting, including the prescribed bits. Thus each round replaces $\alpha$ by $\min(2\alpha,1/T)$. Induction gives at least $\min(2^k/m,1/T)$. With $k=\lceil\log_2 m\rceil$ this is at least $1/T$ including $m=1$, where we take zero steps.

## Size

Let $A$ be the size of the report alphabet, $W_T=T d^{2T}(2T-1)$ the common sample multiplicity, and $H(A)$ the overhead in [graph alphabet reduction](NETWORK_PROOF.md). The combined graph has at most $5m$ vertices and $6W_T m$ tests. The alphabet reduction retains at least $N$ tests and gives a sum of vertex and test counts at most $Cm$, where $C=H(A)(5+6W_T)$. All these constants are absolute for fixed $T$. By [Iterate.amplify](FccHP/IteratePolynomial.lean), after the indicated number of steps the sum is at most
\[
 C^k(v+m)\ \le\ (2m)^{\lceil\log_2 C\rceil}(v+m).
\]
Indeed $C\le 2^{\lceil\log_2 C\rceil}$ and $2^k\le 2m$. The proof bounds the actual graph sizes. The [amplification proof](AMPLIFICATION_PROOF.md) accounts for constructing the tables and addressing them.

## Connection to the FCC word

[Iterate.Exact.tester](FccHP/IterateTester.lean) takes $W$ to be the words accepted by the protected verifier and converts the bit convention to Booleans. Each test reads exactly two four-bit symbols. The violation set is unchanged. Clearing the denominators gives
\[
 m'\,d_H(x,y)\le T\,(\#\mathrm{violations})\,N
\]
for the final $m'$ tests. This is the required tester bound with $L=T$. For a nonempty indexed family with positive witness lengths, apply the existing single-word theorem with threshold $32T$. From every sufficiently good unrestricted fold it returns verified witnesses throughout the feasible prefix. The field stages are now supplied by the [executable packet encoder](TOWER_PROOF.md).

Run `python3 -B iteration_check.py` to compare all 138 binary report tables at scales one through three with a separate Python numbering. The script also checks 1,554 Lean rate evaluations and 10,878 size inequalities including powers of two and adjacent sizes. The theoretical-scale graph is far too large to materialize.

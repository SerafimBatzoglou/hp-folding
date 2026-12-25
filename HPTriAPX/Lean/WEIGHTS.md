# One word for a prefix of satisfiable formulas

Take $t>0$ nonempty three-literal formulas on $m_i$ clauses each. Within a clause the variable indices strictly increase, and each variable occurs in at most $d$ clauses of its formula. Fix a positive inverse tolerance $g$. The output is a single explicit triangular HP word. For every fold of sufficient accuracy the decoder supplies a finite list of assignments for each formula. If all tests through $j$ are satisfiable, one candidate for test $j$ fails strictly fewer than $m_j/g$ clauses.

## Integer weights

The [level estimates](LEVELS.md) hold for $p=1936dg$ and a bound $b$ depending on $t,d,g$ alone. Write $L=164dg$, $C=C_{\rm rel}=8(4b+6)$ and $A=C_U=8000(4b+6)$. [LevelWeights](TriAPX/LevelWeights.lean) uses the same decreasing geometric priorities as Section 10, with a conservative integer radix which permits a direct bound by the number of levels. Set
\[
 R=4LCt+2,\qquad w_i=R^{t-1-i},\qquad B=4LAtR^t+1.
\]
The requested approximation factor is $1+1/B$. These constants are fixed before any sizes $m_i$ enter the computation.

[WeightCopies](TriAPX/WeightCopies.lean) makes $w_i\prod_{k\ne i}m_k$ copies of each formula. Thus the clause count of level $i$ is $n_i=w_i H$ for $H=\prod_k m_k>0$. Write $n=\sum_i n_i$ and $T_j=\sum_{i>j} n_i$. For $i>j$ we have $R n_i\le n_j$. Summing at most $t$ such terms gives $4LC T_j\le n_j$. Also $n\le tR^t H$ and $H\le n_j$, giving $4L U\le B n_j$.

If all tests through $j$ can be satisfied, an assignment satisfies every clause through this level and fails at most $T_j$ clauses. Its fold scores at least $U-C T_j$. Every $(1+1/B)$-approximate fold of score $S$ consequently satisfies
\[
 B(U-S)\le BC T_j+U,\qquad
 4BL(U-S)\le 2B n_j.
\]
Since $B n_j>0$, this forces $L(U-S)<n_j$. [WeightedHost](TriAPX/WeightedHost.lean) applies the contrapositive of the level gap inequality to conclude $g u_j<n_j$.

## Copying and decoding

[CopyIndex](TriAPX/CopyIndex.lean) numbers triples consisting of a level, a copy and a local position. The integer key uses mixed radix with each lower digit bounded by the sum of the corresponding widths. Finite ranking gives an explicit bijection and preserves the order of positions inside every copy.

[FormulaCopies](TriAPX/FormulaCopies.lean) uses this numbering separately for variables and clauses. Variable images are disjoint across copies, and the clauses involving a given variable are images of its original occurrences. The occurrence bound and the increasing order within each clause are preserved. [WeightedCopies](TriAPX/WeightedCopies.lean) checks that the resulting formula is nonempty and has exactly the required level populations.

[CopyRecover](TriAPX/CopyRecover.lean) projects a common assignment to each copy and proves agreement on every literal clause. The sum of the copy failure counts on level $j$ is at most $u_j$, by injection into the failed global rows of level $j$. If each copy failed at least a $1/g$ fraction, we would have $g u_j\ge n_j$, a contradiction.

[BatchWord](TriAPX/BatchWord.lean) uses these projections as its candidates. The satisfying assignments used for the lower bound do not enter the word map or the decoder. This stage ends with a good assignment to a formula. Recovery of a satisfying circuit input from that assignment, the source optimization reduction and the machine-time bounds are separate obligations.

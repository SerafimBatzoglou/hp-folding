# Splitting occurrences and rounding by majority

The step in [SOURCE Section 1](../../HPAPX/SOURCE.md) preceding the [bounded formula reduction](CLAUSE_PROOF.md) uses a family of bounded-degree expanding graphs. The following proof isolates the precise graph property. It includes all variable numbering, padding, and conversion to and from formulas.

## Permutations of ports

For every variable, list its occurrences in input order. Each occurrence has $D$ ports. Use a permutation of these ports, with directed links from the occurrence containing a port to the occurrence containing its image. This permits loops, parallel links and different permutations for different list sizes. [Split.wire](FccHP/SplitNumbering.lean) constructs the global permutation by numbering within each list and transporting the local permutations. No edge connects two different variables.

The required [cut condition](FccHP/ExpanderCut.lean) is that for every two-coloring, the number of directed links whose endpoints differ is at least the smaller color class size. Both orientations count. This condition is vacuous for an empty list or a singleton.

## The new formula

Give each occurrence a Boolean variable and retain the original clauses on those copies. For each directed link from $x$ to $y$ add, for both Boolean values $b$, the clause
\[
       (x\ne b) \lor (y=b) \lor (y=b).
\]
The two clauses together fail exactly once if $x\ne y$, and never otherwise. For $\ell$ original clauses there are $(1+6D)\ell$ new clauses on $3\ell$ copies. Each copy occurs once in the original slots, twice per outgoing port and four times per incoming port. [Split.bounded](FccHP/SplitDegree.lean) proves the bound $1+6D$ using the inverse permutation. This counts repetitions and self-loops. Copying a satisfying assignment gives a satisfying assignment by [Split.satisfiable](FccHP/SplitClauses.lean).

## The reverse direction

Take the majority on each list, choosing false for a tie or an unused variable. Each changed copy endangers at most one original clause. The number of changed copies equals the sum of smaller class sizes. [Split.wire_expands](FccHP/SplitTransport.lean) bounds this by the total number of disagreeing links, using the cut condition separately on each variable. Charge each such link to the failed implication with $b$ the source value. These charges are distinct from each other and from original clauses. Thus [Split.recovery](FccHP/SplitRecovery.lean) bounds the number of original clauses violated after rounding by the number violated in the expanded formula. This is a bound on counts, so the desired fractional accuracy parameter must be multiplied by $1+6D$.

## Handling arbitrary list sizes

It suffices to have degree $d$ permutations on sizes $c^t$ for some fixed $c>1$. For $n>0$ choose $m=c^{\lceil\log_c n\rceil}$, so $n\le m\le cn$. Map vertex $i$ to $i\bmod n$. There are $c$ groups of $d$ ports at each new vertex. Group $\lfloor i/n\rfloor$ carries the old ports of $i$, and unused ports carry loops. This is conjugation of the old permutation plus the identity by a fixed numbering. Any coloring on the $n$ vertices lifts to the $m$ vertices, with neither color class shrinking since the first $n$ vertices keep their indices. Every old disagreement injects into a new disagreement. This proves [Expander.pad_cuts](FccHP/ExpanderPad.lean). Use the empty permutation for $n=0$.

[Split.from_powers](FccHP/SplitPowers.lean) consequently needs only the power-size graph family and its cut proof. For $D=cd$ and graph parameter $5688\cdot6(1+6D)^2K$, the one-word theorem gives strictly fewer than $\ell_i/K$ failed clauses at each eligible threshold when $K>0$. [Split.word_bound](FccHP/SplitSize.lean) gives an explicit bound of $C(J,D,r)(1+\sum_i\ell_i)^4$ letters. This controls output size, with time bounds separate.

## Checks and scope

After the build run `python3 -B split_check.py`. The test uses powers of two through eight with degree eight, including loops. It compares every literal of all 1,455 expanded clauses on seven inputs, verifies occurrence counts, and checks all 1,680 copy assignments against independent majority and loss calculations. It includes unequal list sizes, missing variables, ties and inconsistent clauses. This finite test does not give a family on unbounded sizes. The [expander proof](EXPANDER_PROOF.md) discharges the requirement for all powers.

# One round of amplification with designated inputs

[Compare.round](FccHP/CompareRound.lean) transfers a proximity guarantee from a binary constraint system to its explicit 16-symbol successor. A positive number $N$ of designated readings and at least $N$ original edges are required. The old alphabet has $s$ symbols, an explicit ordering for plurality and a pair of labels encoding bits with a left inverse. Four-bit symbols use the two constant tuples, read at coordinate zero.

## The two families of constraints

Use [normalization](NORMALIZATION_PROOF.md), with $n$ positions including $M$ dedicated copies, and [powering](POWER_PROOF.md). Add one pinned vertex for each new visible bit. The pinned report is constant at the label encoding that bit. Read it at the empty word. All other vertices have arbitrary reports.

* For each walk start use all powered queries, with $T$ copies of each.
* For each dedicated position choose a length $a$ from zero through $T-1$, take that prefix of a full word of length $2T$, and compare the new visible bit to the designated reading of the terminal report on the reversed prefix. Include an extra unused choice among $2T-1$ indices.

There are $W=T d^{2T}(2T-1)$ queries per start in each family. The total is $(n+M)W\le 6mW$ for $m$ original constraints. [Compare.weights](FccHP/CompareWeights.lean) proves $n+M\le 2n$ and $n+M\le5M$ with the common multiplicity. Thus if the combined failure fraction is $u$, the powered fraction is at most $2u$ and the comparison fraction is at most $5u$.

Fix any reports and decode each position by the plurality of endpoint opinions. A discrepancy between the decoded dedicated reading and its raw bit forces at least $1/s$ of the tests on this copy to fail, because those giving the plurality label all fail. [Compare.vote_mass](FccHP/ComparePrefix.lean) proves the prefix distribution by an explicit product bijection. [Compare.raw_error](FccHP/CompareReading.lean) sums over all dedicated copies and adds the changes from rounding. The dedicated copies have identical multiplicities for every designated input.

Let $\delta$ be the normalized graph failure fraction under the decoded labels, $C=12d$, and $L=4s^4(6+4K)$ as in the powering estimate. The original assignment obtained by rounding has failure fraction at most $C\delta$. Its designated bits are at relative distance at most $C\delta+5su$ from the new bits. Powering gives $\min(1,T\delta)\le2Lu$.

Apply the earlier [alphabet reduction](NETWORK_PROOF.md), retaining the raw bits. Its failure fraction $v$ satisfies $u\le3072v$ for the recovered reports, and [Compare.visible_bits](FccHP/CompareRound.lean) checks the exact equality of the recovered visible bits. Conversely, each satisfying original assignment extends by copying, truthful reports and constant pin labels, then evaluation tables and truthful query tuples. [Compare.lift_ok and read_lift](FccHP/CompareCompression.lean) prove satisfaction and equality of all designated readings.

## Choosing the scale and tracking proximity

Take any reference word. Write $x$ for its relative distance to the recovered original readings and $z$ for its distance to the new readings. Suppose the old guarantee gives $\alpha x$ at most the original failure fraction, for $\alpha\ge0$. Choose
\[
  T \ge 3072(6CL+5s+2L)+1,\qquad
  \beta=\min(2\alpha,1/T).
\]
The desired conclusion $\beta z\le v$ follows in two cases.

1. If $T\delta\ge 1$, then $T\beta z\le1\le2Lu$.
2. Otherwise $T\delta\le 2Lu$. The triangle inequality gives $z\le x+C\delta+5su$. Since $\beta\le 2\alpha$, $\beta\le1$ and $T\beta\le1$, we obtain
\[
  T\beta z \le 3CT\delta+5su \le (6CL+5s)u .
\]

In either case $T\beta z\le Tv$. The [scalar proof](FccHP/CompareGain.lean) and [transfer](FccHP/CompareTransfer.lean) apply to every reference word independently. This allows the accepted word to be chosen **after** recovering the old assignment. A complete assignment tester needs an initial circuit system and a bound on the iteration.

## Independent checks

Run `python3 -B compare_check.py`. The checker samples actual tagged ports for a four-position system with a complemented input reading. It independently traces the endpoint and the return labels, and checks the report, visible bit and acceptance on 256 Lean queries. It tests 672 parameter choices by exact rational arithmetic, including the boundary between the two cases. These tests exercise small walk lengths and the arithmetic separately. The full graph at the theoretical scale is too large to materialize.

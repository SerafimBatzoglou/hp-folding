# The matching instance and its HP word

## Exact units

Use the [PASSES](../PASSES.md) choice $Z=100K^2w$ with $K=10^{40}(m+1)^{20}$. For the integer trim, label adjustment and label step, respectively, set
\[
   a=10^{67}(m+1)^{34}w,\qquad L=10a,\qquad T=100L.
\]
Then $Z=10^{15}(m+1)^6a=10^{12}(m+1)^6T$. Thus these integers implement precisely $\eta Z,\lambda Z,\tau Z$. If $e$ is the error in the [extraction theorem](PACKING.md), then $10^{19}(m+1)^6 e\le Z$ gives $10000e\le a$. This implies the strict overlap margin $120e<a$ and the total trimming bound $2e+2am\le Z$.

## Labels and physical indices

Rails.Instance represents a balanced list by three maps on indices $0,\ldots,m-1$ with values in $0,\ldots,q-1$. Values elsewhere are irrelevant. Repeated triples are allowed. Frames occupy indices $[0,m)$, tokens $[m,m+3q)$, and covers $[m+3q,2m+2q)$. Element $j$ in the three respective classes has token index $m+j,m+q+j,m+2q+j$. Its numerical label for index $i$ is $(i-m+1)T$. These labels are injective and spaced by at least $T$. Multiplying the largest by 1000 gives at most $1000(3m)T\le Z$. Two selected frames that agree in one original coordinate would share that token, contradicting the disjointness proved by the [decoder](WELLS.md). Instance.wells gives a feasible matching of the input list directly from the scaled packing.

Each frame occupies 10 groups, each token 5 and each cover 30. The three blocks start at $0,10m,10m+15q$. Instance.owner divides the offset inside the appropriate block by 10, 5 or 30 and adds the first piece index of that block. Instance.address and owner_start prove both directions, including the empty cover block at $m=q$. The resulting intervals are disjoint and exhaust $40m-15q$ groups.

In fact $8$ divides $Z$ and every label, and $4$ divides $L$. In the frame, token and cover formulas this gives divisibility of **each** radius by four, even after the indicated divisions by two. Thus half the sum of consecutive radii is even. The total frame length is also divisible by four and at most $1000mZ$.

## A single word for all matchings

Instance.plan encodes $Z/4-1$, the frame sum divided by four and half of each radius. The block immediately preceding mobile group $j$ uses the following two equal movement lengths.

* At $j=0$ and at the final block use $J=10^5(m+1)^2 T^2$.
* At the first group of a subsequent frame use $(88Z+L)/2+2w$. At the start of any other new piece use $J$.
* Inside a piece use $(R_{j-1}+R_j)/2+2w$.

These are the three choices in [PASSES](../PASSES.md). Every length $b$ is even and at least four, and the word generator recovers $b$ from $b/2-2$. Consequently the internal movement sum is exactly the one used in straightening. Instance.scaled, bounded, large and printed now supply all assumptions of Plan.Printed.extract for this one plan. No matching or fold is used to set a length.

## Unrestricted soundness

For any fold of Instance.word let $s$ be the ceiling minus its score. The ceiling is the actual twice-minority bound. When $672s<M$, Plan.Printed.extract gives a packing after discarding $d$ pieces with $3d\le400s+3\cdot66{,}690$. On each valid index the radii agree with those of the matching inventory. The packing predicates only inspect valid indices, so different default values elsewhere have no effect. The trim and numerical bounds above then give a feasible matching with at least
\[
                      q-338-60d \ \ge\ q-8000s-4{,}001{,}738
\]
triples. When $672s\ge M$, the empty matching suffices. Instance.witness proves this statement for every balanced input and every unrestricted fold with no residual geometric premises. The exception set in this proof is defined using proof-level operations. A solution algorithm and its complexity require separate arguments.

## Executable recovery without finding the proof's exceptional set

Use the measured centers and straightened positions already specified by the word and fold. Neither construction needs the rejected labels. Form the list of all ordered pairs of input piece indices, including the diagonal. On a diagonal entry test the cardinal direction, all internal tangencies and containment of every square in the enlarged strip. Off the diagonal test all interpiece separations. Scan the list from the end. If a pair fails and neither endpoint has already been removed, remove both endpoints. Leave the set unchanged otherwise.

These tests are exactly equivalent to Strip.Packing on the remaining labels. Every failure is covered at the end since the removed set only grows. For the cost, fix any exceptional set $U$ whose deletion gives a valid packing. At every step the removed set $B$ satisfies
\[
                       |B|\le2|B\cap U|.
\]
Indeed each new failing pair costs at most two deletions and contains at least one fresh member of $U$. This includes loops. Consequently the algorithm always gives a packing and costs at most twice the loss of the existence proof.

Apply the same matching decoder to this packing, without branching on the HP score. The matching property is unconditional. In the low-deficit case the count gives
\[
                q\le h+338+120(400s/3+66{,}690)
                 = h+16000s+8{,}003{,}138 .
\]
In the high-deficit case $q\le8000s$ suffices. This is Instance.quality. Instance.soundness gives the ceiling and the numerical statement of Section 1 of [APX](../APX.md) for the computable function Instance.decode on the literal word. The scan uses $(2m+2q)^2\le16m^2$ pair tests. Each piece has at most 30 squares. The full machine-level polynomial running-time proof remains open.

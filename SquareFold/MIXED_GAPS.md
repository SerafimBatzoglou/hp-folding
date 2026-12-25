# Two singletons in the gap argument

**S139 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice with both ends free,
[solve.best](solve.py) constructs an injective unit-step walk in
deterministic polynomial time. Let \(v=\operatorname{OPT}\) and
let \(V\) count the adjacent nonconsecutive H pairs of the walk.
The following guarantee supplements [S137](BUDGET.md) and has
no additive loss.
\[
       v\le115,\quad v\ne58\quad\Longrightarrow\quad
                       V\ge\frac{69}{200}v .
\]
The proof is computer-assisted. No claim of an exceptional word
with optimum 58 is made. The unrestricted three-eighths goal
remains open.

## 1. Reduction to three capacities

Let \(m\le M\) count the H sites by index parity, set
\(n=m+[M>m]\) and \(U=m+n+1\). Each contact uses a side of
each parity, with two available sides per internal H and three
per H end. When counts tie some parity has at most one H end.
Thus \(v\le U\).

For \(v\le115\) the rounded S137 score \(\lceil10v/29\rceil\)
already suffices except at \(29,58,87\), by integer comparison.
Use [S110](PREFIX_SHARDS.md) at 29. At 87 we need 31 contacts.
At \(U\ge90\) [S99](SHORT_RUNS.md) suffices since
\(\lfloor(9U-1)/26\rfloor\ge31\), or three eighths holds already.
This leaves \(U=87,88,89\), at each of which 31 suffices even
against \(U\) itself. We prove the requests directly at these
capacities and use S137 at all unchanged ones.

[The solver step](concentration.py) accepts the current score
if sufficient for \(69/200\) against the actual degree bound.
Otherwise keep the first \(m,n\) H sites on the two parities
and temporarily treat every other H as P, drawing every index.
Use S105, S106, S83 and S94 with request \((n,31)\), including
the S85 interval search when needed, as in [S133 Section 2](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities).
Take the best and allow stopping at 31. Restoration cannot hurt.
Here \(m=43,44\), so all fixed-center candidates are available.
The S99 early-return tests cannot skip these searches since
\(26\cdot31\ge9U\) and \(100000\cdot30\ge34622U-105332\).
These operations are polynomial. No cycle comparison is needed.

## 2. A matching lemma with two singleton partners

Use [S135](GAPS.md)'s padded circle and notation. The X,Y counts
\(N,L\) give \(a=N-x\ge b=L-y\) units after grouping maximal
clusters at spacing two, taking the singleton first in an odd
cluster. Here \(x,y\) count doubles, \(k=b-y\) counts Y
singletons, and the first and then every other X site in each
cluster give \(a\) fixed centers, mutually spaced at least four.
Select any \(E,F\) isolated X,Y sites, in \(P,Q\) original parity
runs respectively. Let \(d\) bound how many of the \(E\) sites
are outside the centers. An isolated site has neither immediate
neighbor among the H sites under consideration.

**Observation.** The two rows of the finite matching lemma in
[S135 Section 2](GAPS.md#2-a-finite-matching-lemma) for 20 and
21 Y tokens still ensure **31 contacts** when up to two of the
Y tokens are singletons. The tokens must form an admissible
grouping for [S83](SWING.md), and the stated X tokens must be
free of immediate Y neighbors.

Indeed the enumerations use only token colors. The argument
freeing a center by removing one or two neighboring tokens
works unchanged because each singleton may be given two places,
as in [S130 Lemma 1](BLOCKED_CENTERS.md#1-the-compatibility-graph).
Removing whole units cannot merge two clusters. Among sixteen
nested pairs at least fourteen use Y doubles. Their charge in
half contacts is at least \(14\cdot4+2\cdot3=62\).
When all Y tokens are doubles the same argument gives 32.

For \(N=L=43\) put
\[
                D=\left\lceil (F-(k-2)_+)_+/2\right\rceil .
\]
The following conditions each suffice for 31 contacts.

| Y doubles | Minimum \(a\) | Minimum \(E-d\) | Additional condition |
|---|---:|---:|---|
| \(y\ge19\) | 33 | 22 | \(P\le8\), or \(Q\le2,\ D\ge10\), or \(Q\le3,\ D\ge12\) |
| \(y=18\) | 35 | 24 | \(Q\le2,\ D\ge9\) |
| \(y=21\) | 33 | 21 | \(Q\le2,\ F\ge20,\ a-b+\lceil(F-Q)/2\rceil\ge22\) |

**First two rows.** Keep all Y doubles and up to two of the
original singletons. This leaves at least 21 units in the first
row and exactly 20 in the second. At least \(D\) units meet the
chosen Y sites. Choose 22 or 24 isolated X centers respectively.
Each Y unit is confined to one gap of these centers. The sites
from each represented Y run are in one gap, since no center
separates successive sites within such a run. Thus the units
meeting the surviving chosen sites occur in at most \(Q\) gaps.
For a condition requiring 9, 10 or 12 such units, keep that
many witnesses when trimming the list to 20 or 21 units.
The other positions can be filled arbitrarily. The X tokens
from an original X run stay consecutive, so the number of
runs per color in the token order is at most \(P\). The final
order now satisfies the corresponding S135 row.

**Last row.** Use all \(b=22\) Y units for the moment. There
are at least 21 free X centers. If necessary increase this to
22 by deleting the first site of one double as follows.
With exactly 21 free centers, [S132 (2)](RETAIN.md#2-a-count-for-retained-sites)
gives at least
\[
                    a-21-b+\lceil(F-Q)/2\rceil\ge1
\]
blocked centers that can be freed by such a deletion. The
deleted site touches a center and so is not isolated. The
second site survives as a singleton starting a new cluster.

Keep 22 free centers and drop the one original Y singleton.
The 21 remaining Y units include at most one singleton. At
least \(F-1\ge19\) of the chosen Y sites survive, meeting at
least ten units. Each original represented Y run still lies in
one gap of the 22 centers. This remains true for a center just
freed, since that X was already present in the original H list
and could not lie between members of a single Y run. Every
surviving double lies entirely in a gap because the centers
are free. Hence the two largest Y token runs together have at
least ten units. The S135 row at 21 applies, proving the claim.

## 3. Checking all three requests

Assume failure at \(t=30\). Enumerate the double counts and
\(0\le u\le\min(N+2y,L+2x)\), where \(u\) counts selected HH
backbone edges. Put
\[
    K=61(a+b)+2u-NL-2ab,\qquad
    \delta=(a+b-(N-2x)k)_+ .
\]
Apply the [S137 comparison](BUDGET.md#3-reapplying-the-incidence-test)
with preliminary tables through directed count 32. Omit directed
and flag tests at a tie. Both checks verify \(a>b,\ u<m\) before
the detailed calculation. Use S132's single-run and two-block
caps, the second incidence test, and S132 step 4 for the isolated
totals \(E,F\), omitted-site bound \(d\), and credit \(G_0\).

At \(U=87\) first include the one-run bound of
[S135 Section 4](GAPS.md#4-from-the-gap-lemma-to-the-approximation-ratio).
Here \(a\ge b\ge22\), so 21 units of one isolated run already
give at least 63 half contacts. For fewer units the failure
inequality is \(3c+j+z+(j+z-c)_+\le61\) in that notation.
Apply it to both colors and tighten the X double cap to \(d\)
after step 4.

Use S109's slot and two-run tests and S133's alternating test,
imposing S132 (1) on the run counts \(P,Q\). Apply Section 2
at \(U=87\). For the remaining run counts minimize
\(Z=\sum_{i,j}\min(e_i,f_j)\) for positive parts with totals
\(E,F\) and the largest X part fixed, as in S133. Failure requires
\[
           2Z+2PQ+\delta\le K,\qquad 2Z-PQ+G_0\le K .
\]
The replay first uses \(Z\ge PQ+\min(E-P,F-Q)\) at \(U=87\).
Indeed subtract one from each part and apply
\(\sum_{i,j}\min(s_i,t_j)\ge\min(\sum_i s_i,\sum_j t_j)\)
to the nonnegative remainders. This follows by twice summing
\(\min(x,y)+\min(x,z)\ge\min(x,y+z)\). The resulting lower
bound for the first left side increases with \(Q\) for fixed
\(P\ge1\), allowing an early stop. Both comparisons leave zero
cases, contradicting failure.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 143,993,945 | 287,613,763 |
| Pairs of double counts | 1,057 | 1,519 |
| Cases entering the detailed calculation | 2,503 | 8,037 |
| Detailed parameter tuples | 520 | 520 |
| Maximum detailed directed count | 18 | 18 |
| Detailed profiles before pruning | 386,339,015 | 386,339,015 |
| Tuples compared with Python | 57 | 57 |
| Distinct final run tests | 9,643 | 82,410 |
| Unresolved | 0 | 0 |

The independent enumerations are those of S133. The replay also
counts 18,014 uses of the last row of Section 2. The separate
[walk audit](audit_mixed_gaps.py) checks 15 solver steps and three
each of direct requests, nested drawings and full solver runs.
All 24 walks passed with 1,251 contacts counted directly from
index pairs. The drawings test the implementation. The exhaustive
comparisons and reductions give the proof. External review and
formal verification are pending.

## 4. Reproduction

~~~sh
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_mixed_gaps.py
python3 replay_mixed_gaps.py
python3 audit_mixed_gaps.py
~~~

# Fifteen forty-fourths for every square HP word

**S113 theorem.** On every finite linear HP string, [solve.best](solve.py)
gives a deterministic polynomial-time fold with
\[
                    V\ \ge\ \frac{15}{44}\,\mathrm{OPT}.
\]
The walk has distinct vertices, unit steps on the ordinary four-neighbor
square lattice and both ends free. Only adjacent H pairs at nonconsecutive
indices score. There is **no additive loss**. The ratio is
\(34.090909\ldots\%\), an increase of \(1/1100\) over
[the uniform S110 guarantee](PREFIX_SHARDS.md). The proof is
computer-assisted. The general three-eighths question remains open.

## 1. Which capacities need a new guarantee?

Let \(v=\mathrm{OPT}\), let \(m\le M\) be the two counts of H sites
by index parity, and put \(n=m+[M>m]\), \(U=m+n+1\). Each contact
uses one site of each parity. Each H site has two available sides,
plus one extra for each H end. Thus \(v\le U\), also when the H ends
have the same parity. The solver uses \(U\) or the sharper degree
bound from the actual ends. It never needs \(v\).

Through \(v=53\) we have three eighths by S110. If \(v\ge54\), then
\(m\ge26\). Except when three eighths already holds, the earlier
comparisons give
\[
 V\ge\max\{20,\lceil17v/50\rceil,W(U)\},\qquad
 W(U)=\max\{\lfloor(9U-1)/26\rfloor,
       \lceil(34622U-105332)/100000\rceil\}.
\]
Here 20 and the term in \(v\) come from S110. The ordinary bound
against \(U\) is [S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs).
The surplus alternative there already gives three eighths.
For \(U\ge200\) the second term of \(W(U)\) is at least \(15U/44\)
by substitution at 200 and the larger slope thereafter.

For \(54\le v\le U<200\), retain a pair only if 44 times the above
integer maximum is strictly less than \(15v\). The following table is
exhaustive. The last column is \(t+1=\lceil15U/44\rceil\) for every
listed capacity, including the larger capacity when two are listed.

| Possible \(v\) | \(U\) | Required contacts |
|---:|---:|---:|
| 91 | 91, 92 | 32 |
| 94 | 94, 95 | 33 |
| 97 | 97, 98 | 34 |
| 100 | 100, 101 | 35 |
| 135 | 135 | 47 |
| 138 | 138 | 48 |
| 141 | 141 | 49 |
| 144 | 144 | 50 |
| 147 | 147 | 51 |
| 150 | 150 | 52 |
| 179 | 179 | 62 |
| 182 | 182 | 63 |

[The forward calculation](check_rounding.py) enumerates \(U,v\).
[The independent calculation](replay_rounding.py) stops at 220,
since \(9/26-1/221>15/44\). It fixes a possible score
\(20\le V<76\), requiring \(44V<15U\),
\(44V<15\min(\lfloor50V/17\rfloor,220)\) and \(W(U)\le V\).
For a fixed \(U\) it requests one more than the largest surviving
score. Both calculations check agreement with the solver's table.

We use the old guarantees outside these 16 capacities, where the last
solver step is unchanged. At the 16 capacities the next argument proves
the required score directly unless the requested fraction of the actual
degree bound has already been reached. This avoids any dependence on
the old stopping test at the changed capacities.

## 2. The additional folding step

Use [the S107 selection](concentration.py). Keep the first \(m\)
minority and \(n\) majority H sites, replacing every other H by P
without deleting any residue. Restoring the original H's cannot reduce
the score. On the selected word evaluate the isolated-site insertions
[S105](INSERTS.md) and marked insertions [S106](FIVE.md). For
\(U=91,94,97,100\) also evaluate the [S83](SWING.md) nested
matching. Lastly use the [S94](INNER_TURN.md) symmetric and directed
comparisons with request \((n,t+1)\), including the S85 directed
search if needed. A score of \(t+1\) permits immediate stopping.
All are polynomial procedures. There is no assumption on the ends or
the spacings in these comparisons.

## 3. Why the requested score is reached

Assume all candidates fail. Use [S107 Section 5](CONCENTRATION.md#5-finite-proof-and-replication)
with the capacities and integer targets in Section 1 above. We give
the changes and the bounds needed to replay that argument.

Group each parity into doubles at spacing two with a singleton first
in odd clusters on the padded even circle. Write \(N,L\) for the X,Y
counts in either order, \(x,y\) for their double counts, and
\(a=N-x\ge b=L-y\) for their unit counts. Put \(k=L-2y\).
Let \(u\) count selected backbone HH edges. Define
\[
 J=NL+2ab-(2t+1)(a+b),\quad K=2u-J,\quad
 \delta=(a+b-(N-2x)k)_+ .
\]
For each parity take its runs in the cyclic list of H sites and
record the positive counts of isolated H sites in them. Write \(P,Q\)
for the numbers of positive parts and \(Z\) for the sum of the
pairwise minima over the two lists. If \(G\) is the larger extra
credit of the two S94 readings, [S107 (4)](CONCENTRATION.md) requires
\[
 2u-10\le G\le K,\quad
 2Z+2PQ+\delta\le K,\quad 2Z-PQ+G\le K,\quad
 6Z+2G+\delta\le3K.                                            \tag{1}
\]

1. Apply S107 steps 1 and 2 without using any unpadded cycle filter.
   The tests are \(J\le10\), the S94 directed and incidence
   inequalities, the S93 flag comparison and the credit bound in
   (1) with \(Z\ge(m-u)_+\). Split \(u\) into its two directed
   counts and apply S107's directional bounds, using its table
   through 22. Every survivor has \(a>b,\ u<m\), both directed
   counts at most 17, and \(U\) among **91, 94, 97, 100**.
   This accounts for the four extra S83 calls.
2. Bound the individual isolated run sizes by \(e,f\) using the
   three drawings of [S107 Section 2](CONCENTRATION.md#2-three-drawings-limiting-a-single-run).
   Include the [S108 whole-unit lemma](BLOCKS.md#2-two-blocks-of-x-units).
   In particular when
   \[
      4\lfloor a/2\rfloor\ge2(t+1)+k+2,\qquad t+1\ge3x,
   \]
   we have \(f\le2t-L-x+1\). This follows by dividing the X units
   into two blocks outside the isolated Y run. If \(s_i\) Y sites
   lie outside the enlarged span of block \(i\) and the block has
   \(d_i\) doubles, failure forces \(s_i+d_i\le t\). For a run of
   size \(r\), sum these inequalities using \(s_1+s_2\ge L+r-1\)
   and \(d_1+d_2=x\).
3. Use the last inequality of (1) with the S107 minimum of \(Z\)
   at totals \(N-u,L-u\) and maximum parts \(e,f\). For the
   remaining cases generate the S106 directional profiles. For
   speed we use a common upper bound on the allowed number of
   marked X doubles and on the allowed number of Y singletons
   **only in these profile generators**. The forward check verifies
   \(x\le9,k\le10\) here and uses 9 and 10. The replay verifies
   both at most 10 and uses 10 for both. In the unit enumeration,
   \(x\) limits the marked X doubles and \(k\) enters the lower
   bound on the number of paired mixed edges with sign minus.
   In the edge enumeration they are upper limits on X usage and
   unpaired mixed edges. Increasing them only adds profiles.
   All geometric and run bounds above use the actual counts.
4. Combine the two directional profiles as in S107 steps 3 and 4.
   For each reading use its lower credit \(g_i\), upper bound on
   incidences and counts \(l_{X,i},l_{Y,i}\) of long first marks.
   The incidence bounds together must allow the required number of
   incident centers. Take \(G\ge\max(2u-10,g_1,g_2)\) and the
   isolated totals at least
   \[
     E=N-\lfloor(u+l_{Y,1}+l_{Y,2})/2\rfloor,\qquad
     F=L-\lfloor(u+l_{X,1}+l_{X,2})/2\rfloor .
   \]
   Use the smallest \(Z\) at these totals in the last test of (1).
   Finally enumerate \(P,Q\), minimizing \(Z\) with the given numbers
   of parts and testing both remaining run inequalities of (1).
   S107's minimization lemma fills the parts to their caps in
   order, starting from one when the counts are fixed. Its
   monotonicity proof justifies using lower totals and removing
   dominated profiles. **No case survives**, proving the theorem.

## 4. Reproduction

Run from SquareFold with assertions enabled.

~~~sh
python3 check_rounding.py
python3 replay_rounding.py
python3 audit_rounding.py
python3 audit_concentration.py
~~~

[The forward program](check_concentration.py) generates unit types
and minimizes on explicit lists. [The replay](replay_concentration.py)
enumerates edge types in both orders and takes dot products of counts
of parts reaching each positive level. They use the new comparisons
when called with a target table. Their default runs retain S107.

| Check | Forward | Replay |
|---|---:|---:|
| Inventories | 13,018 | 16,772 |
| Initial profiles | 8,016,588 | 15,978,665 |
| Comparisons reaching detailed profiles | 911 | 2,151 |
| Detailed directional records | 19,625,966 | 22,182,930 |
| Distinct final run tests | 34 | 104 |
| Unresolved | 0 | 0 |

The [coordinate audit](audit_rounding.py) exercises all 16 capacities,
including tied counts and unbalanced examples with extra H sites.
It checks 96 calls to the additional folding step, 16 direct
requests, four run drawings and two full solver calls. It verifies
118 walks and recounts 8,205 contacts by original index pairs.
The S107 regression checked 1,040 walks with 8,566 contacts.

These are computational checks with two implementations of the
counting argument. External review and formal verification are pending.

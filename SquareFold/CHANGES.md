# A sufficient count of changes between pairs and singletons

For an arbitrary finite linear HP word on the ordinary square grid
let \(m\) be the smaller H count by index parity. Choose either
parity as X, calling the other Y.

* Keep all Y sites. Discard from consideration all X sites adjacent
  along the chain to any Y. Scan the remaining X's in order, taking
  each if at least four indices beyond the last one taken.
  Let \(x\) be the count taken and \(h=\max(0,m-x)\).
* In the Y list, group successive sites two indices apart greedily
  into disjoint pairs S. Each remaining site is a singleton L.
  This grouping is linear. Now read the resulting sequence of
  S and L **cyclically**, ignoring X. Let \(K\) be its number
  of S-to-L changes. Write \(k=\min(K,m)\).

**Theorem 1.** For any word, if either choice gives
\[
                           2k^2>3m(3h+4),                         \tag{1}
\]
then [solve.best](solve.py) achieves at least \(3\,\mathrm{OPT}/8\).
This permits both adjacent H sites and two-step gaps on both
parities. Only the selection discards sites. Every residue appears
in the output walk, including both free ends.

**Theorem 2.** If there is no HH and X sites are at least four
indices apart, then \(K>\sqrt{6m}\) suffices. With equal counts
of the two parities, **\(K>\sqrt{3m/2}\)** suffices.
In the balanced case [S50](RANKS.md) also works when there are
at most \(\sqrt m\) disjoint Y pairs, whatever their positions.

The first condition is nonvacuous even at positive density of
discarded sites. For example take \(m=3n\), \(n\) repetitions
of S,L in the Y units, and \(3n\) X sites. Then \(K=n\) and
\(h<2n/27-4/3\) suffices. The X sites can be distributed in any
order compatible with the stated units and counts. In particular
one can include separated instances of both HH and two-step
X gaps, each costing at most one discarded X when the changes do
not add other adjacent or short gaps.

## Counting mixed comparisons

Use the selected word of X sites and partner units S,L. Let \(A=x\),
let \(y\) be the original Y count, and let \(s,\ell\) be the counts
of S,L. Write \(B=s+\ell=y-s\), and assume first \(A>B>0\).
Use [S50](RANKS.md) with the recovery count \(E\) and the number
\(M\) of strict comparisons of S with a lower-rank L.

**Lemma.** For arbitrary token order we have
\[
                           3E+M\ \ge\ 2K^2/3.                     \tag{2}
\]

In each compressed row mark every L whose preceding partner
in that row is S. There are \(K\) such L's in each row. Indeed
the two readings reverse cyclic order and the numbers of changes
in the two directions are equal. A marked L in this paragraph
is a distinguished partner, regardless of any plain slots between
it and the preceding S.

Of the \(K^2\) pairs of distinguished L's, one per row, consider
first those with ranks differing by at least two. In the row with
larger rank \(d\), the preceding partner S is in the same marked
run, since \(d\ge3\). It has rank \(d-1\), still strictly larger
than the opposite L rank. Charge this comparison to \(M\).
The assignment is injective since the S determines its next
partner. Its row identifies which direction was used.

Let \(r\) be the smaller number of marked runs of the two rows.
Fix a distinguished L in the other row. In any run of the row
with \(r\) runs, among the three possible ranks within one of its
rank there are at most two distinguished L's. Indeed consecutive
partners cannot both be distinguished. Thus there are at most
\(2Kr\) uncharged pairs. Each pair of marked runs contributes a
simultaneous end on one shift, so [S47](RECOVER.md) gives
\(E\ge r^2\). Combining,
\[
            3E+M\ge 3r^2+K^2-2Kr
                     =3(r-K/3)^2+2K^2/3 .
\]
This proves (2).

## Passing from the selected sites to the original target

The selection is nonconsecutive and has X spacings at least four.
Taking the earliest possible X is optimal in count since the
\(j\)-th greedy X is no later than the \(j\)-th in any other
admissible choice keeping every Y. The [two-direction proof](FLOOR.md)
applies to the selection. It uses all original distances and yields
a score at least \(\lfloor W\rfloor\). The [ordinary degree bound](SPARSE.md#parity-and-ends)
is \(\mathrm{OPT}\le2m+2\) on the original word. It suffices to
prove \(4W>3m+4\). Indeed \(W\) is half-integral, and for the four
residues of \(m\), \(4\lceil(6m+6)/8\rceil-2-3m\) equals
\(2,3,4,1\), respectively.

Assume (1). It implies \(2k>9h+12\) since \(k\le m\), so in
particular \(m\ge7,\ x\ge m-h>3h+4\) and \(s\ge k>3h+4\).

If \(B\ge x\), keep \(x\) partners including \(\min(s,x)\)
heavy ones for the numerical matching. On this balanced token
circle, split into two halves of size \(x\). Pair every partner
of one half to the X's of the other in opposite order. The counts
agree. Do the same with the roles of the halves exchanged and
use the heavier matching. Thus
\[
                 4W\ge3x+\min(s,x)>3m+4.
\]
Discarding other partner units for this comparison is harmless
because the algorithm optimizes over every nested submatching.

If \(B<x\), put \(Q=3E+M\), so \(Q>m(3h+4)\) by (1) and (2).
The weighted bound of S50 gives
\[
                    4xW\ge3xy+(x-y)(3y-4s)+Q.                    \tag{3}
\]
For \(x\ge m\) and \(y=m\) the part beyond \(3mx\) is at least
\((x-m)m+Q>4x\), since \(s\le m/2\).

Otherwise \(x=m-h,\ y=m+v\) with \(v\ge0\). This includes \(x=m\)
when the original X count is the smaller one. Now \(s>h+v\)
since \(y-s<x\). The part beyond \(3mx\) in (3) is
\[
  -3mh+4s(h+v)-6hv-3v^2+Q
      \ \ge\ -3mh+4h^2+2hv+v^2+Q>4m\ge4x .
\]
This proves Theorem 1.

For Theorem 2 take \(h=0\). For \(m\ge7\) the stated first
threshold implies (1), and smaller cases follow from
[S16](UNIVERSAL.md). For balanced counts use (2) and the second
test of [S50](RANKS.md#application-to-the-last-balanced-residue)
directly, giving the smaller threshold.

## Implementation and audit

The selection is [priced.retain](priced.py). Both parities are
tried in the existing quadratic-time matching and drawing program.
If the whole word is eligible, the previous endpoint choices are
still included. The only early return in [solve.best](solve.py)
is exact on its stated family. [ranks.sufficient](ranks.py)
tests (1) separately.

Run `python3 check_changes.py`. It checks the charge by recording
the actual ordered pairs of partners used and testing for duplicate
charges. In 31,086 token circles there were 129,975 far comparisons
and 54,254 near ones. It also checks both X choices on all binary
words through length 12, including a search for a larger feasible
X selection. The index-pair audit checked 16,484 selected walks.
All 102 larger examples met (1), including 54 with HH and 48 with
short gaps on both parities. These checks supplement the general
proof and its earlier finite lemmas. External review and formal
verification remain outstanding.

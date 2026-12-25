# Freeing centers by regrouping the other parity

**S143.** Take any finite linear HP word on the ordinary
four-neighbor square lattice, with both ends free. We count
nonconsecutive adjacent H pairs in an injective unit-step fold.
The following sufficient test works at every size. It extends
[S142 (1)](FOURTEEN.md#2-combining-retention-and-matching)
to allow deletions at either end of a cluster and at centers
touching two H sites. It does not by itself improve the
unconditional ratio of [S137](BUDGET.md).

## 1. Inventory

Pad to even length with four or five P's. Choose any nonempty
sets of H sites of opposite index parities X and Y, ignoring all
other H sites without moving them. Let \(N,L\) be their sizes.
Within each parity make maximal clusters at spacing two. Group
each into doubles, with a leading singleton in an odd cluster.
Let \(x,y\) count doubles and \(a=N-x,\ b=L-y\) count units.
We need no ordering of \(a,b\). Take every other X starting
with the first of each cluster. These \(a\) fixed centers have
mutual spacing at least four. A center is free if it touches
no retained Y site along the backbone.

Call a site isolated if neither immediate neighbor is selected.
Take any \(E,F\) isolated X and Y sites respectively. Let \(Q\)
count the circular runs of Y in the selected H list containing
at least one of the chosen \(F\) sites. Let \(d\) bound the number
of chosen X sites that are not fixed centers.

**Exact counts and a spacing bound.** Let \(u\) count selected
HH backbone edges, \(A\) the X gaps of two, and \(\alpha,\beta\)
the selected HHH triples with X and Y endpoints respectively.
Count overlaps. The full isolated totals and a valid bound are
\[
 E_{\rm all}=N-u+\beta,\qquad F_{\rm all}=L-u+\alpha,\qquad
 d=\min\{A-\alpha,\ x-\lceil\alpha/2\rceil\}.                 \tag{1}
\]
Each edge contributes one incidence of each color. A site
counted twice is the middle of one triple, proving the totals.
An omitted isolated X has a fixed predecessor two steps back
with an unselected middle site. Distinct omissions give distinct
such gaps. Also every X gap with selected middle has exactly
one omitted endpoint. It is nonisolated and can account for at
most two gaps. There are \(x\) omissions in all. This proves
both bounds in (1). Smaller valid \(d\)'s work as well.

## 2. Simultaneous release theorem

Write \(k=b-y\), the number of odd Y clusters. Put
\[
\begin{aligned}
 T&=\max\{0,E-d,a-L+F\},\\
 D&=a-b+\lceil(F-Q)/2\rceil,\\
 J&=a-\left\lfloor\frac{L-F+\min(2k,b)}2\right\rfloor.
\end{aligned}
\]
For a request \(0\le c\le a\) define
\[
 n=(c-T)_+,\qquad \ell=(c-\max(T,D,J))_+,\qquad
 s=\min\{n+\ell,\ \max(n,2c-2a+L-F)\}.
\]
One can free at least \(c\) fixed centers while retaining
**simultaneously** at least
\[
                  b-\ell\ \text{Y units and}\quad y-s\ \text{Y doubles}.       \tag{2}
\]
Negative lower bounds can of course be replaced by zero.

**Proof.** Let \(t\) be the actual number free to start. Each
blocked center has either one or two Y neighbors. Their sets
of neighbors are pairwise disjoint by the spacing of centers
and use at most \(L-F\) sites. Thus \(t\ge T\). Write \(p\)
for the number with one neighbor. Counting incidences gives
\[
                      p\ge 2(a-t)-(L-F).
\]

There are two ways to identify centers with just one neighbor
whose simultaneous release costs no units.

* [S132 Section 2](RETAIN.md#2-a-count-for-retained-sites)
  gives at least \(D-t\) centers touching only first sites of
  doubles. Indeed, of the \(b\) last sites of units, at least
  \(\lceil(F-Q)/2\rceil\) are isolated by pairing the chosen Y
  sites within their runs. Each remaining last site obstructs at
  most one center. First sites of doubles cannot be two apart.
  Removing the indicated first sites leaves each second site
  starting a new cluster and preserves the unit count.
* A sole neighbor has to be an endpoint of its Y cluster.
  If it were interior, a Y two steps away on the other side
  of the center would also touch it. Odd clusters supply at
  most \(2k\) such endpoints and at most \(b\), since a cluster
  with two distinct endpoints has at least two units. Thus at
  least \(\lceil(p-\min(2k,b))/2\rceil\ge J-t\) distinct even
  clusters have such a neighbor. Choose one center per such
  cluster. Removing one endpoint from a cluster of length \(2r\)
  leaves \(2r-1\) sites, still \(r\) units. This works at either
  endpoint, with a fresh grouping afterwards.

Use the larger collection. We do not sum their sizes. If
\(t\ge c\), do nothing. Otherwise let \(m'=c-t\). Take that
many blocked centers, giving priority to the chosen collection,
then to any other centers with just one neighbor. Remove only
the Y neighbors of the taken centers. After the preferred
removals at most
\[
             (c-\max(t,D,J))_+\le\ell
\]
centers remain to process. Each costs at most **one** unit,
even with two neighbors. Those neighbors are two steps apart
and therefore consecutive in one current cluster. No earlier
removal took either site. Removing \(j=1\) or \(2\) sites from
a cluster of size \(r\) leaves pieces with a total of at least
\(\lceil(r-j)/2\rceil\ge\lceil r/2\rceil-1\) units. Regroup
within each surviving cluster.

A single site removal loses at most one double, by retaining
every old disjoint pair that avoids it and then taking a maximum
pairing. It remains to bound the total number of removed sites.
At most \(\ell\) centers have two hits among those taken.
In addition the exact number taken with two hits is
\((m'-p)_+\), since single hits took priority. The number of
sites removed is at most \(n+\ell\) and at most
\[
 m'+(m'-p)_+\le\max\{m',2c-2a+L-F\}
                    \le\max\{n,2c-2a+L-F\}.
\]
This proves (2). The construction is deterministic using index
order to break ties. [release.py](release.py) implements it.

## 3. Application to folding

If \(b-\ell\ge z\) and \(y-s\ge w\), where \(0\le w\le z\),
retain \(z\) units preferring doubles. A zero request for
doubles is automatic. Discarding whole units cannot merge
clusters. At least \(c\) centers are free and all \(a\) centers
remain available for a matching lemma that can recover more
of them. When \(\max(T,D)\ge c\), we have \(\ell=0,\ s=n\),
recovering S142 (1).

For example, let \(B=\min(c,z),\ A'=\max(c,z)\). For \(B\ge2\),
[S63](SHARPEN.md) on the free centers and retained units gives
\[
        h=\left\lfloor B-\frac{B(B-1)}{2A'}\right\rfloor+1
\]
nested opposite pairs. Use \(h=B\) for smaller \(B\).
At most \(\min(h,z-w)\) partners are singletons. Thus by
[S83](SWING.md) a sufficient condition for three eighths is
\[
            4h-\min(h,z-w)\ \ge\ 2\lceil3U/8\rceil
\]
for any upper bound \(U\) on the **original** optimum. The
[swing search](swing.py) on the original word can use all
these choices. Its drawing includes every residue, and restoring
H sites cannot reduce the score. This is polynomial time.
[solve.best](solve.py) uses that search unless three eighths
has already been attained, including the special rail case
whose score is at least \(4r-1\) on \(4r\) H sites with P ends.

A second application uses [S142 Section 1](FOURTEEN.md).
At \(a\ge23,\ c=13,\ z=14,\ w=12\) its compatibility graph
gives eleven pairs including at most two singleton partners,
hence 21 contacts. Here are two words where the numerical test
S142 (1) alone does not supply 13 free centers. Positions
start at zero and unlisted sites are P. In both words include
\(20j\) for \(0\le j<12\) and \(20j+2\) for \(0\le j<4\)
as X sites.

* Include Y sites \(20j+5,20j+7\) for \(0\le j<14\).
  Add X sites \(20j+8\) for \(0\le j<11\).
  Then \((T,D,J)=(12,12,18)\). The even cluster rule
  frees a thirteenth center while keeping all fourteen units
  with at least thirteen doubles.
* Include \(20j+5\) for \(0\le j<15\) and \(20j+7\) for
  \(0\le j<13\) as Y sites. Add X sites \(20j+6\) for
  \(j=0,\ldots,8,13,14\). Now \((T,D,J)=(12,11,11)\).
  Here \(n=\ell=s=1\), so at least fourteen of the fifteen
  units and twelve of the thirteen doubles survive.

Both have \(N=27,L=28,a=23\). The degree upper bound is at
most 56, so 21 suffices for three eighths. These examples
separate the tests, without claiming a limitation on other
ways of folding the words.

## 4. Checks

Run the following from SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined probe_rays.cpp -o .scratch/probe_rays
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_prefix.cpp -o .scratch/replay_rays
python3 audit_release.py
~~~

[The audit](audit_release.py) independently counts isolated sites
and greedily pairs from the other end of odd clusters. Over all
length-14 HP words with both parities present, in both orientations,
it tested 32,258 inventories and 88,930 requests from \(t\) to \(a\).
There were 16,608 requests using at least one two-hit release.
The HPH bound improved \(d\) in 608 orientations and the even
cluster bound gave 1,530 requests retaining every unit beyond
both \(t\) and \(D\). Enumerating possible one-hit and two-hit
populations gave the same two maxima for 371,910 abstract
parameter choices through 20 centers. These are maxima of the
accounting bounds, without assuming geometric attainability.

The 194 drawings were checked for length, injectivity, unit
steps and actual contacts by index pairs before and after
restoring sites. The examples above scored 32 and 30 after
restoration. The other 192 walks scored 3,512 in total.

As a separate regression, the old [S110](PREFIX_SHARDS.md)
worker stopped in group 0 at 26 sites per parity. The audit uses its
failed refinement and the representative with every even gap
set to two printed for its unit flags.
Both [S138](RAY_PREFIX.md) recurrences give 28 and 31
respectively, over the target 21. The four literal folds
scored 36, 37, 38 and 38. This addresses that failure only.
The complete 64-group calculation is a separate test.

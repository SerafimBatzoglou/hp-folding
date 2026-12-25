# How many P sites can touch an H cluster?

**T8.** Let h be positive. Use the notation of [T5](ENDS.md).
There are \(P=g+L\) distinct P sites immediately next to an H on
the chain in the trimmed word. Write
\[
 d(t)=\lceil\sqrt{12t-3}\rceil,\qquad
 j(t)=\min(3,2t-d(t)).
\]
Then a new upper bound is
\[
 \mathrm{OPT}\ \le\ 3h-Z-
 \min_{\sum t_i=h,\,t_i\ge1}
 \max\left\{\sum_i d(t_i),\;P-\sum_i j(t_i)\right\}.
\]
It can be combined with the conflict bound by taking the smaller.
All components here refer to adjacency among H sites, including
the covalent H edges.

## Exterior neighbors of one component

For a finite connected set of t lattice vertices with e edges
between them, at most \(3t-e+3\) vertices outside the set have
a neighbor in it. This includes vertices in holes.

First, every connected set with at least two vertices admits a
vertex of degree at most three whose removal leaves it connected.
In fact it has two such vertices. If there is no cut vertex,
take the minimum and maximum of a generic linear functional.
Its sign splits the six directions into two triples. If there
is a cut vertex v, take two different components after its deletion.
On each component together with v, apply induction and choose
a resulting vertex other than v. Each chosen vertex has the same
degree as in its smaller set and its removal leaves the whole
set connected via v. The two-vertex case is immediate.

Now induct on t. For one vertex the count is six. Restore the
vertex removed above. Let k be its number of neighbors already
present, so \(1\le k\le3\). The restored vertex ceases to be
an exterior neighbor. Among the \(6-k\) other positions in its
neighbor hexagon, at least two are already exterior neighbors.
Indeed, in the cyclic list of six positions at least two distinct
unoccupied positions border an occupied position, since there
are at least three unoccupied and at least one occupied.
Thus the increase is at most \(-1+(6-k)-2=3-k\), as required.

## Accounting for components

Assign each of the P specified sites to a component containing
one of its chain-neighbor H's. Assign a singleton between H's
only once. For a component of size t with e edges let p count
the assigned sites and put \(b=3t-e\). The line bound of T5
gives \(b\ge d(t)\). The exterior-neighbor lemma gives
\(p-b\le3\), and the two chain directions per H give
\(p-b\le2t-d(t)\). Thus \(p-b\le j(t)\). Summing both
lower bounds on b gives the displayed result since the score
equals \(3h-Z-\sum b_i\). This works even when distinct
components have common exterior neighbors.

[ports.py](ports.py) computes the minimum by retaining the least
sum of d at each possible sum of j for a fixed total t. It adds
one component at a time from the empty partition. The table is
polynomial in the finite size range and is used here only at
bounded h. No assumption of connectedness of the entire H set
is made.

For example, on \(0^7 L^{13}0^7\) one has \(h=28\), \(Z=14\)
and \(P=26\). The minimum boundary cost is 23, giving
\(\mathrm{OPT}\le47\) where the previous bounds gave 50.
A fold of score 31 therefore clears five eighths in this example.

Run `python3 -B ports.py` with assertions enabled. The regression
compares all 2,047 HP words through length ten against exact
optima. It also checks the boundary table through h = 70 against
the line bound and the inequality \(4b\ge3p\). The latter follows
from \(p\le2t\) for \(t\le6\) using \(d(t)\ge3t/2\) on that
range, and from \(p\le b+3\), \(b\ge9\) for \(t\ge6\).

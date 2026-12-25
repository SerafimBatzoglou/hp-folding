# Local markers and the per-level loss

The following proof replaces the planar edge count in (9.2) with a direct argument on each page. It also reduces the constants. All measurements of the score deficit below use $D=2(U-S)=2\Delta$.

## Four pairs in either reading

A LocalPair stores two marked block starts in word order, with the same block size. Its pool contains the scanned contacts with these two roots in that order. A LocalUnit contains four pairs $A,B,C,D'$ between its terminal indices. It requires $A$ to contain $B$ strictly, and each consecutive pair in the list $A,C,D',B$ to interleave in either order. Both the Section 6 spelling $C\,A\,D'\,C\,B\,D'\,B\,A$ and its reverse have these properties.

The unit is good when all four pools are nonempty. LocalUnit.decode selects actual contacts by least rank, returning the pair of $A,B$ contacts if good, and no result otherwise. The crossing path of length three forces opposite page bits by [the marker page theorem](PAGES.md). The nested order transfers to the actual contact endpoints by order of the roots. LocalUnit.decoded proves this for a successful result. Good units need no orientation flag.

## A counting lemma allowing shared endpoints

Place vertices at $0,\ldots,m-1$. Each edge $(a,b)$ has $a<b$ and length a multiple of the positive period $p$. Forbid $a<c<b<d$ for two edges $(a,b),(c,d)$. There are no other requirements. In particular arbitrarily many edges can arrive at or leave a single vertex.

**Claim.** For vertices in $[l,r]$ the number of distinct starts times $p$ is at most $r-l$. The same holds for finishes.

Induct on the number of edges. If there is an edge, choose one $(a,b)$ of minimum start. Count the start $a$ just once, regardless of how many edges have it. Every start strictly between $a$ and $b$ ends at or before $b$, and every remaining start is at least $b$. Apply induction to the edges with starts strictly inside, in $[a+1,b]$, and to the later ones in $[b,r]$. Both families omit the chosen edge. The former bound is $b-a-1=kp-1$, so at most $k-1$ distinct starts occur there. Adding $a$ gives at most $k$. The latter bound is $r-b$. In all, the number of starts times $p$ is at most $kp+r-b=r-a\le r-l$. Reversing the vertex order proves the finish bound. Arches.starts and Arches.finishes formalize this argument. Truncated subtraction handles empty lists.

The distinction between edges and starts matters. For $p=3$, the edges $(0,6),(0,3),(3,6),(6,9)$ obey the hypotheses and have four edges, but just three starts and three finishes. Sanity.lean checks this sharp example and one with nested edges of different residues. A separate enumeration over 284,659 noncrossing families also passed. It used all $1\le m\le12$, $1\le p\le m+1$, omitting only $p=1$ for $m>8$. The formal proof is independent of that enumeration.

## Application to the scan

A Level lists the local units in actual word order. The label of the first marker in each pair is reserved to that pair and markers in other units of this level. Equal sizes in distinct units force the difference in unit indices to be a multiple of $p$. These are requirements on the eventual word construction.

On each page project every inter-unit link to its pair of unit indices. Strict alternation there would imply strict alternation of the scanned marker roots on that page, since the unit intervals are disjoint and ordered. Thus the claim bounds the number of units incident to repairs on the two pages together by $4(m-1)/p$ for $m>0$. A level of size at most $p$ admits no such link. The proof does not assume a matching on the contracted units.

If a bad unit is untouched by repairs, consider a pair with empty pool. Its first root must be missing. Otherwise the equal size of its scanned partner and reservation leave only the intended second root, since the scan excludes loops. The scan reads roots in word order, giving an edge in the pool. Distinct units charge distinct missing roots. Fold.extract bounds these by $11D$. For $m\le242 f_j$ this proves

$$
 p\,\#\{\text{bad units}\}\le 11Dp+4\max(m-1,0)\le11Dp+968 f_j .
$$

## Scope of the clause count

Incidence stores finite clause sets of size at most $D_v$ for each disk and $2D_v$ for each wall index. The union for the damaged objects on this level costs at most $D_v$ times the disk loss plus twice the total [wall loss](ANCHORS.md) in the same units. Since $2\cdot44D/3\le30D$, the bound on affected clauses times $p$ is $D_v(41Dp+968f_j)$.

Incidence.transfer obtains the stronger constants $82$ and $968$ in (A) **conditional on coverage**. For $\Delta<f_j$ each failed clause must belong to this union, and the selected roof must meet the timing and spacing hypotheses. Otherwise the trivial count $f_j$ suffices. The construction of the incidence sets and the geometric proof of coverage for a single decoded assignment are still necessary. No assignment or hardness theorem is inferred from the count alone.

## Constructing a level from the host word

Use zero-based level $h<t$, occurrence index $i$ in that level's actual backbone order, and physical strip $a<4$. After the guard and wall alphabets put $b_0'=88+2b_s$. [DiskLabels](TriAPX/DiskLabels.lean) uses
$$
       j(h,i,a)= b_0'+4(hp+(i\bmod p))+a+1 .
$$
The largest allowed tag is $b=b_0'+4pt$. Division into blocks of four forces equal strip numbers and group numbers at a collision. Since the residues are below $p$, equal group numbers force the same level and residue. For $i<i'$ the difference of quotients then writes $i'=i+kp$.

[LabeledUnit](TriAPX/LabeledUnit.lean) constructs the four labeled strips at the common spacing parameter $T=100(2b+100)$ and uses $K=900000T$, $E_*=1000K$. At every radius at least $10^{18}E_*$ it gives the reference word and the displaced traces throughout the allowed range. The equalities of the two underlying racks and radii are proved separately to avoid expanding the full paths during elaboration.

[Series](TriAPX/DiskSeries.lean) takes the actual ordered occurrences in a host spelling. Each is an [insert](INSERT.md) in either direction with its prescribed rack. Every tag higher than $b_0'$ must come from such an occurrence. These conditions prove the global tag bound. [UnitRoots](TriAPX/UnitRoots.lean) identifies the eight roots with exactly the eight physical visits. Given a host marker with the same size as a unit marker, invert the host scan to locate the triple. Its tag is higher than $b_0'$, so it comes from a disk. The collision rule locates it on the same level. Within the same disk the two sides of the strip are the only possibilities. In a different disk the occurrence numbers agree modulo $p$. This proves the reservation and period conditions of Level.

[SeriesBudget](TriAPX/SeriesBudget.lean) applies the scan count and size theorems simultaneously. With an even number of host triples and at most $242 f_h$ units on this level, the single missed set satisfies
$$
 p\,|\mathrm{missed}_h|\le 22(U-S)p+968 f_h .
$$
For sufficient radii the chosen disks of all other units have the stated inner and outer ball bounds. Distinct decoded disks on the level are disjoint, including their rims. This result still needs the host triples, their positions and the ordered occurrence lists from the reduction.

## Restricting a global drawing to one level

The physical proof for one list can serve several logical levels. Use one formula $F$ and give each clause a level. Require that clauses on different levels have disjoint sets of variables. This is ensured by the disjoint copies in the manuscript. We do not need the clauses or disk positions of a level to be consecutive.

[LocalRoles](TriAPX/LocalRoles.lean) and [LevelCounts](TriAPX/LevelCounts.lean) label each disk by the level of its first user. Every disk has a user, and all users have the same level. For each clause, the possible roles are the three supply columns of each of its 49 stations, its 49 ordinary tests and its 46 auxiliary checks. Taking the union over a set of $n_j$ clauses on one level therefore accounts for every disk on that level and gives at most $(3\cdot49+49+46)n_j=242n_j$ such disks.

[LocalPalette](TriAPX/LocalPalette.lean) orders each level's disks by global position. Use the integer $1+jp+(r\bmod p)$ at local rank $r$ of level $j$, with $j,r$ zero-based. Reserve zero for out-of-range arguments. Equal integers force equal level and equal rank modulo $p$. [PaintedLevel](TriAPX/PaintedLevel.lean) shows that if equal marker lengths force equal such integers, the restricted sequence has both the reservation and period properties used by [the two-page bound](TriAPX/Level.lean).

[LevelSlice](TriAPX/LevelSlice.lean), [LocalBudget](TriAPX/LocalBudget.lean) and [ColoredBudget](TriAPX/ColoredBudget.lean) retain the original wall incidences and restrict the disk incidences to this list. Any affected clause on level $j$ is still affected after restriction, because all its disks belong to that level. In the small-deficit case every failed clause is affected by the original geometric argument. The two wall contributions are unchanged and the disk contribution now uses the count $242n_j$. In the large-deficit case the total clause count alone suffices. Thus, for the *same* assignment decoded from the fold, with $u_j$ its number of failures on this level,
\[
 p u_j\le d(41pD+968n_j).
\]
Here $D=2(U-S)$ for the generated host. This argument includes empty levels. The physical condition for this proof is that equal disk marker lengths imply equal assigned integers.

## Implementing the refinement in the word

[DiskLabels](TriAPX/DiskLabels.lean) refines a group $g$ to $g(e+1)+c$, where the extra palette has values $0\le c\le e$. Equal disk labels now imply equality of the original group, the extra color and the strip number. With $e=0$ the labels of the original construction are unchanged.

[ColoredHost](TriAPX/ColoredHost.lean) uses just one physical list with original period one. Its original group is always zero. With $t$ logical levels, take $e=tp$ and $c=1+jp+(r\bmod p)$ as above. This leaves one unused group at zero and gives the bound
\[
 b=88+2b_s+4(tp+1).
\]
The local rank is computed using the disk order of the original formula. Changing the palette preserves this order definitionally. Clause tests use the row parity and position in the clause and the gates use the column numbering. None of these quantities read the metric scales. The new bound is used throughout the geometry, including all lengths of disk paths, guards and leads.

[ColoredSeries](TriAPX/ColoredSeries.lean) identifies each physical root with its corresponding triple in either reading direction, so equal marker lengths imply equal colors. The resulting estimate for every unrestricted fold of the generated word is
\[
 p\,u_j\le d\big(82p(U-S)+968n_j\big).
\]
GapParameters.simultaneous uses the same assignment across all levels. GapParameters.cost realizes any assignment with at most $C_{\rm rel}$ lost contacts per failed clause in total, and GapParameters.inventory proves $0<U\le C_U n$. All three conclusions use the same word.

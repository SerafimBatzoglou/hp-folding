# Contact paths by integer crossing counts

This note gives the proof checked in Minority, Flux, Diagonal, Bend and Forest. It covers the initial contact graph argument of [the geometric review](../REVIEW_APX.md). The graph whose vertices are H indices is different from the later incidence graph on whole arms.

## Counting each contact once

Each lattice step changes the sum of the coordinates by one in absolute value. Thus its parity minus the word index parity is constant along the backbone, regardless of where the walk starts. Contacts therefore match opposite index parities. The sum of the numbers of partners over H sites of either one parity equals the score. Summing over both parities counts each twice. In particular the product of the two H counts is another upper bound, useful when one side is tiny.

Let $B$ be the H sites of a chosen parity and $A$ all the others. If both free ends are P, the two backbone neighbors of each H occupy distinct neighbors on the grid, leaving at most two contact partners. With $S$ the score, this gives the exact formula
\[
             2|B|-S=\sum_{i\in B}(2-\deg i).
\]
This bounds the number of degree shortfalls on that side. If the fold has approximation factor $1+a/d$ and any witness has score $S_0$, then
\[
       d(2|B|-S)\le d(2|B|-S_0)+a\,2|B|.
\]
The optimum exists for every word since a straight walk exists and scores lie in a bounded set of natural numbers. No optimum witness is needed to compute the score.

## No four H sites on a unit face

Suppose the word can be cut so that H sites on the same side have equal index parity and those on opposite sides have opposite parities. Four H sites on a unit face would give two disjoint lattice paths between opposite corners, using the two portions of the backbone. We prove that this is impossible by an integer computation.

Write $e=(1,0), n=(0,1)$. Let the first path run from $p$ to $q=p+e+n$, reversing it or swapping paths if necessary. For an oriented edge $a\to b$ give a test site $z$ the value
\[
     [z_x<a_x]\big([z_y<b_y]-[z_y<a_y]\big).
\]
Brackets denote zero or one. Write $F(z)$ for the sum along the path and $R(z,a)=[z_x<a_x,\ a_y=z_y+1]$.

* If $z+e$ is off the path, $F(z)=F(z+e)$. A change would require a vertical crossing incident on $z+e$.
* If $z+n$ is off the path, $F(z)-F(z+n)=R(z,q)-R(z,p)$. On every edge the difference is $R(z,b)-R(z,a)$, since a horizontal edge changing the ray test in that row would have to use $z+n$. These differences telescope.

For $C(z)=[z_x\le p_x,\ z_y=p_y]$, the same horizontal difference law holds when $z\ne p$ and the same vertical law holds when $z+n\ne p$. Consequently $F-C$ is constant along any disjoint second path. If that path connects $p+e$ and $p+n$, both endpoints have $C=0$. But the two laws applied directly at $z=p$ give
\[
          F(p+e)=F(p),\qquad F(p+n)=F(p)-1.
\]
This contradicts constancy. The Lean proof uses induction on a path in an allowed set of sites. It does not invoke a topological separation theorem.

## Bends and the forest count

Assume also that no backbone P is between two H neighbors. At a contact bend whose two neighbors are saturated, their common fourth grid corner must be H. Indeed otherwise each saturated neighbor uses it as a backbone P, which is impossible. The previous result excludes that fourth H. Hence the middle of three H sites with saturated outer sites has to be straight.

In any nonempty subset of H sites where each has two contact neighbors in the subset, all these neighbors are saturated. Maximize the sum of coordinates in the subset. Its two contacts must be opposite by straightness, so one has a strictly larger coordinate sum. This contradiction proves that every nonempty induced subgraph has a vertex of degree at most one. Applying this to the support of a putative cycle proves acyclicity.

Lean identifies the exact graph degree with the number of partners and the number of edges with the score. The finite forest identity then gives, including isolated vertices,
\[
        \#\text{components}+S=|A|+|B|,\qquad
        \#\text{components}+|B|=|A|+(2|B|-S).
\]

The control word PHPPHPPHPPHP in Sanity.lean has polar ends and no shared backbone P. Its indicated fold has four contacts making a cycle. Lean proves no cut of that word satisfies the parity split. This checks why the split assumption must be retained.

## From spacers to the 21 arms

Spacers takes $a+b$ successive H positions. Their start is a positive number of P letters. The distance following each is at least three and the last entry is the number of trailing P's. The only odd inter-H distance is the transition from the first block of $a$ H's to the second block of $b$. The literal word is a list with H exactly at those prefix sums. Their strict separation gives Capped and PrivateP. Exactly one parity change gives SplitAt. For $a>0$ the two parity counts in order are $a,b$.

With $m$ triples and $q$ elements per class, $1\le q\le m$, put $t=40m-15q$ and $M=3(39+33t)$. The number of extra ranks per rail row is $A=171M$ and the guard count on each arm is $G=1000A$. Write $T=2A+M$. For row indices from zero the map from the arm index $i$ in the word is $2i$ for $i<11$ and $41-2i$ otherwise. Summing the widths gives
\[
        a=11G+3T,\qquad b=10G+2T.
\]
RowCounts applies the forest theorem to every fold of this whole family. The score ceiling $D=2b$ is at most $2\cdot10^{10}m$ and the number of components is exactly $G+T+(D-S)$.

RowRanks proves a bijection from pairs of arm indices and local ranks to the H positions. The first eleven arms traverse increasing ranks, the remaining ten traverse decreasing ranks. Schedule takes the intra-row distances indexed by the lower local rank, the nineteen even and one odd inter-arm distances, and the two tails. It constructs the global distance list by finding the arm whose range contains the given rank, reversing the local spacer index when needed. Timing proves the resulting H positions differ by the sum of the correct prescribed spacers on **every** local interval, with the direction determined by the arm. All these statements still allow arbitrary intra-row distances of even length at least four. The particular long runs and internal patterns of RAILS and PASSES have to be supplied separately.

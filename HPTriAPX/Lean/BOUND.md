# The triangular score bound without planar face counting

This is the argument verified in the Lean modules from Local through Blocks. It proves the numerical upper bound of Section 2 and the component counts at equality. The manuscript's proof uses Euler's formula. The following direct growth estimate and supporting lines avoid that dependency.

Let $X$ be a finite set in the triangular lattice. Write $n=|X|$, let $I$ count **oriented** adjacent pairs in $X$, and let $B$ count the sites of $X$ together with all their neighbors. Suppose each $x\in X$ has two distinct designated neighbors outside $X$, called ports. Let $P$ count their union. Every site has at most four occupied neighbors and $P+n\le B$. We prove
$$
                         I+P\le5n .
$$

First let $X$ be connected. At a site with $1\le d\le4$ occupied neighbors, the neighbors form a six-cycle with at least two unoccupied vertices. At least two of the unoccupied vertices neighbor an occupied one in the cycle. In fact if there is only one unoccupied run it has two distinct endpoints, and otherwise there is at least one endpoint per run.

Grow $X$ from one point by adding a neighbor of the current set each time. When the new point already has $d$ occupied neighbors, it is already counted in $B$. Of the six neighbors, the $d$ old points and the two unoccupied vertices just identified are already counted as well. So $B$ increases by at most $4-d$, while $I$ increases by $2d$. The initial value of $I+2B$ is 14. Thus
$$
                        I+2B\le8n+6 .
$$
The proof of Joined.growth also allows starting at any nonempty subset, by maximizing the size of a subset meeting this growth estimate.

For $n\ge2$, consider the six linear functionals
$$
             \pm(2x-y),\quad \pm(x+y),\quad \pm(2y-x).
$$
Each is positive on one triple of consecutive directions. All six triples are represented. At a site with $d$ occupied neighbors, at most $4-d$ such triples can be entirely unoccupied. Indeed, the unoccupied directions split into runs, and a run of length $a$ contributes $\max(a-2,0)$. Each functional attains a global maximum somewhere in $X$ and contributes a triple there. Consequently
$$
                         I+6\le4n .
$$
The two local facts about a six-cycle are verified for all subsets by Lean kernel evaluation in link_counts. The global inequalities are proved for all finite sets meeting their respective hypotheses.

Adding and dividing by two gives $I+B\le6n$, and hence the required $I+P\le5n$. For a singleton $I=0,P=2$, so the inequality is strict. For disconnected sets split along a cut without edges, apply the result recursively to each part, and use subadditivity of the port count. Equality on a connected set forces $I=4n-6$, $P=n+6$ and $B=P+n$. In particular every exterior neighbor is used.

For an injective walk on a word with isolated H letters and polar ends, take $X$ to be its H sites and designate the two covalent P neighbors of each H. Then $I=2S$, where $S$ is the HP score. The $h$ P sites immediately following H letters are distinct. Also take the P immediately before each H with no H two indices earlier. These $r$ additional P sites are distinct from each other and the first group. Thus $P\ge h+r$, and
$$
                         2S+r\le4h .
$$
This is Fold.score_blocks. The argument uses no geometric condition on how the word is folded. Sanity.lean supplies an 18-letter witness with $h=r=6$ attaining $S=9$.

## The factor 22 without enumerating split gaps

Write $P(X)$ for the **set** of designated neighbors of the sites in $X$, with the assignments fixed throughout the argument. Define
$$
                 d(X)=5|X|-I(X)-|P(X)|.
$$
This is nonnegative by External.budget. Call a connected component clean if $d=0$ there and none of its ports are also used by another component. For any set $Q$ of already reserved ports we can select a family $F$ of clean components avoiding $Q$ such that
$$
   |P(X)|\le |X|+11d(X)+6|P(X)\cap Q|+6|F|.
$$
For a connected set the growth estimate gives $|P(X)|\le|X|+6+d(X)$. When $d>0$ the extra costs fit inside $11d$. When $d=0$ the six are paid either by a meeting with $Q$ or by selecting the component.

Split a disconnected set into nonempty parts $Y,Z$ with no edge between them. Write $A=P(Y)$, $B=P(Z)$, $o=|A\cap B|$. Recurse on each side reserving the other side's ports as well as $Q$. This guarantees the selected families together remain clean. The two reservation counts sum to at most $|(A\cup B)\cap Q|+2o$. The two port counts sum to $|P(X)|+o$, and $d(X)=d(Y)+d(Z)+o$. Thus each overlap costs at most $2\cdot6-1=11$, exactly covered by the deficit. This is External.select.

Apply this with $Q$ empty to the entire H set. A pair of H letters two indices apart share a port, so both lie in a clean component whenever one does. This gives the predicate Fold.Whole and prevents splitting any alternating block that touches a selected component. For any whole subset of the H sites, count the right ports and the left ports at global block starts. They exhaust all the ports because every other left port already occurs as a right port. Hence $|P(X)|=|X|+r$ globally, and the analogous formula holds on each retained component with its own number of starts. Each clean component therefore has exactly six starts and different components have disjoint start sets.

Now $d(X)=4h-2S-r=2(U-S)$ for the entire H set. By the selection estimate at most $11d(X)=22(U-S)$ starts are omitted. The formal conclusion is Fold.retain. This proof is existential. The complexity of finding the components in the eventual solution conversion is a separate obligation.

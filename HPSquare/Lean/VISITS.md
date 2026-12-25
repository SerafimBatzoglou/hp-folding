# From the arm forest to many disjoint paths

This is the checked path-counting part of Sections 1–2 of [the review](../REVIEW_APX.md), with a stronger guard bound. Use the [incidence forest](PAGES.md) and the [degree and straightness lemmas](CONTACTS.md). Call a site full when it is H and has contact degree two. The counts here refer to components of the **contact graph on H sites**. Their images are paths in a different graph whose edges represent arms.

## A path of full sites cannot repeat an arm

Consider a simple contact path between two full sites. All its internal sites are full, since each already has two neighbors in the path. Each internal site is straight by the bend rule applied to its two full neighbors. Its entering and leaving contacts lie on opposite pages.

In the incidence forest, traverse the edge of the first arm toward the page of the first contact. Travel through each intervening arm from the incoming to the outgoing page. This works since a contact identifies its two endpoints on its page. Finally traverse the arm of the last site away from the last contact page. Include each endpoint arm even when the corresponding site bends. For a singleton path just use its one arm edge. The Lean construction in Arms.lift_path keeps the entire ordered list of edges.

Consecutive edges are different because contacts cross the two color blocks and different arms are different incidence edges. In a forest a walk with no immediate reversal is a path. Thus all incidence edges are distinct. In particular two full sites on one arm and in one contact component must be the same site. This proves Program.only_visit.

## A stronger guard bound

Write $G$ for the number of guard ranks on a row, $T=2A+M$ for the extra ranks parameter and $s=D-\mathrm{score}$. There are exactly $G+T+s$ contact components. There are $10G+2T$ B sites, at most $s$ of which fail to be full. Let $C$ denote the number of components with a full visit on every B arm. Each such component contributes exactly ten full B sites and every other component contributes at most nine. Counting by component gives

\[
    10G+2T-s \ \le\ 9(G+T+s)+C
    \qquad\Longrightarrow\qquad
    C\ge G-7T-10s.
\]

The bound uses the extra $2T$ B sites beyond the uniform guard count. This improves the review's bound by $2T$ for the same score. With $G=1000A$, $A=171M$ and $672s<M$, it implies $C>985A$. See Fold.count_rich, Program.spanning_bound and Program.many. Program.visit_exists gives the unique full visit to each of the ten B arms in each counted component.

## What the count guarantees

Take a longest simple path between full sites in a counted component, allowing a singleton. It contains every full site in the component. Indeed a simple path from its first site to any other full site consists entirely of full sites. Its first departure from the chosen path would have to be at an endpoint, since the interior vertices already have two neighbors. At either endpoint one could extend the chosen path by a full site. This contradicts maximality. Fold.full_path formalizes this argument.

For each counted component the resulting path visits every B arm and repeats no arm. It has at most 21 sites. Ten B visits with at least one intervening A visit between successive ones require at least 19 sites. Paths from distinct components are disjoint. These are Program.strand_exists and the Strand lemmas. The word order and the position of the endpoints still matter. A counted path may bend at either endpoint or miss one or two A arms. The later straight-column and alignment steps must address those possibilities.

## Ordering and aligning the 19-site portions

Comparison, Segment, Orientation, Spine and Middle formalize this part. Read coordinates of H sites by increasing word index for A and decreasing word index for B. Compare the row labels of distinct arms in the same block in their intended physical order. They have the same comparison as their H coordinates. Contacts on the same page with distinct endpoints in each block preserve this strict order.

Trim each counted path to 19 sites starting on a B arm. If it starts on A, delete that A first. At least 19 sites then remain since the ten B visits still have to fit. In every four consecutive retained sites, both internal sites are straight. The first and third contacts are on the same page since there have been two switches. Thus the comparison of the first and third rows equals that of the second and fourth rows. No row repeats. Induction and at most one reversal put both subsequences in increasing order. The B sites at positions $2t$ must occur on physical rows $2t+1$ for $0\le t\le9$ since the strictly increasing list of ten visits exhausts the ten possibilities.

To see why the intervening A arms agree between paths, fix one such arm $r$ on one path. The [potential](PAGES.md) $p_r$ has different values on its two neighboring B arms. The two contacts use opposite pages at $r$, giving a total change of one in absolute value. A different two-contact route between the same B arms that avoids $r$ would keep $p_r$ constant, which is impossible. Thus the middle arm is forced for each consecutive pair of B arms. This two-step proof is Arms.middle.

All paths now visit the same arms in the same order on this portion. Each pair of successive arms shares just one page. Comparing two disjoint paths at any position, their order is preserved at the next position by the page comparison, and hence throughout by induction. This is Spine.synchronized. The first and last B sites may still bend.

## Charging the two ends

Each of the $C$ spanning components has an ordered portion with 19 sites. Choose one such portion per component. Work at one fixed end, where the last B toward that end has two contacts. Call the A site one step into the portion the inner neighbor, and call the other the extra neighbor. The first contact is on the same page in every component because the pair of arms is common. A bend means the extra contact is also on that page.

Sort the components by the B site at this end. At a bend that is neither first nor last, there are components with smaller and larger B ranks. Their inner neighbors bracket the extra neighbor in A word order by the page comparison. Both bracketing sites lie on the same A arm. Since the ranks of an arm are consecutive in its block, the extra neighbor must also lie on that arm.

All these extra neighbors are distinct from one another and from every inner neighbor. Sites in different contact components are distinct, and the two contacts of a single B lead to different sites. Thus, with $N=1001A$ the largest width and $b$ the number of bends at this end, $C+b\le N+2$. This includes the two possible extreme exceptions. Apply the argument at both ends. The number $K$ of components with both ends straight satisfies

\[
 K\ge 3C-2N-4 \ge 956A-21M-30s-4 > 955A.
\]

The last inequality uses $A=171M$, $M>0$ and $672s<M$. The stronger estimate for $C$ above is essential for this constant. See Spine.bracket, Program.bend_bound and Program.many_good.

## Extending to 21 rows

For each of the $K$ components prepend and append the extra A neighbors. At either end these contacts switch pages with the inward contact. This extends page alternation to all twenty steps without any assumption on the degree of either new tip. Two sites two steps apart cannot be on the same arm, since otherwise that arm and the one between would share both pages. Thus the four-site comparison applies even at the ends. The eleven A sites increase through all eleven A arms. Together with the B order this proves the site at position $t$ has physical row label $t$ for $0\le t\le20$.

The opposite-page criterion gives equal consecutive unit displacements. Each column therefore has positions $x+td$ for one axial unit direction $d$, which may depend on the column. These identities are Spine.site_row and Spine.column.

To rule out a contact skipping rows, take a spanning straight column and a hypothetical contact from row $t$ to row $u>t+1$. Use the potential for the arm of row $t+1$. It takes different values at arms $t$ and $t+2$ by the page switch there. It stays constant from $t+2$ through $u$ along the column. The hypothetical contact would force equality at $t$ and $u$ since it avoids the test arm. This contradiction proves Program.all_adjacent. Uniqueness of the page for each pair of arms fixes the pages of all other contacts. In particular every two contacts through three consecutive rows form a straight segment even outside the chosen columns.

## The two global brackets

Decode every H site by its row and zero-based rank within that row. LocalRank verifies that the comparison of these ranks agrees with the earlier comparison of word indices, taking reversal on B into account. Contacts joining the same rows preserve the comparison between disjoint columns. Thus the two extreme columns chosen on row 0 are extreme on all rows. For a row of width $n$ their ranks $i,j$ obey $i+K\le n$ and $K\le j+1$ by counting the distinct ranks in $[i,j]$. In particular $n-K<46A$ since $K>955A$. The two columns lie in opposite guard runs, each of length $500A$, simultaneously on every row. See Aligned.extremes, Program.global_columns and Program.guard_brackets.

## Local recovery in each five-row block

This proves the local count needed for the numbered-mark argument of [the review](../REVIEW_APX.md). It applies separately to the blocks beginning at rows 4, 10 and 16. Each has five rows of the same width $n$. Write $l$ and $l'$ for the counts of sites of contact degree less than two in the two B rows. Their sum is at most the combined degree deficit there, hence at most the total score loss $s$.

On one B row, each of the $n-l$ full sites has two distinct neighbors. No neighbor can be used by two such full sites, since they would be in the same component on the same arm. Thus they hit $2(n-l)$ sites. All lie in the adjacent outer A row or middle A row, by global adjacency. The outer row accommodates at most $n$. So at most $2l$ sites of the middle row are missed. The opposite B row misses at most $2l'$ middle sites. See Program.hit_size and Program.missed.

At least $n-2(l+l')$ middle sites are hit by full B sites from both sides. Each of these middle sites is itself full. If extension from such a site through the first B row to its outer row fails, the full B neighbor must have a second contact to a different middle site. This second site cannot be hit from the opposite side. Otherwise the two middle sites would both be full on the same arm in one component. Charge the failed extension to that missed second site. No two charges can coincide because distinct shared middle sites lie in distinct components. The loss on this side is at most $2l'$, and by symmetry the other side costs at most $2l$. This is Program.extension_cost and Program.blocked_size.

We retain all middle sites with a two-step extension to each outer row. Thus **at most $4(l+l')$ ranks per row are omitted**, improving the constant six used in the manuscript. Each retained site determines a unique five-site column. Its two B neighbors are full, so no other choices of these neighbors are possible in the same component. The straightness through each internal site then determines the tips. Columns from distinct middle sites are disjoint and in common rank order. Every global column restricts to exactly its local column, which includes the two guard brackets. See Program.local_columns, Track.unique and Program.extends_global.

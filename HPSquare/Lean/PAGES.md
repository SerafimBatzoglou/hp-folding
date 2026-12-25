# Contact order in every fold

This proves the two-page assertion in Section 1 of [the review](../REVIEW_APX.md). All statements through rank order below are checked in Lean. They apply simultaneously to all contacts of a single arbitrary fold. There is no assumed endpoint position, planar embedding certificate or artificial closing arc.

## Integer crossings

Index each unit face by its southwest corner. For a directed unit edge give a face the signed number of crossings of the ray from its center to the right, with upward crossings positive. Sum over a walk. Across any test edge $xy$ take the value at its left face minus that at its right. For one edge $cd$ the result is

\[
  [cd=xy]-[dc=xy]+Q_{xy}(c)-Q_{xy}(d).
\]

Here $Q$ is zero for a vertical test edge. For a horizontal test edge it is a signed indicator of sites on its line to the right of its midpoint. The four unit directions give the identity directly. Thus the last terms telescope over a walk and cancel on a closed curve. See Dual, Prefix and Circuit.

For a contact $ij$ with $i<j$, follow the backbone from $i$ to $j$ and return by the contact. Call its face value $F$. The jump on the forward backbone edge at time $t$ is $[i\le t<j]$. At any other unit edge only the return edge can contribute a jump. Injectivity and nonconsecutiveness are used here.

## Long tails

For any integer face function vanishing sufficiently far above and to the right, suppose the endpoints of all edges with nonzero jump belong to a finite set $S$. If a face has nonzero value, proceed upwards through faces to the first change. Its horizontal crossing edge puts both column coordinates of that face in the first projection of $S$. Proceeding rightwards puts both row coordinates in the second projection. Every corner of every nonzero face therefore belongs to a set of size at most $|S|^2$. This remains true for a sum or difference of crossings with cancellations. See Flux.incident and Fold.escape.

Take $S$ to be the $j+1-i$ backbone sites of the contact interval. Each tail with more than $(j+1-i)^2$ steps contains a step whose left face has value zero, since its step origins are distinct. Tailed requires these inequalities for each pair of H indices. Spacers.tailed obtains them from the length of the entire H-to-H core and the two tail lengths.

## Local propagation

At a backbone site the directions strictly counterclockwise from the forward direction to the direction toward the predecessor form the left sector. Put $m(i,j)=1$ if the contact to $j$ is there and zero otherwise. The left-hand value on the incoming step minus that on the outgoing step equals the sum of jumps over this sector. This is a telescoping sum around one vertex, including the empty sector. At a degree-two H the contacts occupy opposite sectors exactly when they are straight through that H. See Sector and Vertex.

Write $L(t)$ for the left face value of the step at time $t$. The return edge is the only possible contribution in the sector sum. Consequently

\[
 L(t)=L(0)+[i\le t]m(i,j)-[j\le t]m(j,i).
\]

The two tail zeros imply $L(0)=0$ and $m(i,j)=m(j,i)$. Thus both endpoints assign the contact to the same page. Inside the interval the two face values in left-right order are $m(i,j),m(i,j)-1$. Outside, both vanish. See Change and Fold.ends.

For a second contact $kl$ with $i<k<j<l$, both faces of $kl$ have value zero. Indeed at $l$ its sector has value zero, and across $kl$ the jump is zero. At $k$ its sector therefore has value zero too. The two inside values just computed force $m(k,l)=1-m(i,j)$. This is Fold.two_pages. In particular two contacts on the same page with distinct endpoints in each of the two consecutive blocks occur in opposite word orders in those blocks. Reading the second block backwards gives identical rank comparisons, as in Spacers.ordered.

## The incidence forest

The following argument is also checked in Lean. It replaces the face count and the contraction argument in Section 1 of the review. Its input is an arbitrary fold of a tailed word. Each H site belongs to one arm. For each arm, mark a base time no later than any of its H sites. Keep every site between the base and the last H, inclusive, for all arms. Each arm is bracketed by gaps of more than the square of the total number of kept times in steps. Precisely, if $u$ and $v$ are arbitrary step origins in its preceding and following gap, then $u\le v$ and the H indices in $(u,v]$ are exactly those of that arm.

Fix a test arm $r$. For each directed contact from H site $i$ on arm $a$ to H site $j$ on arm $b$, use the face function of the backbone interval with the contact as the return edge. Negate the function for the opposite orientation. Let $P_a(x,y)$ count signed traversals of $xy$ by the backbone prefix to the base of arm $a$.

1. At a unit edge $xy$ with $x$ outside the kept sites, the jump equals $P_b(x,y)-P_a(x,y)$. The return edge has kept endpoints, and the portion of a prefix between an arm base and the site of contact contributes no traversal at $x$. This is Arms.outside.
2. For any such pair of bracketing steps of $r$, the value at the left face of $v$ minus the value at the left face of $u$ equals
\[
       ([a=r]-[b=r])\,m(i,j).
\]
This follows from the local propagation formula and equality of the two endpoint marks. Both formulas hold for either orientation.

Call a face function vanishing sufficiently far above and right with the first property and fixed gap difference $d$ a witness of transport from $a$ to $b$ with value $d$. Such witnesses add along any chain of contacts, even when consecutive endpoints are different H sites on the same arm. They can also be subtracted. For a closed chain the jumps outside the kept sites vanish by telescoping. The exterior estimate gives a left-face zero in each gap at $r$. Thus $d=0$. Subtracting two witnesses shows all transports between the same endpoints have identical value, as formalized in Arms.Transport.unique.

For every arm $a$ define $p_r(a)$ to be the unique such value from $r$ to $a$ if a witness exists, or zero otherwise. Across a contact from $a$ to $b$ it changes by the amount in (2). In the case with no witness at $a$, there can be none at $b$ either by reversing the contact. Neither arm then equals $r$, so the change is indeed zero.

Now identify the pairs (arm, page) related by a contact on that page, taking the equivalence closure. These classes are precisely the page components, including isolates. On the class of $(a,z)$ place the integer
\[
                  p_r(a)+[a=r]z ,
\]
where $z=1$ for left and $0$ for right. By (2) the integer respects every identification and so defines a function on the classes. Joining the two classes for each arm gives the incidence graph. The function rises by one across arm $r$ and is constant across every other arm. Thus there are no loops, no two arms give the same undirected edge, and removing any one arm disconnects its endpoints. Every edge is a bridge. This proves Arms.forest, Arms.bar_injective and Arms.common_page.

## Exterior lengths of the 21-arm word

Bands, Gaps and Joins instantiate this argument for any valid local row programs and even $S$ using exactly the exterior lengths of [RAILS](../RAILS.md). The first ten ordinary joins have lower rows $0,2,\ldots,18$. The odd turn has length $2R+1$. The last nine ordinary joins have lower rows $17,15,\ldots,1$. The sum of the intra-arm lengths plus 21 bounds the number of kept sites by $E$. All joins are longer than $R=2(E+1)^2$. The two tails have length $(E+1+\sum J_i)^2+1$, exceeding both the square of the kept count and the square of the number of sites from the first H through the last H. These checks use the literal binary list and its H-index bijection. The internal row distances for the matching gadgets and the drawing realizing them remain to be verified separately.

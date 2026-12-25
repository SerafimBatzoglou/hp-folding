# Metric stability of a nearly full disk

This note follows Section 3. All arithmetic through Circuit.corner is over integers. For $E\ge10$ and $R\ge10^{18}E$, put $d=\lceil\sqrt{ER}\rceil$. Scale.of_size constructs it as $1+\lfloor\sqrt{ER-1}\rfloor$. Then $E\le d$ and $500000000d\le R$, using $d^2\le4(d-1)^2<4ER$.

## Disk and perimeter

A Circuit is a finite closed walk of unit steps with distinct vertices before returning. Let $Y$ be its vertex set. Its filled lattice disk consists of all $z$ in some finite set $A$ such that every neighbor of every vertex in $A\setminus Y$ is also in $A$. In particular $Y$ lies in the disk. This definition keeps all sites that cannot reach infinity without touching the boundary. The proof only uses the finite-set formulation. It does not assume convexity of the walk. [PAGES.md](PAGES.md) proves enclosure and disjointness for the specific pairs of contacts in Sections 4 and 5. Chord-side and nesting results remain to be proved.

A nonconstant axial linear form has a positive direction among the unit steps. Maximize that form on $A$. If the maximum were at a site outside $Y$, a positive step would remain in $A$ and increase the form. Thus every such site $z$ is within the six tight axial supports of $Y$. This proves Enclosed.in_hex and ensures finiteness. The disk itself is closed under taking neighbors away from the boundary.

For each of $x,y,x-y$, sum only the positive changes along the circuit. This gain bounds that coordinate's width by traversing from minimum to maximum, wrapping past the start if necessary. The sum of the three gains on a single unit step equals $1+\Delta x$, checked on the six directions. The $x$ increments telescope. Therefore $S=u+v+w$, the sum of widths, satisfies $S\le P$ for perimeter $P$.

## Exact count and deficit

In the original coordinates let the bounding rectangle be $[a,b]\times[c,d']$, with $l\le x-y\le h$. Put $u=b-a$, $v=d'-c$, $w=h-l$, and let the cut depths be $p=l-a+d'$ and $q=b-c-h$. These belong to $[0,\min(u,v)]$ by tightness. We have $p+q=u+v-w$. A corner cut at depth $t$ is in bijection with the nonnegative integer pairs whose sum is less than $t$. Reflecting $(i,j)$ to $(t-1-i,t-j)$ in $[0,t)\times[0,t]$ pairs the cut with its complement. Hence twice its count is $t(t+1)$. Both cuts together leave a hexagon with $B$ lattice sites satisfying
$$
 12B+2\big((u-v)^2+(v-w)^2+(w-u)^2\big)+3(p-q)^2=S^2+6S+12 .
$$

Suppose the disk has at least $3R^2-ER$ sites and $P\le6R+E$. The polynomial on the right increases on nonnegative arguments. At $6R-4E$ it is strictly below $12(3R^2-ER)$ and at $6R+E$ it is at most $12(3R^2+3ER)$. Thus $6R-4E<S\le6R+E$. If $M$ counts the sites of the hexagon missing from the disk, then
$$
 12M+2\big((u-v)^2+(v-w)^2+(w-u)^2\big)+3(p-q)^2\le48ER .
$$
In particular $M\le4ER$ and $|p-q|\le4d$. Twice the sum of the three squared differences dominates $(3u-S)^2$ and its cyclic variants. Consequently $|3u-S|\le7d$ and each width differs from $2R$ by at most $5d$. The cut depths differ from $R$ by at most $10d$ using their sum and difference.

Take $o=(a+R,c+R)$ and norm $\|(x,y)\|=\max(|x|,|y|,|x-y|)$. The six support inequalities put the hexagon between the balls of radii $R-16d$ and $R+16d$ about $o$. Circuit.stability proves that the disk lies in the larger ball and misses at most $4d^2$ sites of the smaller one.

## Six witnesses

For a unit direction $e$, center a radius-$2d$ lattice ball at $o+(R-18d)e$. This lies inside the smaller ball. Its $12d^2+6d+1$ sites exceed the entire omission budget. Choose a disk site there. Relative to $o$, the sum of the two active axial forms at the ideal corner has value at least $2R-40d$ at this site. Maximize this sum over the disk. By the positive-step argument, the maximizing site is on the circuit. For $e=(1,0)$ the two forms are $x$ and $x-y$. Each is at most $R+16d$, so each is at least $R-56d$. These bounds give norm distance at most $120d$ to the ideal corner. Lean checks the inequalities for all six directions in near_corner. Circuit.corner returns the corresponding index on the circuit.

## Order, length and inner containment

Suppose $x,y$ witness two distinct directions $i,j$. Among the six signed axial forms choose $u,v$ respectively equal to one on these two directions such that $u+v$ is zero or another signed axial form. For nonneighbors we can arrange $u+v=0$. The finite statement detour_table verifies all ordered choices of $i,j$. Each form is bounded above on a vector by its norm.

The first form has $u(x-o)\ge R-120d$ and the second has $v(y-o)\ge R-120d$. Since $u+v$ is at most one on direction $j$ and $v$ is one there, $u$ is nonpositive there. Hence $u(y-o)\le120d$. This gives $\|x-y\|\ge R-240d$. Moreover every $z$ satisfies
$$
 2R-240d\le \|x-z\|+\|z-y\|+\|z-o\|.
$$
Indeed expand the two forms at $z$ and bound $(u+v)(z-o)$ by $\|z-o\|$. For nonneighbors the final term can be dropped. This proves Witness.detour and Witness.apart.

The six witness indices are distinct. Sort them in increasing time order and include the gap across the end of the traversal. Each gap is at least $R-240d$. Their sum is $P$, so each is at most $R+E+1200d$. A nonneighbor jump would require at least $2R-240d$, exceeding the latter bound. Every transition is consequently between neighbors. Reversing the cyclic orientation would repeat a direction after two steps. Thus the order is one of the two boundary orders.

Every boundary site $z$ lies on a part between successive witnesses $x,y$. The sum $\|x-z\|+\|z-y\|$ is at most that part's gap. The detour inequality now gives $\|z-o\|\ge R-E-1440d>R-10000d$. This works even on the part spanning the start of the traversal.

Membership in a filled disk is constant on a lattice ball disjoint from the boundary. To see this, a site different from the center can take one unit step toward it, decreasing the sum of the absolute coordinate differences without increasing the axial norm. The step is obtained by the same sign choices as in the earlier [hull proof](SHAPE.md). Both endpoints are off the boundary, so membership at either implies membership at the other by closure. Induct down to the center. The ball of radius $2d$ around $o$ has more than $4d^2$ sites. It is contained in both the comparison ball and the radius-$(R-10000d)$ ball. Hence some site in the latter is in the disk, and all are. Circuit.shape combines this conclusion with the outer bound and ordered witness times.

The proof is entirely on lattice sites. Sanity.lean independently checks that the filled region of the elementary six-edge circuit is precisely the seven-site unit ball.

## Tracking at all integer times

Let a boundary vertex lie $t$ steps into a part of length $p$, and let $v$ be the unit vector along the corresponding ideal side. Measure its displacement $z$ from the initial ideal corner. Distances to the two witness vertices yield
$$
 \|z\|\le t+120d,\qquad \|z-Rv\|\le p-t+120d\le R-t+1321d.
$$
For $v=(1,0)$ these force both $z_1$ and $z_1-z_2$ into $[t-1321d,t+120d]$. Thus $\|z-tv\|\le1441d$. The six calculations are in along_unit. For $t>R$, clamp the ideal time to $R$ instead. The end witness gives error at most $p-t+120d\le1321d$. Clamping costs at most $1201d$ on the clock. The result applies even when the actual part wraps past index zero.

For the six part lengths, $|p-R|\le p-R+480d$ by the individual lower bounds. Their absolute discrepancies therefore sum to at most $E+2880d\le3000d$. In particular all partial sums differ from the ideal sums by at most $3000d$. The ideal clock moves by one unit at every integer time and has period $6R$, including at negative phases.

Lift the samples before the first witness by one lap of length $P$, putting all times in the same traversal from the first witness. The ideal clock measured from this witness then tracks each actual vertex within $1441d+1201d+3000d=5642d$. The actual and ideal lap lengths differ by at most $4E$. Accounting for the lift and one additional wrap from an arbitrary starting vertex gives error at most $5650d$. Circuit.traverse proves the comparison simultaneously for all integer offsets from $-P$ through $P$, so it includes reverse travel. This is the lattice-time version needed for vertex comparisons. The manuscript's continuous interpolation is not asserted by the Lean theorem.

## Three attached cycles

Let the reference site be $p$. For each cycle impose the individual scale, area and perimeter hypotheses. Take a common allowance $b$ so the boundary has a site within $b-10000d$ of $p$, and require $100b<R$ separately for each radius. Write $x=o-p$ for the center displacement. Then $\|x\|\le R+b$. The radius-$(R-b)$ ball about the center consists of open disk sites by the detour bound and inner containment.

Any two lattice balls with nonnegative integer radii and center distance at most the sum of radii meet. Indeed from a nonzero displacement there is a unit step reducing its norm by one. Walk from one center until the other ball is reached. Thus for disjoint open site sets with centers $x,y$ relative to $p$ and radii $R,T$,
$$
 \|x-y\|\ge R+T-2b .
$$

One signed axial form $u$ therefore satisfies $u(x)\ge R-3b$ and $u(y)\le -T+3b$. At a given center no one form can witness two other centers. For example if two other centers both have their first coordinate at most $-T+3b$ for their respective $T$, then their second and difference coordinates lie between $-T-b$ and $4b$. No signed coordinate difference can reach the required separation. Arm.Far.incompatible checks all six choices without normalizing unequal radii.

With at least three centers, each center $x$ has two distinct witnessing forms $u,v$. Their sum is neither zero nor an axial form, since its value is at least $2R-6b>R+b$. It must be one of the six corner normals. The two individual forms have values in $[R-7b,R+b]$, putting $x$ within $8b$ of the corresponding $Re$. For two different centers, the witnessing form of the pair must be positive on the first chosen direction and negative on the second, since each radius exceeds $100b$. This excludes both equal and neighboring directions. At most one of each consecutive pair $(0,1),(2,3),(4,5)$ can occur, so there are at most three centers. With three they occupy alternating corners. Attached.three proves both claims. The manuscript permits $10b$ error.

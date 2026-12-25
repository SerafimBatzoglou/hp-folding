# Local disks in an arbitrary fold

These are the metric and attachment implications of Section 6 and the working-object conditions of Section 9. The construction, release drawing and length checks on the generated word are still needed. The [four-pair proof](LEVELS.md) supplies a captured pair of actual contacts $A=(a,a')$ and $B=(b,b')$ with $a<b<b'<a'$ on opposite pages.

## From markers to a computed center

For a local radius $r$ and error $e$, LocalUnit.Sized requires $10\le e$, $10^{18}e\le r$ and three checks for every possible choice of H letters in the specified marker blocks. In word indices, with terminals $l,h$, these are

* $l\le a$ and $a'\le h$, with $a-l+1+h-a'\le e$,
* $b-a+a'-b'+2\le6r+e$,
* $b'-b-1\ge3r^2-er$.

The second expression is exactly the enclosing cycle length. The open interval from $b$ to $b'$ contributes the third expression in distinct interior sites. The first bound measures the route along the word from $l$ to $a$, across the contact to $a'$, then along the word to $h$. In particular each terminal has a point of the rim within distance $e$.

Circuit.readCenter takes the two coordinate minima over the rim, adding $r$ to each. The tight bounding hexagon has exactly those two minima, so this is the center of [the metric proof](METRIC.md). Put $d=\lceil\sqrt{er}\rceil$. The filled disk contains the radius-$(r-10000d)$ ball away from the rim and is contained in the radius-$(r+16d)$ ball. From either terminal its whole extent is at distance at most $e+2(r+16d)<3r$. Disjoint unit intervals yield disjoint filled disks by exterior access.

The registered chart maps onto the lattice by the explicit inverse on the axes, and preserves the triangular norm. Thus it takes a lattice ball exactly onto the ball about the mapped center. We can compute the center before transforming coordinates and simply apply the chart to that point. This avoids searching the interior and applies in all twelve orientations.

## A gate and a test

Keep the lattice units. The large radius is $M$, the small one $m$. In the manuscript's normalized coordinates $\epsilon=m/(1000M)$ and $\delta=m/(10000M)$. Below $s$ is the column coordinate multiplied by $M$, in the same horizontal chart as the center. The translation by the roof midpoint is common to both. Assume the [floor band](CHORDS.md) for every site of the disk in question.

For the large disk, let $o$ be its registered center. Suppose $10^5d<T$ for $T=T_0$. The scale hypotheses imply $48\cdot10^6T\le m$ and hence $10000d\le\delta M$. Apply the band bounds to the top and bottom sites of the inner ball. This gives $|o_2+M|\le2\delta M$.

The surviving supply anchor localizes the selected insert H to within $10E$ of the target. LocalUnit.approach bounds the sum of this error, the target's horizontal difference from $s+M$, the word length from the insert H to either terminal and the local allowance $e$ by $4T$. Thus some rim point is within $4T\le\delta M$ of $(s+M,0)$. The outer ball gives both

$$
 |s+M-o_1|\le M+2\delta M,\qquad |s+M-o_1+o_2|\le M+2\delta M.
$$

Consequently $s-2\delta M\le o_1\le s+M+4\delta M$. These bounds give Gate.horizontal and Gate.vertical. The ball of radius $(1-\epsilon)M$ is contained. The bit is true precisely when $2(o_1-s)>M$.

For the small disk, TestDisk places the radius-$0.9m$ lattice ball in the interior and bounds each interior point's distance from the entry terminal by $3m$. The top and bottom of the larger certified inner ball differ in height by $2(m-10000d)$. The lower floor bound then puts the top strictly above $-2M+m$. This supplies the high site used by the delay argument. It avoids every gate on a disjoint unit interval.

## An auxiliary passage without interpolation

Let a working auxiliary disk be earlier than the chosen row chord. By [chord enclosure](CHORDS.md) its entire filled disk is enclosed by the shortened chord and the roof. Use the low point of its certified ball on the center column,

$$
 z=(o_1,o_2-(M-\lfloor m/1000\rfloor-1)).
$$

This lattice point is in the gate and satisfies $|z_1-s|\le2M$, $z_2\le-2M+3m/1000$. The final lattice step of slack fits since $m\ge1000$. In a finite sealed witness set for this point choose the lowest point with the same registered first coordinate. It lies on the boundary, since otherwise the unit step straight down in the chart would stay in the set. It cannot be on the roof, whose height exceeds $-5E$. Thus it belongs to the actual list of retained chord vertices. Placed.passage works with arbitrary allowed contact shortcuts and either insert orientation. No intersection point on an edge interior is needed.

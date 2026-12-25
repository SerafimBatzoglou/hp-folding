# From the local torus to the three glued edge arrays

This is the graph construction of [SOURCE Section 3](../../HPAPX/SOURCE.md). A scheme $M$ is a list of $m$ triples in parts of size $n$. Every element occurs at least once (Full) and at most six times (Bounded). Repetition of a whole triple is allowed. [Torus.graph](FccHP/TorusGraph.lean) is an explicit simple tripartite graph with $315m+6n$ edges in each array. [Torus.degree](FccHP/TorusDegree.lean) verifies the bound of 36 used by the FCC decoder, including the exact ordering of the endpoint streams.

## Geometry and identification

Color a point $(x,y)$ by $x+2y\bmod3$. Direct edges from color $d$ to $d+1\bmod3$. Write $E,N$ for the east and north steps on the torus. In [TorusArcs](FccHP/TorusArcs.lean) a dart is a down origin $q$ and side $s$. The following list gives its ordered endpoints.

| Side | Start | End |
| --- | --- | --- |
| 0 | $q+E$ | $q+N$ |
| 1 | $q+E+N$ | $q+E$ |
| 2 | $q+N$ | $q+E+N$ |

The pair of coordinates recovers both $q$ and $s$. Keep all three darts of every surviving down origin. This deletes exactly the three sides at each missing down face. The opposite surviving up faces share these same edges. See the [incidence calculation](TORUS_PHASE.md).

A point is shared precisely when $(x\bmod6)+y\le2$, using representatives from 0 to 17. Its hole index is $\lfloor x/6\rfloor$. The [tag](FccHP/TorusGlue.lean) of a vertex retains its point and, at shared points, uses the scheme entry for this hole. At other points it uses the gadget index in a disjoint set of labels. The [port calculation](FccHP/TorusPorts.lean) proves that both endpoints are shared exactly on a rim dart. There the two hole indices agree. Thus an internal edge determines its gadget, and two rim darts coincide exactly for equal point pairs and equal elements.

## Every triangle has a unique source face

A directed three-cycle projects to a directed three-cycle on the torus. Each step is northwest, south or east. With only the last two steps it cannot close in three steps, even across a wrap. Rotate to start at a northwest step, with endpoints $p+E,p+N$. The two remaining steps force the third vertex to project to $p$ or $p+E+N$. In the latter case the initial dart certifies that the down origin survives. In the former case the three down origins $p,p-E,p-N$ all survive, which implies that the up origin survives.

In an up face the diagonal has a private endpoint. In a surviving down face the three points cannot all be shared. At a private vertex the two incident edges determine the same gadget, and their other endpoints must be the tags in that gadget. This proves [triangle_iff](FccHP/TorusTriangles.lean). The converse follows by listing the three darts of a face. [TorusUnique](FccHP/TorusUnique.lean) recovers the gadget and origin and distinguishes the two face types. [TorusIncidence](FccHP/TorusIncidence.lean) now gives the exact list of incident faces on any internal or shared edge. No gluing hypothesis beyond the definition of the tags enters these arguments.

## The literal arrays

Each directed triangle uses each starting color once. For a fixed starting color, enumerate the 315 surviving up origins per gadget and take their respective edges of that color. All these edges are internal. For each part and element add two slots for that color. With $k$ equal to six times the part number, [TorusRimTable](FccHP/TorusRimTable.lean) uses the following down origins and side indices. Subtractions wrap modulo 18.

| Color | First slot | Second slot |
| --- | --- | --- |
| 0 | $(k,17),2$ | $(k,1),0$ |
| 1 | $(k+1,17),2$ | $(k-1,1),1$ |
| 2 | $(k-1,0),1$ | $(k+1,0),0$ |

The slot uses the given element directly. Full guarantees some incident gadget, so each slot represents a true edge. Conversely the six formulas exhaust the rim. [TorusNumber](FccHP/TorusNumber.lean) indexes the filtered list of up origins and uses finite products and sums to enumerate all slots. [TorusTable](FccHP/TorusTable.lean) and [TorusArray](FccHP/TorusArray.lean) prove injectivity and the exact image for each color. The vertex name space has size $324(m+n)$, allowing unused IDs. Reverse the CA array to AC for the compiler. The theorems forms_tri and Triangle.indices convert triangles in both directions with this reversal.

For a fixed vertex there are at most six possible owner gadgets by Bounded. In one gadget a direction and a choice of endpoint recover the down origin by subtracting the displacement in the first table. This gives at most $6\cdot3\cdot2=36$ possible incident pairs of arc and marked end. [TorusDegree](FccHP/TorusDegree.lean) injects the relevant occurrences into those pairs and covers the whole stream enumeration.

## Independent enumeration

Run `python3 -B glue_check.py`. [TorusCheck.lean](TorusCheck.lean) emits the three actual numbered edge arrays. The Python check glues vertex adjacency lists from the original [source checker](../../HPAPX/source_checks.py) and compares every edge, endpoint color, degree and reconstructed triangle. The fixtures are six identical triples, all eight binary triples and a cyclic family of 25 triples. In total they contain 36,999 edges and 24,804 triangles. All triangles have unique owners.

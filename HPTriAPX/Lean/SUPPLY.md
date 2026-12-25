# Completing the one-level insert

Work in near-to-far order, relative to the slit. The gate in column $i$ has center abscissa $g_i$ and terminals $g_i\pm e$ at height $-T$. Write $v_i=g_i-e-20-w_i$ for the first socket of its marker, of width $w_i$. The marker travels between two ten-step margins as in [the marker proof](MARKERS.md).

## Geometry of one extension

Let $x_0=c_A$, $x_{i+1}=g_i+e$. Initially descend from $(x_0,-1)$ to $(x_0,-T)$. From $(x_i,-T)$ go right to $v_i-10$, up to $-1$, across the padded visit to $g_i-e-10$, down to $-T$ and ten steps right to the disk. [SupplyRise](TriAPX/SupplyRise.lean) and [SupplyArch](TriAPX/SupplyArch.lean) construct this path. It stays in $[x_i,g_i-e]\times[-T,-1]$ and meets the two extreme vertical lines only at its initial and terminal sites. The upper visit has this property between its own endpoints, so the verticals meet it only there. [SupplyStages](TriAPX/SupplyStages.lean) checks the strict horizontal gaps, including the first approach from the slit.

[SupplyPrefix](TriAPX/SupplyPrefix.lean) uses the following invariant just after $i$ disks.

* At height at least $-T$ every site has $0<x\le x_i$ and height at most $-1$.
* Below $-T$ every site belongs to a disk with index less than $i$.

The connector just constructed can therefore meet the prefix only at its initial site. To append the next disk, [SupplyNext](TriAPX/SupplyNext.lean) compares the lower sites with the earlier disks by pairwise disjointness. At height $-T$ only the new disk's left terminal is in reach. The right terminal is strictly farther right. This proves the new invariant without restricting the horizontal extent of a disk below its terminal line.

## Times

Let $\lambda_i$ be the disk length. [SupplyTimes](TriAPX/SupplyTimes.lean) proves that the time at $(x_i,-T)$ is
\[
 t_i=x_i-c_A+T-1+\sum_{j<i}\bigl(2(T-1)+w_j+\lambda_j-2e\bigr).
\]
Indeed the next first socket occurs $v_i-x_i+T-1$ steps later. From that socket to the disk takes $2w_i+T+19$ steps. Adding $\lambda_i$ gives $t_{i+1}$. [SupplyBuild](TriAPX/SupplyBuild.lean) retains the full socket-to-socket and terminal-to-terminal traces at these times in the growing simple path.

After $N$ disks, go right to $Z+28M$, then up to $-1$, then right to the first inner foot at $Z+30M-10$. This gives exactly the starting time of [the path from turn zero onward](SERPENT.md). The recursion includes $N=0$.

## Joining the two paths

[JoinSupply](TriAPX/JoinSupply.lean) excludes every intersection below $-T$ by the disjointness of the second path from every supply disk. At or above $-T$ the second path has no site with $0\le x\le Z+28M$. Farther right the prefix stays at height $-1$, ending at the first inner foot. At that height the second path reaches no positive abscissa smaller than this foot. Thus the sole overlap is the prescribed join.

The resulting Single.insertPath is simple, entirely in the notch and of length equal to the generated insert size. [InsertTrace](TriAPX/InsertTrace.lean) identifies every lower marker and every catalog disk at all times in its closed interval. For an unreleased disk the trace is that of the prescribed placed disk. The released ones follow the thin paths. The next use of these statements is after translation, the exterior sweep and reversal into final word order.

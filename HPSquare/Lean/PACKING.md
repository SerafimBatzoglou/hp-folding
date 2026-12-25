# From a low-loss fold to straight pieces in a strip

The Lean result is Rails.Size.Plan.Printed.extract in [Packing.lean](SquareHP/Packing.lean). The output Strip.Packing is independent of the HP construction. A square is addressed by the piece label and its zero-based position on the piece. The width, height and every error in this statement are expressed in lattice units.

## Scope

Take any plan satisfying Scaled, FrameBound and LargeRadii. Thus the scale obeys $Z\ge100K^2w$, the mobile radii $R$ in lattice units satisfy $17Z\le2R$ and $R\le44Z$, and $FZ\le1000mZ$. Here $FZ$ denotes one integer parameter. A Printed inventory assigns disjoint intervals of the mobile list to any finite label set. Each contains 2 to 30 groups. The two movements at each internal junction have combined length $R_j+R_{j+1}+4w$. No movement equation joins distinct pieces.

For any unrestricted fold with score deficit $s$ satisfying $672s<M$, where $M$ is the mobile row size before guards, the recovered positions meet both hypotheses of [WELLS](../WELLS.md) with $E=4000$ and at most
\[
                      \frac{400s}{3}+66{,}690
\]
discarded pieces. This result still requires the actual inventory, the source-instance parameter choices, the WELLS decoding theorem and the separate high-loss argument for the matching bound. It carries no claim of a running-time proof.

## One rejection set and one coordinate frame

Use the [two tests](WALL.md) to define the rejected indices. Discard precisely the pieces whose intervals meet that set. Choosing one rejected index per discarded piece gives an injection by interval disjointness, so Strip.Catalog.cost transfers the group count without a factor of 30. This choice is used only for counting. The test for a given piece is just whether it has any rejected index.

Every index on a surviving piece has its retained cluster and passes the end test. Adjacent indices therefore supply Plan.Leg on this very interval. By the [turn exclusion and straightening proof](TRAVEL.md) the direction is recovered from its first two origins. Apply the signed permutation of [the measured chart](WALL.md) to that direction. Translation is applied only to points. Chart.locate_shift proves that measuring a shifted point equals shifting the measured point along the transformed direction.

Keep the first measured center fixed. Reconstruct every subsequent center by shifting in this single direction by the sum of the intervening radius sums. The reconstruction has exact tangency and is computable from the observed origins, radii and chart. The error per leg is bounded by $\delta=\lfloor221Z/K\rfloor$. Since $4000Z\le S\le5Kd$ for the wall margin $d$, we have $\delta\le d$. Even using 30 legs gives total error at most $30d$ in maximum norm.

## Strip and distance errors

The measured centers fit their squares inside the strip $[0,FZ+4000Z]\times[0,100Z]$ enlarged by $256d$. A reconstructed square therefore fits with error at most $286d$. Different pieces have different mobile indices. The measured distance of two such centers is strictly greater than the sum of their two radii minus $20d$. After reconstruction it exceeds the sum minus $80d$.

Choose the same positive tolerance $e=300d$ for both inequalities. The [scale bound](WALL.md) gives $10^{19}(m+1)^6e\le Z$, i.e. $e/Z\le\rho$ in WELLS. Strip.Packing also records the exact signed unit direction, each step and that the discarded labels are a subset of the input labels. Both orders on each axis and every relative ordering of the pieces are allowed.

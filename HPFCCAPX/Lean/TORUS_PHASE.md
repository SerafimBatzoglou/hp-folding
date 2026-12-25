# The two uniform face selections in the source gadget

[Torus.switch](FccHP/TorusSwitch.lean) proves the local propagation step of [SOURCE Section 3](../../HPAPX/SOURCE.md) on the incidence system of the perforated torus. The [glued graph construction](TORUS_GRAPH.md) connects the vertex graph to this incidence system.

## Incidences

Use coordinates modulo 18. With $E=(1,0)$ and $N=(0,1)$, index an up face by $p$ and its vertices $p,p+E,p+N$, and a down face by $p$ and its vertices $p+E,p+N,p+E+N$. For holes at origins $o=(0,0),(6,0),(12,0)$ remove the up origins $o,o+E,o+N$ and the down origin $o$. [TorusCount](FccHP/TorusCount.lean) identifies the two deleted sets explicitly and counts 315 surviving up faces and 321 surviving down faces.

The three sides of a down face at $p$ have opposite up origins $p,p+E,p+N$ in diagonal, vertical, horizontal order. The inverse maps for an up face are $p,p-E,p-N$. All three of these down faces survive whenever the up face survives. [TorusRim](FccHP/TorusRim.lean) finds the exposed down sides, where the opposite up face is absent. With the first coordinate taken modulo six and the second modulo 18 their locations are

| Side | Down origin |
| --- | --- |
| Diagonal | $(1,0),(0,1)$ |
| Vertical | $(5,0),(5,1)$ |
| Horizontal | $(0,17),(1,17)$ |

## Propagation without a connectivity oracle

Let $U,V$ denote selection of the two types. Exact-one coverage of every internal side implies, at each surviving up face $p$,
$$
U(p)\iff\neg V(p)\iff\neg V(p-E)\iff\neg V(p-N).
$$
Conversely these equivalences give all the internal side constraints by the inverse maps.

[TorusRows](FccHP/TorusRows.lean) propagates the down values directly. Every up face on row two survives, so stepping west makes each down value there agree with $V(0,2)$. From any row above two, stepping south reaches row two. The row-two constraint gives row one, including columns where the row-one up face is absent. On row zero a down face survives exactly when its column is not divisible by six. In every such column the row-one up face survives, giving the last equality.

Thus either every surviving down face is selected, or none is. The up values are their complements. Both choices satisfy all internal constraints. In particular every exposed side has the same selection value, which can be read at a single down face $(0,2)$. Values outside the surviving faces are irrelevant.

Run `python3 -B torus_check.py` to reconstruct the incidence table from the graph's surviving vertex triples and verify the exposed-side formulas, edge types and equality propagation by independent traversal. It reached all 636 triangles, checked 945 internal edges and 18 rim edges, and detected all 1,272 single-face flips from either valid selection. Theorem Torus.triangle_iff now supplies the general result for the glued graph.

# Reducing to a fixed alphabet while retaining designated bits

[Network.reduce](FccHP/TableReduce.lean) takes a graph of arbitrary binary constraints over a common finite alphabet $A$ to a graph of binary constraints over exactly 16 symbols. Vertices and directed edge indices are arbitrary finite types. Loops and parallel edges are allowed. Write $s=|A|$, $n=|V|$ and $m=|I|$. Decoding takes a default element of $A$.

## Reading the input

A vertex $v$ may have a designated bit with a specified map $k_v$ from bits to labels. A legal source assignment with bits $b$ must have label $k_v(b_v)$ there. This is a **restriction on the source representation** to use when introducing the designated inputs. For any such assignment the forward map preserves $b_v$ exactly. For any output assignment the decoded source label at $v$ is $k_v$ applied to its actual visible bit. Neither direction needs injectivity of $k_v$.

Allocate a table for each vertex and a private table for each edge as in the [local proof](TABLE_PROOF.md). Keep the full set of slots even at a designated vertex. There only the slot for the zero mask stores the visible bit. Whenever the test asks for mask $x$, send the request to that slot and apply $b\mapsto x(k_v(b))$ inside the local predicate. This simulates the exact evaluation table for $k_v(b_v)$. Different positions of a query may read the same slot with different transformations. Ordinary slots read their bits unchanged. [Network.view_lift and Network.labels_visible](FccHP/TablePins.lean) verify the simulation and designated decoding.

## Counting failed edges

Each indexed edge gives $D=12\cdot 2^{3(2s+s^2)}$ four-bit queries. Use the same vertex table for all its incidences, so independent endpoint decoding gives a well-defined source assignment. Every violated edge forces at least $D/768$ failed queries. Queries on different edge indices are counted with multiplicity. [Network.issue_cost](FccHP/TableBundle.lean) sums the integer inequalities even when some variables coincide. A satisfying source assignment with the designated labels extends using evaluation tables and passes every query.

[Tuple.graph](FccHP/TableTuple.lean) represents every slot by a vertex with its bit at coordinate zero of a four-bit symbol. For each query add a vertex with another four-bit symbol giving the purported raw answers. Add four constraints. Each one checks both acceptance of the whole tuple and equality of the corresponding coordinate to the appropriate slot bit. A true query can be extended by its actual raw tuple. Conversely, if all four constraints pass then the tuple is the true one and it passes the predicate. Thus the number of failed binary constraints is at least the number of failed queries.

Let $u$ be the number of decoded bad edges and $w$ the number of failed output edges. The two arguments give $uD\le768w$. There are $4Dm$ output edges, hence
\[
  u(4Dm) \le 3072\, w m .
\]
[Network.reduce_sound](FccHP/TableReduce.lean) states this without division so it also covers the empty graph. The forward and backward functions preserve the designated bits as above, and decoding a forward assignment recovers every original label.

[Network.linear](FccHP/TableSize.lean) counts $n2^s+m2^{s^2}+mD$ output vertices and $4mD$ output edges. Their sum is at most $(2^s+2^{s^2}+5D)(n+m)$. For a fixed powering parameter the incoming alphabet is constant. These sizes are large. The [amplification proof](AMPLIFICATION_PROOF.md) includes machine bounds.

## Independent check

Run `python3 -B network_check.py` after the build. A Python implementation generates a two-vertex network with a loop, two parallel edges, and an inverted designated bit. It compares all four issued addresses, the tuple constraints, the Boolean predicate, the original relation, both decoded labels and the visible bit with the Lean program. All 720 groups, including 144 satisfying groups and all 16 possible tuple labels on arbitrary data, matched across 2,880 binary edges. This check uses sampled masks. The Lean inequalities quantify over every assignment and the entire schedule.

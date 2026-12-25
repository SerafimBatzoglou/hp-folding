# From logical packet matches to computation

[The local comparison theorem](PACKETS.md#local-comparison-theorem) used existential witnesses. We now prove bounds for an executable function applied to the actual word and fold. [The machine proof](SLICE_MACHINES.md) now covers this function given packet addresses, endpoint bits and signed coordinate access.

## Canonical indices

At logical level $i$ the supply schedule has a prefix of $i$ gates and the remaining suffix. Let $a$ count consecutive nonhits at the end of the prefix and let $b$ count consecutive nonhits at the beginning of the suffix. Either can be zero. The first visit and the return have expanded indices

$$F(i)=3i-2a,\qquad R(i)=F(i)+2b+1.$$

Indeed, the interval starts at $i-a$, has $a+b+1$ levels, and the first visit has offset $a$ within it. The return has the opposite order. [Layout.indices](CubicHP/Scan.lean) constructs a row with these indices by induction on the compiled schedule. It keeps the invariant that the prefix before the current interval is empty or ends at a hit. Scanning the two adjacent runs therefore stops at exactly the intended boundaries, including the first and last intervals.

An arbitrary row witness also has these indices. The computed returns all have odd prefix span. They are distinct by [Row.same_level](CubicHP/RowAddress.lean). Their count is exactly the number of odd-span levels, using the earlier three-pass census. Hence every return is among the computed returns. Its expanded index forces the same logical level and both outer indices. This proves [Row.canonical](CubicHP/ReturnScan.lean). The first visits are strictly increasing since $a$ increases by at most one per step.

[PacketId](CubicHP/PacketId.lean) computes the absolute middle as the strand offset plus the prefix span plus two. The data level is $Kp$ for packet $p$. The two AC references are $F(Kp)$ for coding and $R(Kp)$ for ownership. Every index is in range by the actual compiler occurrence theorem. No selection of an arbitrary witness enters the computation.

## A finite comparison algorithm

For each AC packet scan the ordered list of pairs of AB and BC packets. A data packet passes the ownership test if its start is adjacent to this AC return and no other AC packet return. Require both ownership tests and equality of each of the three endpoint bit strings. [Graph.extract](CubicHP/Extract.lean) returns the first pair passing these tests, or none.

Every comparison from the geometric theorem passes these tests. In particular, if another AC return were adjacent to one of its data starts, that start would have two owners. The geometric witness is clear at radius one, so those owners coincide and determine the same AC packet. Conversely, every answer passes the tests by construction. Even an answer at a defective location cannot reuse data from another answer, because the ownership test explicitly forbids that. Thus [Graph.extraction](CubicHP/Extraction.lean) guarantees the same count and both injections. The computation needs no test for clearance and no knowledge of the unknown discarded set. A direct scan uses at most $(gM)^3$ candidate triples and at most $2gM$ other-return checks per candidate, before accounting for the cost of each check.

## Reference distances

One strand packet consists of a type, an edge occurrence, and a packet index. The two streams of its endpoints share the same physical site. [Graph.site_inj](CubicHP/Locations.lean) proves that distinct strand packets have different sites. The absolute middle determines the strand number, hence its type and edge, and the level then determines its packet by strict increase of the first-visit index. The fold itself is injective.

For a block of $L\ge1$ consecutive packets on one strand the difference of logical reference levels is at most $KL$. On AC each expanded reference is within $4K$ of three times its logical level, so two references differ by at most $3KL+8K\le11KL$ expanded gates. The same estimate holds on either data type. Each gate costs at most 26 letters. Unit steps prove [Graph.block_radius](CubicHP/Locality.lean), with the manuscript's looser radius $2000KL$.

At any accepted comparison, the AC first visit is within $208K$ of its return by the same index bound. Both data starts are adjacent to that return. Hence all three tested pairs are within $2000K$. These conclusions hold in defective neighborhoods too.

## Adversarial example

[TestDecoder](TestDecoder.lean) constructs an injective piecewise linear unit walk on the whole compiled word. A single edge of each type has one packet of one bit. The two data starts sit at $(0,0,0)$ and $(2,0,0)$, with the AC return at $(1,0,0)$. The program checks the successful comparison and rejects the corresponding straight walk. Changing which B vertex occurs on BC while retaining identical names destroys the triangle and leaves the local comparison intact. Changing the B bit, with all three indices and positions fixed, causes rejection. This is why the coding step has to control collisions of distinct original labels. The example uses sparse walks and tests the decoder separately from the asymptotic loss guarantee.

## From decoded packets to actual edge-disjoint triangles

[Graph.slice](CubicHP/Packing.lean) inspects each index $i$ in turn. For every candidate triple of original edge numbers in AC, AB, BC order, require that extracting from the AC packet at $i$ gives precisely the other two packets at $i$. Also test all three vertex equalities in the original graph. The second check handles local collisions such as the deliberate one in TestDecoder. Each retained triple is a graph triangle. Sharing an AC edge forces the same output by determinism. Sharing an AB or BC edge forces the same AC packet by exclusive ownership, hence also the same output. Thus no two different triangles in a slice share an edge.

[Graph.recover](CubicHP/BestSlice.lean) compares all slices and returns one of maximum size, taking the empty packing for no slices. Its packing guarantee is unconditional. Call the output size $T$. The number of AC packets represented in at least one slice is at most $MT$, by bounding their union by the sum of the slice sizes.

For the quantitative guarantee suppose a set of flagged stream packets satisfies [Separates](CubicHP/Flags.lean). This says that equal unflagged symbols within $2000K$ identify the original vertex and the absolute packet number. Take any decoded group with no flag on any of its six stream packets. The three distance bounds and three bit-string equalities apply. The A and C comparisons force both data packets to have the same index as AC. Together with the B comparison the three endpoints agree in the original graph. Hence this group occurs in its slice.

Every decoded AC packet absent from the slices must therefore have a flagged incidence. Charge it to one such incidence. No two charges can coincide. A common AC incidence determines the AC packet immediately. A common AB or BC incidence also determines the AC packet by injectivity of the extracted comparisons. In particular no factor of six is needed in this deletion step. [Graph.recovery](CubicHP/Recovery.lean) proves the integral form of CROSSES (3),

$$M(g-T)\le 10^{37}K^6(d+g)+|\mathrm{flags}|.$$

The code hypothesis is explicit. The algorithm never sees the flags. Substituting $2^r|\mathrm{flags}|\le648\Delta gM$ gives the scaled version in the same module. [The coding proof](CODING.md) supplies suitable names and a small flag set. Uniform polynomial-time access to the explicit names remains open.

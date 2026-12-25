# Computing the packet matching

[Family.recovery](FccHP/PacketRecovery.lean) proves that the same [candidate function](FccHP/Candidate.lean) works at every pair of admissible scales. It takes the endpoint bit arrays, the bit count with its positivity proof, the coordinate function and the index of an AC packet. It has no access to any proof of matching, chart, test table or exceptional set. The coordinates for a fold are extended by zero outside the word. The successful lookups only read genuine indices.

## Reading the three necessary sites

Scan the signed visit list at the known start of the packet. For each visit emit the middle index together with the index of the P tip on the requested signed arm, if present. For an incoming arm this is the first letter of the visit. For an outgoing arm it is the last. [Enclosed.ports](FccHP/ReadTips.lean) proves equality with the actual ports of centers in the substring. The middle indices strictly increase, so their set and order determine the list. [PortRows](FccHP/PortRows.lean) instantiates this for sets of one and three elements.

At a borrower cut $s$, select the positive arm at $s$ and the negative arm at $s+1$. The lower row has only the through. In the upper row the first, second and third visits are exactly the three passes of an excursion. The order follows from their successive disjoint intervals in the printed word. Use the lower tip $O$ and the second and third upper tips $X,Y$. These are sites in the returned fold.

## Identifying the side packet

The [reciprocal turn argument](DONATION_PROOF.md) gives two tips on the closing pair at $O+(Y-X)$ and $O+2(Y-X)$. [TurnProbe.predict](FccHP/ProbeSite.lean) proves this first predicted site directly from the scan and the forward half of a payment. The through link has only one partner, and a signed arm at a given center has only one P tip.

The decoder searches for the first site alone among positive tips of row $s$ in outer packets. The result of that simpler test is sufficient. The donor test places its first center in the indicated row. Its P tip lies in the same packet by [Enclosed.port_bound](FccHP/ReadTips.lean). Self-avoidance gives a unique letter at the predicted site, and the side packet intervals are disjoint. Thus [Book.lookup_paid](FccHP/Lookup.lean) returns exactly the donor. This replaces the coordinate-frame search in the written proof. On exceptional inputs even a spurious successful lookup will generate at most one candidate per center.

Use the first bit's requested A and C tests. All offers are paid in the geometric comparison, including these two. Missing results yield no candidate. Otherwise the pair recovers both partners on every surviving occurrence, with the same string equalities, distances, disjointness and [loss bound](WHOLE_WORD.md). A returned pair still needs graph and absolute-index checks and removal of collisions. The polynomial-time machine implementation remains to be certified.

## Independent executable check

[ArithmeticAddress](FccHP/ArithmeticAddress.lean) proves that sums of visit lengths and spacer lengths compute the exact addresses without constructing the long P strings. Run `python3 -B lookup_check.py` in this directory. The Python checker uses the manuscript intervals and independently computes absolute addresses including both inter-strand gaps before AC. It places synthetic injective sites on a parabola and moves selected side tips to predicted sites off the parabola. The five cases include missing sites, true donor hits, wrong arms, mixed success and shifted packet indices. The checked Lean functions receive only the modified coordinates and the fixture arrays. The 160 requests and 20 candidate pairs include 85 missing results. These artificial coordinates test the implementation, without asserting that they are folds.

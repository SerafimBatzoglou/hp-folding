# What Lean proves about the physical gates

[Graph.exact_gates](CubicHP/Forced.lean) takes a tripartite graph with $g$ edges in each color pair, arbitrary packet strings of positive bit width $w$ for all vertices, and **any** unrestricted fold of the single compiled word. Put $K=4+6w$ and let $h$ be the number of H letters. The H-contact score $s$ and deficiency $d$ obey $d+2s=4h$. There is a set of at most

$$
                    (d+12g)\,(200K+203)^3
$$

lattice sites outside which every departure from a programmed triple obeys the following rules. Apply the exclusion to the departing H site, separately for each reading direction. The exceptional set is shared by all the tests.

| Dimers between triples | Permitted motion |
|---|---|
| 0 | Straight to the adjacent triple |
| 1 | Reflect on the outer face of the first layer at width two, returning in a neighboring lane |
| 2 | Straight across width two |
| 4 | Two-reflection detour across width two, with distinct first and last lanes |

**Every physical triple face outside the same set sees width zero or two**, including any neighboring triple whose word role is initially unknown. The theorem specifies the actual covalent dimer pairs in each case. The earlier [Graph.physical](CubicHP/Physical.lean) applies already at radius 50 but leaves the possibilities of width one and width four. The larger neighborhood here lets the argument compare multiple lanes.

## From letter indices to local stacks

[Spell.located](CubicHP/Locate.lean) identifies the offset of a strand by splitting the list before and after it. This works when many different edges spell the same string. Within the strand, the same method skips an arbitrary prefix of gates. If the current offset is $b$ just before a triple, its last H is at $b+3$. The next triple begins at $b+7+5q$ for a gate with $q$ dimers. [At.read](CubicHP/Locate.lean) produces the actual index witnesses for a sequence of HPPPH joins and intervening HH runs in either direction. Reversal uses an accumulating proof of the already reversed part.

[Spell.rigidity](CubicHP/Stack.lean) uses the deficiency count and the separation of P sites. A clean terminal exposes just one direction. When its neighbor in the inward direction is another terminal, that second terminal can only expose the opposite direction. Otherwise the second site is a triple middle. Its covalent ends are opposite and the original terminal must be one of them. Shifting the face by one transverse step propagates the outward normal. The same argument on the other face gives an equal thickness in the adjacent lane.

[Bridge.straight](CubicHP/Join.lean) excludes lateral steps along a three-P gap. The second P cannot coincide with a neighboring first P, since their word neighbors have different letters. Similarly the third P cannot coincide with a neighboring second P, and the next H cannot occupy an already reserved third-P site. This proof needs ordinary surrounding joins, which [Spell.exceptions_bound](CubicHP/Exceptions.lean) supplies away from at most two exceptional H sites per strand. Only the endpoints directly incident to breaks are counted. The manuscript allows a larger exceptional set that includes their whole runs.

## From physical coordinates to signed slab paths

A departing terminal at $x$ with unit outward normal $n$ reaches $x+4n$. A normal dimer exits from $x+5n$ with the same direction. A lateral dimer exits from $x+4n+t$ with direction $-n$ for a transverse unit step $t$. [Motion.of_reading](CubicHP/Motion.lean) proves these alternatives recursively in a ready neighborhood of radius $5q+8$. Every dimer includes its pair of covalently bonded word indices.

The subtlety is that a single reflection may never see a far triple. We cannot assume the existence of a complete stack on both sides of the starting gap. [Ray](CubicHP/Ray.lean) therefore records only a finite number of observations. At depth zero it makes no assertion about the unobserved continuation. At positive depth it either sees a triple immediately or a double layer followed by a shorter observation. A complete observation of width $k$ uses depth $k+1$, so the terminal triple is actually inspected. [Ray.fixed](CubicHP/Width.lean) shows that deeper observations then agree on $k$.

[Motion.indices](CubicHP/Index.lean) tracks two such observations, one on each side of the current gap. If their width labels are $a,b$, the current arrival is at slab index $a+1$ in a frame of width $a+b$. At a normal crossing the new labels are $a+1,b-1$. At a reflection the labels exchange sides and the two observations move into the adjacent lane. The index change for the reflected frame is $j\mapsto a+b+1-j$. One unit of observation depth is consumed per dimer. Thus the signed trace lemma never inspects an unobserved layer.

Starting at a triple gives $a=0$. Positive exit implies $k\le q$ by the trace bound. With initial depth $q+1$ the far triple is then visible. Zero exit is left as a possible reflection. The elementary [trace classification](CubicHP/Gates.lean) now applies.

## Recovering physical displacement

A passage crossing a width equal to its dimer count cannot turn. After a turn the remaining steps would have to retreat farther than their number permits, as formalized in [Motion.direct](CubicHP/Direct.lean). Across width two a four-dimer passage must cross, turn, turn, cross. [Motion.detour](CubicHP/Detour.lean) proves this in actual coordinates. A first reflection would encounter the original triple in the next lane too soon. Two initial crossings would encounter the far triple too soon. After one crossing and one reflection, a crossing back through the initial double layer would also hit the starting triple too soon. Finally, opposite lateral steps would give a terminal two different H backbone partners. The first and last lanes are therefore distinct.

## From a neighboring lane back to the program

[Spell.locate_middle](CubicHP/ReverseLocate.lean) recovers an address for any middle in the compiled word. Start at its preceding H. In a dimer block PHHPP no three consecutive H's can start, even with an arbitrary following word. In PHHHPP the only such start in the block is at offset one. For the final triple the following tail must begin cold, which holds both at the free end and at an internal connector. A start inside the padding is impossible. Removing these blocks leaves either a triple in the current strand after a specific prefix of gates, or the corresponding problem in a strictly shorter list of strands.

[Address.unique](CubicHP/Address.lean) shows the recovered split is unique. Of two prefixes of the strand list one extends the other. A proper extension places the second address strictly after all middles of the first strand by the connector formula. Within the same strand a proper extension has strictly larger span. This proof continues to work for identical strands and repeated gates.

[Spell.face_read](CubicHP/Incident.lean) uses the middle directly behind the exposed site and chooses the gate before or after it according to the terminal index. The only obstruction would be the absence of that gate at the very start or end of a strand. Regularity requires a three-P bridge departing outward, hence an H exactly four indices away in that direction. The connector formula excludes this position, including the two free ends. Thus each ready physical triple face has an actual incident gate and its motion law, regardless of orientation.

## Recovering both turns and their outside twos

For positive bit width each packet contains a hit. For supply use slot 2 at the first bit. [process_packet](CubicHP/Intervals.lean) tracks the unflushed suffix as the scan advances. At packet entry its length is strictly less than $K$. With the new packet still to scan the total is strictly less than $2K$. A hit emits the current interval and clears the accumulator. Since at least one reset occurs, the residual suffix again has length less than $K$. The induction also includes the final flush. Thus each interval interior $l$ contains fewer than $2K$ gates, giving at most $2K$ triple levels. Empty interiors are allowed.

[Intervals.turn](CubicHP/Turns.lean) splits the gate list around any specified one. Its surrounding block is $l,1,l^{rev},1,l$, with only zeros and twos in $l$. Its two bounding gates are twos when present. The prefix before the block has even span. The block spans $3\operatorname{span}(l)+22$ letters and each interior gate costs at most 16 letters. [Event.interior](CubicHP/Interior.lean) uses this bound and unit speed along the actual walk. If either bounding gate were absent, an irregular strand-end H would lie within max-coordinate distance $100K$ of either terminal of the selected one. Thus readiness at that radius supplies both twos.

[Graph.roles](CubicHP/Roles.lean) establishes the program alternatives for every graph word of positive bit width. A four can only occur on data, and both adjacent terminals are black. At a one the black terminal is the earlier one on the first turn and the later one on the second turn. All those colors are computed from absolute word indices and one common parity offset.

## Checking a paired turn in physical coordinates

Use [At.pose](CubicHP/Pose.lean) to give a triple the normal from its middle to its last H. In the opposite direction the normal changes sign. At each plain gate, [At.straight](CubicHP/StraightTrack.lean) proves that the normal stays fixed and records the observed physical width at each end. From one departing terminal to the next, cross the gate and then go two more steps through the arrival triple. This displacement commutes with translation. Reading the same passage backwards gives the reversed list on the opposite faces. Every width in a track has enough margin to be observed by its transverse neighbor as well.

[Pair.resolve](CubicHP/PairedTurns.lean) tests either turn first. Suppose the first reflects by a transverse unit vector $t$. The return follows exactly the list of widths that the first outer pass would read backwards. The two departing sites differ by $t$ after every step, including for an empty list. At the far end the return therefore sees the same width two as the outer pass. Its one cannot cross. After this second reflection, the third traversal gives the same argument in reverse for the first turn. Both turns thus reflect, with width two certified at each of their terminals.

If neither reflects, consider either turn along the direction of a physical triple face. It crosses a width one. Seen from the black terminal the next distinguished width behind the triple is two and the one ahead beyond the opposite triple is one. Both intervening lists are plain and equally long. White sees the reversed assignment. [Event.verdict](CubicHP/SupplyWindow.lean) gives these alternatives on the word. Starting at the P before the first bounding two, the word span up to the P after the other two is $3\operatorname{span}(l)+54$. The interval bound and unit speed guarantee a ready box of radius 50 at every terminal used when the selected terminal is ready at radius $100K+100$.

## Comparing two lanes

[View.later](CubicHP/Track.lean) compares two physical tracks starting at sites one transverse step apart. One track ends at a width one, and the other consists of plain gates followed by a width two. If the first ends no later than the second then propagation of widths forces a width one at a gate known to be zero or two. To advance the induction, the two observed widths at the current sites must agree. The next departing terminals are therefore still one transverse step apart.

In [Spell.widths](CubicHP/Lane.lean) one extra unit of radius suffices to apply the entire local test independently to a transverse neighbor. The width must be the same, by propagation and uniqueness. The word parities must be opposite, by bipartiteness. A width four is impossible since both terminals would be black. For width one compare the two tracks ahead and then those behind. The black side would need a strictly longer plain stretch in one comparison and a strictly shorter one in the other. This is the interval contradiction of the manuscript. The Lean proof uses two finite observations in the walk directly, so there is no need to extend local tracks to a global list indexed by all integers.

The resulting radius is $100K+101$. [Fold.forced](CubicHP/Forced.lean) now excludes the false crossings in every directed gate reading. For the four-dimer detour [Motion.detour_bonds](CubicHP/Detour.lean) gives both normal bonds and both lateral bonds. The volume bound follows by taking the union of boxes of this radius around the deficient H sites and the two possibly irregular H sites per strand.

## Recovering an arbitrary inner bond

[Spell.locate_twin](CubicHP/Twin.lean) addresses a dimer by the preceding P. Its local pattern is PHHP. The pattern cannot begin anywhere in the six-letter prefix PHHHPP, including the final P, since the suffix begins cold. In a dimer block PHHPP it occurs at the first position only. Scanning the word gives an event $e$ and a zero-based dimer number $d<q$. The first H is $4+5d$ letters past the departing terminal. From the far terminal, the other H is at distance $4+5(q-1-d)$.

[Spell.early](CubicHP/Early.lean) chooses the closer end. Since $q$ is one, two or four for a gate containing a dimer, the selected dimer is first, or second in a gate of four. In particular its first H in that direction is at distance four or nine from the chosen terminal. [Fold.early_position](CubicHP/EarlyPosition.lean) follows those very indices through the three-P joins. The total endpoint distance is the sum of the maximum distances of the individual joins and dimer steps. Equality forces the indicated index at each step. In the second case the first dimer is normal, so the selected site is exactly nine lattice steps from the departing terminal along its normal.

Now take any lateral dimer on an inner face of a width-two gate. Across its outgoing gap is another double layer. If it were first, looking back along the normal would instead see the starting triple. The exposed normal is unique, so this is impossible. [Spell.inner_switch](CubicHP/Inner.lean) therefore recovers a particular directed four-dimer event and identifies the selected bond with its first lateral bond. This proves that an inner path cannot be hidden from the classification, without assuming in advance that it comes from a visible switch.

## Why a center persists

The entering terminal of that switch is black. Its first inner lateral pair begins nine steps away in the same lane, with the opposite letter parity. Its other endpoint is in the white intermediate lane. The second lateral pair therefore has an endpoint in the same white lane on the opposite inner face. On each double layer, a lateral dimer blocks the normal partner in that column. The other face must pair laterally too. Combining these facts, [Spell.outer_persist](CubicHP/Lateral.lean) shows that a white lane involved in an outer reflection on one side is involved in an outer reflection on the far side. No assumption is made about which transverse neighbor supplies either partner.

[Spell.Center](CubicHP/Centers.lean) tests a triple terminal for white parity and a strand that starts black. These conditions identify a return. Data remain black and idle strands start white. In a supply interval with $p$ interior gates, number the triple levels from 0 through $3p+2$. The prefix before this interval has even span, each plain gate has even span, and each turn contributes 11. Exactly levels $p+1$ through $2p+1$ have odd relative span. [Visit.parity](CubicHP/Visit.lean) proves this including $p=0$. [Graph.center_iff_return](CubicHP/Returns.lean) identifies a center with a middle pass on an actual AC supply strand for either terminal. This equivalence holds at defects too. Equal spellings do not require a unique name stream, since the address still specifies a unique occurrence.

[Graph.persistence](CubicHP/Persistence.lean) proves the equivalence of center membership at the two sides of every physical gate and at the other end of the arrival triple. A zero or straight two preserves the word strand and terminal parity. In a white lane the only other option is a one-dimer reflection, since data start and finish black. The outer-pair argument forces a reflection at the far white lane, so both terminals are returns. The same argument applies from either side. The radius $100K+130$ includes a move of 14 steps to the far side, the five steps to an inner site, one transverse step, nine steps back to a chosen terminal, and the gate classification margin. The exceptional set has size at most $(d+12g)(200K+261)^3$.

## Count each triple once

[Graph.roster_counts](CubicHP/Roster.lean) counts sets of actual middle indices in the binary word, independently of the fold. The leaf roster comprises all black triples. The hub roster comprises the white returns. Both are defined by prefix parity on strands starting black. The opposite parity of terminal and middle is taken into account in [leaf_iff and hub_iff](CubicHP/Roster.lean).

For a supply interval of $p+1$ logical levels the odd prefixes are exactly those numbered from $p+1$ through $2p+1$. There are $p+1$ of them. A two between consecutive intervals adds an even span and starts the next interval at a new level. Thus [supply_ratio](CubicHP/Census.lean) counts one third of the supply levels as returns. Every data prefix has even span. Idle strands start white and contribute to neither set.

[The catalog](CubicHP/Catalog.lean) sends prefix lengths to absolute middle indices. Within a strand each extra gate strictly increases the address. Between strands the connector offset keeps the images disjoint, including for equal strings. The catalog fits in the word because each address supplies an actual middle index. Summing over the $g$ strands of each type gives $g(m+1)$ hubs and $4g(m+1)$ leaves, even when the layout is defective. Here $m=KM$ and $M$ is the packet count.

## Coverage and overlap

Use adjacency of **middle sites** for the global incidence graph. [Incidence](CubicHP/Incidence.lean) allows edges at defects too. This variant retains the upper bound because two middles can never be backbone neighbors, so every neighboring leaf consumes one of at most four contact slots at a hub. In a clean slab, a terminal translated by one transverse step has its middle translated by exactly the same step. The local coverage proof therefore gives an edge in this graph.

[Graph.frequent](CubicHP/Wait.lean) bounds the number of consecutive plain gates ahead of any triple on any black-starting strand. Each data packet has a four, so the remainder of one packet and a prefix of the next suffice. Supply has a one at each turn. A plain stretch between successive intervals can include the end of the third pass, the two joining intervals, and the beginning of the next first pass. Each pass has fewer than $2K$ interior gates. The common bound $4K$ covers both kinds of strand. It permits a short remaining suffix ending at a strand boundary.

Start at a black triple and follow this plain stretch forward. It spans at most $64K$ letters. If the strand ended there, the irregular terminal would contradict readiness. At a one, the reflected partner is a return. At a four, the intermediate white lane carries a lateral inner pair and therefore a lateral outer pair. Its triple is a return. [Spell.track_center](CubicHP/Beside.lean) transports this particular neighboring center back to the initial level. Each step costs at most 16 units of radius. Allowing $100K+130$ for persistence, one lateral step and one step to the middle gives $r=164K+132$ for [Graph.coverage](CubicHP/Coverage.lean).

Write $L$ for the number of black triples, $U$ for those with zero owners and $V$ for those with multiple owners. The incidence count is at least $L-U+V$ and at most four times the hub count, which equals $L$. Thus $V$ is at most $U$. All missed middle sites lie in the seed zone of radius $r$. Injectivity gives $V\le U\le(d+12g)(2r+1)^3$.

## Exclusive ownership and switches

[Clear](CubicHP/Clear.lean) excludes deficient H's, irregular joins and middle sites of black triples with multiple owners. Mark the boxes of radius $100000K$ around these sites. There are at most
$$
(d+12g)\bigl(1+(2r+1)^3\bigr)(200000K+1)^3
$$
marked sites. [Graph.two_box_cost](CubicHP/Clear.lean) bounds this count plus $4g$ by $10^{37}K^6(d+g)$. It is still necessary to identify a distinct reference site for each packet charged to this bound.

At a center face, its four transverse translates are physical triple faces by the slab rule and black by bipartiteness. If one had two neighboring centers, both would be owners at its middle index. [Cross.four](CubicHP/Cross.lean) gives the four positions and exclusive ownership. Center persistence applies across either gate width and the same local argument applies again on the arrival side and at the next departure. Here a persistent leaf means a persistent transverse position. The strand occupying it can change.

[Transit](CubicHP/Transit.lean) is a word gate with specified departure site, dimer count and arrival site. Each departure determines the entire directed gate. For two earlier terminals at the same site, injectivity and uniqueness of the middle's address give the same event. The same reasoning works for two later terminals. A shared earlier and later terminal would have two distinct middle neighbors, which is impossible.

Use $a,b$ for the two leaf displacements from the center. A four from $a$ must pass through this center because its pivot is a neighboring center of $a$. The bond on the right inner face joins $a$ to the center, and the bond on the left inner face joins the center to $b$. They determine both leaves uniquely. Conversely, if the near center site is paired laterally, the far outer and inner sites in that lane pair laterally. The inner-pair converse recovers a [Pivot](CubicHP/Pivot.lean) in this orientation. Its two leaves are distinct.

The departure on leaf $b$ cannot cross normally because the left inner site there is already paired laterally. It cannot take a second four because that switch would need the same pivot with a different entering leaf. Thus it reflects, and the reflected partner is the unique center. [Pivot.reflect_far](CubicHP/LeafAction.lean) uses the reverse gate to prove the corresponding reflection on leaf $a$ on the far side. No other leaf can use either the center reflection or the switch, so the remaining two go straight. If the center never reflects, then there is no switch and every leaf goes straight. At width zero every path already goes straight.

[Graph.five_lane](CubicHP/FiveLane.lean) combines the cases. The statement applies to every physical triple face belonging to a center outside a common exceptional set, for every fold, with positive packet bit width. The local proof only needs a clear radius $100K+130$, leaving room in the larger marked boxes for comparisons along packets.

## Next interface

Use actual supply intervals to anchor successive crosses and follow the two data strands through the packet. Recover their packet phases and directions from the width pattern, then derive the six-slot partition and packet injection. The gate theorem alone does not assert the identities or packet numbers of its occupants.

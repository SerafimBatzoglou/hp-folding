# Supply references and packet decoding

This note follows [Sections 6 and 7](../CROSSES.md#6-a-local-packet-decoder). The [five-lane result](PHYSICAL.md#exclusive-ownership-and-switches) is available in every unrestricted fold. [Graph.local_decoder](CubicHP/LocalDecoder.lean) combines the loss estimate, the physical path and the logical decoder. The conclusion is an injective packet matching with three bit-string equalities. Recovering actual graph triangles requires the later coding argument.

## Where the three visits occur

For a width parameter $w>0$ put $K=4+6w$. The logical supply schedule is a list of $KM$ pairs of a nominal width and a hit bit. A hit has width two. Within an interval of levels, let $l$ list the widths between levels, and put $L=|l|+1$. All its internal hits are false. The expanded gates in the binary word use

$$l,\ 1,\ \mathrm{reverse}(l),\ 1,\ l.$$

Exactly one two separates this list from the next interval. Consecutive hits give $l=[]$, with the two reversals adjacent. The last interval has no separating gate after it.

[Layout](CubicHP/Layout.lean) derives this correspondence from the compiler with its reverse accumulator. At a hit the accumulator is flushed. Its reversal is the first pass. The first one in the expanded list uniquely determines the initial plain pass, since a plain pass contains only zeros and twos. We can therefore use the earlier interval length bound on that very pass and recurse on the tail. This keeps the hit locations and proves $L\le 2K$ throughout.

[Sheet](CubicHP/Sheet.lean) identifies an interval in both lists. If there are $b$ logical levels before the interval, its expanded prefix has length $3b$ gates. This follows by induction since a preceding interval contributes $3L-1$ gates plus its separating two. Write $a$ for the offset within the current interval, $0\le a<L$. At logical level $b+a$ the expanded level numbers are

$$3b+a,\qquad 3b+2L-1-a,\qquad 3b+2L+a.$$

They are strictly increasing, within the strand, and at most $4K$ away from $3(b+a)$. The second lies on the return and has odd prefix span. This construction includes the final level of the strand.

## Charging exceptional packets

[Row.same_level](CubicHP/RowAddress.lean) proves that the middle visit alone determines the logical level. Split the expanded list at its return index. The prefix ends with the first one followed by the reversal of the last $L-1-a$ entries of $l$. The suffix starts with the reversal of the first $a$ entries followed by the second one. Scanning to the nearest one on each side recovers $L-1-a$ and $a$, even when either is zero. Thus $L$ and $a$ are fixed. The return index then fixes $b$.

[Occurrence](CubicHP/Occurrence.lean) relates a pair of strand and level numbers to an absolute middle H in the emitted word. The two numbers uniquely specify that middle, and the absolute index determines both numbers. This does not depend on distinct contents of the strands.

For edge occurrence $e$ of type AC and packet $p$, choose the return middle at logical level $Kp$ of strand number $2g+e$, counting from zero. [Reference.unique](CubicHP/Reference.lean) proves that equality of two such middles forces equality of the edges and then, by the preceding argument and $K>0$, equality of the packet indices. The return characterization identifies this middle as a hub without any assumption of regularity.

In an arbitrary fold self-avoidance carries the injection to sites. Discard chosen references in the second marked set of radius $100000K$. Their number is at most its volume. Per edge also discard packets with $p<2$ or $p+2\ge M$. There are at most four, even when the end ranges overlap. [Graph.survival](CubicHP/Survival.lean) now gives a set of at most

$$10^{37} K^6(d+g)$$

discarded pairs. Every remaining pair is interior and has a return middle clear at this radius. The statement counts actual packets. Below we construct a comparison in every such neighborhood.

## Why a data start cannot be reused

Fix a data type, edge occurrence and packet number. [UsesStart.unique](CubicHP/Reuse.lean) considers any comparison using the first middle of this packet adjacent to a supply reference clear at radius one. That data middle is fixed by its occurrence. It is a leaf since data strands start black and all their gate spans are even. Two references beside it would both be owners. The leaf is outside the set with multiple owners by clearance at the first reference. Hence the two return indices coincide, and reference injectivity gives the same AC packet. This applies across neighborhoods without matching their coordinate frames.

## From measured gate comparisons to whole packets

[Compares](CubicHP/Decode.lean) takes a logical supply packet and two windows in the actual compiled data gate lists. Each window is specified by a side, two name streams, the smaller gate index and a direction. At every offset the hypothesis requests actual in-bounds list reads. A data four has nominal width two and fires once. All other data gates preserve their width and do not fire. The two nominal widths must equal the supply width, and the two firing indicators must sum to the supply hit.

[PacketIndex](CubicHP/PacketIndex.lean) and [ClockRead](CubicHP/ClockRead.lean) prove the read rules for the compiled lists. Nominal zeros occur at residues $0,1,3$ modulo $K$. Since $K\ge10$, two consecutive zeros in increasing order start at residue zero. A reversed window reading the zeros at offsets zero and one would have its offset one at residue zero. Its offset three would then be a zero two positions before that residue, which is impossible. Thus both windows read forward starting at residue zero. In-bounds reads give actual packet indices $u,v$.

At each bit the six slots now give exactly the finite partition in [Slots](CubicHP/Slots.lean). It forces one AB strand and one BC strand. That order is fixed across the whole packet because each window has a single side. Function extensionality gives the three packetwise bit string equalities. [Compares.decode](CubicHP/Decode.lean) proves these conclusions for every $w>0$. The absolute indices $p,u,v$ can still differ. Identifying them requires the later coding argument.

## Geometry at every level

Take a surviving reference and any logical level from the first level of the packet through the arrival level of its last gate. The level difference is at most $K$. Each return is within $4K$ expanded indices of three times its logical level. Hence the two returns differ by at most $11K$ expanded indices. Each step costs at most 26 word positions. [RowRange](CubicHP/RowRange.lean) transfers the resulting $286K$ bound to physical distance using only the unit walk property. The initial clearance of $100000K$ leaves more than enough room for all three passes, and for checking an additional supply interval at a neighboring leaf.

### Two reflections

Use a triple's outward terminal in the direction of increasing word index as its front. A straight segment transports the fronts of its triples by the observed widths. Look at a segment consisting of a plain list, a single reversal and the reverse plain list. The gate theorem at the reversal puts the arrival terminal one transverse step from the outgoing terminal. The two word axes there are opposite. Follow the two plain pieces away from this turn, one backward and one forward. They see exactly the same widths in the same order. Transport of a front commutes with transverse translation at each step. Thus the same transverse displacement holds at the other ends. [At.foldBack](CubicHP/Reflect.lean) also handles the empty plain list.

Split the original interval at the chosen level into lists of spans $b$ and $c$. Measured from the beginning of the expanded interval, the offsets preceding its three triples are

$$ b,\qquad b+2c+11,\qquad 2(b+c)+22+b.$$

[RowOffsets](CubicHP/RowOffsets.lean) computes all three in the full word. Between visits one and two the plain list before the turn is the right part of span $c$. Between visits two and three it is the reverse left part of span $b$. Applying the preceding result twice proves that both forward middles are transverse neighbors of the return middle. Their word axes point opposite the return axis. They are distinct by the strict index order and self-avoidance. The outer visits have even prefix span and the return has odd prefix span. Hence they are leaves and a hub respectively. [Row.frame](CubicHP/RowFrame.lean) also gives the five-lane law on the return face pointing in the direction of increasing logical level.

### Exactly two other data occurrences

The four transverse neighbors of this hub all supply actual leaf middles by the cross theorem. There can be no fifth leaf next to it by the degree bound. Removing the two distinct forward visits therefore leaves exactly two middles.

Suppose one of those two belonged to another supply visit. [Layout.outer](CubicHP/Outer.lean) locates its row by dividing the expanded index by three to locate the interval. Within that interval, even prefix span excludes the middle pass. The level belongs to the first or third pass, so it has a corresponding return. That return is at most $4B$ expanded gates away for $B=2K$. The clearance at the original hub covers $26\cdot4B$ steps plus the full verification margin for this competing row. By the two reflections its return is also an owner of the disputed leaf. Unique ownership makes the two return indices equal. [Row.same_passes](CubicHP/RowAddress.lean) then fixes both outer visits as well. This contradicts their removal. The argument applies even to another portion of the same strand.

An idle strand cannot supply a leaf since it starts white. The lookup in the actual concatenated strand list therefore identifies each remaining occurrence as AB or BC data. [Graph.packet_rows](CubicHP/PacketRows.lean) proves this simultaneously at all $K+1$ levels outside the packet loss bound. It allows the two data occurrences to come from the same strand until the trajectory and clock argument distinguishes them.

## One path across all K gates

[Row.step](CubicHP/Step.lean) selects the next row and reads the actual gate preceding the current return in word order. The return faces forward in logical order when read backwards in the word. In the interior of an interval this gate has the scheduled width, and the next return is exactly one expanded index earlier. At the last level of the interval it is a one. A new interval begins if the schedule has a next gate. The shared two connects the old third visit directly to the new first visit. The construction includes intervals of length one, with a reversal on either side of their only return.

[Occurs.transit](CubicHP/Anchor.lean) identifies the transit of an adjacent pair by its event and both absolute middle indices. At an interior gate, the center's actual transit to the next return has width zero or two. Uniqueness of the gate at the departure terminal rules out an exchange, whose center would read a one. Hence the five-lane law is quiet. Its center transit fixes the arrival terminal. Uniqueness of the outward normal fixes the orientation of the next return.

At a boundary the current return reads a one. No quiet gate is possible, so the law must be an exchange at width two, the nominal width of this hit. The old third visit lies at a transverse displacement $t$ from the center. Its ordinary two carries it straight to the new first visit. Thus the outgoing face of that visit is at displacement $t$ from the continued center, with the same orientation. By the new row's geometry it is also a leaf of the new return. [Cross.center_of_spoke](CubicHP/Transfer.lean) identifies those centers by exclusive ownership. This proves the orientation and displacement of the next return even though the two returns are not consecutive in the word.

[Step.advance](CubicHP/Advance.lean) combines the two cases. The center advances in the same direction by the prescribed width, and the exchange indicator is exactly the supply hit. [Graph.packet_path](CubicHP/Corridor.lean) starts at the actual chosen reference. It constructs a single sequence of all $K$ such transitions, preserving the row and two-data conclusions at every level. This avoids having to compare arbitrary choices of rows at consecutive levels.

## Following the same two data strands

Fix one connected sequence of returns. The four transverse displacements at a return give four distinct neighboring leaf middles. Every neighboring leaf is obtained this way, by the bound of four. The outward face at each displacement belongs to one of the two word ends of that triple. Indeed the triple already has an exposed face in the direction of increasing word index. Any different exposed face at the same middle has opposite normal. [Seat](CubicHP/Seat.lean) selects the direction facing the physical path for each of the two remaining data middles.

A reader fixes the edge occurrence, its side and the chosen direction. We keep the word level, absolute middle index and transverse displacement as changing quantities. [Occurs.travel](CubicHP/Travel.lean) excludes both strand ends at a ready middle, since either would put an exceptional terminal one step away. Thus the reader has another gate on its own strand. From level $b$ a forward reader takes gate $b$ to level $b+1$, and a reverse reader takes gate $b-1$ to level $b-1$. The two middle indices are at most 26 letters apart. This leaves enough margin to identify the terminal at each end of the transit.

At a quiet gate the two departures go straight, reading exactly the nominal width. At an exchange let $a$ be the leaf with a four and $b$ the leaf that reflects back to the center. [Station.pivot](CubicHP/PivotSeat.lean) identifies the reader at $a$. Neither forward supply visit can depart through a four, as their actual lists have only zeros, ones and twos. Every tracked data middle has a different strand number from the supply. Thus the two distinct tracked data middles exhaust the remaining leaves, one of them at $a$. The other cannot occupy $b$ because its actual gate is never a one. It goes straight through a two. The first reader crosses from $a$ to $b$. The two landings are distinct, both nominal widths are two and the sum of the firing indicators is one. [Station.split](CubicHP/SplitGate.lean) handles either order of the readers.

At each landing the arrival terminal has the normal opposite to physical advance. Uniqueness of that normal aligns the next triple in the same word direction as before. Moving to the other end of the triple preserves the transverse displacement of the landing. [Station.carry](CubicHP/Carry.lean) therefore supplies the same two readers at the next level, with distinct middles. No assumption that their edge occurrences differ is needed in the induction.

[Corridor.follow](CubicHP/Follow.lean) accumulates these readings for an arbitrary number $d$ of steps. Starting from level $h$, a reverse reader has $h\ge d$ because every step starts above zero. For $d=K$ the smaller gate index is $h-K$, and the offset-$t$ read is at $(h-K)+(K-1-t)$. The forward read is at $h+t$. Thus the windows are genuine contiguous portions of the compiled data lists. The two readers now meet all the hypotheses of Compares.decode.

## Local comparison theorem

The clock forces both readers to be forward, making their initial middles actual packet starts. The bit tests determine a single AB and a single BC occurrence. [Comparison](CubicHP/Comparison.lean) records the three packet-string equalities and the two start adjacencies to one clear AC return. [Graph.local_decoder](CubicHP/LocalDecoder.lean) gives a set of at least $gM-10^{37}K^6(d+g)$ AC packets with such comparisons, for positive bit width and arbitrary names in every unrestricted fold. Selecting any witnesses on this set yields injections to the two data packet sets, since sharing a data start forces equality of the AC packets. The two functions are only constrained on this set.

The selection in this theorem uses classical choice. The [extraction proof](EXTRACTION.md) gives a finite algorithm and transfers the same loss estimate to its actual outputs.

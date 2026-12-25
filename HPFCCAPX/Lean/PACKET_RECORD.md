# Reading a packet back from its binary text

[Seven.read_packet](FccHP/PacketRecord.lean) takes a guarded occurrence of the encoded text of one [packet](FccHP/BitWord.lean) with arbitrary test roles. Its witnesses refer to positions in the **whole word**. It derives the strand and cut-1 facts required of that packet by the [comparison](DONATION_PROOF.md), independently of the fold.

## Defining the sections

For an occurrence on the half-open word interval $[o,e)$ and chronological time $s$, define its [row](FccHP/VisitRow.lean) to consist of centers with index in this interval having an actual arm with the plus tag of type $2s$. This works identically for forward and return visits. The two lengths determining a signed arm force any other arm there to have the same signed tag or its flip. Thus within $0\le s<108b$ a center can belong to just one chronological row, since types are $2s$ before wrap. The interval restriction distinguishes visits to the same type in different packets.

## A pass and its reverse

Track a pass on chronological rows $[l,r)$ using [Trace](FccHP/PassTrace.lean). It specifies both external P tips as absolute indices. Its function $A$ gives one center in the row set at each time and exhausts all centers of the word interval. The word join from $A(s)$ to $A(s+1)$ uses the indicated outgoing and incoming tags. These joins are undirected.

A single visit has these properties by the two arm readings and the unique HHH middle in its text. [Trace.join](FccHP/TraceJoin.lean) concatenates chronological traces whose external tips are consecutive in the word. Their absolute intervals may occur in either order. This proves [render_both](FccHP/Render.lean) by induction, prepending the next piece of the reverse traversal in word order as one appends it in chronological order. Exhaustion and the uniqueness of the chronological row identify a single pass's row set as exactly the singleton $\{A(s)\}$.

## Excursions and adjoining spans

The three portions of an excursion give distinct word intervals in the order forward, backward, forward. Call the pass functions $A,B,C$. The adjacent pair of external tips at the first join gives the closing turn $A(r-1),B(r-1)$ and at the second gives the opening turn $B(l),C(l)$. The two forward visits are distinct because their indices lie in disjoint intervals. The [Loop proof](FccHP/ScanExcursion.lean) identifies the whole row set with exactly $\{A(s),B(s),C(s)\}$.

[Scan](FccHP/RowScope.lean) retains the row descriptions, center coverage, a through between every two successive rows and the two exposed tips. It records that no time outside the span within this cycle contributes to its row sets. Consequently concatenation of chronologically adjacent spans preserves their rows unchanged. [Scan.append](FccHP/ScanJoin.lean) supplies the remaining through at the join. [DecodeTests](FccHP/DecodeTests.lean) applies this to the entire packet.

## Cut 1

At the last row $s$ of unit zero of a test, check each possible same-tag join out of a row member $x$, allowing the partner to be any center in the entire word. A through from $x$ rules out such a turn because the through has a different partner tag and the signed arm has a unique partner.

* In a donor, this row ends a three-pass excursion. Passes one and two close to each other. The third crosses into the next span. Thus the only possible reversal is the prescribed pair in one of the two orders.
* In the other outer role, all three passes continue through this row.
* In either center role, the singleton crosses. For a borrower the next span starts a three-pass excursion. The crossing and the actual opening turn give the required four word indices.

[ActiveTest](FccHP/ActiveTest.lean) proves the two active cases. [AtCut](FccHP/AtCut.lean) transfers the facts to any concatenation preserving the two specific rows. [PacketTests](FccHP/PacketTests.lean) obtains them simultaneously at all six tests of every bit.

The resulting [Record](FccHP/PacketRecord.lean) contains the exact word witnesses, including the row-zero reference and the signed leg used by geometry. The proof chooses witnesses by classical choice. Only the activated tests constrain them. Executable decoding and its time bound are separate obligations. To apply the records globally one must also locate disjoint packet intervals in the assembled strands and exclude idle strands from these rows.

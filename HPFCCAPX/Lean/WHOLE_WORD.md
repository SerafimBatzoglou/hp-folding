# From the binary word to a matching of packet occurrences

[Family.matching](FccHP/MatchBound.lean) takes endpoint bit arrays, a positive bit count, an arbitrary fold of the compiled HP word and scales $10^{12}F\le R$ and $100R\le T$. Here $F$ is the comparison radius. The conclusion matches each surviving AC occurrence with one AB and one BC occurrence. It imposes all three full string equalities, a distance bound $F$ from each side reference to the AC reference, and pairwise disjointness of all the selected outer occurrences. The two side references are therefore within $2F$. Occurrences are indexed by edge and position in the packet stream. Equality of endpoint names and equality of positions require the separate coding argument.

## Partition of the word

[Divide](FccHP/Divide.lean) records half-open intervals at explicitly computed offsets, each carrying a guarded copy of the indicated substring. Only centers must be covered. For a list of strands, advance by the strand length plus the prescribed spacer length. A gap cannot contain a center because every letter in it is P. At the free end a final spacer of length zero is allowed. The proof of [divide_group](FccHP/DivideGroup.lean) accounts for the trailing separator only when a suffix remains. The final offset is the difference of two assembled lengths, so splitting twice leaves exactly the idle suffix.

Within a strand the same construction with zero spacing refines the intervals into individual packets. The starting tag of each active packet is the positive calendar tag at time zero. [first_row](FccHP/FirstMiddle.lean) uses the first visit itself, fixing the reference at the left endpoint plus twice the incoming half length. The references are injective by separation of the intervals, even for identical packet contents. These arguments include empty lists.

## Reversals

At a distinguished cut, consider any same-tag join of two actual centers anywhere in the word. The first has a leg with the specified calendar tag. An [idle visit](FccHP/IdleParity.lean) has odd index on both arms since the period is even. Its center cannot carry this leg. The partition thus puts the first center in a unique active packet, and its arm places it in precisely the row needed for the [packet test](PACKET_RECORD.md).

The test identifies a donor and the ordered closing pair in one of two orientations. It works even before locating the partner. AC never has the donor role, so the packet belongs to the outside group and offers this test. Its through index lies inside its own interval and differs from the requesting AC through. This proves [Book.schedule](FccHP/FullSchedule.lean). The tables are common to every fold and every AC request.

## Counting and non-reuse

Apply the [geometric comparison](DONATION_PROOF.md) at each surviving first middle. For $h$ H letters, defect $D$ and $g$ edges per class, the number of excluded AC occurrences is at most
$$
(a+b+20g)(4F+1)^3,
$$
where
$$
a(T+1)\le D(2R+200T+211)^3(T+1)+288h(24R+13)(2R+1)^3,
\qquad
b(2\lfloor R/1000\rfloor+1)\le12h\,\mathrm{tipCost}(M).
$$
This follows by pulling back the exceptional set along the injective first-middle map. The selected partners for different AC occurrences are disjoint by the reciprocal B-test argument and separation of their AC intervals. The matching theorem uses classical choice to state existence. Computing candidates without testing the exceptional set is a separate obligation.

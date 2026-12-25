# Paying two for a close pair and three halves for a singleton

The subsequent [two-direction proof](FLOOR.md) improves (3) to a
single floor of the whole matching value.

This note separates a numerical matching theorem from the remaining
geometric question for X spacings of at least four. The former
has the desired leading constant for **every** mixture of the two
kinds of partner. The latter is proved here with explicit corrections.

## The weighted circle theorem

Consider a circular list with \(A\) letters X and \(B\) other letters,
of which \(s\) are S and \(\ell\) are L. Allow X to match either S
or L, at respective values \(2\) and \(3/2\). Each letter may be
used at most once. The matched letters must be in nested order
\(i_1,\ldots,i_t,j_t,\ldots,j_1\) after a cut, with pairs \(i_v,j_v\).
Let \(W\) be the maximum total value. If \(A\ge B>0\), then
\[
  W\ \ge\ 2s+\tfrac32\ell-
         \frac{2B^2-\ell^2/2}{2A}+\frac{3r_+r_-}{4A}.                \tag{1}
\]
Here \(r_+,r_-\) are the two marked-run counts in
[BALANCE.md](BALANCE.md), treating both S and L as Y.

**Proof.** Use the two rows of \(A\) slots there. A marked slot
represents the partner at its end, with its original value.
For each relative shift take the same cyclic matching of the
two copies. Before deducting unused partners, their total value
is \(2(2s+3\ell/2)\).

Each singly marked column uses its partner. In a maximal overlap
of two marked runs the prefix construction uses all the partners
of one row in the overlap. Thus each doubly marked column loses
at most two, and a column marked L in both rows loses at most
\(3/2\). When the two runs end together, the extra pair with the
following plain slot recovers at least \(3/2\) from the discarded
row. This recovery is valid even if the last column had two L's.
For all-marked rows use all partners of the second row and all
centers of the first.

Across the \(A\) shifts, there are \(B^2\) doubly marked columns,
\(\ell^2\) of them doubly L, and \(r_+r_-\) simultaneous ends.
The sum of the deductions is at most
\(2B^2-\ell^2/2-3r_+r_-/2\). Take the best shift and use the
[two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle),
keeping the direction of larger **total value**. This proves (1).

In particular take \(A=m=2s+\ell\). Substitution gives
\[
                        W\ge \frac{3m}{4}+\frac{3r_+r_-}{4m}.      \tag{2}
\]
Indeed \(B=(m+\ell)/2\) and \(2B^2-\ell^2/2=m^2/2+m\ell\).
The correction is positive whenever there is at least one S.
No restrictions on the order or number of switches were used.

## The physical theorem

In an arbitrary linear HP word select nonconsecutive H sites.
Call sites of one parity X and the others Y. Require X spacings
at least four. In each maximal cluster of selected Y's two indices
apart, make disjoint pairs starting at the first Y. Each such
pair supplies one S. Any leftover Y supplies one L. Each X is
one letter. The two sites of S cannot have a selected X between
them. All residue indices remain available for drawing.

Fix **any** nested matching in these units. In a reading from
outside to inside split the list of matched units into blocks
of constant orientation, meaning the arm holding the X sites.
In each block read the selected partners along their arm. Within
each remaining two-step cluster, put its single first if its
length is odd, then use pairs. This leaves the numbers of S and
L in the block unchanged. Indeed every retained pair stays in
one cluster, and there was at most one singleton per original
cluster. No other block can split a retained pair. In particular
the gap into an L inside a block is at least four.

Let \(w\) be the total value of this matching, \(o\) the number
of blocks with odd L count, and \(c\) the number of boundaries
having all the following properties after that regrouping.

* The preceding block ends with S.
* The next block begins with L.
* The X of the preceding last unit and the Y of that L are
  three steps apart on their common arm.

Construct the opposite reading by reversing the blocks and both
lists within each block. Regroup the Y's anew. The same \(o\)
applies in both directions. Let \(c_1,c_2\) be the two counts.
There is a polynomial construction with score at least
\[
                          w-o/2-\min(c_1,c_2).                    \tag{3}
\]
For a single block this gives at least \(\lfloor w\rfloor\),
including arbitrary ordering of the two kinds of partner.
Use [priced.py](priced.py) with \(w=W\) to combine (1) and (3).
The integer comparison \(8W-4o-8\min(c_1,c_2)\ge 3U\), where
\(U\) is any valid upper bound on the original optimum, then
suffices for the exact approximation goal. With balanced original
counts \(m\), (2) applies. For unbalanced counts one can always
choose the same number of original sites of both colors before
forming units and use the original degree bound.

**The geometric corrections in (3) can accumulate.** In particular
a numerical value strictly above \(3m/4\) need not suffice after
rounding separately in each block.

## Drawing rules

Use the padding and H and V interfaces of [PIVOT.md](PIVOT.md).
A horizontal contact can also have a clear right ray on the Y side,
or both outer rays clear. Reflect as needed. All group advances
within a block have X length at least four and Y length at least
two. Both lengths at a switch are odd and at least three. These
are the specific consequences of the previously proved paths
that we use.

1. A **single** from H gives one contact. Both rays are free after
   an ordinary switch, after two even advances of at least four,
   or after opening by the lower U. With Y advance two the Y
   ray is free, and both rays can be kept if both were clear.
2. A **slide** from H with both rays free and unchanged orientation
   gives two contacts on consuming one X and one Y. The Y ray
   stays free if the Y advance is two. The
   [right slide](STRIP.md#geometric-transitions) has the new
   X immediately above the previous Y. On a switch with both
   rays clear the [unit square](CHAIN.md#rung-paths) instead
   supplies three new contacts. This last improvement is optional.
3. A **double** from H without a switch consumes one X and two
   successive partners. If the Y ray was free or the first Y
   advance is two, use the [height-three double](CAPACITY.md#drawing-a-list).
   This gives two contacts and ends in H, with the Y ray free
   if the two partners were two steps apart. In particular the
   gap **between** partners can be arbitrarily large.
4. One S can always be taken for two contacts from H or V. With
   a switch into S from V, the result is H with clear Y ray.
   From H without the ray and with first Y advance at least
   four we can go to V. From V without a switch we can stay
   in V. These follow from the [turns](TURNS.md) and
   [three-state drawing](PIVOT.md#transition-rules). A single
   from V without a switch always ends in H. From V on a switch
   with Y advance at least five, a single ends in H with both
   rays clear by the upper height-three and lower height-four
   paths.

The opening double uses the lower path of [PIVOT.md](PIVOT.md),
with the Y ray clear if the partners are two steps apart. End
with the U on the empty side. Every counted edge joins selected
sites and is noncovalent. Omitted residues are drawn at their
actual indices.

## The block calculation

First enter horizontally or at the opening. Write the block as
successive sections
\[
                            S^a L S^b L
\]
up through every second L, followed by a suffix with at most one
L. Each full section will earn \(2a+2b+3\) contacts and end in H.

At the beginning of a section, take any leading S with first Y
advance two by rule 3, earning two and remaining horizontal.
Repeat until the remaining prefix is empty or its first advance
on the Y arm is long. This preliminary step is only for unchanged
orientation. Use \(a\) for the remaining prefix length.

* If \(a=0\), reach the first L by a single with both rays free.
  This is possible also on a switch or at the opening. Take the
  next Y by a slide. If \(b=0\) this finishes the section.
  Otherwise the slide used the first partner of the first S.
  Use a double from that position for its second partner and
  the next Y, continuing until reaching the final L. Each
  double has incoming Y advance two. This gives one single,
  one slide and \(b\) doubles, exactly \(b+2\) centers and
  \(2b+3\) contacts.
* If \(a>0\), reach the first partner of the first S by a
  single with both rays clear. Use the **next X** to slide to
  the second partner of that same S, leaving its Y ray clear.
  Consume the other \(a-1\) pairs of this prefix by ordinary
  doubles, retaining that ray. In the remaining \(L S^b L\)
  simply take consecutive partners two at a time. The first
  double uses the free ray. Every later one enters at distance
  two since the previous one ended at the first partner of
  an S. This uses \(2+(a-1)+(b+1)=a+b+2\) centers and yields
  \(3+2(a-1)+2(b+1)=2a+2b+3\) contacts.

In the final suffix take each S by rule 4, and the lone L, if
present, by a single. A V entry to this single within the block
involves no switch. This earns the floor of the block value.

If the block starts with a switch from V, a first S directly
restores H and pays two. Proceed with the remaining units.
A first L with incoming Y advance at least five restores both
rays, so the case \(a=0\) works unchanged. If this L is the
only L in the block, use the suffix rule. This leaves just
a switch from V into an L with Y advance three.

Only the suffix rule can have ended the preceding block in V,
at an S. Revisit that final S. Instead of taking both its partners,
take just the second one by a single, losing one contact and
ending in H. Indeed an S outputting V came from H or from V
without a change. The second partner has a longer incoming
advance and the single is available in either case. The switch
now proceeds normally. Every such loss is counted by \(c\),
and changing the final S does not alter any other boundary's
indices. This proves (3).

## Computation and adversarial tests

A cyclic interval recurrence maximizes total half-contact units,
four for S and three for L. On each cut skip either end or pair
opposite ends and continue inside. For the chosen matching, the
second table processes centers in order. In each block it records
the number of consumed Y positions and the last interface. One
center advances by one or two Y positions. In the latter case
it can bypass the first, as at the exceptional boundary above.
The table can also leave one Y unused at the end of a block,
in which case the next advance is measured from the actual last
site. This includes the entire proof schedule. Each move is one
of the verified paths and the final walk is reconstructed from
the maximizing trace. Time and space are \(O(n+h^2)\) for \(n\)
residues and \(h\) selected sites.

The forward table can fall short of the floor of the whole
matching value. A length-74 example has H indices
\[
 0,4,7,9,13,15,19,23,25,29,31,34,38,41,45,48,52,56,60,64,69,71,73 .
\]
For even X the maximum matching value is 16. The selected
matching has successive block types \(LS,\ SS L SS,\ LL\)
after grouping in the forward direction. Its forward table
gives 15 and its reverse table gives 16. This is a limitation
of one reading of a fixed matching. No upper bound on the
optimum follows from it.

[check_priced.py](check_priced.py) compares against an independent
recursive maximum on all 29,523 ternary words of lengths one
through nine. It checks per-shift deductions in 25,420 alignments.
The geometry test includes every type and switch sequence through
seven units with four-step long gaps and three-step switches,
random larger inputs, and the length-74 case in both directions.
That test verified 213,145 specified nonconsecutive contacts
on 13,124 drawings.

[check_readings.py](check_readings.py) tries 61,705 distinct
sequences of units and switches assembled from seven motifs,
their reversals and intervening words of up to four units.
In four cases the forward score was below the floor of the
whole matching value. The opposite reading recovered all four.
This is finite evidence only. See [STATUS.md](STATUS.md#reproduction).

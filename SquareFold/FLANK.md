# One long side suffices for each short center pair

**Update.** [S66](CLUSTERS.md) allows distance three on both
sides under a Y-cluster condition, with one odd incidence allowed.

On the ordinary square lattice take a linear HP word of any length.
Select H sites at their original indices, with no two consecutive.
Pad the word to an even circle by appending four P's if the length
is even or five if odd. Call one index parity X and the other Y.

**Condition.** Between consecutive selected Y's in circular order,
either all successive X gaps are at least four, or there are exactly
two X sites at distance two. In the second case **at least one**
of the two distances to the flanking Y's must be at least five.
The other can be three. The long side is chosen independently for
each pair. There is no restriction on Y spacings.

**Theorem.** With both selected counts positive, the quadratic
selection and matching algorithm gives a free-ended injective
unit-step walk of the entire word with the [S63](SHARPEN.md)
score guarantee. In particular, for smaller selected count \(z\ge3\)
the score is at least
\[
                       \lceil3(z+1)/4\rceil .
\]
Only nonconsecutive adjacent H pairs score. All skipped sites stay
in the walk at their original indices.

The [combined solver](solve.py) therefore achieves three eighths
of optimum when the **whole H list** satisfies this condition for
either parity assignment, with no lost contact at either endpoint.
Indeed each contact uses both parities, so the degree bound is at
most \(2z+2\) for the full list. The [small-count theorem](UNIVERSAL.md)
covers \(z<3\). The one-omission conclusions of [S62](SELECTION.md)
and S63 also hold with this relaxed condition. This improves
[S59](HOOK_PAIRS.md), which required both sides to be long. It
allows mixtures of single and paired Y partners in arbitrary order.

## Why extra room can come from either side

Form the [S59 units](HOOK_PAIRS.md#matching-and-the-source-of-the-extra-contact).
Each X has its own token. Pair Y sites greedily at distance two to
make S units and leave L singletons. Match opposite tokens in
nested order, with charges four per S and three per L, measured
in half contacts. A block keeps X on one arm of the inward
reading. As in S59, read the retained Y sites in each block
with a singleton first in each odd two-step cluster, then pairs.
Each retained S lies in one cluster and at most one retained L lies
in each, so the charge is unchanged.

An advance of two between X sites in a block still forces an
intervening Y on each neighboring within-block X advance. Indeed
the two sites are the whole X run between Y's. An intervening Y is
at odd distances at least three from the centers and can be used
as a hook. This fact holds when some centers are skipped.

At a switch **into** the first X of a short pair, an actual
advance of three from a nominal preceding Y implies that the
flank on this side is short. If there is a switch out immediately
after the second X, its Y advance from that X must consequently
be at least five. The two switches refer to the same pair
on the same arm. Thus the case that needs the longer exit is
recognized by the last two X advance labels **3, 2**. For all
other switches one can use the lower bound three on the Y advance.

If there are pending Y sites when switching, the endpoint of that
arm is farther back. Its advance to the next X only increases by an
even amount. Use the nominal distance from the last Y of the old
block for the preceding argument, even when that Y is passed over.
All moves allowed at an odd lower bound remain legal at larger
odd advances.

## A horizontal double with an extra contact

Use the [S59 interfaces and paths](HOOK_PAIRS.md#interfaces-and-drawing-rules).
Here is the additional move used in [hook_pairs.py](hook_pairs.py).
The previous horizontal contact is at \((0,0),(1,0)\), X on
the left. All higher rows and the left outer ray of row zero
are free. On the X arm let an intervening H split the advance
\(d\) into odd distances \(u,d-u\), both at least three. On
the opposite arm the two partners are at advances \(e,r\)
successively, both even and at least two. Require the right
outer ray free if \(e>2\).

Put \(a=(u-1)/2,\ b=(d-u-3)/2,\ t=(e-2)/2,\ q=r/2\).
Interpolate by unit steps along
\[
\begin{array}{ll}
X &(0,0),(-a,0),(-a,1),(0,1),(0,2),(-b,2),(-b,3),(1,3),\\
Y &(1,0),(1+t,0),(1+t,1),(1,1),(1,2),
       (1+q,2),(1+q,3),(2,3).
\end{array}
\]
Repeated consecutive vertices mean no step. The hook at \((0,1)\)
is reached after exactly \(u\) steps and touches the old X.
The remaining X path has length \(2b+3=d-u\). The two new
partners at \((1,2),(2,3)\) touch the new X at \((1,3)\).
The paths on rows zero to two stay in disjoint half-planes, and
on row three they end side by side without crossing. This gives
three different contacts. The Y ray is clear on row three
when \(r=2\), so the outgoing mask is \(2[r=2]\). The intervening
H lies strictly inside the advance and cannot be used in a
different move. None of these edges is covalent.

The second change permits up to **two** unused Y sites at the
end of a block. This can restore both free rays when a switch
is followed by a two-step X advance. From two clear rays take
the one-row square at the switch, scoring three with the first
Y of an S. A link with both advances two then uses the mate,
scores one more, and clears both rays. If two S units were
offered, their full charge has been met while the second pair
can be passed over. The next switch or final U includes those
residues. The optimizer keeps their positions until the actual
advance is computed.

## Finite induction

For any matching of charge \(h\) the claim in either reading is
\(\lfloor h/2\rfloor\) contacts in one block and
\(\lceil h/2\rceil\) with two or more blocks. Here are the
complete changes to the [S59 induction](HOOK_PAIRS.md#finite-induction-without-a-length-cutoff).

* Label the first X by 5 and switch advances by 3 or 5 according
  to the nominal distance. Inside a block use 2 for an exact
  two-step gap, 6 when a hook is promised, and 4 for other
  even advances of at least four. Permit 2 after 3, 5 or 6.
  After 2 the next within-block label must be 6.
* The Y labels of L, S and T are unchanged within blocks. At
  a switch use 5 on Y if the two preceding X labels are 3, 2
  and 3 otherwise. At the opening use the placeholder 3.
* A record contains the interface, pending X and Y suffixes
  \(I,J\), and a lower bound \(v\) on twice the score minus
  all charge so far. Start with the opening interface and
  empty suffixes at zero. Append one X and the one or two
  Y gaps, subtracting their charge. Try zero or more moves
  in order, adding twice their gain. Every move consumes
  one X and one to three Y sites, always using the last and
  skipping at most one before the first used Y. Use S59's
  ordinary rules plus the new horizontal double above. No
  other hook extensions are needed.
* Retain the greatest balance per interface and suffixes.
  Keep only \(|I|\le1,\ |J|\le2,\ v\ge-2-4|I|\), reducing \(v\)
  to at most \(2+(v\bmod2)\). These are lower bounds throughout.
  Before a switch require \(I\) empty and pass over all remaining
  Y sites. The final test requires an empty X suffix and balance
  at least \(-1\) in one block or zero after any switch.
* The state includes the surviving records, last X label, and
  two flags for a required long exit and for the presence of a
  switch. The labels 5 and 6 give the same future permissions
  when recording the last label. Pending labels retain their
  own move information. All data range over finite sets.

Both checkers start with the empty plan and visit the entire
reachable closure under these rules. The terminal test passes
after every transition. By induction this proves the two
roundings at all lengths.

| Implementation | States | Transitions | Requiring upper rounding |
|---|---:|---:|---:|
| [Python](check_flank.py), discarding dominated masks | 89,769 | 972,370 | 668,699 |
| [C++](audit_hook_pairs.cpp), all masks and separate labels | 146,893 | 1,609,967 | 1,099,296 |

The C++ replay generates assignments by recursive search from
a common suffix buffer. Python expands tables one center at a time.
In the actual drawing [priced.optimize](priced.py) retains the
last **used** Y at the boundary. Its pruning permits two remaining
sites after the final X. The verifier's nominal gaps can only
underestimate actual switch lengths, as explained above.
Closing and deleting the padding give the required linear walk.

## Rounding and selecting

The [S60 inside lemma](INSIDE.md#one-block-with-an-intervening-h)
and [S59 spare-unit induction](HOOK_PAIRS.md#finite-induction-without-a-length-cutoff)
are both single-block statements. Their hypotheses on neighboring
even advances and hooks are unchanged. In one block there are no
switches on which a flanking distance was required. The enlarged
optimizer still permits every earlier drawing. The new multiple-block
rounding thus gives the entire [S60 weighted test](INSIDE.md#a-stronger-weighted-drawing-test).
The numerical arguments of S61 through S63 apply without change.

In the [S62 selector](selection.py) use six tags. Y still denotes
a last Y and X a longer ordinary run. A or B denotes a single X
after a gap of at least five or exactly three, respectively.
An X following either A or B at gap two completes the run, giving
U after A or T after B. Neither can take another X. Only T needs
gap at least five before taking Y. Gaps of four or more between
X sites extend an ordinary run as before. Enumerating the initial
tag and capped distance and insisting on their return enforces
the circular condition even across the seam. The count guarantee
remains nondecreasing in the retained Y count at fixed X count.
Selection, matching and drawing take quadratic time and space.

The unpadded endpoint argument of [S62](SELECTION.md#proof-of-the-one-omission-theorem)
also works. Deleting an endpoint X cannot create a short pair.
If the first X of a pair at index two would now be three from
the final endpoint Y, the same deletion rule removes that X.
Removing a Y at index one when zero was already omitted only
increases the left flank of the next run. All other newly
relevant opposite-parity gaps over the seam are at least five.
Thus no new violation can be introduced. The endpoint contact
is distinct because the required seam gap is at least three.

## Checks

Run the S65 commands in [STATUS](STATUS.md). The local path
checker tests 22,529 moves. [audit_flank.py](audit_flank.py)
builds 1,300 plans, of which 1,281 violate the old two-sided
condition. It checks both readings, with 61,922 distinct claims
across 2,600 drawings, including 4,955 new horizontal doubles
and 3,267 exits with two Y sites pending. It also checks 200
optimal plans and 90 two-parity optimizations. The literal
selector audit checks 10,188 tables and 14,873 traces. These
are computational checks of the construction in addition to
the finite proof. External review and formal verification remain
pending.

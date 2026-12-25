# Paid ladders and the two remaining route problems

[route_families_suffice](CubicHP/TrackFamilies.lean) reduces the
199/500 theorem to drawing the join and delay moves and drawing
complete fixed tiles. Both obligations include polynomial-time
evaluation of each site on the input word. The reduction includes
the new drawings and the tests used to choose between them.

## Where can a positive charge survive?

Use the notation in [TRACK_FRAGMENTS](TRACK_FRAGMENTS.md). A
selected block starts at track index \(a\), finishes at \(z\),
and uses offsets \(r\) through \(r+z-a\) of one move, with the
usual closing marker if the last offset equals the edited length.

* [TrackMask](CubicHP/TrackMask.lean) checks the finite recipe and
  mask data in the kernel. The main bonus is attached at offset
  \(h=0\) or \(1\), and if \(h=1\) there are no deletions.
  The nine rules with an optional direct bonus all have \(h=0\),
  no dummy and last mask 393664. Their final original interval has
  a long outgoing crossing.
* [TrackBonus](CubicHP/TrackBonus.lean) uses strict order of the
  edited keys to identify the anchor's offset after editing. If a
  direct bonus is present, its start has the maximum possible
  original rank and no dummy can follow. Therefore it occupies
  the final slot.
* [TrackDemand](CubicHP/TrackDemand.lean) localizes the charge.
  If local gap \(i\) contributes, then
  \(0<a+i\) and \(a+i+3<n\). The main anchor would require
  \(r+i=h\). If \(r>0\) the block begins at the track boundary,
  so \(a=0\), \(i>0\) and \(r+i\ge2\), impossible. A direct
  charge requires \(i+1=z-a\) and the real closing marker.
  Summing these two possible contributions bounds the block's
  charge by the recipe's gross amount.

Test \(a+h>0\) using the actual traceback. If false, every
positive slot must be a final direct bonus. If true, a positive
block has \(r=0\) and \(a+h+3<n\). Indeed, either a main charge
certifies this or a direct charge forces \(h=0\), \(a>0\) and
a sufficiently early start. In the latter case the left boundary
condition forces \(r=0\).

## Paying the direct-only blocks

[TrackLastGap](CubicHP/TrackLastGap.lean) applies the ordinary
ladder separately on each edited interval. A final credit occurs
between real primary markers of consecutive original ranks. The
outgoing mask gives a duration \(D>2\) and an H at \(D-1\).
The initial marker is H and its site is adjacent to the ladder
site at \(D-1\), so this pays one nonconsecutive contact. The
ordinary block assembly adds the scores without counting a seam
twice. [TrackCore](CubicHP/TrackCore.lean) verifies the test and
the time to query the route. Each remaining block starts at
offset zero, including blocks that begin at the track boundary
with a later main anchor.

## Leading incoming crossing, tags 1 and 146

A ladder normally descends at the initial center, crosses to the
corner ray, ascends to the corner and steps to the final center.
[TrackReverse](CubicHP/TrackReverse.lean) reads the entire
sequence of ladders in reverse clock order, with the isometry
\((x,y,z)\mapsto (w-y,w-x,z)\) for block width \(w\).
Consequently each new gap goes first to its corner and then
extends the second step. This preserves simplicity, unit edges
and diagonal pins. Original sums in \([0,2w]\) become sums in
the same range. Touching \(2w\) early is legal at a free end.
At an internal end, the last gap has duration two. The reversed
clock then starts with a gap of two, so the ordinary drawing has
positive coordinate sum at every positive time. Reflection gives
strict upper clearance until the final site.

[TrackIncoming](CubicHP/TrackIncoming.lean) proves that the
first corner is at \((0,1,0)\) at time one. In both lead rules the
first gap has length greater than two, with H at time one and
at the next marker \((1,1,0)\). This pays the single required
contact. The isometry, reversed times, marker lookup and ordinary
route are all computable within the established polynomial bound.

[TrackLeadPattern](CubicHP/TrackLeadPattern.lean) proves the first
atom is in \(\{4,5,15\}\), and the final atom is short, for both
the arbitrary reset suffix and the fixed two-interval pattern.
[TrackEntry](CubicHP/TrackEntry.lean) interprets these incoming
codes in both physical directions. [TrackUnedited](CubicHP/TrackUnedited.lean)
transfers all pins to the physical clock, including the closing
pin of a full move. If the last interval is cut off, the track
ends there and the end is free. [TrackLead](CubicHP/TrackLead.lean)
combines these facts and dispatches by tag.

## What remains

[TrackCompact](CubicHP/TrackCompact.lean) checks all four catalogues.
Outside tags 1, 2, 3, 120 and 146, each pattern has fixed length
at most six original intervals. Its edited width \(m\), including
any dummy, satisfies \(2\le m\le h+3\le4\). A strict right clip
would give \(z=n-1\), hence \(z-a\ge h+3\) by eligibility of the
main anchor. This contradicts \(z-a<m\). The drawing for each
of these 70 tags can assume the full edited move and its closing
marker. Durations remain arbitrary. The other two tags, join and
delay, have unbounded reset suffixes and can be clipped on the
right. Their possible terminals include free ends.

## Checks

Run `python3 -B check_track_paid.py` from this directory.
[The replay](check_track_paid.py) enumerates minimal and stretched
offers from the 75 tags, including long reset strings. It varies
both ends of the fragment and all eligibility margins (zero or
positive at the left, zero through three at the right). It
checked 370,048 positive cases, including 7,200 direct-only cases
and 5,136 right-clipped lead cases. The check includes the two
unbounded families and 166,824 complete fixed cases in its tests
of the reduction.

[The Lean probe](CheckTrackPaid.lean) emits actual coordinates for
the three certified evaluators on distinct test clocks of width
at most eight. The independent checker compares all sites with
the original Python corner construction and checks adjacency,
injectivity, pins, slab bounds and the designated H contacts.
The 1,251 drawings comprised 69,537 positions. In 458 drawings
the end ray was used before the endpoint. The interpreter test's
width limit does not occur in the proofs.

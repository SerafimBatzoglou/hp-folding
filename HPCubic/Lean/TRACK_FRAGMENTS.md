# From one charged track block to the physical word

The reduction [fragments_suffice](CubicHP/TrackInstance.lean) still
requires a polynomial-time family of local drawings. It supplies the
following information to each drawing. Write \(n\) for the markers on
a track, numbered from zero **in the direction of pricing**, and
\([a,z]\) for a block of positive charge. Its width is \(z-a\).

## Recovering the row and the move

1. [TrackNeighbors](CubicHP/TrackNeighbors.lean) compares ranks after
   the cyclic cut. The inverse prefix ranks of consecutive markers of
   one parity admit no marker of that parity strictly between them in
   cyclic order. This follows by comparing the prefix counts just
   before and just after any proposed intermediate marker.
2. [TrackOrder](CubicHP/TrackOrder.lean) transports this statement to
   the original row using the calendar permutation and strict ordering
   of dates. For a reverse price table both the rank comparison and
   date comparison reverse. Hence time measured in the pricing
   direction increases through the original list. In particular, if
   a later item exists, the next track position has to be the least
   later item. [TrackSuccessor](CubicHP/TrackSuccessor.lean) proves
   this in both directions. The only exceptional step goes from the
   last item to the first.
3. [TrackBatch](CubicHP/TrackBatch.lean) inducts on the optimizer
   traceback. For a move starting at original rank \(q\), with width
   \(m\) and owner \(u\), its list \(G\) of edited markers occurs
   contiguously. Immediately after \(G\) comes a real marker of
   rank \(q+m\) and owner \(u+1\). This holds even at the last move,
   by the separate final marker. Its own bonus is zero.
4. [TrackJob](CubicHP/TrackJob.lean) uses the positive charge to find
   a paid anchor. Its owner is the common owner on \([a,z)\).
   Consequently this owner is a genuine traceback index, even if
   the block starts at an unpaid marker. All markers of this owner
   belong to the one list \(G\). A default idle pick has zero
   credit everywhere, so the selected action has a valid catalogue
   witness for exactly the original substring of \(m\) intervals.
5. [TrackFragment](CubicHP/TrackFragment.lean) locates marker \(a\)
   at offset \(r\) in \(G\). Induct on the next track step. Until
   the last offset there is a following marker of the same owner.
   At the last offset there is still the real closing marker, so
   a wrap is impossible. Its new owner makes a further step inside
   the block impossible. This proves
   \(r+z-a\le |G|\), and identifies every marker through \(z\).
   If \(r>0\), a predecessor in the track would have the same owner,
   contradicting the left boundary. Thus \(a=0\). Similarly if
   \(r+z-a<|G|\) then \(z=n-1\).

## Reading the unpadded word

Let \(P\) be the padded period, \(T_i\) the physical tick in the
pricing direction (including the two-step offset of a dummy) and
\(D(t)\) either \(t\) or \(P-t\) according to direction. The calendar
uses a common origin \(K\) and relative times \(c_i\in[0,P)\).
Thus \(K+c_i=D(T_i)+e_iP\), for \(e_i\in\{0,1\}\).

[TrackPhysical](CubicHP/TrackPhysical.lean) proves that within our
block the ticks are strictly increasing. The relative calendar times
are strictly increasing forward and strictly decreasing in reverse.
A change in lift would either violate that order or separate the
relative times by at least \(P\). Therefore at each local marker \(j\)
the block time is exactly \(T_{a+j}-T_a\).

At every integer time \(t\) from zero through \(T_z-T_a\), the
corresponding physical index \(D(T_a+t)\) lies between the two
original endpoint dates. Both dates are on the finite input, so
reducing modulo \(P\) gives that same index. In reverse, a tick
equal to \(P\) correctly gives word index zero. Finally the prefix
bill increases by exactly the eligible bonus at each marker. Thus
[TrackLetters](CubicHP/TrackLetters.lean) proves the local H predicate
and the exact charge
\[
  \sum_{a\le i<z} [0<i]\,[i+3<n]\,\mathrm{bonus}(i).
\]
The closing marker contributes no charge to this block, even when
it earns a bonus for the next block.

The fragment offset and catalogue witness are used in correctness
proofs. They are not additional inputs to the timed evaluator,
which must still compute its positions from the word, table pair,
track, block endpoints and requested time.

## A fully paid family

[TrackFixed](CubicHP/TrackFixed.lean) turns each fixed pattern
witness into a match of the mask list against the physical atoms.
Tag 120 has a single mask, 393664. On codes through 18 it accepts
precisely \(6,7,8,17,18\). [TrackDirectAtom](CubicHP/TrackDirectAtom.lean)
checks the crossing encoder on both orientations. In forward order
the last intervening retained H has physical time one before the
endpoint. In reverse order the first intervening H of the original
word becomes the corresponding last H. Neither empty intervals nor
the short code 1 occur, so the duration \(D\) is strictly greater
than two.

The move has one real marker and no dummy. Since the block has
positive width, it must use this marker and the real closing
marker. Its charge is exactly one. On the ordinary ladder the
sites at times 0 and \(D-1\) are neighbors. Both carry H, and
\(D-1>1\) excludes a backbone edge. This proves the full slab,
pin and score claim for [tag 120](CubicHP/TrackPlainPaid.lean).

[TrackDispatch](CubicHP/TrackDispatch.lean) reads the owner at the
block start, reads its actual traceback tag, and obtains the
duration by two clock queries. These operations, the ladder and
branch selection have polynomial machine cost. The generic
case lemma permits a separate time proof for each route family.
The new conditional result `other_routes_suffice` excludes tag 120
from the outstanding obligation.

## Independent replay

Run `python3 -B check_track_fragments.py` from this directory after
the build. [CheckFragmentOpt](CheckFragmentOpt.lean) caches the
winning prefix at each maximization and passes the remaining suffix
table through the traceback. Its theorem `Replay.solve_eq` proves
equality with `Opt.plan` for every table and interval word.
[The Python replay](check_track_fragments.py) independently checks
the traceback from the offers and prices, using the Lean mask
data. It compares all widths, tags and prices. Fee ties go to the
last catalogue entry, with regular entries after special ones.
Equal total scores go to the longest first move.

Reconstruct both edited rows in physical time from the recipe
fields and sort by date. For all 64 pairs and every possible
cut, check successor order, fragment boundaries, charges and the
index of every letter from the first through last marker of each
charged block. Ten test words are shared with the grid check. Four
additional words separate the two parity runs to expose long
windows. This forces clipping and positive blocks containing dummies.
The tests exercise the circular construction directly, bypassing
the large-word cutoff. They do not assume a local drawer exists.

The 196 distinct optimizer requests on 14 words gave 896 pairs,
34,288 cuts and 124,928 selected tracks. In 16,816 positive blocks
there were 512 left clips, 416 right clips, 1,136 blocks with
dummies and 264 reverse blocks ending at word index zero.
The replay checked 188,136 input positions including endpoints.

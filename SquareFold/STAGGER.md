# Three eighths with independent choices of the end of each run

**Theorem.** Suppose no HH occurs. Give the circular H list its
index-parity colors. For each HPH in the linear word assume that
at least one of the H symbols just before or after that pair in
the circular list has the opposite color to the pair. Then the
polynomial algorithm [stagger.py](stagger.py) achieves at least
\(3\,\mathrm{OPT}/8\) on the four-neighbor square lattice with
both ends free.

Thus each short gap may be first or last in its monochromatic run.
The choice is independent for each gap. This extends [the directional
theorem](DETOUR.md) and includes all no-HH words in which every
monochromatic run in the circular H list has at most three H's.
The length of a run containing no short gaps is unrestricted.
As before the single-color case trivially has optimum zero.

## Transition lists

Use the paired subsequences in the [spacing theorem](SPARSE.md)
with the same two or three extra P's across the seam. Within a
constant-orientation run of \(q\) pairs there are \(q-1\)
transitions. Each has two even spacings. Call a spacing S if it
has length two, R if it contains an H of parity opposite to the
two ends, and L otherwise. R has an interior H at odd distances
of at least three from both ends. L has length at least four.
These names describe gaps, separately from the names of the moves.

In either reading every S **internal to the transition list** has
an R immediately before or after it on the same arm. Indeed S
comes from an original HPH. On the side specified by the hypothesis
the next H beyond the pair has the opposite parity, so must lie
strictly before the next selected H of the same parity. This
property persists in any contiguous sublist.

## Two switches for staggered gaps

Write three successive rungs as \(A_iB_i,\ 0\le i\le2\).
Suppose \(A_0A_1\) and \(B_1B_2\) are R and at least one of
\(B_0B_1,A_1A_2\) is S. The reflected case is identical.
Choose intervening H's \(A_*,B_*\) in the two R gaps of the
opposite color to that arm's selected color.

Replace the middle rung with \(A_*B_*\). In the new order both
transitions are odd switches with both lengths at least three.
Use the ordinary [height-three switches](SPARSE.md#geometry-of-a-list-of-pairs)
with the following modifications. Each only affects one arm.

* If \(B_0B_1\) is S, draw the first right arm from \((1,0)\)
  to \(B_1=(1,2)\), then through \((1+t,2),(1+t,3)\)
  to \(B_*=(1,3)\), where the distance along the word from \(B_1\)
  to \(B_*\) is \(2t+1\). This earns the same-arm contact \(B_1B_*\).
* If \(A_1A_2\) is S, draw the second left arm from \(A_*=(0,3)\)
  through \((-t,3),(-t,4)\) to \(A_1=(0,4)\), and then to
  \(A_2=(0,6)\), where \(2t+1\) is now the distance from \(A_*\)
  to \(A_1\). This earns \(A_*A_1\).

In each case \(t\ge1\). The first switch can use the right exterior
ray on the common row and the second the left exterior ray. Neither
uses the other's ray. The two outside boundary rows remain clear
except at the rungs. Thus this two-transition piece joins without
conditions at either end. The two new rungs and one or two extra
contacts give at least three. The old middle sites remain in the
walk, although their original rung is no longer required.

Remove disjoint such pieces greedily in left-to-right order,
allowing reflections. Every remaining contiguous piece contains no
such pattern. In particular if one transition in its interior
has R on one arm and S on the other, the S has an adjacent R on
its arm, which would give precisely the pattern just treated.
Thus an R opposite S can occur only at a boundary of a remaining
piece.

## Drawing a remaining piece

Start with both outward rays clear. Apply the following priorities.

1. If both gaps have length at least four and there is an R on
   a free side, use [the same-arm detour](DETOUR.md#a-new-same-arm-contact)
   on that side. This earns two and clears both rays.
2. Otherwise use [a Z step](STRIP.md#geometric-transitions) if
   possible. When both rays are clear and exactly one side is
   short, slide toward the short side. This leaves its new ray
   clear. Each Z earns two.
3. Otherwise use a link, earning one. A height-four link always
   clears both rays. A height-two link clears at least the rays
   on the short sides.

The first transition earns two. We claim that no two consecutive
transitions earn only one. Suppose \(j,j+1\) are the first such
pair. Transition \(j\) must be short on just one side, say the
left, since clearing both rays would enable a Z or better.
The new left ray is clear. If the next left gap were R, the next
transition could use the detour if both gaps were long, and a Z
toward the left if the right gap were short.

So the preceding left gap at \(j-1\) must be R, since \(j\) is
internal. Transition \(j-1\) earned two. If the right gap there
were long, a Z would have needed both rays clear, so whenever
a two-contact choice was available the rule would use a detour
and clear both rays. That would allow two at \(j\). Hence the
right gap at \(j-1\) was S. This R opposite S can occur only on
the boundary, necessarily the first transition here. In this case
the rule slides right and leaves the right ray clear. At \(j\)
the left gap is short, so a rightward Z is feasible using that ray.
This is again a contradiction.

## Combining and selecting

Consequently a remaining piece of \(t\) transitions earns at least
\(t+\lceil t/2\rceil\). A removed two-transition piece earns at
least three, satisfying the same formula. The outer rows of the
removed pieces separate any uses of outward rays. Summing the
bounds and adding one for the initial rung gives
\[
  1+(q-1)+\lceil(q-1)/2\rceil = \lfloor3q/2\rfloor .
\]
All the credited contacts are distinct and noncovalent. Changes of
orientation in the original list still use ordinary height-three
switches and the two ends use the original U connections. The
selection, small counts and exact rounding follow from [SPARSE.md](SPARSE.md)
without modification. The extra scan and drawing use linear time
after the ordered list has been selected.

## Checks

Run `python3 check_stagger.py` to generate both arm lists from
the three gap types, requiring only the local neighbor condition
on each arm. For each pair of lists the script makes an actual
linear word and checks the reconstructed path and score. It tests
all such pairs through six transitions, longer independent random
spacings, and the full algorithm including the circular selection.

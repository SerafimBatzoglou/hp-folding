# Three eighths with short gaps at the ends of parity runs

**Theorem.** Suppose no HH occurs. List the H's in a circle in
sequence order, keeping their original index parities. A short gap
is an actual HPH in the linear word. Choose one parity to be read
clockwise and the other counterclockwise. Require that each short
gap is the **last gap of its parity run in its own reading**. In
other words, after traversing both H's in the specified direction,
the next H in that direction must have the other parity.

If either choice of directions works, [detour.py](detour.py)
constructs a deterministic polynomial-time fold with at least
\(3\,\mathrm{OPT}/8\) contacts on the ordinary square lattice.
The word can have arbitrary length, the ends are free and no
additive loss occurs. Both parities may have arbitrarily many HPH
patterns. With no short gaps the hypothesis is vacuous.
With only one parity of H the optimum is zero regardless of the test.

For instance, any number of copies of HPHPPHPHPP satisfies the test.
Longer runs are possible too. In clockwise order, a run with H
spacings 4,6,2 can alternate with one of the other parity with H
spacings 2,4,8, using odd gaps of length at least three between runs.

## A new same-arm contact

Use the [circular selection](SPARSE.md#geometry-of-a-list-of-pairs),
adding two P's for even word length and three for odd length. All
odd H-to-H spacings are at least three. The only possible spacing
of two is a short gap as defined above. We still take any ordered
subsequences as the two arms, retaining every residue in the walk.

Start with a horizontal rung at \((0,0),(1,0)\), with all higher
levels unused. Suppose the next pair uses even spacings \(d,e\ge4\).
Assume the left outward ray is clear and an H lies \(u\) steps along
that arm, where \(u\) is odd and \(3\le u\le d-3\). Put
\(a=(u-1)/2,\ b=(d-u-3)/2\). Draw the left arm through
\[
 (0,0),(-a,0),(-a,1),(0,1),(0,2),(-b,2),(-b,3),(0,3),(0,4)
\]
by unit steps. Use the usual right half of a
[height-four link](SPARSE.md#geometry-of-a-list-of-pairs).
The first excursion ends exactly at step \(u\). Thus the skipped H
at \((0,1)\) touches the old left H and this is a scoring contact.
The remaining length is \(3+2b=d-u\). The two excursions occupy
separate pairs of levels, the two arms stay on opposite sides of
\(x=1/2\), and only the rung is occupied on level four. This move
needs no right ray and leaves both rays clear. Reflect to exchange
arms. In either direction it earns **two**, including the new rung.

## Constant-color runs of pairs

Given any nested list of opposite-color pairs, divide into maximal
runs with constant left color. Within one run choose the order in
which the left arm travels in the prescribed direction of its color.
The right arm then travels in the prescribed direction of the other
color. This choice may reverse the whole run of pairs.

In this order, whenever one arm makes a two-step transition followed
by another transition in the run, the next spacing on that arm is
at least six and contains an intervening opposite-color H. Indeed
the very next H in this reading has the opposite color by hypothesis.
Both lengths to and from it are odd and at least three, even if the
next selected H lies much further on.

Start with both outward rays clear. Use the following rule on
successive even spacings, with [the strip moves](STRIP.md#geometric-transitions).

1. Use a Z whenever possible, in either direction. To slide right
   requires the right ray and either the left ray or a left spacing
   of two. The reflected test slides left. Earn two.
2. If Z is unavailable and the last move was a height-two D leaving
   just one clear ray, use the new detour on that side when both
   current spacings are at least four. Earn two.
3. Otherwise take the ordinary link L or D. Earn one.

The first transition, if any, earns two. **No two consecutive
transitions earn only one.** An L clears both rays, as does D with
two short spacings. A D with one short spacing clears at least
the ray on that side. If it clears only this ray, the next spacing
there is long and provides exactly the interior H required above.
If the other spacing is short we can use Z toward the clear side.
If it is long the detour works.

Thus for \(q\) pairs, counting the first rung and the \(q-1\)
transitions, we earn at least
\[
  q+\lceil(q-1)/2\rceil=\lfloor3q/2\rfloor .
\]
All counted contacts are distinct. Each detour uses sites from its
own gap, each Z counts an edge across its two rungs, and the rung
edges occur once each. There are no covalent HH edges.

## Joining the runs

A run drawn in reverse order is reflected vertically and traversed
backward on each arm. More explicitly, for a transition ending at
\((x,y),(x+1,y)\), reverse each coordinate list including its start
and map \((a,b)\) to \((a-x,y-b)\). These are the restrictions of
the same reflection of the entire run up to translations of the
local origins. Injectivity and contacts within the run are preserved.
The resulting drawing is between the heights of its end rungs.
It may use outward rays at either end.

At each color change in the original list insert a height-three
odd switch. It touches its two boundary levels only at the rungs.
The initial and terminal U connections have the same property.
Consequently the runs assemble without collisions even when the
directions change. This proves exactly the constant-color run
payment used in [the spacing theorem](SPARSE.md). That theorem's
selection and rounding arguments apply unchanged, including the
separate treatment of small minority counts. They use only the
cyclic colors and this payment. The spacing test concerns the
original H list, so dropping a majority site for the pairing
cannot remove the intervening H used by a detour.

The algorithm tries the two directions, chooses the best guaranteed
list from [plans](sparse.py), draws it, removes the added P's, and
compares against the [small constructions](star.py). The extra work
after selecting the list is linear in the word length, since the
searched gaps are disjoint. The cubic time bound of the spacing
algorithm suffices.

## Reproduction

Run `python3 check_detour.py` in SquareFold. The test exercises
3,168 local detours, then all lists produced by the selection
algorithm in each permitted direction for 3,386 words. These
include all passing gap lists on one through nine H's with
spacings in \(\{2,3,4\}\), and 500 longer random examples with
variable P tails. There are 63,233 full schedules. Every walk is
checked for unit steps, injectivity and the claimed score. The
argument above does not depend on the test.

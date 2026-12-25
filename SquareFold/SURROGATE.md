# A temporary partner pays for one more contact

**Theorem.** Consider the ordinary four-neighbor square HP model on
a finite linear word. Call the H sites of either parity X and the
others Y. Assume the following two conditions on original indices.

* Successive X sites have gaps two or at least six. Split the X
  list at gaps of at least eight. Within each resulting component
  at most one gap can be two.
* Every X–Y distance is at least five, increased to seven for an
  X in a component containing a gap of two.

Then [the algorithm](solve.py) produces a simple unit-step walk
with at least \(3\,\mathrm{OPT}/8\) nonconsecutive H–H contacts.
Both ends are free. There is no condition on Y gaps, counts, or
the order of X's and Y's. This settles the last exception in
[S55](CARRY.md).

We prove a stronger statement about any **selection** of H sites
meeting the two conditions. Arbitrary unselected residues may
occur, including H's adjacent to selected ones. Retain all original
indices and write \(x,y\) for the selected X and Y counts. Let
\(f(A,B)\) be the symmetric integer bound of [S52](STRICT.md).
For \(A\ge B\ge2\) it is the next integer strictly above
\(B-B(B-1)/(2(A-1))\). For smaller \(B\) use \(B\).

**Selection theorem.** Put \(a=2x\). We attain \(f(a,y)\) and
also any integer \(K\ge3\) satisfying \(y>0\) and
\[
 \begin{cases}
 f(a,y+1)\ge K, & K\text{ odd},\\
 f(a-\lfloor a/K\rfloor,y+1)\ge K, & K\text{ even}.
 \end{cases}                                                     \tag{1}
\]
The second line uses fewer X tokens for the matching estimate
only. All \(x\) actual centers remain available in the drawing.

## A geometric gain in one block

We use the inward order of a nested matching, with X's on one
arm and Y's on the other in each maximal constant-orientation
block. Different blocks use disjoint arm intervals. Within each
block list the available distinct X sites on its center arm and
the prescribed Y's on the opposite arm, in inward order. Write
\(b\) for the number of these Y's. Normally we need
\(\lceil b/2\rceil\) centers. Assign a double (two Y's) to each
center and a single to the last center if \(b\) is odd. The
[S55 drawing](CARRY.md#carrying-a-partner) earns at least one
edge per assigned Y.

We can score **one more contact** in any one of these situations.

1. An odd block is followed by a switch. Use its final single.
   An odd last block in a list of at least two blocks can be
   handled by reversing the entire order, interchanging the arms.
2. An even block has at least \(b/2+1\) centers. Assign doubles
   followed by **two** singles, using the first of these singles.
3. A single odd block with \(b\ge3\) has at least \((b+3)/2\)
   centers. Assign doubles followed by **three** singles, using
   the first of these singles.

Take the first required centers in order. Call the indicated single
the designated one. In particular it is at the start of its block
or preceded there by a double. These assertions concern actual
edge counts. They do not require an extra pair in the token matching.

### Getting to the designated single

Pad by eight or nine P's to make an even circle, with at least
nine steps over the seam. Use the [S55 positions](CARRY.md#carrying-a-partner).
H is a horizontal final edge with all higher rows empty. C means
H with both outer rays also empty on its row. In V the old X is
at \((0,0)\), the last Y at \((0,1)\), with the right rays on
these rows and all higher rows empty. W has the same endpoints,
but allows obstructions on row two in columns at most zero.
In V and W we have reflected if needed to put X on the right arm.
Write \(d,e\) for the advances to the next X and its first
actually used new Y, and \(r\) for the gap to another Y when used.

Apply S55 up to and including the designated single. It either
earns **two** and leaves W or earns one and can leave C.

* At the opening or on a switch, a single leaves C by the
  lower U or the height-three or higher switch.
* At a two-step advance from V, share the last Y. At a six-step
  advance from W, use the pending Y and the assigned one. These
  are exactly the two-contact cases and leave W without a pending Y.
* From V with \(d\ge6\), take the ordinary rise of height three
  at \(e=2\), and of height five at \(e\ge4\) even for a single.
  The upper arm in the latter case uses its loop on rows two
  and three. The last row is clear outside the two endpoints.
* From W at \(d\ge8\), passing the pending Y makes \(e\ge4\).
  The height-four rise for \(e=4\) or height-six rise otherwise
  again leaves C.

If we already earned two, use the ordinary W switch in situation 1.
In situations 2 and 3 there is another single without a switch.
Here \(d\ge6\) since the component already used its two-step gap.
There is no pending Y and \(e\) may be two. Take exactly the
[S55 W paths](CARRY.md#coordinates-for-the-drawing) up to the
first Y, with height two for \(e=2\), four for \(e=4\) or \(d=6\)
when \(e>2\), and six otherwise. This leaves H since the height
is at least two and neither path goes higher. If a third single
remains take an ordinary even link from H, again ending in H.
A subsequent switch or cap uses S55.

### Spending the clear rays

Now suppose the designated single left C. With no switch next,
normalize X on the left and Y on the right at \((0,0),(1,0)\).
Take the [slide](STRIP.md#geometric-transitions) to the next
single. With \(u=d/2-1,\ v=e/2-1\), go through
\[
 \begin{array}{ll}
 X & (-u,0),(-u,1),(1,1),\\
 Y & (2+v,0),(2+v,1),(2,1).
 \end{array}
\]
The new X touches both the old and new Y. The paths are disjoint,
have lengths \(d,e\), and end in H. A third single if present uses
an ordinary link as above.

On a switch put the **new** X arm on the left. Its starting site
is the old Y. Both advances are odd and at least five. With
\(u=(d-1)/2,\ v=(e-1)/2\), go through
\[
 \begin{array}{ll}
 X & (-u,0),(-u,1),(0,1),\\
 Y & (1+v,0),(1+v,1),(1,1).
 \end{array}
\]
These paths are disjoint and end in H. The four H corners of
the unit square give four edges, so the new group earns three
in addition to the preceding single. If the new group is a
double we have still gained one. Leave its second Y pending.
If the block ends here, a switch or cap passes over that site.

Otherwise there is a pending Y, since a nominal single would have
ended the new block. Normalize the new X on the left at \((0,0)\)
and its first Y on the right at \((1,0)\), in H.

* At \(d\ge6\) pass over the pending Y. Now \(e\ge4\). Use the
  two height-four rises of the [ordinary even link](CHAIN.md#rung-paths)
  to reach C. On a double, finish by the usual loop to V.
* At \(d=2\) use the pending Y and the next group's first Y,
  leaving its second Y pending if present. Take X straight to
  \((0,2)\). The Y arm goes via
  \((1,1),(1+v,1),(1+v,2),(1,2)\), \(v=e/2-1\).
  The first contact is at \((1,2)\). For \(r=2\) continue through
  \((1,3),(0,3)\). For \(r=4+2z\) instead continue through
  \((1,3),(1+z,3),(1+z,4),(0,4),(0,3)\).
  Both give the second contact at \((0,3)\). The upper loop
  uses fresh rows, and the left rays on rows two through four
  remain empty. This is W after reflection.

We have restored the S55 promises, including that any W here
came from a two-step advance and has a pending site whenever
there is another group in this block. This completes all three
geometric arguments. As in S55 interpolate every path by unit
steps, ignore repetitions of a waypoint, cap on the guaranteed
empty side, then delete the padding. Each claimed edge connects
selected opposite sites, which cannot be consecutive in the word.
Shared Y's score with different X's. The squares and slides add
only edges involving new sites.

## Why a temporary partner works

Choose any selected Y as the first site of the circular display,
and put an extra copy of that site immediately before it. These
two tokens are consecutive. Give each X two copies, apart from
the reductions described below. We seek exactly \(K\) nested
opposite pairs, truncating a larger matching if necessary.

If at most one copy of the doubled Y participates, we already
have \(K\) pairs with distinct physical Y's. Draw by S55.
If both participate, they must occur in the **same block**.
Indeed consecutive used tokens separated by an arm boundary
would be matched to one another, impossible for equal colors.
On one arm they must be consecutive partners without an
intervening X. The same reasoning keeps both tokens of any
double-used X on one arm within one block.

Delete one occurrence of the doubled Y. Retain the lists of
**all distinct centers used before deletion**. This leaves
\(K-1\) real partners in the same blocks, none empty. If the
affected block now has even size \(b\), it still has at least
\(\lceil(b+1)/2\rceil=b/2+1\) centers. Situation 2 supplies the
lost contact. If its size is odd and there is another block,
situation 1 applies. Thus the only issue is a single block with
\(K-1\) odd, requiring \(K\) even. For odd \(K\) we use both
tokens of every center and (1) already proves the result.

## Removing the single-block obstruction

Let \(K=2t\ge4\). Cut just after the chosen Y in the original
list, omitting that Y from the resulting line of sites. Consider
all intervals of this line with at least \(t\) X's and at most
\(y-K+1\) Y's. The complement on the original circle contains at
least \(K-1\) Y's.

If any such interval has \(t+1\) or more X's, use them against
\(K-1\) Y's of the complement, in opposite order. Situation 3
with \(b=2t-1\) scores \(K\) on the real word immediately.

Otherwise every such interval contains exactly \(t\) X's.
It suffices to consider the intervals trimmed to their first and
last X. Process these by increasing right endpoint. Whenever an
interval contains no previously chosen site, choose its last X.
The intervals occasioning choices are pairwise disjoint since
each new one begins after the last chosen right endpoint. Thus
we chose at most \(\lfloor x/t\rfloor=\lfloor a/K\rfloor\)
centers, meeting every interval under consideration.

Use just **one** token at each chosen center, keeping two at
every other center. The even line of (1) and monotonicity of
\(f\) still supply \(K\) pairs on the list with the doubled Y.
Suppose there were just one block using both Y copies. Its
center arm, trimmed to the first and last used centers, would
lie entirely on the line, avoiding the chosen Y, and would have
at least \(K-1\) real partners in its complement. It would need
at least \(t\) centers, hence be one of the intervals above.
But that interval has exactly \(t\) centers with at least one
of them reduced to a single token. Its capacity is less than
\(K\), a contradiction. This proves (1).

## Closing the free-end case

By [S55](CARRY.md#endpoints-and-rounding), it suffices to treat
\(x=m+1,\ y=m=4j+2\), with \(m\ge22\). The goal even at degree
bound \(2m+2\) is \(K=3j+3\). Now
\[
  2x=2m+2,\qquad \lfloor 2x/K\rfloor=2.
\]
Both lines of (1) follow from
\[
  m+1-\frac{m(m+1)}{4m-2}
  =\frac{3m}{4}+\frac12+\frac{m-2}{8m-4}
  > 3j+2 .
\]
Thus even if every H direction is saturated in an optimum fold,
we earn the needed contact. No saturation decision is required.

## Algorithm and audit

[The implementation](surrogate.py) checks only \(K=f(a,y+1)\)
as a possible improvement over \(f(a,y)\). Their difference is
at most one by the formula for \(f\), including its symmetric
and small-count cases. For fixed \(x\) the maximum guarantee
is nondecreasing in \(y\) by (1). Thus the [S55 selection
program](carry.py) can again retain only the largest \(y\) for
each state and \(x\). Its original run is retained as well.
A full eligible list is chosen by the new count rule since
\(a-\lfloor a/K\rfloor\) is nondecreasing in \(a\) and ties
prefer larger selections. The early three-arm return in the
solver is independently exact when used.

The interval tests use windows of \(t+1\) or \(t\) consecutive
centers. Counts follow by subtracting their index span in the
selected list and their number. This is linear after selection.
The [token matcher](capacity.py) takes quadratic time and space,
and the new routes in [carry.py](carry.py) take linear time.

Run the following from SquareFold.

~~~sh
python3 check_surrogate.py
python3 audit_surrogate.py
python3 check_carry.py
python3 audit_carry.py
python3 check_small.py 15
~~~

The first audit checks all 1,152,702 relevant subinterval comparisons
across the small displays tested, compares against an independent
token optimum, and verifies 2,456 drawings. In 1,292 of them the
guarantee exceeds the ordinary two-token matching maximum. It
also checks 408 endpoint drawings at the formerly exceptional
counts, 65,536 subset optima, 90,601 count comparisons and 25,000
rounding comparisons. The second audit forces 9,283 local moves
and 8,640 prescribed drawings with 150,020 distinct claims within
their drawings, including 566 squares followed by a short advance.
The S55 checks passed again. All 65,520 words of lengths 4 through
15 passed the exact comparisons with minimum observed ratio 1/2
on positive optima. These are computational checks of the
human proof, pending external review and formal verification.

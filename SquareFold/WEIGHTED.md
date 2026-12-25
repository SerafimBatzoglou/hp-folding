# A weighted matching theorem for arbitrary even advances

The obstacle in [BOUNDARY.md](BOUNDARY.md) rules out a fixed payment
of three contacts per two matched pairs on two monochromatic arms.
One can instead let the arms advance at different rates. A gap of
length two counts for **two units**, and any longer even gap for
**three units**. The locations of short and long gaps are arbitrary
on both arms.

## Arm lemma

Begin at a horizontal rung of two H's at \((0,0),(1,0)\) with all
rows above empty. Each arm has a list of subsequent H positions
of the color of its starting H, in the reading direction away from
this rung. All advances are positive even numbers and include any
skipped letters. The two lists lie in disjoint arcs and will be
used as prefixes. With \(W\) the smaller of the two total gap
weights, the construction earns at least
\[
   \begin{cases}
        \lceil W/2\rceil & \text{if both outward rays are clear},\\
        \lfloor W/2\rfloor & \text{without any ray promise}.
   \end{cases}                                                   \tag{1}
\]
These are **additional** contacts, excluding the starting rung.
The final rays may be occupied. As usual the claimed edges require
noncovalent rungs, which holds in the matching application below.
One arm may stop before exhausting its list.

For example a pair of all-long lists with \(k\) gaps apiece earns
at least \(\lceil3k/2\rceil\) beyond the initial rung. With one
all-long and one all-short the lesser weight limits the score.
For three short gaps opposed by two long ones, the payment is
three. The estimate applies without dividing a word into such
uniform pieces.

### Geometry

Use two bits for the clear left and right rays. Let \(d,e\) be
the next left and right advances. The following moves all use a
new horizontal rung. They are described by coordinates in
[STRIP.md](STRIP.md#geometric-transitions) and
[CAPACITY.md](CAPACITY.md#drawing-a-list).

* **Link.** Consume one gap per arm and score one. Two long
  gaps reset both bits. Otherwise retain every clear bit and
  set each bit on a short side.
* **Slide.** Consume one gap per arm and score two. A right slide
  requires the right bit and additionally the left bit if \(d>2\).
  Only the right bit can remain clear, exactly when \(e=2\).
  Allow its reflection.
* **Double.** Consume one gap on the left and two on the right.
  Require \(d\ge4\), a second right gap \(v\), and either \(e=2\)
  or the right bit. The height-three double earns two. Only the
  right bit can remain clear, exactly when \(v=2\). Allow its
  reflection.

No bound on the larger even lengths is used. Each earned edge is
a new edge having a newly reached vertex. For fixed lists, optimize
these moves by the two prefix indices and the two bits, starting with
the actual supplied bits. Stop at any point. This takes quadratic
time and space in the number of listed gaps, plus the time to draw
the chosen path. See [weighted.optimize](weighted.py).

### Finite proof of the arm lemma

We prove both parts by strong induction on the total number of gaps.
Measure gain in **twice** the number of additional contacts. The
inductive targets are \(W\) from clear and \(W-1\) otherwise. For
an empty side both claims hold. From clear, start with a slide,
earning four in the doubled units and consuming weight at most
three on either side. The remaining minimum is at least \(W-3\).
The weaker induction hypothesis on the suffix suffices.

For the other part start with no ray promise. We explain the entire
finite test [check_arm_weights.py](check_arm_weights.py). The two
sides are streams of symbols 2 and 3. Read the next symbol of the
side whose **total read weight** is smaller, choosing left at a tie.
Let \(X,Y\) be these two totals, \(d=X-Y,\ b=\min(X,Y)\). We need
only \(d\), the last two read symbols on each side, and the following
records. A record \((i,j,f,v)\) witnesses a drawing consuming
everything read except the last \(i,j\) gaps, ending with clear
bits \(f\), and earning doubled gain at least \(b+v\).
Initially both suffixes are empty and there is one record
\((0,0,0,0)\).

After appending a symbol \(w\), increase the corresponding pending
length and decrease each \(v\) by \(\min(|d|,w)\), the increase in
\(b\). Update \(d\). Try all legal moves on the pending lists and
add their doubled rewards. For equal pending lengths and bits take
the maximum. Processing lengths in decreasing order handles every
continuation since each move consumes at least one gap on both
sides. At most three symbols on one side and two on the other are
needed during this operation.

Let \(P,Q\) be the weights actually consumed by a record **just
produced by a move**. We can close this branch by induction if
\[
              b+v\ \ge\ \max(P,Q)-[f=3].                         \tag{2}
\]
In fact both consumed prefixes are nonempty, and the minimum total
weight on the original remaining lists is at least
\(W-\max(P,Q)\). With both bits set the suffix earns at least this
in doubled units, otherwise at least this minus one. This proves
the required \(W-1\). Pending but unconsumed symbols are part of
the remaining lists. To test (2), the verifier computes
\[
   \max(P,Q)-b=
   \max\{\max(d,0)-\text{pending left weight},
          \max(-d,0)-\text{pending right weight}\}.
\]

If no such move is found, check that the largest record value is
at least \(-1\). If the side requested next has no further symbol,
its total is \(b=W\) and this drawing suffices. If the input
continues, keep only records with \(i,j\le2\) and \(v\ge-10\).
Discarding witnesses can only weaken a lower bound. Retain just
the last two symbols of each read list. All future updates now
depend only on the stored state. The empty initial state has the
same stopping property.

Starting at the initial state, close under both possible read
symbols. There are 178 states, 146 transitions ending by (2) and
210 continuing transitions. Every stopping test passed. This
proves the inductive step for arbitrary lengths. Repeated states
are safe because each update represents actual prefix drawings
and either reads a new symbol or finishes by strong induction.
The maximum discovery depth 28 is a property of the search, not
a cutoff on the length of the lists.

## From weights to a polynomial algorithm on full HP words

Color H's by index parity. Append the usual two or three P's to
make an even circle. Give each H **three consecutive tokens**,
except when another H occurs exactly two indices before it,
in which case give it **two**. Equivalently the token count is
the weight of the preceding same-color gap, with the whole circle
used for a color occurring only once. The padding prevents a new
short gap across the seam.

A nested matching uses distinct tokens in the circular order
\[
                  i_1,\ldots,i_k,j_k,\ldots,j_1
\]
after erasing unused tokens, pairing \(i_t,j_t\) of opposite colors.
Require that the **distinct physical H sites** used contain no
two consecutive indices of the original linear word. Partition
the pairs into maximal groups of constant left color. For a
matching with group sizes \(t_1,\ldots,t_b\) define
\[
                          F=\sum_{\nu=1}^b\lfloor t_\nu/2\rfloor .
\]

**Theorem.** On any finite linear HP word, [weighted.py](weighted.py)
constructs a fold of score at least the maximum \(F\) over such
matchings. The algorithm is included in [solve.best](solve.py).
In particular this proves the exact goal for any word where the
maximum meets \(\lceil3U/8\rceil\) for a valid upper bound \(U\)
on the optimum. The weighted matching theorem alone does not prove
this comparison on all inputs.

### Drawing the matching

All used copies of a site lie in one group on one arm. Otherwise
the copies straddle a boundary of the two readings and the first
or last matched pair uses two copies of the same site, impossible
by color. Within a group, remove repeated occurrences of each
physical site on each arm. The resulting lists may have unequal
lengths. If the group had \(t\) token pairs, the total number of
tokens available at the distinct sites on **each** arm is at least
\(t\). Read a list in clockwise order, reversing its drawing order
if necessary. The weight of a gap between two listed sites of one
color is at least the token count at the later site, since
skipping other sites never shortens the gap. Dropping the first
site's token count costs at most three. Reversing the list leaves
the total gap weight unchanged. Thus both totals are at least
\(t-3\).

Put the first two sites of the group on a rung. Apply (1) starting
clear. Including this rung the group earns at least
\[
                    1+\lceil(t-3)/2\rceil=\lfloor t/2\rfloor .
\]
The group may end early. In passing to the next group both arms
change color, so the advances are odd, and at least three by the
nonconsecutive condition on all used sites. Use a height-three
switch P to start the next group clear. The initial and final caps
also have odd lengths at least three. Hence every credited contact
scores. Unused letters are still physically placed. Cutting out the
added P's gives a simple square-lattice walk with both ends free.

### Optimizing the token matching

Use circular intervals in the doubled token list. An anchor is a
pair of opposite tokens with at least three steps of physical
distance on its inward arc. At a root also require at least three
steps on the outside. A bit records whether there is a pending
unpaired token **pair** of the current left color in the group.
Earn the bit on processing the current pair. A subsequent pair
of the same orientation receives the complemented bit, a changed
orientation receives zero. Start at zero. This counts exactly
the floor for every group.

The next anchor may be any two strictly interior tokens. If its
orientation changes, require at least three steps along each
arm from the current sites. When the orientation is the same,
zero distance on one or both arms is allowed, since tokens can
be copies. These tests enforce the nonconsecutive condition.
Indeed if two neighboring physical H's are both used, they are
adjacent in the cyclic list of distinct used sites. They either
cross one of the two caps or occur at a change of color in one
reading. All these possibilities are forbidden. Conversely any
permitted matching passes the tests.

As in [CHAIN.md](CHAIN.md#the-interval-algorithm), keep maxima over
subintervals for the two left colors and both bit values. Discard
either endpoint or take the anchor there. Use binary searches on
the token coordinates for the stricter rectangle at a change of
orientation. A continuation of value zero may always be omitted.
Trace back a maximum and draw the groups as above. For word length
\(n\) with \(h\) H's there are at most \(3h\) tokens, so the whole
algorithm uses \(O(n+h^2\log(h+1))\) time and \(O(n+h^2)\) space.

## Reproducible checks

[check_weighted.py](check_weighted.py) independently enumerates
the next two tokens in the short cases and checks the nonconsecutive
condition and the coordinates. It checked 1,173 direct-search
comparisons and 1,523 full words. On 33,258 pairs of arm lists it
also tests the claimed weights, every step, self-avoidance and
the actual cross contacts above the initial rung, including starts
without either free ray. See [STATUS.md](STATUS.md#reproduction).

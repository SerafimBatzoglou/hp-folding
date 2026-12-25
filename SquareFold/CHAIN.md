# A one-row switch and optimization over all nested rungs

Let \(m\) be the smaller H count by index parity.

**Theorem.** If no HH occurs, the polynomial algorithm [solve.py](solve.py)
attains at least three eighths of optimum in each of these two cases.

* \(m\le18\). There is no constraint on the number of other H's.
* Each maximal run of one index parity in the **circular H list** has
  at most nine members. The number of runs is unrestricted.

The lengths of P stretches are unrestricted, including at the ends.
The second assertion is proved in [NINE.md](NINE.md). Both proofs use
finite calculations. The optimization and the geometric rules below
also apply to arbitrary words, including ones with HH.

## Rung paths

Append two P's to an even word and three to an odd word, obtaining a
circle of even length \(N\). A nested list of distinct H pairs appears
in circular order \(i_1,\ldots,i_t,j_t,\ldots,j_1\), with arbitrary
intervening positions. Each pair joins opposite parities. Require the
outside distance from \(j_1\) around to \(i_1\) and the inside distance
from \(i_t\) to \(j_t\) each to be at least three. All rung edges are
then noncovalent, even if consecutive H's in the word participate.

As in [STRIP.md](STRIP.md), put the current rung at \((0,0),(1,0)\)
by translation. All rows above are empty. In state 1 both outward rays
on the current row must be empty. State 0 promises nothing about them.
A move between consecutive rungs has lengths \(d,e>0\) along the two
arms, of equal parity. Count one for each rung in addition to the
bonuses below.

**One-row switch B.** From state 1, for *any* two odd lengths draw the
left arm from \((0,0)\) through
\[
        (-a,0),(-a,1),(0,1),\qquad a=(d-1)/2,
\]
and the right arm by reflection in \(x=1/2\) with \(a=(e-1)/2\).
Follow straight unit steps, omitting zero-length segments. The new
rung is one row higher. Its left end touches the old left end and
its right end touches the old right end. Thus we earn
\[
                       [d\ge3]+[e\ge3]
\]
extra contacts. These are precisely the sides on which the vertical
edge between the rungs is not a backbone edge. The output state
can be taken as 0. When both lengths are one the vertical edges are
backbone edges, and the straight move works **from either state**
and leaves state 1. We include that case separately.

In particular, for two large odd gaps, spending the clear rays gives
a square with all four boundary edges scoring, including its rungs.
A height-three switch in the next odd gap can restore both rays.

Here are the other options of [chain.py](chain.py). Whenever a stronger
state is available it is safe to retain only state 0.

* **Ordinary switch P.** For odd \(d,e\ge3\) use the height-three
  paths of [REFLECTION.md](REFLECTION.md#a-drawing-from-one-end) from
  either state, returning state 1. They use no outward rays.
* **Ordinary even link.** Use [the even rises](CAPACITY.md#drawing-a-list).
  With both lengths at least four use the height-four move from either
  state, returning state 1. When a side has length two, use height two
  and preserve the input state. These moves and P claim no bonus.
* **Slide Z.** For even lengths from state 1 the rightward slide of
  [STRIP.md](STRIP.md#geometric-transitions) gives one additional
  contact, the new left H with the old right H, and returns state 0.
  Their separation in the list is at least three in both directions.
* **Hooks H.** If both lengths are even and at least four and the
  input state is 1, use a height-four rise. Either side can employ an
  intervening H at odd distance \(u\ge3\) from the start and at least
  three from the end. For length \(d\) on the left draw through
  \[
  (-a,0),(-a,1),(0,1),(0,2),(-b,2),(-b,3),(0,3),(0,4),
  \quad a=(u-1)/2,\quad b=(d-u-3)/2.
  \]
  Reflect on the right. Each hook earns one for the contact of its
  intervening H with the old endpoint, and **two hooks together earn
  three** because the intervening H's also touch across row one.
  That last pair is separated on both arcs by the old and new rungs
  respectively. The output is state 1.
* **Two partners M.** Apply [the double construction](CAPACITY.md#drawing-a-list)
  with one intervening H on the right, or reflect it. If the distance
  to that H is \(v\), the remaining \(e-v\) is positive even. For odd
  advances require \(d\ge5,\ v\ge3\). For even advances require
  \(d\ge4,\ v\ge2\) and at least one of state 1, \(d\ge6\), \(v=2\).
  This earns one extra contact with the new left site and returns
  state 0.

Every claimed bonus uses a new edge with a new vertex. Each step
preserves the empty upper half-plane and uses an old outward ray only
when it is guaranteed empty. Connect the initial rung below and the
last rung above by the usual U's of depth half the respective odd
length rounded down. This gives a simple cycle. Removing the padding
gives an injective unit-step walk with all claimed contacts. A word
with no admissible pair can be drawn straight.

## The interval algorithm

An anchored state specifies the current H pair, its inward interval
and the ray bit. Its value includes this rung and the best continuation,
including the option to stop. Require the inward interval length to
be at least three. At the root require the other interval to have
length at least three and start with state 1.

Let \(h\) be the number of H's. Store for each circular interval of
H ranks, ray bit and left parity the maximum anchored value with both
endpoints in the interval in the prescribed order. Take the maximum
of the two intervals that discard one end and the value anchored at
the two ends themselves. Fill by increasing span. The continuation
queries have strictly smaller span. For a rule specifying minimum
advances \(d_0,e_0\) and a parity, locate the first and last eligible
ranks by binary search, then use the maximum table. The requested
left parity and the opposite right parity enforce the advance
parities. The straight one-step pair is queried directly. For a
hook take the earliest intervening H satisfying the initial distance
and parity, since it leaves the largest set of possible next rungs.
For M the same argument works, and the exceptional \(v=2\) is also
the earliest possible. The cost is \(O(n+h^2\log(h+1))\) time and
\(O(n+h^2)\) space on logarithmic-bit indices. Trace back the choices
and use [sparse.realize](sparse.py) to emit the coordinates.

## Finite theorem for small minority count

Use the [degree bound](SPARSE.md#parity-and-ends) of \(2m+2\).
For \(m\le2\) use [the unrestricted small-count construction](DIMERS.md#bounds-and-the-two-smallest-positive-counts).
In the other cases remove surplus majority sites **only from the list
we plan to match**, leaving \(m\) of each color. All inter-site
distances are at least two and all opposite-color distances are at
least three, including across the pad. These properties persist
on passing to a subsequence.

For a nested matching on the circular color list, group its rungs
into maximal constant left-color groups. A group of \(q\) rungs
can earn \(q+[q\ge2]\). Start each group clear by the first cap or
P, use Z on the first within-group step when available, then use
even links. Define \(T\) to be the maximum of the sum of these
payments over all nested matchings.

[check_chain.cpp](check_chain.cpp) proves the following finite
inequality. For \(3\le m\le18\), either \(8T\ge6m+6\), or the
anchored moves above still give at least \(\lceil(6m+6)/8\rceil\).

1. Write the circular colors as alternating runs with positive lengths
   \(A_0,B_0,\ldots,A_{r-1},B_{r-1}\). Enumerate both compositions of
   \(m\) for every \(r\), taking just the lexicographically largest
   rotation of the A composition and all B compositions. This covers
   every circular order. In each reflection \(A_i\) faces
   \(B_{t-i\bmod r}\) for a fixed \(t\), as proved in
   [REFLECTION.md](REFLECTION.md#averaging-and-the-endpoints).
   Taking the shorter length in every block gives a lower bound on
   \(T\). It is safe to skip the full calculation when that bound
   meets both the target and the running minimum of \(T\).
2. To compute \(T\), try each cut. For a linear interval, either
   discard an endpoint or pair its two opposite endpoints and
   continue inside. Record the previous left color and whether the
   group has so far used exactly one pair. A new color starts a
   singleton. A repeated color earns the extra unit exactly when it
   changes a singleton to a longer group. Maximize over both initial
   colors with the singleton bit off. One choice starts the first
   group correctly and neither can inflate the count.
3. On the four remaining inputs at \(m=18\), try all nested anchored
   rungs directly, using only the color order. Odd moves use P or,
   from a clear pair, B with bonus two. Even moves use the ordinary
   link or Z. If each arm skips at least one H, both even lengths
   are at least four and the clear state can be restored. A skipped
   opposite color in such an arm is at distance at least three from
   each end, so from state 1 it enables H. The two indicators in
   the inner loops test the strictly skipped sites before including
   the trial endpoint. This gives a valid lower bound independent
   of all actual spacings.

The minimum \(T\) for \(m=1,\ldots,18\) was
\[
       1,2,3,4,5,6,7,7,8,9,10,10,11,12,12,13,14,14 .
\]
The stronger check succeeds on all four exceptions. This proves
the assertion since no letter is removed from the physical walk.
The C++ search counted 347,265,746 cases with rotational ties
allowed in the second composition. The finite search is used only
in the proof.

## Independent checks

[check_chain.py](check_chain.py) computes the expected numbers of
cases by counting cyclic compositions via rotations. It independently
enumerates all next H pairs for short inputs and checks the interval
optimizer, the walk and the contacts. Its tests include 4,095 words
through length eleven, 7,776 lists of five gaps in 1 through 6,
600 additional inputs for the direct search and 500 longer walks.
See [STATUS.md](STATUS.md) for reproduction.

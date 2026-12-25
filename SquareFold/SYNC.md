# Matching arms by the total time of their gaps

Start at a horizontal rung as in the [weighted arm lemma](WEIGHTED.md).
Each gap on an arm has **time one** for a two-step advance, **time
two** for any longer even advance. This is a count in a proof. The
actual backbone path still uses every prescribed unit step.

Let \(x,y\) be the numbers of subsequent gaps in the two lists.
Let \(A,B\) count the long gaps. Set \(T=x+A,\ U=y+B\).
Put \(c=0\) if both rays are clear and \(c=1\) if no rays are promised.

**Theorem.** There is a drawing with at least
\[
             \left\lceil\frac23(x+y-|T-U|-c)\right\rceil
                                                        \tag{1}
\]
additional contacts beyond the starting rung. A prefix of each list
may be used. In particular two lists of \(k\) gaps each with equal
counts of long gaps earn at least \(\lceil4k/3\rceil\) from clear,
regardless of the two orders. The theorem also applies when the
lengths differ. For example, \(2k\) short gaps and \(k\) long gaps
earn \(2k\) from clear.

When \(x=y=k\) and \(A=B=2k/5\), the independent weight argument
and the simultaneous-short estimate both give \(6k/5\). The new
estimate gives at least \(4k/3\). It does not require the short
gaps on the two sides to face each other.

## Proof by induction on the total number of gaps

Use only the links, slides and doubles with the two free-ray bits of
[the weighted construction](WEIGHTED.md#geometry). In units of three
times the contact count the target is
\(2(x+y)-2|T-U|-2c\). If either list is empty the target is
nonpositive. Suppose a drawing has consumed nonempty prefixes of
\(a,b\) gaps with time difference \(e\), gained \(V\) contacts,
and reached a state with penalty \(c'\). It suffices that
\[
               3V-2(a+b)\ \ge\ 2|e|+2c'-2c.                     \tag{2}
\]
Indeed the time difference on the suffixes is \(T-U-e\), of
absolute value at most \(|T-U|+|e|\). Apply the inductive hypothesis
with penalty \(c'\) and add the contacts. If just one ray is clear
we may discard that information for (2).

The following finite check proves either (2) or a sufficient drawing
at exhaustion on **all** inputs. It also uses one available ray
before the induction restarts.

* Read a symbol on the side of smaller total read time, left at a
  tie. Record the difference \(d\) of left and right read times and
  the last two symbols on each side. Initially these are zero and
  empty.
* A record \((i,j,f,w)\) represents a drawing with \(i,j\) pending
  symbols at the ends of the read lists, exact ray promises \(f\)
  and \(w=3V-2N\) for \(N\) symbols read on both lists combined.
  Begin with zero pending, the given starting bits and value zero.
  Reading a new symbol increments one pending length and reduces
  every \(w\) by two.
* Try all legal moves from the pending symbols, adding three times
  the earned contacts to \(w\). Process larger lengths first and
  take maxima at equal pending lengths and bits. Every move reduces
  both pending lengths. In a new record with \(i,j\) symbols pending
  of times \(r,s\), the left side of (2) is \(w+2(i+j)\) and
  \(e=d-r+s\). Close the branch if any such record satisfies (2).
* Otherwise verify that some record has \(w\ge-2|d|-2c\). This
  suffices if the side requested next is exhausted. Any unread
  symbols are on the other side, which is at least as far ahead in
  time. Each such symbol adds two to the length term and at least
  two to the subtracted time term. Stopping the drawing now pays (1).
* To continue retain only records with \(i,j\le2\) and \(w\ge-14\).
  Discarding drawings is safe for a lower bound. The two most recent
  symbols on each side determine the pending suffixes. The initial
  state itself passes the stopping test.

[check_sync.py](check_sync.py) starts separately with neither ray and
both rays, closing under both possible symbols. Every stopping test
passed and the sets were nonempty. A repeated state can be reused
because all future tests are on the relative quantities just given.
Each read consumes an input symbol, so a finite input eventually
terminates or uses strong induction.

| Start | States | Transitions using (2) | Continuing transitions | Maximum discovery depth |
|---|---:|---:|---:|---:|
| Neither ray | 158 | 143 | 173 | 28 |
| Both rays | 90 | 77 | 103 | 18 |

[audit_sync.py](audit_sync.py) replays the argument using actual
two- and four-step gaps, storing the pending words in each record
and using the surplus over **consumed** symbols. It uses the optimizer's
move generator, explores continuations by a stack and omits the
value cutoff. It obtains the same state and induction counts.
[check_weighted.py](check_weighted.py) checks the new inequality
and the physical paths on 33,258 pairs of lists.

## A polynomial algorithm choosing the groups

Use the padded circle of [CHAIN.md](CHAIN.md). A group starts at a
pair of H's of opposite index parity. Read clockwise on the left and
counterclockwise on the right. On each arm take **consecutive H's
of its current parity**, passing over all opposite-parity H's.
Within a group take any of the above moves on those lists. The group
may stop at any rung. To begin another group, advance by odd distances
of at least three on both arms to a new pair. This uses the height-three
switch P and resets the rays. The two cap lengths must also be at
least three. In particular every rung scores, and all other credited
edges are noncovalent by the arm construction.

[sync_arms.py](sync_arms.py) optimizes these drawings on every word.
For each inward interval from one H to another of opposite parity
and physical length at least three, store the maximum score including
that rung, for each of the four ray states. A continuation within
the group uses at most two next occurrences of the same parity per
arm. Look these up in precomputed cyclic lists, reject any move leaving
fewer than three steps inside, and recurse on the exact new interval
and new ray state. A switch can go to **any** interior rung at least
three steps inward on both sides with the opposite left color.
Store a second table of maxima at clear starts indexed by containing
interval and left color. Discarding either endpoint or taking the
exact interval gives this table by increasing span. Two binary searches
suffice at a switch. The initial rung must leave at least three
steps outside. Backtrack the winning drawing and remove the padding.

The recurrence includes the option to stop and accounts for all
permitted drawings. A continuation from a group that stops early
can still reach its prescribed next group since the unused advances
are even. A final cap can likewise grow by an even amount. Thus (1)
can be used independently in all groups. With \(h\) H's among \(n\)
letters the time is \(O(n+h^2\log(h+1))\) and the space \(O(n+h^2)\).

The second search in [audit_sync.py](audit_sync.py) enumerates entire
group boundaries and uses a separate prefix optimizer. Comparisons
passed on 2,247 words. All 2,538 nonempty drawings in the extended
test passed a direct count of contacts. [solve.best](solve.py)
includes this algorithm. The earlier special return for the exact
three-arm family already attains its degree bound minus one, which
suffices for three eighths.

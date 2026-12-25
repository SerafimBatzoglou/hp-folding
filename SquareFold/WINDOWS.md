# Sliding windows and a bound allowing exceptional gaps

A gap in a list of H's of one index parity is short at two backbone
steps and long otherwise. A list passes the **window test** if each
interval of at most five gaps contains at most two long gaps. Long
gaps can have different physical lengths.

## Results

Let \(m\) be the smaller H count by index parity. The following are
sufficient conditions for the exact three-eighths guarantee on the
ordinary square lattice with free ends.

1. **Circular test without HH.** Suppose there are no consecutive H's.
   On the original full lists of H's of each parity, include the gap
   across the padded seam and check the windows cyclically. Add two P's
   at even word length, three at odd length. Each window uses distinct
   gaps. If both lists pass, [solve.best](solve.py) gives at least
   \(3\,\mathrm{OPT}/8\) with no restriction on \(m\).
2. **Linear test including HH.** Take the first \(m\) H's of each
   parity in the original word. Check just the two **linear** gap
   lists. If both pass, the same guarantee holds for \(m\ge58\).
   With no HH it holds already for \(m\ge47\). The threshold statements
   are sufficient, with no assertion that smaller cases fail.
3. **Exceptional gaps.** In the two linear lists from part 2, mark
   any long gaps so that each window has at most two **unmarked**
   long gaps. Let \(E\) be the total number marked. The marks have
   no effect on the actual spacings. Split the combined selected H
   list at its middle. Let \(c\) be one if the middle pair are
   consecutive residues, zero otherwise. Set \(c=0\) at \(m=0\).
   Let \(A\) count, on each of the four half-lists of one parity,
   the long gaps with at least two other long gaps in the preceding
   four positions. Read the first half forward and the second
   backward, count even marked gaps, and add the four counts.

   On **every word**, [sync_arms.py](sync_arms.py) gives a score
   satisfying
   \[
             10V\ge 8(m-c)-18-\min(5E,3A).                        \tag{1}
   \]
   In particular the exact guarantee holds whenever
   \(m\ge51+16c+2\min(5E,3A)\). Optimize \(E\) if desired by
   tracking the last four retained long-gap indicators and minimizing
   the total marked. Even marking every long gap is permitted.

These are constructive statements. The algorithm uses the actual
H indices for all moves and gives an injective unit-step walk.
The [earlier solver](solve.py) also has an early return for the
exact three-arm family, which by itself satisfies the ratio.

## A short proof of part 1

Suppose two equal-length lists of \(t\) gaps pass the window test,
and both rays are clear at a starting rung. There is a drawing
consuming both lists in full and earning \(\lceil3t/2\rceil\)
additional contacts or more. Use a first block of length
\(t\bmod 6\) and then blocks of length six from **no** ray promise.
The complete finite calculation is as follows.

| Length | Start | Allowed lists per arm | Minimum extra contacts |
|---:|---|---:|---:|
| 1 | Clear | 2 | 2 |
| 2 | Clear | 4 | 3 |
| 3 | Clear | 7 | 5 |
| 4 | Clear | 11 | 6 |
| 5 | Clear | 16 | 8 |
| 6 | No promise | 26 | 9 |

For each ordered pair of permitted binary lists try every
[link, slide and double](WEIGHTED.md#geometry) on the first one or
two gaps. Recurse on the remaining lists with the new free rays.
An empty list opposite a nonempty one is infeasible and empty
against empty scores zero. Maximize over moves, then minimize over
the two lists. The table is calculated by the first function in
[check_windows.py](check_windows.py) and independently checked by
the forward recurrence in [audit_windows.py](audit_windows.py).
The empty initial block needs no move.

Thus a group of \(q\) pairs from consecutive same-parity sites earns
\[
                  1+\lceil3(q-1)/2\rceil=\lfloor3q/2\rfloor .
\]
Here the two arms can be read in either direction. Reversal preserves
the window test.

This is exactly the group score needed for the [circular selection
proof](SPARSE.md#even-minority-count). That proof of pair selection
uses only the two colors, including the insertion argument in the
[odd case](SPARSE.md#odd-minority-count). It gives a nested list
of groups whose rounded scores sum to at least three eighths of
the free-end degree bound for \(m\ge2\). To make the transfer
explicit, in **each** group start at the first planned H on each
arm and use the first \(q\) consecutive H's of that parity in
that reading. The planned group contained at least that many.
This replacement can only shorten the portion of each arm used,
even if surplus H's were omitted in the selection proof. Each
replacement list is a contiguous part of a full cyclic parity list.
The arm intervals stay disjoint and all groups retain their orientation.

At changes of orientation both joining lengths are odd and at least
three, since there is no HH and the seam is padded. Use the ordinary
height-three switch resetting both rays. The ends likewise permit
noncovalent caps. These choices are included in the
[interval solver](SYNC.md#a-polynomial-algorithm-choosing-the-groups).
For \(m\le1\) use the [three-H construction](STRIP.md#three-h-sites)
and the degree bound. This proves part 1.

More generally the same transfer works if the two lists pass the
table's **score tests** for every opposing pair of windows of the
indicated lengths, even when individual windows have more long gaps.
Use both choices of which parity is read clockwise and read the
other backward. These are finite local tests on the full lists.

## A stronger bound allowing costs

For two arbitrary lists of \(t\) gaps start clear. In the marking
version use the marks in part 3 and let \(e\) count positions where
at least one arm has a mark. In the other version count positions
where at least one arm has a long gap with at least two long gaps in
its previous four positions, calling this count \(a\).
The best drawing consuming both lists in full earns an additional
score \(G\) with
\[
                      5G\ge 8t-6-\min(5e,3a).                    \tag{2}
\]

Here is the full finite induction. Read one gap from each side at
each step. Histories are the previous four symbols of each side,
initially all short. Symbols 2, 3, 4 mean short, long, marked
long. The two versions use these rules.

* In the marking version admit a new pair if each resulting
  five-symbol word has at most two occurrences of 3. Credit five
  if either new symbol is 4.
* In the other version admit all pairs using just 2 and 3. Credit
  three if either new symbol is 3 with at least two earlier 3's
  in the same five-symbol word.

A record \((i,j,f,w)\) witnesses a drawing consuming all but the
last \(i,j\) symbols read, with ray promises \(f\). At depth \(t\)
its surplus \(5G-8t+\text{credits so far}\) is at least \(w\).
Initially take the record \((0,0,3,0)\). On a read, increase each
pending length by one and subtract eight minus the credit from \(w\).
Try all legal sequences of moves on the pending symbols, including
no moves. Marked gaps are **long** for geometry. Add five per earned
contact to \(w\). Retain only records with both pending lengths at
most two. Before the next read, only the last two physical gap types
can still be pending. Hence old marks in the first two positions of
the new four-symbol histories may be replaced by 2 since they do not
contribute to the window count of 3's.

At fixed pending lengths a record with a superset of the promised rays
and at least the same value suffices for another. Either side may be
reflected to the other with simultaneous exchange of the bits and
pending lengths. For the same ordered histories, a state that supplies
every record in a previously stored state can use that state as its
next state. This discards only possible drawings or guaranteed surplus.

The induction certificate consists of the states reached by these
rules. Every state has a record with no pending gaps and \(w\ge-6\),
and every admissible input pair supplies the records required at some
state in the certificate. Thus by induction on the number read, a
certificate state with all its witnesses is available after any prefix.
Stopping with the empty-pending record proves (2) separately for both
versions. There is no depth cutoff.

| Version | States | Verified transitions | Largest discovery depth |
|---|---:|---:|---:|
| Preceding four | 5,006 | 20,024 | 46 |
| Marking | 22,436 | 159,299 | 46 |

[check_windows.py](check_windows.py) generates these sets.
[audit_windows.py](audit_windows.py) treats the states as proposed
certificates and checks the initial state, stopping guarantee and
all outgoing transitions independently. For every predecessor record
it enumerates target pending lengths and uses a forward optimization
between the two boundaries with physical gap lengths two and four,
requiring a specified final mask. It checks against the full set of
proposed states without relying on the generator's pruning decisions.

## Applying the inequality to linear inputs

Use the two choices of orientation from the
[half-list construction](PERIOD.md#from-pieces-to-a-full-fold),
including deletion of a pair at a unit middle cap. For \(q\) remaining
pairs in either candidate, (2) gives score times five at least
\(8q-9\) minus its cost, including the initial rung. The inequality
also holds for \(q=0\). Restrictions to sublists and reversal preserve
admissibility of the marks. The preceding-four counts were already
defined in the reading direction, and deletion of a last gap cannot
increase them. Each gap of the two linear lists contributes to at
most one candidate. The total cost is therefore bounded by \(5E\)
in the first version and by \(3A\) in the second. The two values
of \(q\) sum to at least \(m-c\). Taking the better score proves
(1) and the claimed sufficient condition by \(\mathrm{OPT}\le 2m+2\).

With no exceptions the larger \(q\) alone gives at least
\(\lceil(8\lceil(m-c)/2\rceil-9)/5\rceil\). For \(c\le1\)
and \(m=58,\ldots,66\) this gives respectively
\(45,45,47,47,48,48,50,50,51\), sufficient in each case. From
67 onward (1) suffices. For \(c=0\) the larger
candidate gives \(37,37,39,39\) at \(m=47,48,49,50\), respectively.
From 51 onward use (1). This proves part 2.

Physical checks in the audit include 1,473 full words and 70
applications of the circular test with both color counts at least
three. See [STATUS.md](STATUS.md#reproduction).

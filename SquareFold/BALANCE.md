# Matching an arbitrary two-color circle by canceling parentheses

Let \(F\) be the largest nested matching of opposite colors on a
circle of \(A\) X tokens and \(B\) Y tokens, \(A\ge B>0\). Nested
means that after deleting unused tokens and cutting the circle the
retained positions have order \(i_1,\ldots,i_F,j_F,\ldots,j_1\)
for pairs \(i_s,j_s\). In particular every token is used at most once.

**Theorem.** For every circular order,
\[
              F\ \ge\ B-\frac{B^2}{2A}+\frac{r_+r_-}{2A},         \tag{1}
\]
where the two nonnegative integers defined below are both positive
if \(A>B\). In particular for **any** order with two X tokens per
Y token in the totals,
\[
                         F>3B/4 .                                \tag{2}
\]
There is no restriction on the number of runs or their lengths.
The proof uses two readings as in [JUNCTIONS.md](JUNCTIONS.md).
They can be compressed **independently**.

## Compressing a reading

Read X as an opening parenthesis and Y as a closing one. Cut the
circle at a minimum of the cumulative sum for increments \(+1,-1\),
so every prefix has nonnegative sum. Match each closing parenthesis
to the latest still available opening one. Exactly \(A-B\) X's
remain unmatched by this operation. They separate balanced words
with all prefix sums nonnegative. Indeed no parenthesis pair
straddles an unmatched X, since that X would have been on top
of its opening parenthesis at the closing step. At the cut the
last and first balanced words concatenate in that order.

Make a circular row of \(A\) slots, preserving token order.

* Give each unmatched X its own **plain** slot.
* In each intervening balanced word end a **marked** slot at every
  Y. Include in this slot all X's since the previous slot.
  A nonempty balanced word ends at a Y.

There are \(B\) marked slots. A prefix consisting of \(h\) slots
from the beginning of any marked run has exactly \(h\) Y's and
at least \(h\) X's, with its last token a Y. This is the only
property of cancellation needed in the construction. Apply it
to the clockwise and counterclockwise readings separately.
Let \(r_+,r_-\) count marked-to-plain transitions in their rows.
If there are no plain slots keep the balanced linear cut in each row.

## Every shift has a matching

Put the rows one above the other. Align their slots at any relative
shift. We first make pairs between the **two copies**, increasing
in both reading orders cyclically. No token is used twice in its copy.

A column with one marked slot contributes a pair between the Y of
that slot and the other slot's X. A column with two plain slots
is left available.

Consider a maximal consecutive interval of \(h\) columns with both
slots marked. At least one row begins a marked run at the start of
this interval. Use \(h\) X's in its portion of the interval against
the \(h\) Y's of the other portion, in order. The prefix property
supplies all \(h\) X's, even when the first row contains many
interspersed Y's. If the next column has two plain slots, append
**one additional pair**. Use the last Y in the portion supplying
the X's, after all those X's, against the next plain X in the
other row. This column was free and can be used by only this interval.

All these lists concatenate in order. If every slot is marked,
simply use all the X's of the first row against all the Y's of
the second. In particular the construction also works at \(A=B\).

Let \(D\) count the doubly marked columns, and \(E\) the doubly
marked columns immediately followed by doubly plain ones. We used
exactly \(2B-D+E\) pairs. Over the \(A\) relative shifts,
\[
                     \sum D=B^2,\qquad \sum E=r_+ r_- .
\]
The first equality counts all pairs of marked slots, and the
second all pairs of marked-to-plain transitions.

## Returning to a single circle

A cyclic matching of \(L\) pairs in opposite readings gives a
nested matching of at least \(\lceil L/2\rceil\) on the original
tokens by the [two-copy lemma](JUNCTIONS.md#from-two-readings-to-one-circle).
For clarity, interpolate the correspondence by an orientation-reversing
homeomorphism. Cut in a gap containing a fixed point, which cannot
be a matched endpoint. In this linear order the pairs have increasing
first and decreasing second positions. Those with first position
smaller than second form a nested matching, and so do the others
with their roles exchanged. Use the larger set. In particular
the two copies never give permission to reuse a token on the
original circle.

Taking the best shift and halving proves (1), including when
the shift giving the most doubly plain coincidences differs from
the one with fewest doubly marked columns. Formula (2) follows
since at \(A=2B\) the last term of (1) is positive.

[balance.py](balance.py) implements the bound and a witness.
Cancellation and evaluating the right side of (1) take linear time.
Trying every shift and every gap to extract a witness is polynomial.
The existing HP optimizers may instead use their maximum nested
matching. No additional computation is required in the solver.

## Consequences for square HP

Write \(m\) for the smaller original H count by index parity.
Use **any** of the three spacing regimes from
[SECTORS.md](SECTORS.md#square-hp-theorem), with no tile or section
hypotheses. In each regime assign two tokens per X site and one
per Y site. The [turning theorem](TURNS.md) in regime 1, or
[capacity theorem](CAPACITY.md) in regimes 2 and 3, attains the
full maximum \(F\) of this list in actual nonconsecutive contacts.

For the numerical estimate we can restrict to \(m\) original sites
of each parity. Their \(2m,m\) tokens give a matching in the full
circle. Draw with the **full** optimizer, so the restriction need
not respect Y pairs. Thus for \(m>0\) the score \(V\) satisfies
\[
                    V\ \ge\ \lfloor3m/4\rfloor+1.                \tag{3}
\]
In particular the earlier [seven-run](ROUND.md) limitation is
removed for this strict bound. The weaker non-strict \(3m/4\)
alone would leave a rounding problem at every multiple of four.

For a precise comparison to the original optimum let
\(U=\min_i(2h_i+e_i)\) with \(h_i\) the number of H's of index
parity \(i\) and \(e_i\) the number at the two endpoints of that
parity. Then \(U\le2m+2\) by the [degree bound](SPARSE.md).
Line (3) alone proves the exact three-eighths target in all
the following cases.

| \(m\bmod4\) | Sufficient upper bound \(U\) |
|---:|---:|
| 0 | \(2m+2\) |
| 1 | \(2m\) |
| 2 | \(2m+1\) |
| 3 | \(2m+2\) |

In particular this covers **all** inputs of the three regimes with
two P tails. It also covers all balanced inputs in regime 1, since
the Y count is even and the balanced degree bound is \(2m+1\).
The solver's early exact return on its three-arm family already
attains three eighths. The assertions about the numerical score
in (3) concern the capacity and turning candidates themselves.

**More from (1).** In the table's row 1, unequal counts also
suffice. It is enough to prove this for \(m\ge17\) by the
[small-count theorem](UNIVERSAL.md). For an extra Y, restrict
to \(A=2m,\ B=m+1\). Formula (1) gives
\(F\ge3m/4+1/2>3m/4+1/4\), as needed by integrality.
For an extra X restrict to \(A=2m+2,\ B=m\), giving
\(F\ge3m/4+1/4\), strict if \(r_+r_->1\). If the product is one,
the \(A-B=m+2\) plain slots are consecutive, so there are at
least \(m+2\) consecutive X tokens. Pair \(m\) of them in reverse
order with all Y's on the complement.

In row 2 an extra Y also suffices. For \(A=2m,\ B=m+1\) the
bound just used is strict above \(3m/4+1/2\) unless \(r_+r_-=1\).
In that case \(m-1\) consecutive plain X's give \(m-1\) pairs,
enough for \(m\ge17\). For an excess of \(d\ge1\) X sites use
\(A=2m+2d,\ B=m\). The bound is strict above \(3m/4+1/2\)
provided
\[
                          r_+r_->(2-d)m+2d.
\]
In particular three extra X sites suffice for \(m\ge17\).

The possible endpoint exceptions left by these deductions have
\(m\ge17\), more than seven runs per color, and are of two kinds.

* \(m=1\bmod4\), equal counts, both ends H of opposite colors.
  Here (1) suffices if \(r_+r_->m\).
* \(m=2\bmod4\), one or two extra X sites, both ends Y.
  Here the preceding product test applies.

These are limitations of the stated estimates, not examples violating
the desired guarantee. The general spacing problem also remains.
On arbitrary selections, (1) can still be used in the capacity
theorem with its losses, or in the [weighted
construction](JUNCTIONS.md#consequence-for-arbitrary-spacings-allowing-hh)
with its own token counts.

## Checks

[check_balance.py](check_balance.py) compared the construction with
a direct interval computation of the true maximum for all 18,736
binary words through length 14 with \(A\ge B\). It checked all
145,474 shifts and the order, distinctness and colors of 990,100
two-copy pairs. It also tested 300 larger words. The physical audit
checked 450 square-lattice drawings, including 5,144 individual
promised contacts on 225 turning examples. Reproduce with
[STATUS.md](STATUS.md#reproduction).

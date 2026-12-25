# Four fixed lines from the original word

[RunLines](CubicHP/RunLines.lean) proves **Run.readings** for every
finite word. This discharges the group, local price and placement
requirements of [SEGMENTS](SEGMENTS.md). In particular
[Run.price_graph](CubicHP/RunProof.lean) needs only the domination of
grammar tilings by physical row prices. No switch data are supplied
by the caller.

## Full runs at retained switches

Index the retained H's in the original linear order. Each interior
switch \(k\) goes from an even time at \(k\) to an odd time at \(k+1\).
Write \(l\) for the last odd before \(k\), and \(h\) for the first even
after \(k+1\). Both exist by the endpoint removal lemma. The even
run consists of \(l+1,\ldots,k\) and the odd run of
\(k+1,\ldots,h-1\). Put \(x=k-l\) and \(y=h-k-1\). The even row uses
the span from \(l+1\) through \(h\), and the odd row the span from
\(l\) through \(h-1\), both inclusive.

For any two such switches \(i<j\), the even site at \(j\) gives
\(h_i\le j\), and the odd site at \(h_i-1\) gives
\(h_i\le l_j+1\). Equality holds at consecutive switches. Indeed,
if \(h_i\le l_j\), there is an even-to-odd switch between that
even site and that odd site. Thus the assigned intervals are
disjoint and consecutive pairs meet at just their endpoint on
each parity. See [RunEdges](CubicHP/RunEdges.lean).

## The price tests in both readings

Let \(s\) be the retained size and \(q(k)\) the position in the
pivoted order. The right prefix condition of length one says the
last site of the forward reading is odd. Hence \(q(k)+1<s\) at
our even switch and its backward position \(s-2-q(k)\) is valid.
A relative shift taking \(q(k)\) to an in-range reading index and
\(k\) to an in-range original index identifies those indices under
rotation. For the backward reading the shifts have opposite signs.

If the first run has length one, its preceding site in that reading,
when present, has the opposite parity. After the second run the
next site, if still in the prefix, has the original parity. Thus a
second target in the prefix forces length at least two, and a
third forces length at least three. In the opposite reading use
the pair \(y,x\) and exchange the delimiters. These tests use full
runs even if the meeting cuts a run.
[RunPositions](CubicHP/RunPositions.lean) proves the index facts.

When consecutive switches \(i<j\) lie in one group, differences
between their rotated positions equal \(j-i\). In forward order
a singleton target at \(i\) implies \(l_j=i+1\). In backward order
a singleton target at \(j\) implies \(h_i=j\). The target in
question is therefore preceded by a site and followed exclusively
by sites up to the next switch in that reading. This is precisely
the whole-prefix singleton test, even across a piece boundary.
[RunHistory](CubicHP/RunHistory.lean) proves both statements.

## Order and orientation

[RunCode](CubicHP/RunCode.lean) uses the two length classes and
three direct bits. A direct bit at retained index \(t\) is one
exactly when the actual H times there and at \(t+1\) differ by one.
The bits at \(l,k,h-1\) are respectively the entry, middle and exit.
The exit is the entry of the next pair. At a group start use its
entry bit with a nonsingleton preceding flag. Later flags use the
previous target's class. In reverse order exchange the two outer
bits and exchange the lengths.

[RunOrder](CubicHP/RunOrder.lean) sorts each group by increasing
original index. Concatenating the three sorted groups gives the
sorted interior switches. Each group is consecutive in the full
switch order. A group on the backward side visits its sorted list
in reverse. [RunView](CubicHP/RunView.lean) checks all 288 combinations
of two length classes, three bits, parity and reading direction.
Reversing the visit, interchanging the runs and exchanging the
outer bits gives exactly the same local row letters when the
reading coordinates are restored.

Finally concatenate the letters in the chosen row direction. For
a backward group the reverse reading of its dictionary cancels
the reversed visit when the desired line is forward, and vice
versa. This gives all four lines directly from the original list.
None of their definitions needs the mixed meeting. Empty groups
give empty blocks and cause no exception.

The underlying price comparison is now proved for these fixed
lines conditional on [Expands](CubicHP/SegmentReading.lean). The
corresponding [physical expansion](INTERVALS.md) is now proved.
The physical offers still need to be optimized, drawn and timed.

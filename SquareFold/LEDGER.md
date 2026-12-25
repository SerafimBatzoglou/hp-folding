# A score bound for arbitrary words, with a mixed-family three-eighths theorem

A block is a maximal consecutive string of H's. Define
\[
 B(w)=\#\{\text{blocks of length two}\}
      -\#\mathrm{HPH}
      -\sum_{\text{blocks }J}\max(0,|J|-3).
\]
Count occurrences with overlaps. Let \(m\) be the smaller H count on
even and odd indices. Define \(B_*\) as the maximum \(B\) obtained by
temporarily relabeling surplus majority H's as P so both counts are
\(m\), leaving all minority H's unchanged.

**Theorem.** For every finite linear HP word, [ledger.py](ledger.py)
constructs an injective unit-step square-lattice fold in polynomial time.
Its number \(S\) of nonconsecutive neighboring H pairs satisfies
\[
       4S\ \ge\ 3m+B_*-7,\qquad B_*\ge B(w).
\]
In particular, **if \(B(w)\ge10\) or even just \(B_*\ge10\), then
\(S\ge3\,\mathrm{OPT}/8\)** with no end restrictions or additive loss.
Here we used \(\mathrm{OPT}\le2m+2\) from [the degree bound](SPARSE.md#parity-and-ends).
If the retained H circle has a cut into equal halves crossing no
backbone HH edge, the 7 improves to 4 and the sufficient 10 to 7.
A sharper sufficient test in either case is to compare the rounded-up
integer score in the bound to \(3U/8\), using any valid upper bound
\(U\) on the optimum.

This allows simultaneous occurrences of HH, HPH and HHH in arbitrary
order. It proves a bound with a constant loss for every word whose H
blocks have length at most three and are separated by at least two P's,
even with arbitrarily many triples. A negative \(B_*\) can still give
a linear loss. The theorem does not settle the unrestricted ratio.

## 1. A local weight that adds over transitions

Use the [circular pairing geometry](SPARSE.md#geometry-of-a-list-of-pairs).
Append two P's to an even length and three to an odd length to form a
circle. This preserves index parity and prevents any new gap of one
or two steps between H's. We work with a nested family of \(q\ge1\)
rungs, each pairing a chosen color going forward with the opposite
color going backward. These choices of color are constant throughout
the family. The spacings to the next rung are positive and even.

For a gap of length two use label 4 and weight \(-2\). For a longer
gap, let \(u,w\) be the indicators of H one step after its start
and one step before its end, in reading order. Use label \(u+2w\)
and weight \(u+w\). For label 4 take both indicators to be zero,
even if the intermediate site is H. A transition \(t=(a,b)\) has
one label for each arm. Let \(W(t)\) be the sum of their weights.
The involution \(\bar t\) interchanges labels 1 and 2 on both arms
and leaves 0,3,4 fixed. It reverses the readings.

**Arm lemma.** For \(n=q-1\) transitions \(t_1,\ldots,t_n\), there
is a drawing with bonus \(b\) beyond the horizontal rungs such that
\[
              4b\ \ge\ 2n+\sum_i W(t_i).
\]
In particular if \(c\) rungs are actual backbone HH edges, then
\[
              4S\ \ge\ 6q-2+\sum_i W(t_i)-4c .
\]
Only the first and last rungs could be covalent, since any inner
rung has another selected pair on each side on the circle.

### Geometry of the bonus table

Use the two clear-ray bits of [the strip proof](STRIP.md#geometric-transitions).
Initially both are clear. Write \(u,w\) for the left indicators and
\(v,x\) for the right. The Z slide, its reflection and the height-four
link have the same coordinates as in [strip.py](strip.py).

| Move | Ray requirements and output | Bonus |
|---|---|---|
| Right Z | Right clear, and left clear unless \(a=4\). Only the right can remain clear, exactly if \(b=4\). | \(1+w+v\) |
| Left Z | Left clear, and right clear unless \(b=4\). Only the left can remain clear, exactly if \(a=4\). | \(1+u+x\) |
| Height four | Both gaps long. No rays needed, both output rays clear. | \(uv+wx\) |

Here the \(b\) inside ray conditions denotes the right label. The Z
pays for the diagonal advance that puts a new H next to the old H
on the opposite arm, plus up to two same-arm contacts as in
[the dimer proof](DIMERS.md#rungs-and-extra-contacts). Zeroing the
indicators on short gaps prevents counting any covalent same-arm
contact. The height-four bonus counts the two potential horizontal
contacts on intermediate levels.

Also allow a height-two rise on **any** two gaps. On each arm
independently a short gap goes straight up and leaves its ray clear.
Assign it middle indicator zero. A long left gap \(2+2k\) has two
options from \((0,0)\) to \((0,2)\).

* If the incoming ray is clear, use the lower loop through
  \((-k,0),(-k,1),(0,1)\). It leaves the new ray clear and the site
  at \((0,1)\) has indicator \(w\).
* Regardless of the incoming ray, use the upper loop through
  \((0,1),(-k,1),(-k,2)\). It blocks the new ray and the site at
  \((0,1)\) has indicator \(u\).

Reflect for the other side. For the two middle indicators \(y,z\)
the bonus is \(y+z+yz\). Each marked middle site touches the remote
endpoint of its own gap, at backbone distance at least three, and if
both are marked they touch each other. No bonus uses an edge counted
on another transition. The coordinate descriptions keep the arms
separate and use only the specified rays on shared levels.
The closures below and above are U's using only the rungs at the
shared levels. The extra P's are removed to open the walk.

### A finite inequality and four schedules

Measure a move only by its bonus. Let \(F(t)\) denote the best
single bonus with both incoming and both outgoing rays clear, and
\(E(t)\) the best with both incoming clear and no output condition.
Let \(G(t,u)\) be the best sum for two transitions starting and
ending with both rays clear. The intermediate mask must respect
the move table. The all-lower height-two choice shows these maxima
are defined. Put \(D(t)=2+W(t)\).

The following potential \(\phi(t)\) has rows and columns indexed
by the two labels, in order 0 through 4.
\[
 \begin{pmatrix}
 0&1&-1&0&0\\
 1&4&0&3&1\\
 -1&0&4&3&1\\
 0&3&3&4&2\\
 0&1&1&2&4
 \end{pmatrix}.
\]
The table above gives the inequalities
\[
\begin{aligned}
 2(F(t)+E(\bar t))&\ge D(t)+\phi(t),\\
 2(E(t)+F(\bar t))&\ge D(t)-\phi(t),\\
 2(G(t,u)+G(\bar u,\bar t))&\ge
                  D(t)+D(u)+\phi(u)-\phi(t).
\end{aligned}
\]
This is a finite arithmetic lemma. The function `certificate` in
[check_ledger.py](check_ledger.py) independently enumerates the
move table, taking the maximum over each choice of the first move
and each legal second move. It checks both endpoint inequalities
on all 25 transitions and the last inequality on all 625 ordered pairs.

In the forward direction partition the transitions into consecutive
twos starting at transition 1, and separately starting at 2. In
either partition use \(G\) for each complete pair, \(F\) for an
unpaired initial step and \(E\) for an unpaired final step. For
\(n=1\) take the two choices \(E,F\) separately. Do the same in
reverse order, reversing both readings. The reversed schedules
can be reflected vertically and traversed backward on each arm.
Equivalently the reversed Z is the opposite Z, reversing a lower
loop gives an upper loop and conversely, and a reversed height-four
link can be redrawn with the same two bonuses. Thus the forward
dynamic program can attain at least each of these four scores.

Across the four drawings every consecutive pair occurs once in
each direction. The first and last transition account for the two
endpoint inequalities. Sum the displayed inequalities. The potential
terms cancel, and the right side is \(2\sum_i D(t_i)\). Thus the
sum of the four bonuses is at least \(\sum_i D(t_i)\), proving
the arm lemma by taking the best. With no transitions it is immediate.

## 2. Summing the two orientations

For any word write \(T,A,P\) for its numbers of consecutive HH,
HHH and HPH occurrences. Directly summing over maximal H blocks
gives \(B=T-2A-P\). Each odd block contributes one to the count
difference in favor of its end color, each even block zero. Thus
there are at least as many odd majority-ended blocks as surplus
H's. Relabel the first H in that many distinct such blocks as P.
Removing a singleton does not decrease \(B\). Shortening an odd
block of length at least three increases its block contribution
by one. These changes never create HPH since the removed H was
at a block boundary. This proves \(B_*\ge B(w)\).

Take a maximizing balanced selection. The following argument uses
only retained H's, treating all others as P. Reinstating the other
H's leaves every counted noncovalent contact intact. The case
\(m=0\) is trivial. Split the circular list of \(2m\) retained H's
into two halves of size \(m\), using a cut crossing at most one
backbone edge between retained H's. Such a cut exists by placing
one boundary across the added P's. Write \(c\le1\) for the number
of crossing edges. If a cut with \(c=0\) exists, prefer it.

Select all even H's of the first half against the odd H's of the
other in reverse order. Also use the opposite orientation. Each
list has equal counts on its two sides, and the two rung counts sum
to \(m\). The total number of covalent rungs is at most \(c\).
For an empty list use zero, which still satisfies the second
inequality of the arm lemma with no gaps and \(q=0\).

Sum gap weights over both orientations. In either half an internal
HH edge UV gives two candidate indicators. Selecting U gives the
outgoing one and selecting V the incoming one, in the reading
order. The outgoing one is absent for lack of a further symbol
of U's color only at the last color change. The incoming one can
likewise be absent only at the first change. Thus at most four
indicators are lost in total from the halves' ends.

A short spacing containing H suppresses two more indicators and
contributes weight \(-2\), for a total loss of four. A short
spacing containing P simply contributes \(-2\). Short spacings in
the halves are a subset of all HHH and HPH occurrences in the
balanced word. Hence the total weight is at least
\[
              2(T-c)-4-4A-2P=2B_*-2c-4.
\]
The arm lemma gives the better of the two scores the bound
\[
  8S\ge 6m-4+2B_*-2c-4-4c,
  \qquad 4S\ge3m+B_*-4-3c.
\]
This proves the theorem including the safe-cut refinement.

## Algorithm and tests

The balancing dynamic program scans the word, storing the number
of retained majority H's and the last two retained H/P bits.
These determine the increment of \(T-2A-P\) at the next position.
Try both choices only on majority H's, and trace back an optimum.
The program then tries all half cuts and both orientations. For
each, it maximizes the bonus with a four-state ray table, traces
back the best schedule, draws it and compares with the small
constructions. Indicators are evaluated on the full input so
ignored H's can only add bonuses. The two tables and scans take
\(O(n^2)\) time in the word length on logarithmic-bit indices.
The coordinate magnitudes are linear.

Run `python3 check_ledger.py` with assertions enabled. In addition
to the finite inequalities it compares 100 move sets to a separate
implementation, checks 16,544 drawn moves including the [short-gap refinement](ROTATION.md), compares the balancing
dynamic program to exhaustive optimization on all 8,191 words of
length at most 12, and tests the score bound on these and 1,000
longer random inputs.

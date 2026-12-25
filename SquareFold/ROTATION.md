# Averaging the actual local scores over every cut

This note proves a **deterministic, input-dependent lower bound** for
the polynomial algorithm [ledger.py](ledger.py) on arbitrary square HP
words. Its corollary gives three eighths except with exponentially small
probability on independent letters of any fixed H probability \(p>0\).
For fair letters the limiting guaranteed fraction is at least
\(16947/32768=0.517181396484375\). The probability is over the input.
The algorithm is deterministic. A random-input theorem leaves open the
required guarantee on every word.

## Local scores

Use the balanced H selection and geometry of [LEDGER.md](LEDGER.md)
and retain all letters in the actual walk. Use the four long-gap labels
0 through 3 in that note. Split the short label into 4 for HPH and
5 for HHH. The two labels have identical motion rules. In the
height-two rise only, label 5 gives an H on the middle row. It
therefore contributes to the possible **cross** edge on that row,
although neither backbone edge along its own arm scores. In detail,
if the markers \(y,z\) for the two long-side loops are defined to
be zero for short gaps, the bonus is
\[
            y+z+(y+[a=5])(z+[b=5]).
\]
This refinement can only increase the old guarantee. All labels use
the original word, including any H's ignored in choosing the rungs.

For ordered pairs of consecutive gaps \(a,b\) on the forward arm
and \(c,d\) on the backward arm let
\(G(a,b;c,d)\) be the maximum bonus over their two transitions
starting and ending with both rays clear, allowing any legal
intermediate mask. This is the two-step table of the arm lemma
with the additional label. Each move has bonus at most three, so
\(0\le G\le6\).

## The deterministic product bound

Let \(m\ge2\) be the minority count. The balanced selection has \(m\)
retained H's of each parity. Sort each parity clockwise, and call
the lists \(X_0,\ldots,X_{m-1}\) and \(Y_0,\ldots,Y_{m-1}\).
Subscripts are cyclic. Let \(A_i\) label the gap from \(X_i\)
to \(X_{i+1}\) and \(B_j\) the gap **backward** from \(Y_j\)
to \(Y_{j-1}\). Write \(N_{ab}\) for the histogram of
\((A_i,A_{i+1})\) and \(M_{cd}\) for that of \((B_j,B_{j-1})\).
Set
\[
       Q=\sum_{a,b,c,d}N_{ab}M_{cd}\,G(a,b;c,d).
\]
Let \(T\) count the retained covalent HH edges. Then the algorithm
obtains score
\[
 V\ \ge\ \left\lceil
 \frac{2m^2+Q-24m-2T}{4m}
 \right\rceil
 \ \ge\ \frac m2+\frac{Q}{4m}-7 .
\]
Thus for example \(Q\ge m^2+31m\) suffices for \(3/8\) with no
additive loss since \(\mathrm{OPT}\le 2m+2\).
The exact boundary correction below often works earlier.

### Proof

For each cut \(t=0,\ldots,2m-1\) of the circular retained H list,
take the next \(m\) symbols as the first half. Match all its X's
in forward order with all Y's of the other half in reverse order.
There are equally many. The solver uses \(m\) cuts and both
orientations, giving the same drawings up to reflection, arm exchange
and reversal of traversal.

Every ordered pair \((X_i,Y_j)\) occurs **exactly once** across
these lists of rungs. Indeed let \(I(t),J(t)\) count X's and Y's in
the first \(t\) retained positions, continuing cyclically for the
second lap. The pairs have indices
\[
   i=I(t)+r,\qquad j=J(t)-1-r\pmod m,
   \qquad 0\le r<I(t+m)-I(t).
\]
Thus \(i+j=t-1\bmod m\). There are two possible cuts for given
indices, separated by \(m\). Their first halves partition the
X's, and taking the one containing \(X_i\) forces \(Y_j\) on the
other side by the formula. This proves the assertion, including
the \(m^2\) total rungs and \(T\) total covalent deductions.

For a list of \(q\) rungs, use the two groupings of transitions in
the forward direction only. Their combined rung count is \(2q\).
Every consecutive pair of transitions occurs together in one
grouping, earning \(G\). An initial singleton uses \(F\), the best
bonus starting and ending clear. A terminal singleton uses \(E\),
the best starting clear with arbitrary output mask. For just one
transition take these two singleton choices. For no transitions
the bonus is zero.

Sum the two scores over all cuts. If every rung began two further
transitions in cyclic order, the sum of their \(G\) values would
be exactly \(Q\) by the ordered-pair bijection. At most the last two
rungs per cut do not begin such a pair. Write \(O\) for the sum of
the omitted table entries, so \(O\le24m\). Let \(J\ge0\) be the sum
of the singleton bonuses. The best of the \(4m\) drawings, counting
empty choices as zero, earns at least the ceiling of
\[
                 (2m^2+Q-O+J-2T)/(4m).
\]
The full dynamic program achieves at least this. Since \(T\le2m\)
the stated bound follows. [rotation.py](rotation.py) computes the
exact expression from the histograms and the two boundary rungs per
cut in linear time given the selection. Zero and one minority H have
separate immediate evaluations in the code.

## Corollary for independent letters

Let each successive letter independently be H with a fixed probability
\(0<p<1\). Write \(q=1-p\) in this section. Define the six weights
\[
  (\pi_0,\ldots,\pi_5)=(q^3,pq^2,pq^2,p^2q,pq,p^2)
\]
and
\[
    H(p)=\sum_{a,b,c,d}\pi_a\pi_b\pi_c\pi_d\,G(a,b;c,d).
\]
For every fixed \(\varepsilon>0\), except on an event of probability
at most \(C\exp(-c n)\) for constants depending on \(p,\varepsilon\),
a word of length \(n\) obtains
\[
        V\ \ge\
         \left(\frac14+\frac{H(p)}8-\varepsilon\right)
         \mathrm{OPT}.
\]
In particular \(H(p)\ge 1+2p-p^2>1\). Taking
\(\varepsilon<(2p-p^2)/8\) proves the three-eighths
inequality on the stated event of high probability.

### Frequencies

First use all H sites of a given parity in one direction in an
infinite independent sequence. Conditional on H at a specified
site, the successive gaps of that parity, divided by two, are
independent geometric random variables with success probability
\(p\). For a two-step gap the single middle letter independently
gives label 4 or 5. For a longer gap the two neighboring letters
used as marks are distinct independent sites of the other parity.
The sites used by different gaps are disjoint. Thus successive
labels are independent with law \(\pi\). We do not require
independence between the two arms.

For one parity and one label pair, the mean number of starts in
a word of length \(n\) using this infinite extension is
\((n/2)p\pi_a\pi_b+O(1)\). Going to the finite circular word
changes at most the last two starts in the reading direction.
Use zero counts for a list of fewer than two H's in this estimate.

Here is a concentration argument for those finite counts. Changing
a single letter of the given parity splits or merges one circular
gap, changing at most five ordered-pair occurrences. A letter of
the other parity can affect markers only within its one containing
gap, hence at most two occurrences. Lists of size at most two
also satisfy the five-change bound. Revealing the independent letters
one by one gives a martingale of conditional expectations with
increments bounded in absolute value by five. For a centered
increment \(Z\) conditional on the past, convexity on \([-5,5]\)
gives \(\mathbb E(e^{tZ}\mid\mathrm{past})\le\cosh(5t)
\le e^{25t^2/2}\), the latter by the power series. Iterating and
applying the exponential moment bound with \(t=\eta/25\) and
its negative gives probability at most
\(2e^{-\eta^2 n/50}\) for deviations exceeding \(\eta n\).

The same argument applies to the two H counts, each with mean
\(pn/2+O(1)\). Thus \(m\) is within \(O(\eta n+1)\) of \(pn/2\),
and balancing removes at most \(O(\eta n+1)\) surplus sites, outside
an exponentially small event. Each removal changes at most five
entries in the affected histogram, no matter how it was selected.
The original letters used as markers stay in place. A union bound
over the fixed number of entries shows that \(N_{ab}/m\) and
\(M_{ab}/m\) are within \(O_p(\eta+1/n)\) of \(\pi_a\pi_b\)
simultaneously, where the implicit constant depends only on \(p\).
Consequently \(Q/m^2\) is within \(O_p(\eta+1/n)\) of \(H(p)\).
Using the deterministic bound, \(\mathrm{OPT}\le2m+2\), and
sufficiently small fixed \(\eta\) proves the corollary.

### Exact polynomial check

In the expansion \(H(p)=\sum_{i=0}^{12}h_i p^i(1-p)^{12-i}\)
the integer coefficients in increasing order are
\[
 (1,14,89,342,883,1596,2048,1870,1201,530,153,26,2).
\]
For each of the \(6^4\) choices compute \(G\), multiply by the
four corresponding monomials and bring to degree twelve with
\(p+(1-p)=1\). [check_rotation.py](check_rotation.py) does this
with integers, comparing two move enumerators. Each
\(h_i/\binom{12}{i}\) is at least
\(1+2i/12-i(i-1)/(12\cdot11)\), the coefficient for
\(1+2p-p^2\) in the binomial basis. Nonnegativity of the basis
gives the claimed inequality. At \(p=1/2\),
\(H(p)=8755/4096\), giving \(16947/32768\) before the
arbitrarily small \(\varepsilon\) loss.

Run `python3 check_rotation.py` to verify the polynomial and
compare the boundary formula against explicit cut enumeration and
the physical output on 4,095 short words and 500 random words.

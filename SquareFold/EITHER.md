# Closing the chain with either endpoint omitted

**Theorem.** Let a linear square HP word have both ends H of
opposite index parity. Assume there is no HH and that the H's of
one parity X have pairwise index distances at least four. The
polynomial algorithm [solve.best](solve.py) achieves at least
\(3\,\mathrm{OPT}/8\) without additive loss. The H's of the
other parity Y may have arbitrary two-step clusters. Counts of
the colors can differ, and there is no size bound.

This closes the opposite-endpoint exception in [S41](CLOSING.md)
and removes the count restrictions on that case in
[S47](RECOVER.md). Other endpoint patterns and the general
square HP theorem remain open.

## Two drawings of the original word

The length \(n\) is even. In addition to the ordinary drawing,
[priced.py](priced.py) tries both of the following selections
on the original circle with no padding.

* Select all H's except the endpoint Y.
* Select all H's except the endpoint X.

Only the selection omits a site. The whole chain is drawn. In
either case the omitted H has a P next to it on the linear chain.
Hence any advance between selected H sites across the seam has
length at least three. In particular an even one has length at
least four. No two-step cluster is created across the seam, and
there is no new X spacing below four. These are exactly the seam
conditions in the [two-direction proof](FLOOR.md#available-moves).
Thus with maximum weighted matching value \(W\) on the selection,
the construction gives \(\lfloor W\rfloor\) noncovalent contacts
between selected H sites. The seam edge itself joins the omitted H
to the other endpoint, so opening the circle at that edge gives a
distinct additional contact. The total is at least
\(1+\lfloor W\rfloor\). If there are no pairs, the rectangle with
sides 1 and \(n/2-1\) realizes the seam edge. We have \(n\ge4\).

## The two inequalities complement each other

The [small-count theorem](UNIVERSAL.md) covers smaller parity
count through 16. The [one-endpoint argument](CLOSING.md#keeping-one-endpoint-while-closing-the-chain)
already covers unequal counts and every residue except
\[
                x=y=m=4k+1,\qquad m\ge17.
\]
We prove this case without using the saturation obstruction.
The [degree bound](SPARSE.md#parity-and-ends) gives
\(\mathrm{OPT}\le2m+1\), so \(3k+2\) contacts suffice.

Write \(s\) for the number of disjoint two-step pairs in the
Y list, obtained by pairing from the start of each cluster. Write
\(t\) for this count after omitting the endpoint Y. We have
\(s-1\le t\le s\) because only an end of a cluster can be removed.
Denote by \(W_Y,W_X\) the matching values when omitting the
indicated endpoint. These values are half-integral. It suffices
to have **either one strictly greater than \(3k+1/2\)**.

In the notation of [the recovery theorem](RECOVER.md), \(A\) counts
X's, \(B\) counts partner units (one per pair or singleton), and
\(P=A-B\) counts plain slots. For \(a\) X sites and \(y\) Y sites
forming \(j\) pairs, its weighted bound at \(a>y-j>0\) reads
\[
 W\ge\frac{3y}{4}
    +\frac{(a-y)(3y/4-j)+3E/4}{a},
 \qquad E\ge\frac{P(A-P)}{A}.
\]

Omitting Y gives \(A=m\), \(P=t+1\), and
\[
            W_Y\ge\frac{3m}{4}-\frac t m+\frac{3E_Y}{4m}.
\]
Thus \(3E_Y>4t-m\) suffices. If \(s<m/4\), this already holds.
Assume from now on \(s\ge(m+3)/4\).

Omitting X instead gives \(A=m-1\), \(P=s-1\), and
\[
          W_X\ge 3k+\frac{s-3/4+3E_X/4}{m-1}.
\]
Thus \(3E_X>2m+1-4s\) suffices. In both applications
\(A>B>0\). If neither strict test held we would have
\[
       3(E_Y+E_X)\le m+1+4(t-s)\le m+1.                            \tag{1}
\]
But \(s\le(m-1)/2\), so
\[
 \frac m4\le t+1\le\frac{3m}4,\qquad
 \frac{m-1}4\le s-1\le\frac{3(m-1)}4 .
\]
In each row \(P(A-P)/A\ge3A/16\) throughout this interval.
Consequently
\[
        3(E_Y+E_X)\ge\frac{9(2m-1)}{16}>m+1
\]
for \(m\ge17\), contradicting (1). This proves the result.

The two matchings and the drawing tables take quadratic time in
the word length. Both are tried directly, so no estimate of the
optimum or saturation test is needed by the algorithm.

## Checks

Run `python3 check_either.py`. The test enumerates the permitted
words and X choices through length 22. It also generates 800 longer
instances in the critical residue, including the previously open
counts \(m=169,s=74\). An independent index-pair recount of 17,836
closed walks checks the endpoint edge and the score on the selection
separately. Omitting X won strictly in 2,065 comparisons and omitting
Y in 5,561. The minimum seam distance of three occurred 3,362 times.
The numerical sum comparison also passed 1,561,238 combinations
of \(m,s,t\) through \(m=5000\). These tests supplement the proof,
which relies on the computer-assisted two-direction theorem.
No external review or formal verification is claimed.

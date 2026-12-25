# The last contact with unrestricted flanks

**Theorem.** Consider a linear HP string on the ordinary square
lattice with no HH. Append four P's if its length is even and
five if odd. Choose one index parity as X, the other as Y.
In the cyclic list of H sites, between consecutive Y sites allow

* any number of X sites with all successive gaps at least four, or
* exactly two X sites at distance two.

In one such interval we also allow a longer X run with a single
gap of two at either end and all other gaps at least four. There
is no additional restriction on the Y sites or the flanks. If
either choice of parity works, [solve.best](solve.py) constructs
an injective unit-step walk with both ends free and at least
\(3\,\mathrm{OPT}/8\) nonconsecutive H–H contacts.

This closes **every full-list case** of [S69](SIDE.md). The
remaining issue for that class was one contact at two minority
H ends. The argument uses two new inequalities on nested matchings.
It does not require rounding up the weight of a fixed plan.

On arbitrary words, the same condition on a nonconsecutive
**selection** of H sites of unequal counts \(x,y\) with minimum
\(m\ge17\) guarantees \(\lceil3(m+1)/4\rceil\) contacts.
The entire original word is drawn. In particular, if ignoring
one or more majority sites leaves this condition and the counts
are still unequal, the conclusion holds against the original
optimum by the degree bound. For original minimum at most 16 use
[S16](UNIVERSAL.md). The unrestricted problem remains open.

## One more pair at the half boundary

On the circular token list write \(A\) for the number of centers,
\(B=s+\ell\) for the partners, of which \(s\) are heavy S's and
\(\ell\) light L's. Assume \(A>B>0\). Maximize cardinality \(F\)
and weight \(H\) independently, paying four per X–S and three per
X–L in half-contact units. Use the two readings in
[S61](SURPLUS.md#the-two-readings). Each row has \(A\) slots.
A plain slot is an X. Each marked slot ends with its partner and
contains zero or more X's before that partner. A run of \(t\)
marked slots contains exactly \(t\) X's, with at least \(j\) X's
in the first \(j\) slots.

**Lemma 1.** If \(F\le\lfloor A/2\rfloor\), every marked run in
either reading has length at most \(F\).

Suppose a run has at least \(F+1\) slots. Take its last \(F\)
slots, and write R for the partner immediately before them.
This suffix contains at most \(F\) X's by the prefix property.
If at least \(F+1\) X's are outside, use those against R followed
by the suffix partners in reverse matching order. All the exterior
X's occur before R when cutting just after the suffix.

The only remaining case has \(A=2F\) and exactly \(F\) X's in
the suffix. The prefix through R is balanced. The first suffix
slot must therefore start with an X. Match R to this X and match
the exterior X's to the suffix partners in reverse order. The
retained cyclic order is
\[
           X^F,\ R,\ X,\ (\text{partner})^F .
\]
This gives \(F+1\) nested pairs in both cases, a contradiction.

Let \(v_i,u_j\) be the run lengths of the two rows and write
\(C=\sum_{i,j}\min(v_i,u_j)\). As in [S63](SHARPEN.md), for
any common run cap \(B/2\le f\le B\), put \(q=B-f\). Concentrating
each row to \(f,q\) minimizes \(C\), since the sum of minima
against a fixed row is concave in each length. Thus
\[
                C\ge B+2q .                                      \tag{1}
\]
We can now take \(f=F\) even at equality in Lemma 1, since S63
gives \(F>B/2\). In particular S61's cardinality inequality yields
\[
 F\ge\min\left(\lfloor A/2\rfloor+1,\
             B-\frac{B(B-1)}{2(A+1)}\right).
\]
The added one in the cap is useful even when the bound is rounded
to an integer.

## Heavy partners recovered in several shifts

Put \(Q=2A(4B-\ell)-4B^2+\ell^2\). Let \(M\ge0\) be the number
of [S50](RANKS.md) comparisons of an S to a strictly lower rank
L on the opposite row.

**Lemma 2.** Under the common run cap \(f\) above,
\[
           2AH\ \ge\ Q+M+4B+8(B-f)-2\ell .                        \tag{2}
\]

For a chosen ordering of the readings V,U define
\[
 \Delta(V,U)=\sum_{\text{S in V of rank }h}
                        \#\{j:u_j\ge h\}.
\]
For each such S and U run align the start of its V run with
the start of the last \(h\) marks of that U run. The
[S61 construction](SURPLUS.md#the-extra-pair) keeps both partners
in the S column. Before recovery the deduction there was four.
Indeed the U mark has rank at least \(h\), so the S in V cannot
have received a strict-rank rebate against an L. Nor is this a
double L. All these recoveries are distinct by shift and column.
We may add one beyond the ordinary three for **each** event,
giving
\[
                 2AH\ge Q+M+3C+\Delta(V,U).                       \tag{3}
\]
Ordering V to have the smaller longest run gives
\(\Delta\ge s\) as in S63. This proves (2) if \(q=0\).

Now \(q>0\) and both rows have at least two runs. Sort each
length list in decreasing order. If one row has at least three
runs of length at least \(q\), concentrate the other to \(f,q\).
This gives \(C\ge B+3q\), hence
\(3C+s\ge4B+9q-\ell\), sufficient. Otherwise order the rows so
that \(v_2\le u_2\), without requiring \(v_1\le u_1\). Write
\[
 t=\sum_{j\ge3}u_j,\qquad
 K=\sum_i\big(\min(v_i,u_1)+\min(v_i,u_2)\big).
\]
Every tail length \(u_j\le q\) contributes at least \(2u_j\)
to \(C\) by concentrating V. Also \(K\ge B+2q-t\).

* If \(v_1\ge u_1\), then \(K=B-t+2(B-v_1)\).
* If \(u_1\ge v_1\ge u_2\), then \(K=B+u_2+B-v_1\), with
  \(u_2=B-t-u_1\ge q-t\).
* If \(v_1\le u_2\), then \(K=2B\).

For each of the first two U runs, at most \(\ell\) of the
contributions counted by \(K\) come from L's in V. Thus
\(\Delta(V,U)\ge K-2\ell\). Using (3),
\[
  3C+\Delta(V,U)\ge4K+6t-2\ell
                 \ge4B+8q+2t-2\ell .
\]
This proves (2).

## Application when centers are the minority

Use [S69](SIDE.md#selection-and-arithmetic) with \(x=A=m\),
\(y=m+d,\ d\ge1\). We show \(2H>3m+4\) for **every even**
\(m\ge2\). This suffices for the missing residue \(m=4k+2\)
since it gives \(H\ge6k+6\). For \(B\ge m\) use S63 as in
S69. Otherwise \(P=m-B>0,\ s=d+P,\ \ell=m-d-2P\).

If \(F>m/2\), then \(H\ge3F\ge3m/2+3\). Otherwise Lemma 1
permits \(f=m/2\). Compared with the S69 estimate from \(3B+s\),
equation (1) adds at least \(3(m-2P)\) to the right side of
the inequality for \(2mH\). Thus
\[
  2mH-(3m+4)m
  \ \ge\ 2m+(4d-8)P+d^2+d>0 .
\]
Indeed \(d\ge1\) and \(2P\le m-d\). This proves the claim.

## Application when centers are the majority

The only remaining S69 case is \(y=m=4k+2\ge18,\ A=m+1\).
Suppose \(H\le H_0=3m/2+2=6k+5\). By S69 we need
\(3\ell\le m+4\). Also \(\ell\) is even. If \(\ell=0\),
S63 gives \(2H\ge3m+3\) while \(H\) is divisible by four.
This excludes \(H\le H_0\), since \(H_0\) is odd. Hence
\(\ell\ge2\).

The maximum cardinality matching gives \(4F-\ell\le H_0\).
Since \((m+4)/3<(m+4)/2\), we have \(4F<2m+4\) and
\(F\le m/2=\lfloor A/2\rfloor\). Apply both lemmas with
\(f=F,\ B=(m+\ell)/2\). Since \(H_0+\ell\) is odd,
\(4F<H_0+\ell\), and (2) gives
\[
  2AH-Q \ge 12B-8F-2\ell
       > 12B-2H_0-4\ell =3m+2\ell-4 .
\]
But \(2AH_0-Q=3m+4-2\ell\le3m+2\ell-4\). This contradiction
proves the required gain.

## Algorithm and checks

[side.bound](side.py) raises the S69 floor at \(m=4k+2\ge18\)
to at least \(3k+3\) in both cases just proved. For fixed \(x\)
this is constant over all \(y>x\) when it applies. An increase
at \(y=x-1\) is also safe since the old floor at \(y=x=4k+3\)
already reaches \(3k+3\). The monotonicity needed by the
quadratic selector is preserved. The actual matching and
drawing algorithms are unchanged. On full lists with unequal
counts use \(\mathrm{OPT}\le2m+2\). For equal counts the seam
argument in S69 covers the only case requiring an extra contact.

Run [audit_heavy.py](audit_heavy.py) and the C++ replay in
[STATUS](STATUS.md). Python constructs the boundary witness in
both readings of binary words through length 16, using the
exterior option 52,732 times and the internal pair 5,332 times.
It checks the weighted ledger on 97,816 shifts of 8,460 words,
then tests 181,720 pairs of integer partitions with 3,199,662
choices of light count, placing the L's adversarially in each
row. It checks 391,230 majority and 937,360 minority count
cases plus 261 physical walks with both ends on the minority
parity. Among 621 values of \(m=18,22,\ldots,2498\), 616
gain at least one contact over the previous numerical minimum
at \(x=m+1,\ y=m\).

The independent [C++ program](audit_surplus.cpp) works directly
on uncompressed circles, with no rank or run computation. It
enumerates 401,947 binary necklaces through length 22 and
4,181,902 ternary necklaces through length 16. It checks the
new weighted inequalities at all 22,726 applicable run caps
\(F\le\lfloor A/2\rfloor\) with \(A>B>0\). The selector and
physical drawing tests of [S69](SIDE.md) pass as well. These
are computational checks in addition to the proofs. External
review and formal verification are pending.

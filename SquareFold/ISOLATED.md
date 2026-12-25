# Three eighths with a bounded number of isolated H sites

Here an isolated H is a maximal **linear** block of exactly one H,
so it has no H as an immediate backbone neighbor. This definition
allows an isolated H to belong to HPH. Count H sites at the
two ends by the same rule. Let \(a=m+d\ge m\) be the two
H counts by index parity, \(p,q\) their respective numbers of
isolated sites, and \(s=p+q\).

**Theorem.** There is a deterministic polynomial algorithm for
ordinary square HP folding with score at least \(3\,\mathrm{OPT}/8\)
whenever
\[
                s\ \le\ \left(2-\frac{2\sqrt6}{3}\right)m-10 .     \tag{1}
\]
The coefficient is about 0.367. Another sufficient condition is
\[
                      m\ge277,\qquad 3s\le m .                    \tag{2}
\]
There is no assumption about the distribution of the isolated H's,
the lengths of the other H blocks, the P runs, the parity imbalance
or the free ends. In particular arbitrarily long parity runs and
arbitrary mixtures of HH, HHH and HPH are possible.

More precisely for \(m\ge1\) the following integer test suffices,
where \(e=d+q-p\).
\[
 \begin{split}
 \Phi={}&4m^2-12ms+3s^2-104m+36s-36\\
        &+(16m-6s-52)d+3d^2+4e^2>0.                              \tag{3}
 \end{split}
\]
This is a sufficient test only. At \(m=0\) the optimum is zero.
The [small-count theorem](UNIVERSAL.md) works through \(m=16\)
regardless of (3).

## Inventory of blocks

Use the notation and [product theorem](MARKED.md). X is the parity
with \(a\) H sites and Y the parity with \(m\). Let \(b\) count
blocks of at least two H's. Each such block contains both colors,
and the sites of a given color within it form a single chain of
two-step T gaps (HHH). Thus the two counts of T gaps are
\[
           t_X=a-b-p,\qquad t_Y=m-b-q,\qquad e=t_X-t_Y.
\]
The number \(u\) of consecutive HH edges is \(t_X+t_Y+b\).
Each nonsingleton block contributes at most one to the absolute
difference of its parity counts, so \(|e|\le b\).

Write \(J_X,J_Y\) for the counts of doubly marked **long** gaps
in the two lists. Let \(I\) count covalent XY edges in the original
forward order and \(J\) the YX edges, so \(I+J=u\).
For X forward the long first marks number \(I-t_X\) and the long
last marks \(J-t_X\), since a T accounts for one of each. For Y
backward the corresponding counts are \(I-t_Y,J-t_Y\).
The credit table therefore gives exactly
\[
 K=2(I-t_X)(I-t_Y)+2(J-t_X)(J-t_Y)
       +t_Xt_Y+2t_XJ_Y+2t_YJ_X.
\]
The first two terms sum to \(b^2-e^2+(I-J)^2\). In particular
\[
                K\ge b^2-e^2+t_Xt_Y+2t_XJ_Y+2t_YJ_X.             \tag{4}
\]

## Charging overflows to isolated sites

The cyclic overflow counts satisfy
\[
   P\le\min(p,d+q+J_X),\qquad Q\le\min(q,p-d+J_Y).               \tag{5}
\]
For the second bound in each minimum, overflows can occur only
on unmarked long gaps. Even including short HPH gaps the count
on X is \(a-t_X-(u-2t_X)+J_X=d+q+J_X\), by inclusion-exclusion
on the long marks. The Y count is obtained the same way.

For the first bound, write the increment on a gap as at most
one minus the number of incident covalent HH edges inside it.
This holds for all long gaps and T's with equality and also
holds for HPH. On any interval of \(k\) gaps each of the \(k-1\)
intermediate sites that is not isolated contributes at least one
such edge, distinct for distinct sites of this parity. Thus its
sum is at most one plus the number of intermediate isolated sites.

For a direct cyclic argument, begin just after any counter value
of zero and traverse a full period. Between a zero and the next
zero (or the end), up to the last overflow, lower clipping never
occurs. If that part has \(r>0\) overflows its sum is \(2+r\),
since the final counter is two. It has at least \(1+r\) isolated
intermediate sites by the interval estimate. Different parts use
disjoint sites. If the counter is never zero, lower clipping never
occurs and the full-period increment sum is the overflow count.
Every nonisolated site contributes at least one incident edge over
the period, so that sum is at most the isolated count. This
proves both remaining bounds in (5).

## Compensation between the two costs

The joint overflow deduction is \(D=mP+aQ-PQ\).
Replacing \(P,Q\) by \(p,q\) can only increase it. We will use the
stronger inequality
\[
       2t_XJ_Y+2t_YJ_X+mp+aq-pq-D\ \ge\ 2e^2.                  \tag{6}
\]
Suppose \(e\ge0\). By (5), \(q-Q\ge(e-J_Y)_+\). Keeping \(P\)
at most \(p\), the saving in the deduction is at least
\[
                (a-p)(q-Q)\ge(b+t_X)(e-J_Y)_+.
\]
Both \(b\) and \(t_X\) are at least \(e\), so this is at least
\(2e(e-J_Y)_+\). The term \(2t_XJ_Y\) supplies at least
\(2eJ_Y\). If \(e<0\), interchange the colors, using
\(p-P\ge(-e-J_X)_+\) and \(m-q=b+t_Y\). This proves (6).
In particular a large difference in the number of T's cannot
cause both a large credit loss and a large overflow deduction.

## The integer comparison

Put \(z=(a+m-s)/2\). Then \(t_Xt_Y=(z-b)^2-e^2/4\),
\(u=2z-b\), and \(mp+aq-pq=ms-(s-d)^2/4+e^2/4\).
From (4) and (6) we obtain
\[
 K-D-6u\ge
     b^2+(z-b)^2+6b-12z-ms+\frac{(s-d)^2}4+\frac{e^2}2
 \ \ge\
     \frac{z^2}{2}-9z-\frac92-ms+\frac{(s-d)^2}4+\frac{e^2}2.     \tag{7}
\]
The last step minimizes the quadratic at \(b=(z-3)/2\) over all
real values.

Let \(h=a+m\), and \(G=\lceil3U/8\rceil\) for the original
[degree bound](SPARSE.md#parity-and-ends). From \(U\le2m+2\)
one gets \(2G-1\le 3m/2+2\) by the four residues of \(m\).
Apply [the product bound](MARKED.md) using \(4u\) for missed
credit, then (7). The score \(V\) satisfies
\[
 \begin{split}
 2h(V-G+1)
 &\ge 3am-(2G-1)h+K-D-6u\\
 &\ge 3am-(3m/2+2)h+
       \frac{z^2}{2}-9z-\frac92-ms+\frac{(s-d)^2}4+\frac{e^2}2\\
 &=\Phi/8 .
 \end{split}
\]
A positive right side gives \(V\ge G\) by integrality, proving (3).

In (1) and (2) one may assume \(m\ge17\). For \(0\le s\le0.37m\)
the coefficient of \(d\) in (3) is positive, and the part independent
of \(d,e\) decreases with \(s\). At the upper endpoint of (1)
that part is \((16\sqrt6-32)m-96>0\). At \(s=m/3\) it is
\(m^2/3-92m-36\), positive from \(m=277\) onward. This proves
both simpler statements.

## Verification

The algorithm is [marked.py](marked.py). Its proof with independent
finite replay is in [MARKED.md](MARKED.md). The implementation
[solve.best](solve.py) includes this candidate, apart from an early
exact return on the specified three-arm family.

[check_isolated.py](check_isolated.py) tests the identities and
inequalities on 34,915 strings, including all strings with both
parities of H through length 14. The tests include 8,717 cases
with positive overflow cost, 16,478 with unequal T counts, and
2,810 passes of the scalar test. The final polynomial expansion is
also checked by exact interpolation using three values of each of
its four variables, sufficient since it has degree at most two
in each. These tests supplement the general proof.

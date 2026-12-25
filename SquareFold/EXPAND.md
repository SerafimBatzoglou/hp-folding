# Recovering contacts inside long H blocks

For each maximal linear H block of length \(l\) give it the value
\[
 f(1)=0,\qquad f(2)=1,\qquad f(3)=0,\qquad
 f(4+2k)=k-1,\quad f(5+2k)=k-2\qquad(k\ge0).
\]
Define
\[
      B(w)=\sum_{\rm blocks} f(l)-\#\mathrm{HPH},
\]
counting overlaps. Let \(m\) be the smaller H count by index parity.

**Theorem.** The polynomial construction [expand.py](expand.py)
produces a free-ended square-lattice fold with score \(S\) satisfying
\[
                        4S\ge 3m+B(w)-7.                           \tag{1}
\]
In particular \(B(w)\ge10\) suffices for the exact three-eighths
guarantee by \(\mathrm{OPT}\le2m+2\). One can also compare the rounded
bound below with \(\lceil3U/8\rceil\) for the [degree bound](SPARSE.md#parity-and-ends).

The [earlier inventory](LEDGER.md) assigns \(3-l\) at lengths
\(l\ge4\). This result gains three units of inventory per additional
pair of H's beyond lengths four and five. It places no restrictions
on the other blocks, their order, the P gaps or the free ends.
The condition on \(B\) can still fail by a linear amount.

## Balance and shorten

In the surplus parity choose as many odd blocks beginning in that
parity as the surplus. There are enough since an odd block contributes
one unit of its first parity to the difference and an even block
contributes zero. Temporarily label the first H of each chosen
block P, giving \(w_0\). Shortening odd lengths at least three
increases the value by one and removing a singleton costs zero.
No new HPH is created by removing a boundary H. Thus
\(B(w_0)\ge B(w)\). Restoring these labels at the end preserves
all contacts. When \(m=0\) a straight walk suffices.

For every block of length \(4+2k\) or \(5+2k\) with \(k>0\),
temporarily remove \(2k\) H's just after its second H. Call these
blocks shortened. In the resulting base word \(v\) they have length
four or five. We keep the original indices of retained H's. Their
parities are unchanged, and each parity now has \(M=m-\sum k\)
sites. We have
\[
              B(v)=T-2A-P,\qquad B(w_0)=B(v)+\sum k,
\]
where \(T,A,P\) count HH, HHH and HPH in \(v\). Indeed no P gaps
have changed and every base block has length at most five.

Use the even circle with the usual padding of two or three P's.
Split the circular **H list** of \(v\) into two halves of size \(M\)
at opposite boundaries. A boundary has rank equal to the number of
retained H's before it, modulo \(2M\). In each shortened block
forbid the boundaries after its first and third H. Call the
boundary after the second its center.

## A choice of boundaries

Require neither boundary to be forbidden. Among such splits, maximize
\[
             g=-3c+2a+p,                                         \tag{2}
\]
where \(c,a,p\) count occurrences of HH, HHH, HPH respectively
in \(v\) with sites in both halves (count H sites only).
An HH boundary contributes \(-3\) plus two per neighboring
HH edge. A boundary across a single P contributes one, with
the padding seam contributing zero. No triple can cross both
boundaries, since that would require \(M=1\) and there would
be only two H's.

**Claim.** An allowed split exists with \(g\ge-3\).
Call the boundaries between distinct linear blocks, the seam
after the final H, and all centers preferred. With \(R\) blocks
and \(b\) shortened ones, there are \(R+b\) preferred and \(2b\)
forbidden boundaries. If \(R>b\), at least one preferred boundary
has a nonforbidden opposite. For \(R=b\) write \(C\) for the
preferred set. The forbidden set is then \(C+1\). Failure would give
\(C+M=C+1\) by equal sizes. Thus \(C\) would be invariant under
addition of \(M-1\), whose orbits modulo \(2M\) have size at
least \(M\) since \(\gcd(M-1,2M)\le2\). But \(|C|=2b\le M\),
with equality only if every block has length four in the base.
Then \(M=2b\) is even, the gcd is one and the orbit has size
\(2M\), a contradiction.

Using the resulting split, a preferred boundary between blocks or
at the seam gives \(c\le1\). A center crosses two HHH triples, so
even if \(c=2\) we have \(g\ge-6+4\). This proves the claim.

## Two orientations

Use all even H's in the first half against all odd H's in the second
in reverse order. Use the opposite choice of parities for a second
drawing. The two counts in each drawing agree by balance, and the
rung counts add to \(M\). Select the rungs by the retained indices
but draw the **full word** with all omitted residues in place.

First account for the base gaps using the [arm lemma](LEDGER.md#1-a-local-weight-that-adds-over-transitions).
A short gap has weight \(-2\). A longer one counts its two interior
end marks. Over both drawings, each HH edge internal to a half
offers two marks, one from each endpoint. The forward mark can
be absent for lack of another site of its color only at the last
color change of that half, and the backward one only at its first.
This loses at most four marks overall. Each internal HHH suppresses
two marks and costs two in weight. Each internal HPH costs two.
The sum of base gap weights is therefore at least
\[
                 2(T-c)-4-4(A-a)-2(P-p).
\]
Only crossing HH edges can give covalent base rungs, each in at
most one drawing. For a drawing with \(q\) rungs the arm lemma
gives four times the score at least \(6q-2\) plus gap weights
less four per covalent rung. This holds also for zero rungs
with a straight walk. The sum of the two lower bounds in the base
is consequently
\[
                       6M+2B(v)-8+2g.                              \tag{3}
\]

## Drawing the removed pairs

We show that for each shortened block the right side of (3) gains
\(8k\) on the full word. We use the arm lemma on the actual
advances, so there is no need to stretch a chosen base drawing.
The padding length is unchanged. Number the first four H's of
the base block 1 through 4.

**Internal case.** If the center is uncut, these four H's belong
to one half. The two orientations use the gaps \(1,3\) and \(2,4\)
respectively, up to reversal. Only these advances in the two drawings
contain the insertion. Each used to be short and now has length
\(2+2k\), all H's, of weight two. The two weight increases give
eight in (3).

In addition each drawing gets at least \(k-1\) actual contacts
beyond the move bonuses on this advance. To see this use the paths
in [strip.py](strip.py) and [ledger.py](ledger.py).

* In a slide or a height-two rise the parallel parts of the
  excursion have \(k+1\) aligned positions. One is the turn edge
  of the chain. Of the \(k\) remaining edges at most one is used
  by the same-arm mark bonus.
* In a height-four link the excursion on levels one and two has
  width \(k-1\), supplying \(k-1\) noncovalent contacts. The
  credited bonuses of the link are across the arms.

These counts hold on either arm and in either reading. They use
edges within this advance, disjoint from rungs and all other
bonuses. Thus the gain is at least \(8+8(k-1)=8k\).

**Center case.** The two halves contain \(1,2\) and \(3,4\)
at their adjacent ends. One drawing closes this boundary from
2 to 3, the other from 1 to 4. Both have a rung here. An all-H
U of odd length \(2j+1\) has exactly \(j\) noncovalent contacts
between its columns, **including** the rung when \(j>0\).
The turn is covalent. The lengths of the two caps change from
1 and 3 to \(2k+1\) and \(2k+3\), so each gains \(k\) contacts.
For the length-one base cap the new rung removes its covalent
deduction. For the other cap the old rung was already credited.
The other new edges are strictly inside the cap. Even with only
one rung there is no double count, since two centered boundaries
would put at least two sites of each parity in each half.
Again the gain in (3) is \(8k\).

The forbidden boundaries ensure these cases exhaust the possibilities.
Other advances keep their base weights or improve when original labels
are restored. The geometry and injectivity of the strip with U caps
apply unchanged. Removing the padding leaves a linear unit-step walk.
Take the better drawing. By (3),
\[
   8S\ge6M+2B(v)-8+2g+8\sum k,\qquad
   4S\ge3m+B(w_0)-4+g .
\]
This proves (1). The cut scan, balancing, four-mask move optimization
and traceback take linear time in word operations, using a stable
two-class partition to prefer nonsingleton blocks when balancing.
The implementation uses a binary sort key for that partition and
hash sets for site counts. A polynomial worst-case time bound suffices.

## Checks

Run `python3 check_expand.py`. The independent contact count uses
index pairs on the literal walk. It checks all permitted cuts on all
32,767 words through length 14 and on structured larger examples.
Further random tests exercise the optimizing cut. Across 34,627
words there are 79,149 splits, 158,298 drawings, 15,540 internal
and 5,053 centered restorations, including 701 splits centered at
both ends. A separate local check covers 11,259 moves with one or
both advances expanded, and 400 all-H caps. These checks supplement
the argument and do not constitute formal verification.

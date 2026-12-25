# Fixed blocks for the three-quarter proof

[Reduction.lean](HP3D/Reduction.lean) verifies the implication
from four specific propositions to [the final target](HP3D/Target.lean).
The [proof map](README.md) tracks the status of these obligations.
It changes the choice of scale and the implementation of the search.
The estimates that suffice for this approach are drawn from
[the original argument](../THREE_QUARTERS.md).

## Blocks that compose

Use one FCC step per letter. The first step is from a virtual origin
and is omitted from the actual output. For a list of steps, the
position of letter \(i\) is the sum of the steps through \(i\),
starting at zero. A bridge is a self-avoiding list whose occupied
heights are all strictly above zero and at most the final height.
Height at \((X,Y,Z)\) is \(Y+Z-X\), twice the vertical coordinate
in the oblique basis. Appending two bridges puts their sites in
disjoint height intervals. It preserves all contacts within each
and adds the budgets for straight runs. This includes the empty
bridge. See [Path](HP3D/Path.lean) and [Join](HP3D/Join.lean).

Write a nonempty H chain as its leading P tail followed by letters
\(H P^{a_i}\), and remove the terminal tail by setting the final
entry to zero. Thus each block in this convention has one entry
per H. Let \(g,r,l\) count the positive entries, groups of positives
and entries at least two. Charge a block of \(h\) H's
\[
          P=29380h+5876-2926g-4338r-4464l .
\]
On the full list, with terminal entry zero, the k=11 signed HALO
estimate gives \(5876\,\mathrm{OPT}\le P\). The exact identity
needed here is proved in [Charged](HP3D/Charged.lean).
The upper-bound obligation is
\(57l\le1469\,\mathrm{deficit}+69r+12g\) for every core fold.

At a cut \(g,l\) are additive, and at most one group merges.
Thus \(P(ab)+1538\le P(a)+P(b)\), even with a nonzero final
entry in the left block. For a fixed integer \(k\), maximize
the score \(V\) over bridges with at most \((k+1)h\) straight
runs. The all-vertical bridge shows that the maximum exists.
For \(G=23504V-3P\) we get
\[
              G(ab)\ge G(a)+G(b)+4614.
\]
These facts are proved in [Blocks](HP3D/Blocks.lean).

## A finite uniformity argument

Before cutting a word, attach a fixed finite collection of \(D\)
binary marks at every H. The choice may inspect the whole word.
Allow every contiguous substring with its inherited marks. Fix
\(q>0\), a base length \(b>0\) and a tolerance \(\epsilon>0\).
Take a block of size \(bq^{n+1}\) and split it into \(q\) equal
children. Call it uniform if each child's rate in each mark differs
from the block mean by less than \(\epsilon\).

The local hypothesis asks that all such uniform blocks satisfy
\(10G/h\ge1\). It suffices to prove this when the child size is at
least \(b\). This requires a surplus of \(1/235040\) contacts per H
above three quarters of the price in contact units, including the
fixed end charge. The earlier limiting comparison reserves
\(1/100000\) before boundary and discrepancy errors. It remains to
bound those errors and exhibit the required bridges.

Let \(A=10G/h\), let \(r_j\) be the frequency of mark \(j\),
and put
\[
                     W=(D+1)A-\sum_j r_j^2 .
\]
The child average of \(A\) is at most the parent value. The mean
of a mark over the children equals its parent value, so
\[
      \sum_i W_i+\sum_{i,j}(r_{ij}-r_j)^2\le q W .
\]
If \(W\le0\), uniformity is impossible since it would give
\(W\ge1\). Some squared deviation therefore costs at least
\(\epsilon^2\), and some child has \(W_i\le W-d\), where
\(d=\epsilon^2/(q+1)>0\). Iterate down the tree. At the leaves
we have \(A\ge-1057680\) even from the trivial score zero.
Thus \(W\le0\) is impossible at heights \(n\) with
\(nd>(D+1)1057680+D\).

It follows that a **single fixed size** \(M=bq^n\) works on all
unmarked lists of that size. Every such list admits a marking,
and \(W>0\) implies \(G>0\). No computation of the marks or the
energy is required of the folding machine. See
[Energy](HP3D/Energy.lean), [Subdivision](HP3D/Subdivision.lean)
and [Fixed](HP3D/Fixed.lean).

## From a fixed size to all lengths

[Stack](HP3D/Stack.lean) uses any maximizing bridge for each
successive group of \(M\) H's, and a straight path on the final
\(s<M\) entries. After \(t\) full groups the score gives at least
\(4614t-88140s-17628\) in units of \(G\). This is nonnegative
when the total H count is at least \((20M+4)M\). Add the two
terminal P tails as vertical paths. [Large](HP3D/Large.lean)
proves the claimed comparison against every fold subject to
the stated signed upper bound and fixed-size result.

Below that threshold we use the **bounded-turns lemma**.
For each H bound there must be a uniform bound on the number
of straight runs in some optimum free-end walk. The verified
[routing proof](ROUTING.md) uses [SHELLS](../SHELLS.md), whose arbitrarily long
ladders each use boundedly many changes of direction.
The **time lemma** realizes both searches and the concatenation
on an actual polynomial-time machine. For fixed run budget \(B\)
and length \(n\), a list of \(B\) lengths in \(0,\ldots,n\)
and \(B\) directions gives at most \((12(n+1))^B\) trials,
including padding with zero lengths. Either branch uses a
fixed \(B\). [SearchTime](HP3D/SearchTime.lean) proves the
single-tape implementation with polynomial overhead.

The [completed proof](HP3D/ThreeQuarters.lean) certifies the
mathematical approximation theorem by this route. The earlier
Python solver and its tie-breaking choices are outside its scope.

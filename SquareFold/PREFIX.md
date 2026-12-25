# Certifying entire families of square HP words from a prefix

**S101.** Consider any finite linear HP word on the ordinary four-neighbor
square lattice. The fold must be an injective unit-step walk with both
ends free. Only adjacent H pairs at nonconsecutive indices score. Let
\(V\) denote the score of [solve.best](solve.py) and \(m\le M\) the H
counts on the two index parities. Put \(U=2m+1+[M>m]\).

**Theorem.** The polynomial algorithm achieves \(V\ge\mathrm{OPT}/3\)
on every word. It achieves \(V\ge3\,\mathrm{OPT}/8\) for \(m\le23\)
and, in fact, whenever \(\mathrm{OPT}\le48\). It achieves
\(V\ge35\,\mathrm{OPT}/104\) unless
\[
 \mathrm{OPT}=U\in\{54,57,60,63,66,69,72,75,78\}.
\]
Even in this list, a failure requires two H ends and a consecutive HH
pair. The list gives necessary conditions only. The algorithm does
not need to know the optimum.

The main step is the following computer-assisted absolute score bound.
The numbers do not depend on the majority count or the physical spacings.

| Lower bound on \(m\) | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Guaranteed contacts | 14 | 15 | 15 | 16 | 17 | 18 | 18 |

## 1. A projection that covers all suffixes

Append two P residues to an even word or three to an odd word and
read the resulting even cycle. Choose **any** \(j\) H sites of each
parity for \(17\le j\le23\), \(j\le m\). Record only their parities
in circular order. Physical distances between successive selected
sites can be arbitrarily large. A gap is even and at least two
between equal colors, odd and at least one otherwise.

Of all rotations, reversals and color exchanges choose the
lexicographically least binary string. It starts with zero and ends
with one. Otherwise a rotation could start with a longer run of zeros.
Color names have no geometric effect. Reversal exchanges the two
arms and reflects the drawing, with the same available moves.

Let \(P\) be a known prefix with \(a\) zeros and \(b\ge1\) ones
remaining. Every completion contains both subsequences
\[
                        P1^b,\qquad P0^a1 .
\]
Retain the ones, or retain the zeros and the last one. Apply a
lower bound valid for arbitrary spacings to each of these shorter
lists. Success on either proves the target for **all** completions.
Skipped sites stay in the backbone and keep their original positions
in its order. Their adjacent gaps merge, still obeying the same parity
rule. In particular no projected change of color is assumed to be
a unit step or assumed to be long.

[The search](check_prefix.cpp) starts with zero. Extend by either
available symbol while reserving a final one. At length 14 and at
every even length from 16 on, compare each prefix of width \(w\)
against the last \(w\) known symbols and the reversed first \(w\)
symbols, also testing their complements. Discard if any comparison
gives a smaller string. Each comparator occurs at the start of a
permitted orbit member, so no least representative is lost. Width
one is automatic. At even lengths from 16 on test both projections.
If neither works and \(a=0\) or \(b=1\), the suffix is forced. Use
the full-spacing search below. This stopping rule must apply by
length \(2j-2\), since only two symbols remain then.

## 2. What the interval calculation certifies

Use [S16](UNIVERSAL.md) with target
\(G_j=\lceil3(2j+2)/8\rceil\). A rung is a pair of opposite colors.
The state is clear if both outward rays on the row are available,
spent if no ray is promised. In a projected list of size \(n\)
all unit indicators are unknown at color changes, zero elsewhere.
An anchored interval \([i,k]\) must have \(k-i\ge2\), since a single
odd gap might be one. A root also needs \(n-(k-i)\ge2\). Both cap
distances are then odd and at least three. Earn one per rung.

For a fixed rung, expose the unit indicators \(l,r\) on its first
and last inward gaps. For each allowed pair maximize over stopping
or choosing a strictly inner rung \([x,y]\), then take the minimum
over the indicators. Values at the inner rung use the old information
only. The induction is valid because each actual spacing assignment
offers all the moves credited for its indicators.

Write \(d=x-i,\ e=k-y\) for **rank** advances. From the moves in
[SUBLIST.md](SUBLIST.md#drawings-optimized) one gets these rules.

* If the left color stays the same, even links preserve the state.
  From clear, a slide earns one more and leaves spent. When
  \(d\ge2+l,\ e\ge2+r\), both physical advances are even and at
  least four, so a link restores clear even from spent.
* If the left color changes, the two physical advances are odd.
  They are long (at least three) on exactly those sides satisfying
  \(d>l\) and \(e>r\), respectively. If both are long or both short,
  a switch can restore clear from either state. From clear one
  may instead earn one per long side and forget the output rays.

[The fast implementation](prefix_bounds.h) tabulates interval
maxima by left color and state. A threshold \(d\ge D,e\ge E\)
queries the interval \([i+D,k-E]\). Both short requires the exact
inner pair \([i+1,k-1]\) and \(l=r=1\). Compute the maxima from
the anchored values and the two intervals dropping one end.
It suffices to retain seven consecutive spans since the largest
drop is six. Sixteen lanes handle consecutive cyclic starts, with
the first four entries copied after the last for wraparound.
A valid value is stored with bias four. An empty value is zero and
can gain at most three in a single step, so it never wins over a
valid stop. Even \(3n+4\) fits a byte for the supported \(n\le64\).
The unrestricted root maximum uses just the first \(n\) starts.

On forced full lists [the S16 verifier](check_universal.cpp)
branches on whether a color change is a unit gap, recomputing its
robust lower bound after each decision. Once all such marks are
known, use its two refinements. An even gap has code 0 until split
into exactly two or at least four. Code 1 is exactly one and code 3
means odd and at least three. Thus a sum of lower lengths equal
to two is certified exact only for a known two or two units.
A failed refinement branches on the next unresolved even gap.

* C uses nested rungs, allowing the hooks and two-partner moves
  of [S16](UNIVERSAL.md#additional-moves-for-fully-marked-lists).
* Z uses a block of consecutive slides between two lists of sites
  each of a single color. Deduct one for each unit cap. The first
  right slide starts clear. For the next one, the preceding right
  advance is exactly two and preserves that ray, and the next left
  advance is exactly two and needs no ray. Ordinary links suffice
  elsewhere. Under reversal use the reflected slides.

All these moves on **any sublist** are included in [sublist.py](sublist.py).
It tests cap penalties and all four ray masks, so no particular
selection by a separate balancing routine is required. The algorithm
uses the original gaps when constructing the walk and deletes just
the padding. The only early return before this candidate is the
[exact three-arm case](THREE_ARMS.md) scoring \(2m-1\), sufficient
throughout this calculation. The finite proof search adds no work
to the polynomial folding algorithm.

## 3. Ratios

Each contact consumes degree at both parities. An internal H has
capacity two and an end H has capacity three. In a tie at least one
parity has at most one H end. This proves \(\mathrm{OPT}\le U\).
Apply [S16](UNIVERSAL.md) through \(m=16\), then the table with
\(j=m\) through 23. For all \(m\ge23\) we may keep \(j=23\), which
also proves the claim through optimum 48.

For larger counts, [S99 Section 3](SHORT_RUNS.md) gives either three
eighths already or \(V\ge\lceil9U/26\rceil-1\) against the capacity.
Consequently use
\[
                  v(U)=\max(18,\lfloor(9U-1)/26\rfloor).
\]
For \(U\ge107\), already \(9U/26-1\ge35U/104\). For \(47\le U<107\)
integer comparison gives \(3v\ge U\) always. The only cases with
\(104v<35U\) are the nine listed above, where \(v=U/3\) and
\(104v\ge35(U-1)\). Thus a failure requires full saturation. When
the counts tie, both ends must be H on opposite parities. Otherwise
both must be minority H's. [S83](SWING.md) excludes words without HH.

## 4. Reproduction and audit

Run from SquareFold with assertions enabled and Clang supporting byte
vectors and bit reversal.

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 check_prefix.cpp -o .scratch/prefix
clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay_prefix
.scratch/prefix 17 21 trace >.scratch/prefix17.out 2>.scratch/prefix17.leaves
.scratch/prefix 22 22 trace >.scratch/prefix22.out 2>.scratch/prefix22.leaves
.scratch/prefix 23 23 trace >.scratch/prefix23.out 2>.scratch/prefix23.leaves
python3 audit_prefix.py
~~~

The run gave the following totals. Probes count prefixes reaching
the projection test. Full lists reach the spacing search. The final
two columns count successful leaves after all unit indicators have
been exposed and a refinement is needed.

| \(j\) | Probes | Closed by projection | Full lists | Slides | Paths |
|---:|---:|---:|---:|---:|---:|
| 17 | 791,250 | 564,088 | 28 | 101 | 353 |
| 18 | 3,320,552 | 2,379,861 | 385 | 1,717 | 6,507 |
| 19 | 1,814,033 | 1,295,323 | 2 | 6 | 30 |
| 20 | 7,466,012 | 5,357,634 | 32 | 122 | 481 |
| 21 | 31,530,540 | 22,733,780 | 339 | 2,285 | 9,074 |
| 22 | 136,066,293 | 98,496,339 | 2,958 | 26,201 | 104,648 |
| 23 | 75,162,498 | 54,272,472 | 33 | 134 | 557 |
| Total | 256,151,178 | 185,099,497 | 3,777 | 30,566 | 121,650 |

There were 107,369 mark nodes, 4,533 refinement roots, 299,899
refinement nodes and zero failures. The calculation at 22 already
supplies 18 for every larger count. The successful run at 23 gives
a second route to the same bound.

[The independent scalar replay](replay_prefix.cpp) enumerates all
inner pairs directly. It imports neither the vector code nor the
original verifier. [The audit](audit_prefix.py) compares all binary
lists at lengths 5 through 14 and 15 examples per length from 15 to 64,
for 33,486 comparisons. It checks every one of the 152,216 refinement
leaves using the scalar rules. For a sample from each count and each
refinement type it constructs two actual words, including one with
longer gaps, reversed order and possible new H's among the gaps.
It checks 636 walks returned by the sublist algorithm for injectivity,
unit steps and independent index-pair scores. This is a reproducible
computer-assisted proof. The independent code checks the interval
values on the sample and all refined leaves. It does not replay the
entire prefix traversal. Formalization and outside review are pending.

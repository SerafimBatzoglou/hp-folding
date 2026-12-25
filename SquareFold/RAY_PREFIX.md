# Two additional tests for arbitrary HP spacings

**S138.** These lemmas extend the [S101 prefix
method](PREFIX.md) for the ordinary square lattice. They apply to
arbitrary finite linear HP words, with free ends and only
nonconsecutive neighboring H pairs scored. Both use the existing
[sublist search](sublist.py). The verification at 26 selected H's
of each parity passed. See [S146](SQUARE_345.md) for the totals.

## 1. Two possible orders in the unknown suffix

Follow S101. Select \(m\) H sites of each index parity, write the
binary circular list of their parities and take its least representative
under rotation, reversal and exchange of colors. Its first symbol
is zero and its last is one. At a known prefix \(P\), suppose there
remain \(a\) zeros and \(b\) ones, including the final one.

**Lemma.** For any \(1\le i\le a,\ 2\le j\le b\), every completion
contains at least one of the subsequences
\[
               P0^i1^j,\qquad P1^{b-j+1}0^{a-i+1}1.
\]

**Proof.** Consider the \(i\)-th remaining zero. If at least \(j\)
ones follow it, take the first subsequence. Otherwise at least
\(b-j+1\) ones precede it. Use those ones, the zero in question
and all later zeros, then the reserved final one. This is the
second subsequence.

The [worker](check_prefix.cpp) still tries the two original
projections. If both fail and the prefix has length at least 20,
it also tries the lemma when \(a>0,\ b\ge2\), with
\(i=\lceil a/2\rceil,\ j=\lfloor b/2\rfloor+1\).
Both new subsequences must pass S101's bound with unknown
spacings. The bound can use different drawings on them.
Skipping H sites preserves the parity rule for backbone
distances. Every residue is drawn. This test never discards a
completion on the basis of an unguaranteed spacing.

## 2. A sequence of links and slides with two separate ray promises

After exposing unit gaps, label spacings by the [S16](UNIVERSAL.md)
codes. A 1 or 2 is exact, a 3 or 4 gives a lower bound of that
parity, and a 0 permits any positive even length. Replace zeros by
two in lower sums. A sum of two is exact if its first code is
nonzero, since it then consists of one exact two or two exact ones.

**Lemma.** The value given by [the forward calculation](ray_halves.h)
is attained or exceeded by the sublist algorithm for every realization
of these codes and every word containing the selected sites.

Choose a cut of the circle and use the X sites in its first half
of \(m\) selected sites, in forward order. Use the Y sites of the
second half in backward order. These lists have the same size
because the two colors have equal totals. Pair in order. If the
first or last rung has cap distance one, drop it entirely.
The remaining cap distances are odd and at least three since
every drop extends the corresponding arc. Use zero as the lower
bound if no rungs remain.

Give each retained rung one contact. Between successive rungs
the left and right advances are even. Let \(f\) be a subset of
the two sides whose outer horizontal rays are free, and \(S\)
the set of sides known to advance exactly two. Starting with
both rays free, maximize additional contacts by these transitions.

* An ordinary link earns no bonus. It gives back \(f\cup S\),
  or both rays if both lower lengths are at least four.
* A slide toward side \(s\) requires \(s\in f\) and \(f\cup S\)
  equal to both sides. It gives one bonus and returns
  \(\{s\}\cap S\).

**Proof.** These are precisely the guarantees of L and the two
orientations of Z in [the sublist construction](SUBLIST.md#drawings-optimized).
In a link the height-two path of each side preserves an available
ray, and a side of length two rises straight, making its ray
available. Two long sides allow the height-four reset. A slide
requires its own ray and the other ray unless that opposite
advance is two. On its own side it leaves the ray free if the
advance is two. Thus every transition works for the entire
spacing class. All rungs and bonuses are noncovalent. The caps
use the remaining residues, including the padding removed at
the end.

For a fixed cut, record the best bonus separately for each
output mask. Initializing all four values to zero is valid at
the opening. At each later step an all-link drawing has both
rays free and zero bonus, so the zero initialization is again
a valid floor for every mask. Each higher value is backed by
an actual transition from an earlier drawing. The maximum
over terminal masks and cuts gives the claim. Reversal of the
circular list only exchanges the two arms, under which both
moves are symmetric. The sublist search can also skip unselected
H sites. The chain length and distances used for the caps are
those of the padded word of S101.

The extra test runs between the earlier slide test and the
more expensive chain search. A successful leaf is written with
code R. [The independent calculation](replay_prefix.cpp) starts at
the innermost usable rung and extends towards the outside. It
stores the best remaining score conditional on each incoming
pair of ray bits. It can start at any rung with an admissible
outer cap and tests both choices of forward color. In the probe
mode it fixes the same forward color as the first calculation,
so their numerical values can be compared exactly.

## 3. Adversarial checks

The earlier verifier stopped at 20 for this spacing class
with 26 selected sites of each parity and target 21.

~~~
2224222422242232222222111111111111111111111122222223
~~~

The two recurrences give **28** on the whole class. On one
literal representative the sublist walk actually has 36 contacts.

[The audit](audit_rays.py) checks all 229,374 choices of suffix
and admissible thresholds in Section 1 through length 13. It
compares the recurrences on 44,148 balanced lists of four, six
and eight sites with every allowed spacing code, 2,688 larger
lists through 64 sites, and the class above. All 46,837
comparisons agree. The audit also checks 642 literal drawings,
including expanded spacings and additional H sites, with
10,669 contacts counted directly from index pairs.

At 17 sites per parity all 64 shards passed. The new method
used 391,321 probes and 281,742 successful projections. The
original method used 791,250 probes. The full-order count
remained 28, with 722 unit-branch nodes and 26 refinement roots.
The new 672 refinement nodes gave 95 R, 10 Z and 244 C leaves.
All leaves passed replay and 148 physical walks passed.

For \(m=26\), shard 1 needed 17,342,435 probes with the new
slides alone. With both lemmas the count fell to 7,064,493,
with 5,245,182 projection successes. The same 1,190 full
orders by count led to 161 R, 11 Z and 151 C leaves,
all verified. A shard is only one part of the computation.

## 4. Reproduction

Use a separate output directory for changed worker rules.
The driver distinguishes S110 and S138 and replays completed
shards when resuming. Use assertions throughout.

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -DUSE_SPLIT_PREFIX -DUSE_RAY_HALVES prefix_shard.cpp -o .scratch/shard138
clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay138
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined probe_rays.cpp -o .scratch/probe_rays
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_prefix.cpp -o .scratch/replay_rays
python3 audit_rays.py
python3 prefix_shards.py 17 --rays
python3 prefix_shards.py 17 --rays --finish
~~~

For the 26-site computation use the same binaries.

~~~sh
python3 prefix_shards.py 26 --rays
python3 prefix_shards.py 26 --rays --finish
~~~

To divide the first command into two disjoint workers, append
`--start 0 --step 2` to one and `--start 1 --step 2` to the other.
The finish command requires all 64 complete shards.

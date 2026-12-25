# A strict asymptotic improvement and a finite cutoff

**T10.** The expanded [frontier construction](frontier_fold.cpp)
gives the following two simultaneous guarantees for arbitrary
finite linear HP strings. Use the [same model and quantities](ENDS.md#1-target)
as before. For \(h\ge1\) put \(N=h-1\), \(B=4N-R-L\).
For the score S of the returned walk we have
\[
        18S\ge6B+N-53,\qquad 20S\ge7B-61.                       \tag{1}
\]
Consequently
\[
 \boxed{3S\ge 2\,\mathrm{OPT}\text{ for }h\ge91},\qquad
 \boxed{10S\ge7\,\mathrm{OPT}-55}.
\]
Indeed \(2\,\mathrm{OPT}\le B+7\). When \(N\ge90\),
\(6(3S-B)\ge37\), whence \(3S-B\ge7\) by integrality.
The second claim follows directly by substituting \(B\ge2\,\mathrm{OPT}-7\)
in (1). No restriction on HH, P lengths or either P tail is needed.
With no H use the straight walk. Taking the higher score of this
construction and [T9](FIVE.md) also gives five eighths at every
length. [The combined constructor](best.py) replaces T7 in T9 by
the expanded graph. Every old transition and both endpoint rules
remain available, so the new optimum in graph credits dominates
the old one. It retains both reading directions. Two thirds without a size restriction is still open here.

## Flexible detours

Use the [T7 geometry](FRONTIER.md#geometry) with the following
changes, implemented by the flexible mode of [the graph](frontier.hpp).
For a singleton allow the P on any row. For a long gap choose
its two neighboring P sites A and B as in T7, now anywhere within
rows −2 to 2. Choose a **common direction** \(u=(0,s)\),
\(s\in\{-1,1\}\), independently for each gap. Reserve the two
rays in that direction, including the bases.

If A and B are in different columns, use the T7 rule with this u.
For any nonvertical unit vector \(B-A\), exactly one of
\(B-A-u\) and \(B-A+u\) is a unit vector. This proves the
turn for odd lengths. In the remaining case let V be the farther
of A and B in direction u, so the other is \(V-u\). Reserve also
the ray with base \(C=V+(s,0)\) and direction u. C is adjacent
both to V and to \(V-u\). For two P's use A,B. For more, use
\(V-u\) and a detour with one fewer P between C and V, read in
the required order. Its sites have signed height at least that of
V and therefore avoid \(V-u\).

Keep the entire intersection of each ray with rows −2 through 2.
This remains a complete intersection test. Two vertical rays in
the same column that meet have a common point in this band because
both bases are in the band. Ordinary sites also lie there.
The compactness restriction on dropping a column with an empty
center is removed. The depth-two restriction is retained.
All new coordinates including the third ray obey the same
two-column backtracking limit as in T7.

## Dense block

The second change is a separate move for eight successive zero
gaps. Use it only if the current H is at \((F,-1)\), where F is
the rightmost reserved column, with H's also at \((F,0),(F,1)\).
Walk through the four sites in column \(F+1\) at heights −1
through 2 in increasing order, then the same four in column
\(F+2\) in decreasing order. The first step and the step between
columns are horizontal. Both columns were completely unused.

There are six new vertical edges, seven between the two new
columns and six to the known triple at F. Subtract eight covalent
edges. The block pays **11 contacts**, or **12** when immediately
repeating, since then the old column F also has an H at height 2.
No edge paid by a block is paid by another move.

After a block, mark the last three columns inaccessible in the
entire stored band and remember H's only on their three middle
rows. The three triples are genuinely present. Forgetting earlier
H's and the two new top H's may forgo credit. The repeat state
retains the extra information needed for the twelfth contact.
New detours obey the full reservation test, including in the old
column F where earlier rays could extend beyond the band. All
other old columns are beyond reach. Thus this erasure can never
cause an overcount or a collision.

Represent the block in the graph by eight zero edges with seven
forced intermediate states. These states cannot terminate a walk
or change to an ordinary move. The split of the credit across
these edges is arbitrary, with the required totals above.
An accepting path necessarily uses whole blocks. Along ordinary
edges we count just the known earlier H neighbors, deducting one
for a covalent incoming edge. The current H is always known.
At the end use the horizontal tail as in T7. The graph argument
therefore bounds the true contact count from below. The constructor
also recounts contacts on the completed coordinates.

## Universal certificate

All [T7 class and lifting checks](FRONTIER.md#finite-graph-and-construction)
apply unchanged, including to the forced intermediate states.
There are 834,152 physical states including the extra states,
and 9,478 classes. For fixed constants \((u,v,t)\) use suffix
profiles of achievable lower bounds on
\[
                         uS-vB-tN.
\]
A suffix has tag p true if empty or starting with a positive gap.
Count zero runs at their right ends. For a prepended gap x, an
edge of credit r and continuation value y offer
\[
             y+ur-v(4-[x=L]-[x=0\text{ and }p])-t .
\]
Maximize over edges with present continuation, omitting any
missing entry. Induction works even from a forced intermediate
state, since the profile concerns edge credits. Start the empty
profile at zero on terminal classes only.

[The checker](flex_cover.cpp) uses the same monotone search as
T7 with a ceiling of 120 and deletion below −110. It then checks
the **final** lists directly, with no clipping or deletion in
the recurrence. Every profile, including the empty seed, must
attain the stated bound at the initial class. For every profile
and each prepended letter, the unmodified recurrence must dominate
a listed profile with the correct new tag. This proves (1) by
induction on length.

| u | v | t | Profiles including empty | Inclusions | Minimum |
|---|---|---|---:|---:|---:|
| 18 | 6 | 1 | 18,157 | 54,471 | −53 |
| 20 | 7 | 0 | 20,324 | 60,972 | −61 |

The fixed graph gives linear-time optimization and reconstruction
on a word RAM. The implementation additionally uses an ordered set
for the final recount, so the whole algorithm takes \(O(n\log(n+2))\)
time and linear space for n letters.

## Replay

Use C++20 and Python 3.10 or later with assertions enabled.

```sh
mkdir -p .scratch
c++ -std=c++20 -O3 -Wall -Wextra flex_cover.cpp -o .scratch/flex_cover
.scratch/flex_cover
c++ -std=c++20 -O3 -Wall -Wextra frontier_fold.cpp -o .scratch/frontier_fold
python3 -B flex_check.py .scratch/frontier_fold
echo PPHHHPHHPPPHHPPH | .scratch/frontier_fold --flex
```

[The physical check](flex_check.py) independently tested 10,541
emitted walks, including 126 using dense blocks. It verifies
injectivity, every step, direct nonconsecutive H-pair counts, both
inequalities and the cutoff. Cases include all flag words through
eight gaps, long odd and even gaps, mixed detour lengths, dense
runs on either side of long detours, the old periodic obstruction
and arbitrary-tail examples. This is a computer-assisted proof
with shared graph code, supplemented by geometric regressions.

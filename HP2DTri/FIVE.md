# Five eighths for every finite triangular HP word

**T9.** For every finite linear HP string the [combined
algorithm](five.py) finds a self-avoiding triangular-lattice
fold in polynomial time whose number S of nonconsecutive H–H
contacts satisfies
\[
             8S\ge5\,\mathrm{OPT},\qquad
             3S\ge2\,\mathrm{OPT}-14.
\]
The first guarantee has no additive term. The second still has
one. Both allow arbitrary tails and arbitrary internal P lengths.

## Candidates

Use the [T5 strip with end layouts](ENDS.md), the [T7 frontier
graph](FRONTIER.md) in both reading directions, and a small list
of explicit five-row layouts when applicable. Choose the candidate
with the most contacts. A fold for the reversed word can simply
be read backward. The algorithms take linear time on a word RAM
with constant tables. T7 gives both assertions for \(h\ge72\)
and the second assertion for every h. The case \(h\le1\) is
trivial.

[wide.txt](wide.txt) supplies short certificates. Each line gives
the flags and a list of directions for the representative with
two P's per L, starting at the origin. Directions 0 through 5 are
\((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)\) in order.
The H sites lie in five rows. A long gap's two P sites are in
the same strict half-plane above or below row zero. Reserve outward
rays and realize the gap exactly as in [T7](FRONTIER.md#geometry).
For a same-column pair also reserve the ray one column to the
right above, or to the left below, starting at the height of the
deeper site. The two-ray construction works at this depth by
translation. The tail at the first H goes left horizontally and
the tail at the last H goes right horizontally.

[wide.py](wide.py) checks the representative walk and its contacts
directly. It checks disjointness of the ray unions for different
gaps, all individual sites outside their own gaps and both tails.
It suffices to test the rays out to the largest absolute height
in the representative since any intersecting rays already meet
there or closer in. The endpoints of the tails are at heights
within the same range. The horizontal tails are disjoint since
the first is on row zero and the terminal H, if on that row,
cannot be to the left of the origin. Thus these certificates
work for all lengths, with the same H sites and contact counts.
The heuristic search used to find them is unnecessary for replay.

## The two family tests

Use the notation and upper bounds from [T5](ENDS.md#1-target).
For \(B=4N-R-L\) and a,b the indicators of positive first and
last gaps, we have \(2\,\mathrm{OPT}\le B+7-a-b\).
Thus the following is sufficient for either candidate:
\[
                   16S-5B+5a+5b\ge35.                        \tag{1}
\]
Hereafter flag strings are written in the original order. A zero
run is counted at its **start** in that order.

**Strip test.** Repeat [the T5 family argument](ENDS.md#3-certifying-the-short-inputs)
with the following changes in [finite.cpp](finite.cpp).
Use 16 units per extra contact and the flag charge
\[
       5(4-[x=L]-[x=0\text{ after a positive}])-16[x\ne0].
\]
Use a fictitious positive predecessor. This absorbs the baseline
one contact per positive flag. Give the initial prefix \(5a\)
and use the terminal threshold \(35-5b\), adding the remaining
suffix charge. Clip profiles from above at 112 and drop values
below −40. These are only weakenings. All overlap and transition
rules are unchanged. At a cut with fixed suffix w the test can
settle all prefixes of that length with the specified preceding bit.

**Frontier test.** Use the frontier graph on the **reversal**.
The unknown prefix of length j becomes the terminal part of its
walk. Compute profiles of lower bounds indexed by the graph
classes. Each present entry gives a realizable additional payment
\[
             16S_{\rm prefix}-5B_{\rm prefix}+5a
\]
when starting in that class and reading the prefix in reverse.
The score includes every contact paid as these H sites arrive,
including links to previously placed H's from the fixed suffix.
Tag each profile by positivity of the last original prefix flag.

For the empty prefix use zero on terminal classes, missing elsewhere,
with positive tag. To append x in original order we must prepend
a transition in the reversed order. For an edge from state s to
state t of reward r the offer at s is the prior value at t plus
\[
 16r-5(4-[x=L]-[x=0\text{ and previous tag positive}])
      +5[j=1\text{ and }x\ne0],
\]
where j is the new length. Take maxima over edges. Keep the
weaker profiles at each length and tag as in T7, capping at 96
and dropping values below −66. Induction gives a dominated profile
for every prefix. Throughout both computations a missing coordinate
makes no claim. In particular it is skipped before adding rewards.

For \(64\le N\le70\) directly test every retained profile at
the initial class, adding five for a positive tag. The minimum
is 35, so (1) holds for the reversed frontier fold on this range.

For shorter families still unresolved by the strip test, use
the actual fixed suffix w. Run an ordinary forward maximum
payment DP on the reversed w from the initial class. Let F(s)
be 16 times the best score ending in s. Evaluate \(B_w\) using
the specified preceding bit p. For each profile V of length j
and tag p, require a common present state s with
\[
                   F(s)+V(s)\ge35-5b+5B_w .
\]
Since \(B=B_{\rm prefix}+B_w\), a pass proves (1) for all
such strings. The maximizing state can depend on the profile.
No score from one folding algorithm is added to a score from
a different one.

## Exhaustion

Use the same lengths and recursion as T5, with K = 6 on N from
13 through 18 and K = 9 on N from 19 through 63. Whenever
both family tests fail, move the cut one flag to the left,
trying every compatible flag and preceding bit as in T5. At
the first possible cut test the actual seeds and send all
remaining words to the concrete test. For N from 1 through 12,
use that concrete test on every flag string directly.

The concrete test first uses the full T5 strip DP and the smaller
of the T5 upper bounds. When necessary it applies the [T8 component
bound](PORTS.md), then both orientations of the frontier DP, and
finally the checked wide layouts. In each case it verifies the
integer score inequality directly.

## Replay

Use Python 3.10 or later and C++20 with assertions enabled.
Run in this directory.

```sh
mkdir -p .scratch
python3 -B catalog.py > .scratch/catalog
python3 -B wide.py > .scratch/widecat
python3 -B ports.py
c++ -std=c++20 -O3 -Wall -Wextra frontier_cover.cpp -o .scratch/frontier_cover
.scratch/frontier_cover
c++ -std=c++20 -O3 -Wall -Wextra frontier_fold.cpp -o .scratch/frontier_fold
python3 -B frontier_check.py .scratch/frontier_fold
c++ -std=c++20 -O3 -Wall -Wextra five.cpp -o .scratch/five
.scratch/five .scratch/widecat < .scratch/catalog
```

The [finite verifier](five.cpp) reads 960 moves and 21,762 cap offers.
It tests 128,256 suffixes with preceding bits for N from 13 to 18
and 19,036,334 for N from 19 to 63, including recursive calls.
There are 1,176,149 concrete words tested, 70,906 component tests,
5,025 frontier tests and 107 wide tests. The least direct margin
is zero. The last line confirms verification for N from 1 to 70.

The short certificate checker also unfolds long gaps of lengths
2, 3, 14 and 15 with nonempty tails in both orientations. During
discovery, omitting part of a same-column reservation in the search
generated invalid proposals. The disjointness test rejected those.
Only the corrected, checked witnesses are used. These computations
are a computer-assisted proof with shared code for the graph and
the moves. The coordinate replays test the implementations separately.

After building the executable, try
`echo PPHHHPHHPPPHHPPH | python3 -B five.py`.
It prints the score and each successive coordinate pair.

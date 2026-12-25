# Four and five parity runs of unrestricted length

**S118.** Work with any finite linear HP string on the four-neighbor
square lattice, with both ends free. Only adjacent H's at
nonconsecutive indices count. Let \(m\le M\) count H's by index
parity, \(e=[M>m]\), and \(u\) count pairs HH on the linear backbone.
Read the H's cyclically, colored by index parity. A run is a maximal
block of one color in this list, including any merge at the seam.
For example, HPH is one run, and HPPH has one run of each color.

**Theorem.** The deterministic polynomial algorithm
[solve.best](solve.py) scores at least \(3\,\mathrm{OPT}/8\)
in each of the following cases.

* At most **five runs per color** and no HH, at every size.
* At most **four runs per color** and at most two HH edges, at every size.
* At most **four runs per color** and \(m\ge58\), with arbitrary HH.
* At most **five runs per color** and \(m\ge102\), with arbitrary HH.

There is no additive loss. Run sizes, spacing within runs, tails
and excess of one parity are unrestricted. See Section 4 for sharper
thresholds. The unrestricted three-eighths question remains open.

The [earlier three-run result](THREE_RUNS.md) permits arbitrary HH at
all sizes. [S118's matching calculation](#1-a-matching-inequality)
can also be used on any subsequence. In particular it can handle
words with many more runs if sufficiently few H's need to be omitted.
Every residue of the input still appears in the walk.

## 1. A matching inequality

On a circular list of tokens in two colors, let \(F\) be the largest
number of disjoint opposite-color pairs in nested order. This means
that after a cut and deletion of unused tokens the list has the form
\(i_1,\ldots,i_f,j_f,\ldots,j_1\) with each \(i_s\) paired to \(j_s\).
Write \(a\ge b\) for the token totals. With at most \(r\) runs of
each color, the following bounds hold.
\[
\begin{array}{ll}
r=4:& F\ \ge\ B_4(a,b)=\min\{(5a+9b)/20,\ 49b/60\},\\[2mm]
r=5:& F\ \ge\ B_5(a,b)=\min\{(3a+6b)/13,\ 21b/26\}.
\end{array}                                                       \tag{1}
\]
Use the same notation on unsorted arguments by sorting them first.
These are exact computer-assisted inequalities for **all sizes**.

### Reducing to run lengths

For \(b=0\) there is nothing to prove. Write the run lengths in
cyclic order as \(x_0,\ldots,x_{2r-1}\), with even indices carrying
the larger color. Pad a shorter list with empty alternating runs.
First prove the linear part for \(b\le a\le cb/d\), taking
\[
              (p,q,t,c,d)=(5,9,20,22,15),\quad(3,6,13,3,2)
\]
respectively, with target \((pa+qb)/t\). If \(a>cb/d\), replicate
every token \(d\) times and delete excess tokens of the larger color
to reach \(cb\) of that color and \(db\) of the other. Deletion never
increases the number of runs per color. A matching on the smaller
list also works before deletion. Its projection to original tokens
has maximum degree at most \(d\) and is bipartite, so it is a union
of \(d\) matchings. To see this, add isolated vertices to equalize
part sizes and edges with multiplicity to make all degrees \(d\).
Counting edges out of any subset gives Hall's condition, so we can
peel off perfect matchings. Within each part of the decomposition
only one copy of any token survives, preserving cyclic order and
nesting. The largest part thus proves the constant multiple of \(b\)
in (1). This is the [scaling argument](ROUND.md#scaling-and-losses).

Suppose the linear part fails. Divide all lengths by the positive
integer \(F\), retaining the letters \(x_i,a,b\) for these normalized
lengths. Then
\[
        pa+qb>t,\qquad b\le a\le cb/d,\qquad b>1 .
\]
The last inequality follows since the target is at most \(b\).
Every normalized run length is at most one. Otherwise the whole
run could be paired against the opposite color in reverse order
for more than \(F\) pairs in the original circle. Rotate to make
\(x_0\) largest among even runs, and reflect if needed to ensure
\(x_1\ge x_{2r-1}\). All these assumptions preserve the problem.

### From a path to a disjunction of inequalities

Start with the interval of run indices \([l,h]=[s,s+2r-1]\),
read modulo \(2r\). Record the edge \((l,h)\). At each step replace
the interval by \([l+i,h-(2-i)]\) for some \(i=0,1,2\) and record
the new edge. Stop at width two inclusive. Each edge joins opposite
colors. All left endpoints lie strictly before all right endpoints
in the chosen linear order. Both endpoint sequences are monotone
inward. There are \(2r\,3^{r-1}\) paths before deduplication.

For each path form its bipartite graph on runs, with the recorded
edges. Allow any number of token pairs on each edge within the
run capacities. They can all be realized in nested order. Process the
edges from outside in, assigning the next available tokens from
the left or right respectively, including when a run is repeated.
No run is used on both arms.

The maximum number of these pairs in the original list equals the
minimum weight of a vertex cover of this graph with original run
sizes as weights. Indeed expand each run to its tokens and each
edge to a complete bipartite graph. Apply the bipartite matching
and vertex cover theorem. Any cover of the expanded graph must
include all tokens of at least one endpoint of each edge, since
two uncovered tokens there would be adjacent. The reverse construction
uses all tokens of each chosen run. Empty runs cost zero.

Consequently for **every** path at least one inclusion-minimal cover
\(C\) satisfies
\[
                         \sum_{i\in C} x_i\le1 .                  \tag{2}
\]
Only this direction is needed. The proof does not require that
every possible matching be described by a path.

### Exact certificates

[run_covers.cpp](run_covers.cpp) searches for a proof tree by
linear optimization. The [standalone checker](replay_run_covers.py)
uses Python integers, with no optimization library. The tree can
be regenerated and streamed directly into the checker.

Start with the inequalities \(0\le x_i\le1,\ b\le a,\ da\le cb\)
and the above symmetry inequalities. Allow a node to name any
start run and sequence of steps. The checker decodes the sequence
from \(r-1\) ternary digits including leading zeros, reconstructs
the edges and tries **all** subsets of runs. It tests a cover for
minimality by removing each member separately. It then demands a
proof for each minimal cover in increasing bit mask order, adding
(2) to that branch. In subsequent branches it can impose that
each earlier cover costs at least one. If no earlier branch applies
these inequalities hold. It also allows a single proof closing the
whole remainder under these lower bounds.

A leaf gives nonnegative integer multipliers of currently available
inequalities. The checker adds the indicated multiples, including
right sides. It accepts only a sum with left side \(D(pa+qb)\)
and right side at most \(Dt\) for \(D>0\), or with left side zero
and a strictly negative right side. Thus each leaf contradicts failure.
All branches must close and the input must end there. This proves
(1) independently of the pivot rule and the searcher's choice of
paths.

| Runs | Different cover families in search | Splits | Objective bounds checked | Contradictions checked |
|---:|---:|---:|---:|---:|
| 4 | 108 | 3,277 | 14,735 | 2 |
| 5 | 405 | 146,670 | 929,683 | 1,058 |

The balanced constants are sharp for token matching. For \(r=4,5,6\)
take consecutive run lengths
\[
             2r-1,\ r,\ \underbrace{1,\ldots,1}_{2r-3},\ r .
\]
There are \(3r-2\) tokens of each color and \(F=2r-1\) in these
three examples, verified by the interval recurrence in Section 5.
In particular the four-run bound fails for five runs and the
five-run bound fails for six. These examples concern the matching
estimate alone.

## 2. Applying the inequality twice to one fold search

Select H's with no two consecutive on the backbone. Let their counts
by parity be \(N,L\) in either order. Require at most \(r\) runs of
each color in this selection. In each parity group sites at spacing
two into maximal clusters. Pair successive sites in each cluster,
leaving one singleton for odd size. The [S83 drawing theorem](SWING.md#1-the-drawing-theorem)
allows any nested matching of the resulting units. It assigns
3 half contacts for two singletons, 4 for a singleton and a double,
and 6 for two doubles. The search [swing.search](swing.py) maximizes
the charge over permitted selections, and can draw a walk earning
at least the floor of half the charge. Let \(H\) be its maximum
charge. We give two lower bounds on that same maximum.

Use \(A,B\) units respectively. The singleton counts are
\(s=2A-N,\ t'=2B-L\). Both replacing a double by a unit and
replicating a unit into several tokens preserve the run bound.
With
\[
         f=\lceil B_r(A,B)\rceil,\quad
         i=(f-s)_+,\quad j=(f-t')_+,
\]
there is a matching of \(f\) units using at least \(i,j\) doubles
on the two colors. At least \((i+j-f)_+\) pairs use two doubles.
The charge table gives
\[
                  H\ge3f+i+j+(i+j-f)_+.                         \tag{3}
\]

For the second application, replace a singleton by three identical
tokens and a double by four. Each color now has one token per
selected site plus two per unit. We claim
\[
                      H\ge \lceil B_r(N+2A,L+2B)\rceil.           \tag{4}
\]
Take the guaranteed token matching and read both arms inward.
Group successive pairs while the left color stays constant.
Copies of one unit that are used belong to a single group on
a single arm. If they straddled a cut between arms, the outermost
or innermost pair would have equal colors. On one arm their used
copies are consecutive, so there is no change of color among them.

Within each group take the two lists of distinct used units in
inward order. Match all units of the shorter list to as many units
of the longer list, preserving this order. Each singleton on the
shorter list earns at least three and each double at least four,
irrespective of the opposite units. Thus the charge covers all used
tokens on that list. Concatenation is nested and reuses no unit.
This proves (4), with only the final rounding in S83.

Both estimates refer to the ordinary padded search. There is no
need to identify a favorable selection in the solver. The solver
already tries S83 unless it has achieved three eighths against
a valid upper bound or taken the [rail case](rails.py). The latter
scores at least \(2m-1\) with even \(m\ge2\), also sufficient. The
polynomial algorithm is unchanged.

## 3. Arbitrarily large sizes

Suppose a permitted selection has at least \(k\) sites of each
color. Trim to exactly \(k\) per color and regroup. Sort the two
unit counts as \(a\ge b\), so \(b\ge k/2\). Two consequences of
(3) are
\[
                 H\ge4f-2b+k,\qquad H\ge5f-2a-2b+2k.             \tag{5}
\]
For four runs, if the linear term in (1) is smaller, substituting
it into (5) and averaging with weights \(3/7,4/7\) gives
\[
                 H\ge 11k/7+2b/35\ge8k/5 .
\]
If the other term is smaller the first bound alone gives
\(H\ge k+19b/15\ge49k/30\).
For five runs, in the linear case use weights \(11/23,12/23\)
to get
\[
                  H\ge35k/23+2b/23\ge36k/23 .
\]
Otherwise the first bound gives \(H\ge k+16b/13\ge21k/13\).
In particular all integer roundings can use
\[
              H\ge\lceil8k/5\rceil\quad\hbox{or}\quad
              H\ge\lceil36k/23\rceil                            \tag{6}
\]
respectively. For example, a word with \(m=1000\) and any number
of runs has the desired guarantee if some nonconsecutive selection
with at most five runs per color keeps 960 H's of each color.
Indeed \(\lceil36\cdot960/23\rceil=1503\) and 751 contacts suffice.

For the theorem itself every HH edge crosses a run boundary, so
\(u\le2r\). Delete from the selection any H immediately preceded
by H, losing at most the first site of each run. This leaves
\(k\ge m-r\) on each parity in the selection. Every contact needs
one site of each parity, each with at most two contact neighbors
plus one extra slot at a free end. Thus \(\mathrm{OPT}\le U=2m+1+e\).
We need \(H>2\lceil3U/8\rceil-1\), whose right side is at most
\(3m/2+2\) by the four possible residues of \(m\). For \(r=4\)
we have \(8(m-4)/5>3m/2+2\) for \(m\ge85\). For \(r=5\)
we have \(36(m-5)/23>3m/2+2\) for \(m\ge151\).

## 4. Handling HH at the smaller sizes

Use [S110](PREFIX_SHARDS.md) for \(m\le25\). The remaining
calculation involves \(26\le m\le84\) or \(26\le m\le150\),
respectively. The number of P's and \(M\) may be arbitrarily large.

Trim to \(m,m+e\) sites of the two colors X,Y for planning,
preserving all original indices. We use an upper bound \(u\)
on the number of HH edges among those sites, at most \(2r\).
There may be fewer after trimming. Order these edges arbitrarily.
At step \(v\), remove the X endpoints of the first \(v\) edges
and the Y endpoints of the rest. Use empty entries at the end if
needed to bring the number of entries to \(u\).

The selections can be made nested on each color, with exactly
\[
                         N=m-v,\qquad L=m+e-u+v
\]
retained for \(v=0,\ldots,u\). For X list all distinct X endpoints
in order of first occurrence, then append every other X in any
order. Drop the first \(v\) sites of that list. Every X endpoint
required for removal is among them. Do the same with Y on the
reversed edge order, dropping the first \(u-v\). Repeated endpoints
cause no problem. There are enough sites since \(m>u\). Every
resulting selection avoids HH and still satisfies the run limit.

As \(v\) increases by one, X loses one site and Y gains one.
On a single parity the number of units equals the maximum number
of sites selectable at mutual distances at least four. On a
spacing-two cluster of length \(l\), this number is \(\lceil l/2\rceil\)
by taking alternate sites, and distinct clusters have separation
at least four. Thus X loses zero or one unit and Y gains zero or
one. Regrouping can change which units occur.

For each step retain possible pairs of unit counts \(A,B\).
Initially try all counts from the ceiling of half the corresponding
site count up to the site count. At each following step pass to
\((A-i,B+j)\) for \(i,j\in\{0,1\}\), intersecting with the new
allowed ranges. At **every** step discard a state if either (3)
or (4), after dividing by two and rounding down, reaches
\(\lceil3U/8\rceil\). Under failure the actual counts would survive
the whole chain. An empty final set suffices for the theorem.

The entries below are the largest \(m\) surviving this necessary
test in the finite range, or 25 if none survives. **All larger \(m\)**
therefore have the guarantee, with Section 3 covering the infinite
tail. A surviving state does not establish a bad example.

| HH upper bound | Four, equal | Four, unequal | Five, equal | Five, unequal |
|---:|---:|---:|---:|---:|
| 0 | 25 | 25 | 25 | 25 |
| 1 | 25 | 25 | 29 | 25 |
| 2 | 25 | 25 | 37 | 30 |
| 3 | 29 | 26 | 45 | 38 |
| 4 | 37 | 30 | 53 | 46 |
| 5 | 41 | 38 | 61 | 54 |
| 6 | 49 | 42 | 69 | 62 |
| 7 | 53 | 49 | 77 | 70 |
| 8 | 57 | 54 | 85 | 78 |
| 9 | — | — | 93 | 86 |
| 10 | — | — | 101 | 94 |

[check_run_covers.py](check_run_covers.py) is the forward calculation.
[audit_run_counts.cpp](audit_run_counts.cpp) instead works backward
by the numbers of doubles. It tests (4) by an integer comparison
against the maximum charge \(h=2\lceil3U/8\rceil-1\) compatible with
failure. For (3) the largest allowed \(f\) is
\[
 \min\{\lfloor h/3\rfloor,\ \lfloor(h+\min(s,t'))/4\rfloor,\
       \lfloor(h+s+t')/5\rfloor,\ \lfloor(h+2s+2t')/6\rfloor\}.
\]
Indeed the right side of (3) is the maximum of the corresponding
four affine lower bounds, by considering which singleton counts
are exhausted. The two calculations agree on every table entry.

## 5. Reproduction and checks

Run from SquareFold with assertions enabled. The streamed proofs
are reconstructed locally and never used by the folding algorithm.

~~~sh
mkdir -p .scratch
set -o pipefail
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all run_covers.cpp -o .scratch/run_covers
for r in 4 5
do
  .scratch/run_covers "$r" | python3 replay_run_covers.py "$r"
done
python3 check_run_covers.py > .scratch/forward118
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all audit_run_counts.cpp -o .scratch/arc118
.scratch/arc118 > .scratch/back118
diff -u .scratch/forward118 .scratch/back118
python3 audit_run_covers.py
python3 check_swing.py
python3 replay_swing.py
~~~

[audit_run_covers.py](audit_run_covers.py) checks (1) on 32,176
binary lists through length 15 with first color fixed and one
through five runs per color. For each cyclic interval it maximizes
over dropping the first or last position or pairing the two ends
if opposite, then takes the best cut. The same recurrence gives
the sharpness examples. The audit independently counts contacts
on 84 actual drawings, testing lengths, unit steps, injectivity
and the predicted charge on selections including HH removals.
The two S83 geometry checks again passed on 410 and 310 states
including the initial state. The proof is computer-assisted.
External review and formal verification remain pending.

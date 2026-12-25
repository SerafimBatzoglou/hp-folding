# A three-fifths approximation for every finite triangular HP string

**Theorem.** For every finite linear word w over H and P, the
[algorithm](algorithm.py) returns a self-avoiding walk on the
six-neighbor triangular lattice in polynomial time. Its number
S of unordered, nonconsecutive H–H contacts satisfies
\[
                       5S\ge3\,\mathrm{OPT}(w).
\]
There is no additive term. The algorithm also retains the
[large-input bound](DEEP.md) with asymptotic ratio \(99/160\).

This is a computer-assisted proof. The two finite computations
concern a strip used for arbitrarily many H's and the treatment of
its ends for small H counts. The P runs have no length cutoff.
The [replay](#replay) checks the finite inequalities from the supplied
coordinates. The [earlier notes](STRIP.md) give the elementary
strip moves. The previous isolated-H theorem is unnecessary here.

## 1. Target

Use the coordinates and [conflict inequality](README.md#an-endpoint-aware-conflict-bound)
of the first note. The steps are \(\pm(1,0),\pm(0,1),\pm(1,1)\).
We may assume \(h\ge2\) H's since a straight line works otherwise.
Set \(N=h-1\). Each of the N intervening gaps has flag 0, S, or L
for zero, one, or at least two P's. Write Z for the number of
zeros, R for the number of maximal runs of zeros, L also for the
number of long gaps, and \(g=N-Z\). If E is the number of lattice
edges among H sites then \(S=E-Z\). Thus a construction earning
\(E\ge N+T\) has score at least \(g+T\).

Let a and b be the indicators that the first and last gaps are
positive. Even if there is just one gap we use both indicators. Then
\[
                2\,\mathrm{OPT}\le 4h+3-R-L-a-b.                 \tag{1}
\]
To see this, first remove both P tails. Any fold restricts to a fold
of the shorter word without losing a contact, so an upper bound
there suffices. In the trimmed word there are two H ends, \(2g\)
letter changes, \(g-L\) HPH centers and \(g+1-R-a-b\) PHP centers.
The last count is the number of singleton H runs away from the
ends. Substitution gives (1).

We will also use
\[
                 \mathrm{OPT}\le3h-\lceil\sqrt{12h-3}\rceil-Z.   \tag{2}
\]
Here is a proof. Let A, B, C count distinct x, y and \(x-y\)
coordinates of the H sites. Each of the three families of parallel
lines contributes at most h minus its number of occupied lines
to E, by taking points in order along each line. We prove
\(12h\le(A+B+C)^2+3\). Permute the line families by lattice
symmetries to arrange \(A\le B\le C\). Equivalently one may use
the three variables \(x,-y,y-x\) with sum zero, in any order.

Sort the x coordinates increasingly and y coordinates decreasingly.
In the resulting \(A\times B\) array the differences increase
strictly in each index. The first row followed by the rest of the
last column forms an increasing chain. Remove it and repeat.
The A chains have lengths \(A+B-1-2j\) for \(0\le j<A\). Each
contains at most C occupied entries. If \(C<A+B\), summing the
positive excesses above C gives
\[
 h\le AB-\lfloor(A+B-C)^2/4\rfloor.
\]
Indeed \(A+B-C\le A\), so the list includes all positive terms
of the progression with step −2. Multiplying by twelve and using
\[
 (A+B+C)^2-12AB+3(A+B-C)^2
 =2((A-B)^2+(B-C)^2+(C-A)^2)
\]
gives the claim, since the rounding costs at most three.
For \(C\ge A+B\), \(h\le AB\) suffices. This proves (2).

## 2. The strip with two ends

Use the ordered state and moves of [T3](STRIP.md) with the three
additional [T4 moves](DEEP.md). Recall that a group of one to four
flags moves from station \((i,0)\) to \((i+1,0)\). A lower ray of
index j has x coordinate j and negative y. An upper ray of index
j has x coordinate \(j+1\) and positive y. The tip is the cell
closest to the station line. On each side store \((x,f)\) where
all occupied indices are below \(i+x\), and f certifies an H tip
at \(i+x-1\). The pair of records is ordered lower then upper.
There are at most \(6^2=36\) states.

An **end layout**, or cap, consumes k gaps and ends at station
\((0,0)\). It may have an arbitrary incoming P tail. Its earlier
H sites and all its P sites on the station line have negative
x coordinates. Off the station line it uses only indices at most
zero. The empty cap uses the straight incoming tail and state
\(((0,0),(0,0))\). The other caps are the 793 explicit coordinate
lists in [caps.jsonl](caps.jsonl). We give the geometric test in
detail so none of the search that found the lists needs to be trusted.

### How to check a cap

Each line contains an ordered H list, one route per gap, and a
direction for a straight incoming tail from the first H. The last
H is the origin. Consecutive sites on the H list are neighbors.
There are three types of route.

* An empty route allows just zero P's.
* A site common to the two H neighbors allows zero or one P.
* A triple \((A,B,d)\) reserves rays \(A+jd,B+jd\), \(j\ge0\).
  For successive H sites p,q require the unit steps
  \(p,A,B,q\). Require at least one of A,B adjacent to both p,q.
  For a singleton P use such a site. For \(n\ge2\) P's go out
  on the first ray and return on the second. For even n split the
  sites equally. For odd n give the extra site to the first ray
  if \(A+d\) is adjacent to B and otherwise to the second, checking
  in that case that \(B+d\) is adjacent to A. These tests give
  the turning edge by translation. A zero gap uses the direct step.

The [validator](caps.py) reserves every ray in full, including
the tail starting one step from the first H. It checks disjointness
of all H sites, individual P sites and rays. For reproducibility,
all site and ray origins have both coordinates bounded in absolute
value by 12. Ray directions are unit steps with nonpositive first
coordinate. For nonparallel rays, solving for an intersection uses
a determinant of magnitude one and numerators at most
\(2\cdot24=48\) in magnitude. Parallel rays have the same direction
or opposite directions. If they intersect, one origin lies on the
other ray within 24 steps. The same 24-step bound suffices for an
individual point on a ray. Thus testing steps 0 through 48 suffices.
For the sign of y and the greatest index on each side this test
also suffices, since y cannot change sign later and x never increases.
The validator enforces \(x\le [y>0]\) everywhere.

On each side take one more than the greatest reserved index,
with lower cutoff −1 if \((-1,0)\) is an H and 0 otherwise.
If the side has no reservations take the cutoff. Set f according
to actual H membership. This guarantees that any subsequent strip
move using an H tip at index −1 has its required left station.
When the left cap is empty both cutoffs are zero.

The extra payment for the cap is its internal H-edge count minus k,
plus one for each of its nonstation H sites adjacent to the next
station \((1,0)\). These last sites are precisely the tips of
index zero marked by records \((1,1)\). If one cap serves as the
entire construction, subtract all these prospective links and
send the final P tail straight to the right. All other constructions
use at least one strip group between their caps.

### Closing

Suppose the strip has reached station m. For the final k gaps use
a cap for the reversed list with the final P tail as its incoming
tail. Reverse the walk and turn it by \((x,y)\mapsto(m-x,-y)\).
Its sides interchange, and index j maps to \(m-1-j\).
The cap's prospective station is now the existing station \(m-1\).

For a nonempty closing cap, pair the current record \((x,f)\)
on each side with the opposite cap record \((y,u)\).
The old reservations end at most at \(m+x-1\) and the new ones
begin at least at \(m-y\). Require \(x+y\le0\).
When equality holds and both flags hold, count one horizontal H
edge between the two tips. If an earlier move counted a link to
station \(m+1\), it left \((1,1)\) and the test forces \(y=-1\).
The definition of the cutoff supplies precisely that station in the
turned cap. When the closing cap is empty use the ordinary strip
deduction for a missing right station.

Thus the interiors of the caps and the strip are disjoint,
and all counted edges are distinct. In particular the cap-to-station
links use a nonstation H of the cap, while the strip payments
charge the strip's own tips and its station edges. The
preceding-tip and closing bonuses each connect different blocks.
Unit steps and self-avoidance follow even with unbounded P runs.

### Optimization

For each prefix and state retain the best extra payment with a
predecessor pointer. Allow starting offers for each compatible left
cap, separately from paths that have already used a group. Try every
strip move and close in all compatible ways. This separation ensures
that a two-cap path has at least one central move. Test single-cap
paths separately. There are only constantly many choices per prefix,
and the tests are relative to the current station. Thus the larger
payment in a given state can always replace a smaller one.
The [implementation](algorithm.py) constructs the selected path in
linear time on a word RAM, hence polynomial time in bit operations.
Reading the fixed library is a constant cost. Both caps can be empty,
so [T4](DEEP.md) proves the theorem whenever \(N\ge102\).

### An example where the two ends matter

Consider \(0^8 L^{13}0^8\). The 30 H's include a run of nine
at each end. Bound (1) gives \(\mathrm{OPT}\le54\), so 33
contacts suffice. Use the last line of the library on the left
and the penultimate line, turned, on the right. Each takes eight
zeros and two long gaps, earns ten extra H edges, and leaves nine
long gaps between the two caps. The left state is
\(((1,0),(-1,1))\). Alternate a single upper L reserving relative
indices \([-1,0]\) and a single lower L reserving \([0,1]\),
beginning and ending with the upper move. After the first move
and after every further pair of moves the state is
\(((0,0),(0,0))\). The right cap before turning has state
\(((0,1),(0,0))\), so closing is legal. This gives at least
\(13+10+10=33\) contacts for arbitrary lengths of the 13 long
gaps and of both P tails.

## 3. Certifying the short inputs

Here is the full coverage argument for \(1\le N\le101\).
Use the minimum U of (2) and the floor of (1) divided by two.
For a concrete word of flags one can run the payment DP without
constructing a walk and test \(5(g+T)\ge3U\). This is the direct
test. It is used for every flag word with \(1\le N\le12\)
and for all unresolved leaves of the search below.

Set
\[
 C=2N+10Z-3R-3L.
\]
Charge 2 per flag, 10 more per zero, 3 less per L and 3 less
per zero immediately following a nonzero. Start after a fictitious
nonzero. These charges sum to C. By (1), it suffices to show
\[
                    10T-C+3a+3b\ge21.                         \tag{3}
\]
Indeed \(10g+C=12N-3R-3L\). We use (3) only as a sufficient
test, so direct checks may succeed when it fails.

### Lower bounds on prefixes

Take \(K=6\) for \(13\le N\le18\) and \(K=9\) for
\(19\le N\le101\). For the family test restrict both caps
to at most K gaps. Since \(N>2K\), a matching construction
necessarily contains a central move. Direct tests retain the
whole library.

At cut j after j flags the key records whether the preceding
flag is positive and the next three flags. A profile has four
rows indexed by \(i=0,1,2,3\), each with a coordinate for each
ordered strip state. An entry offers a lower bound on
\[
        10T_{\rm partial} - C_{\rm first\ j} + 3a
\]
for a construction through \(j+i\) flags, before final closing.
Only the first j flags have been charged, even in the later rows.
A missing entry promises nothing. The witnesses for different
entries need not agree.

At \(j=K-3\), enumerate all \(3^K\) initial strings. Insert their
left-cap offers, including the empty cap. Start all compatible
group moves at cuts strictly before j, in increasing order, taking
coordinatewise maxima. Each move spans at most four flags and
ends by K. Read off the four rows and charge the common price.
Retain the original seeds as well as the reduced list described
below.

To pass to \(j+1\), try each possible fourth lookahead flag.
Move rows 1 through 3 down by one. From row 0 try each matching
group of length k and place its resulting state in row \(k-1\),
adding ten times the extra payment. Subtract the charge of flag
\(j+1\) from all offers. Use the updated preceding bit and
lookahead. This operation is monotone in each entry.

The checker may lower values above 90 to 90 and delete values
below −28. Within a key remove a profile if another retained
profile is coordinatewise **weaker**, with missing entries treated
as minus infinity. Discarding a stronger profile is sound since any
prefix that could supply its offers can supply the weaker offers.
If the weaker profile is itself removed the same assertion follows
by transitivity. Induction on j now shows that every actual prefix
supports at least one of the retained profiles for its key. All
numbers retained are signed bytes, with −120 reserved for missing
entries. Arithmetic is in ordinary integers before clipping.

### Backward tests for whole families

Fix a suffix w starting at cut j, initially the last K flags.
For row i and state s, let \(B_i(s)\) be ten times the maximum
additional payment for finishing from s on w with its first i
flags removed. Use a right cap, possibly empty, with any number
of group moves before it. The table for suffixes of length at most
K is computed from shorter suffixes. Either close immediately on
the entire remainder, or choose a matching first move and finish
on the shorter remainder. The empty remainder earns the terminal
deduction. Prepending a letter to w shifts the old rows 0 through
2 to rows 1 through 3. For the new row 0 a cap alone is now too
short, so try each first move of length k with the old row \(k-1\).

Let p be the preceding bit and \(C_p(w)\) the suffix price using
that bit. For **every** retained profile V of the corresponding
key, check whether there is **some** present coordinate with
\[
               V_i(s)+B_i(s)\ge21-3b+C_p(w).
\]
If so, all actual prefixes in the family pass (3). The witness
through \(j+i\) consumes just the i overlapping flags. The suffix
table starts after those flags. They are charged exactly once.

Otherwise refine the family by moving the cut back one position.
Prepend each flag with the specified positivity p and try both
possibilities for the new preceding bit. This covers every prefix
that could have failed. At \(j=K-3\) perform the same test on
every original compatible seed. For a seed that still fails,
the initial \(K-3\) letters of that seed followed by w give
one concrete flag string. Apply the direct test. This terminates
and exhausts every flag string, because the initial suffixes
range over all \(3^K\) possibilities and both preceding bits.
Only a successful lower bound can discard a family.

### Replay

With Python 3.10 or later and a C++20 compiler, run from this
directory with assertions enabled.

```sh
mkdir -p .scratch
python3 -B deep_check.py
python3 -B catalog.py > .scratch/catalog
c++ -O3 -Wall -Wextra -std=c++20 finite.cpp -o .scratch/finite
.scratch/finite < .scratch/catalog
c++ -O3 -Wall -Wextra -std=c++20 crosscheck.cpp -o .scratch/crosscheck
.scratch/crosscheck < .scratch/catalog
python3 -B adversarial.py
```

[The catalog writer](catalog.py) derives 960 ordered strip moves and
21,762 nonempty cap offers. Rows are indexed lower record first,
each record ordered by offset then flag. Move entries M give
the word, source, destination and payment. Cap entries A give
the word, state and payment. The [checker](finite.cpp) uses
ternary codes with a leading 1 to preserve initial zeros.
Its running-memory optimization discards old layers starting
at N = 50. Looking up a discarded group would abort the replay.
All tests from there succeeded without requiring a discarded group.

| Gap count N | Suffix tests | Families discharged immediately | Concrete DP tests |
| --- | ---: | ---: | ---: |
| 1–12 | — | — | 797,160 |
| 13–18 | 89,094 | 47,410 | 11,544 |
| 19–101 | 4,119,398 | 3,775,877 | 42,240 |

All 850,944 direct tests passed. The least value of
\(5(g+T)-3U\) in those tests was zero. The T4 invariant
verified all 51,906 inclusions. Together with the construction
and (1)–(3), this proves the theorem.

## 4. Adversarial checks and scope

The [second coverage pass](crosscheck.cpp) takes the first program's
lists of profiles as conjectured bounds. It checks all 7,583,286
initial and step inclusions against the final lists using integer
offers without clipping. This validates the use of weaker profiles
independently of the pruning logic. It rebuilds the end payments
from individual side records, recomputes the suffix tables from
scratch for 2,104,246 suffixes, and performs the 850,944 concrete
DP checks backward. It derives (1) by counting the literal changes
and triples of a shortest trimmed representative. This pass uses
the same catalog and profile generator as the main checker.
The main checker also reproduced its output under Clang's
undefined-behavior sanitizer.

The [geometric regression](adversarial.py) tests every layout and
all 21,762 catalog offers against physical paths. It checks
13,345 compatible joins of representatives with a single middle
group. It compares with all contact maps of self-avoiding walks
for all 2,047 HP words through length ten and runs 10,731 stress
cases, including long P detours, two dense ends and the cutoffs
between verification regimes. Scoring uses unordered pairs of
chain indices and a distance test independent of the payments.

During development the geometric checks caught backwards P
pairs from a search that grew the chain in reverse, and the
single-P shortcut had to select the common neighbor explicitly.
The final library has corrected coordinates. Removing some
apparently redundant offers also exposed two failures with eight
zero gaps at each end and 13 or 15 long gaps between them.
Alternate cap placements were restored. The stress cases include
these patterns.

The checks are reproducible software-assisted arguments. The code
shares the construction tables and has not been verified in a proof
assistant. No assertion of optimality of the ratio is needed.

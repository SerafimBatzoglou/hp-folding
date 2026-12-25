# Two thirds for every finite HP string on the triangular lattice

**Theorem (T13).** There is a polynomial-time algorithm which, given any
finite linear HP string, outputs a self-avoiding unit-step fold of score
$S$ satisfying both

$$
  3S\ \ge\ 2\,\mathrm{OPT},\qquad
  7S\ \ge\ 5\,\mathrm{OPT}-39.
$$

Here $\mathrm{OPT}$ is the maximum number of **unordered** pairs of
nonconsecutive H letters at adjacent sites. The first inequality has no
additive loss. The second gives an asymptotic ratio of at least $5/7$
as the optimum tends to infinity.

The proof is computer-assisted. The [constructor](mobile.py) uses a
fixed finite graph in both reading directions and a small
[table of additional walks](mobile.txt). The computation proving the
guarantee is separate from running the constructor. The
[replay script](replay_mobile.sh) rebuilds the graph and both proof
certificates from source. All the finite comparisons are integer tests.

The idea is to move the remembered region with the last H, including
changes of its **height**. This lets a locally dense group of H's end
on a different row from where it started. We can forget old contacts
at a cost to the score we claim. To ensure self-avoidance we treat old
occupied sites in the opposite way, blocking extra space whenever we
forget their exact positions. Each long P gap reserves enough space
for every possible length before the next H is placed. Thus three gap
types suffice for an induction that applies to infinitely many inputs.

## 1. Word parameters and upper bounds

Use $\mathbb Z^2$ with the six steps listed in cyclic order

$$
 (D_0,\ldots,D_5)=((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)).
$$

Two sites are adjacent exactly when their difference $(x,y)$ has
$\max(|x|,|y|,|x-y|)=1$. If there are fewer than two H's, use a straight
walk, with the empty walk allowed. Both scores are zero. Otherwise let
$h$ count H's and $N=h-1$. Record the initial and final P lengths and
the $N$ numbers of P's between consecutive H's in H order. Encode these
gaps by $w\in\{0,\mathsf S,\mathsf L\}^N$ according as the number is
zero, one, or at least two. Define

* $Z$ as the number of zeros and $R$ as the number of maximal nonempty
  runs of zeros,
* $g=N-Z$ as the number of positive gaps and $L$ as the number of long
  gaps,
* $a,b$ as the indicators of a positive first and last gap, counted
  separately even for $N=1$,
* $B=4N-R-L$. In particular $B\ge 3N$ since $R\le Z$ and $L\le N-Z$.

An H set inducing $E$ edges scores $E-Z$. Deleting both P tails from
any fold preserves this score. We may therefore derive upper bounds
using the trimmed word, even if a proposed trimmed fold could never
be extended. All our **output** walks accommodate both tails.

### 1.1. Conflict bound

We use the [endpoint-aware conflict argument](README.md#an-endpoint-aware-conflict-bound).
For the trimmed word,

$$
                    2\,\mathrm{OPT}\ \le\ B+7-a-b.                 \tag{1}
$$

Indeed, H sites have $4h+2$ neighbor incidences left after removing
chain edges. In a fold of score $s$, exactly $2s$ reach other H's.
Call the other incidences conflicts, including those going to empty sites.

There are $2g$ chain edges with different letters at their ends.
For each such edge consider its two elementary triangles. Each triangle
has one other side from H to non-H. This side gives a conflict unless
it too is a chain edge. In the latter case the two chain edges meet at
the center of an HPH or PHP substring. Each center accounts for at
most two exceptions, one for each choice of the first edge. Any one
conflict can be produced at most twice, once per triangle containing it.
Hence the number of conflicts is at least $2g-c$, where $c$ counts
these alternating centers.

There are $g-L$ singleton P gaps. Of the $g+1$ H runs, $R$ have length
at least two, and $a+b$ are singleton runs at the ends. The remaining
singleton H runs are PHP centers. Consequently
$c=g-L+g+1-R-a-b$. Substitution in $2s\le 4h+2-2g+c$ proves (1).

### 1.2. Component bound for the finite comparisons

We give the [component argument](PORTS.md) here for completeness.
Let $P=g+L$ count distinct P sites next to H on the trimmed chain,
and put

$$
 d(t)=\lceil\sqrt{12t-3}\rceil,\qquad j(t)=\min(3,2t-d(t)).
$$

For a concrete flag word we use the following upper bound on $\mathrm{OPT}$

$$
 U(w)=\min\left(
 \left\lfloor\frac{B+7-a-b}{2}\right\rfloor,\quad
 3h-Z-\min_{\sum t_i=h,\ t_i\ge1}
      \max\left(\sum_i d(t_i),\ P-\sum_i j(t_i)\right)
 \right).                                                         \tag{2}
$$

**Line count.** For any nonempty set of $t$ sites inducing $e$ edges,
put $u=3t-e$. Count the distinct values of $x,y,x-y$ on the set.
By lattice symmetry take their counts to be $A\le C\le D$ respectively
(swapping coordinates and mapping $(x,y)$ to $(x,x-y)$ generate
the permutations up to sign). Along the lines of each family, the
number of edges is at most $t$ minus the number of nonempty lines.
Thus $u\ge A+C+D$.

Form the $A$ by $C$ array of possible coordinate pairs, with $x$
increasing downwards and $y$ decreasing to the right. Peel off the
first row followed by the rest of the last column, then repeat in the
remaining rectangle. These paths have lengths $A+C-1-2i$, $0\le i<A$.
On each path $x-y$ strictly increases, so at most $D$ entries occur in
the set. If $D<A+C$, the sum of the positive excesses of the lengths
over $D$ is $\lfloor(A+C-D)^2/4\rfloor$. Thus
$t\le AC-\lfloor(A+C-D)^2/4\rfloor$. The identity

$$
 (A+C+D)^2-12AC+3(A+C-D)^2
 =2\big((A-C)^2+(C-D)^2+(D-A)^2\big)
$$

and the rounding error of at most $1/4$ give $12t\le(A+C+D)^2+3$.
If $D\ge A+C$ this follows already from $t\le AC$. Hence $u\ge d(t)$.

**Exterior sites.** For a connected set there are at most $u+3$
distinct sites outside the set adjacent to it, including sites in holes.
First, any connected set of size at least two has two vertices of degree
at most three, each removable without disconnecting the rest. If there
is no cut vertex use the two extremes of a generic linear functional.
Exactly three directions increase it. If there is a cut vertex, take
two components of its deletion. Apply induction to each component
with the cut vertex restored and choose a removable vertex other than
the cut vertex in each. Its degree is unchanged and the rest stays
connected through the cut vertex. The two-site base case is immediate.

Now induct from the singleton with six exterior neighbors. Restore a
removed vertex with $k$ neighbors already present, $1\le k\le3$.
The restored vertex ceases to be exterior. Among the $6-k$ vacant
positions in the surrounding hexagon, at least two already touch an
occupied position along the hexagon. Indeed there is a nonempty occupied
part and at least three vacant positions in this cycle. The increase in
exterior count is therefore at most $-1+(6-k)-2=3-k$, the increase in $u$.

**Summation.** Take the connected components of the H set, including
covalent H edges. Assign each of the $P$ sites once to a component
containing a chain-neighbor H. In component $i$ the assigned count
$p_i$ is at most $u_i+3$ by the exterior bound and at most $2t_i$
by the two chain directions per H. Thus $p_i-u_i\le j(t_i)$. Summing
and also using $u_i\ge d(t_i)$ gives both lower bounds on $\sum u_i$
inside (2). The score is $3h-Z-\sum u_i$, proving the claim.
[component.hpp](component.hpp) minimizes by retaining the least sum
of $d$ for each pair of total size and sum of $j$, starting from the
empty partition and appending one component at a time. We only call it
on individually examined words with $N\le34$.

## 2. Realizing arbitrarily long gaps

A representative walk uses exactly two P sites $A,B'$ for a long gap,
with $A$ followed by $B'$ in chain order. We describe space to reserve
so that these sites can remain the first and last P sites for **any**
length $n\ge2$. Choose a direction $d=D_i$. Write $Q^+$ for the ray
$\{Q+jd:j\ge0\}$ in direction $d$.

* If $A,B'$ lie on different lines parallel to $d$, reserve
  $A^+\cup (B')^+$. For $n=2m$ traverse $m$ sites out on the first
  ray and $m$ back on the second. For $n=2m+1$ take one extra site on
  the first ray if $A+d$ is adjacent to $B'$, and otherwise on the
  second. Exactly one of $A+d\sim B'$ and $A\sim B'+d$ holds, by
  the six directions. Thus the connecting step is always a unit step.
* Otherwise write the two sites as $U,V$ with $V=U+d$. Set
  $C=V+D_{i-2}$ with indices modulo six. This site is adjacent to both
  because $d+D_{i-2}=D_{i-1}$. Reserve $U^+\cup V^+\cup C^+$.
  For two sites keep the original pair. For $n\ge3$, in the order
  from $U$ to $V$, start at $U$ and use the preceding construction for
  $n-1$ sites from $C$ to $V$. Reverse if needed. Neither of these
  last two rays contains $U$.

In the first case the two lines are disjoint, so the route is simple.
The second case reduces to the first with one extra site. Overlap of
reservations belonging to the **same** gap is harmless. Require
disjointness between different gaps, every H, singleton P sites, and
the two outward tail rays beyond their endpoint H's. We may then
expand all the gaps independently while preserving all H positions
and the score. See [layouts.py](layouts.py), functions `corner`, `route`
and `render`. No bound on a P run or a tail enters the argument.

## 3. The moving window

This section defines the finite weighted graph in [mobile.hpp](mobile.hpp).
We specify a subfamily of walks. Completeness of the move list for
general folds is unnecessary. The key properties are that **every**
offered walk can be realized and that there are enough offers to
satisfy the inequalities in Sections 5 and 6.

### 3.1. Physical state and invariant

Keep an absolute frontier column $F$, initially the first H column,
equal to the rightmost column used or reserved so far. Use coordinates
relative to the current H, which is now the origin $O$. Let $r$ be
the relative coordinate of $F$. Require $r\in\{0,1,2\}$. Keep two masks.

1. For occupancy, block everything strictly left of column $r-2$.
   In the three columns $r-2,\ldots,r$, store bits indexed by
   $\lambda(y)=\max(-2,\min(2,y))$. Each outer bit blocks a whole
   half-line. Everything strictly right of $r$ is free.
2. For H sites, remember exact points in columns $r-3,\ldots,r$ and
   rows $-2,\ldots,2$. An outer bit here represents just one site.
   The extra column permits contacts across the left edge of the window.

All sites already used or reserved must be blocked. Every remembered H
must be real, and the current H must be remembered. Initially $r=0$,
only $O$ is remembered, and the occupancy bits are $(-2,0),(-1,0),O$.
Thus the entire leftward ray from the first H is protected even if
the actual prefix is empty.

### 3.2. Move, update and credit

For a flag $0,\mathsf S,\mathsf L$, respectively, try all representative
sequences of one, two or three unit steps from $O$ to the next H, $q$.
Use no P, the one intermediate site, or the long-gap reservation of
Section 2 on the two intermediate sites. For each long gap try both
vertical directions $(0,\pm1)$. Require $q\ne O$ and $|q_y|\le1$.
Reject if $q$ is in its own P reservation or if any new site, including
the full reservation, is blocked. This test is finite. All vertical
ray bases lie within rows $-2$ to $2$, so one marks the ray up to and
including its outer label. In the parallel case the third base is one
column to the right for upward rays and one to the left for downward rays.

Let $f$ be the maximum of $r$ and all new column coordinates. Require
$q_x\ge f-2$. Set $r'=f-q_x$ and translate by $-q$. The absolute
frontier can only advance. Update the occupancy mask by union with
the new sites and reservations, discarding columns left of $f-2$.
On vertical translation use every label met by the translated old
label. For example, for $q_y=1$ the old top label becomes both $1$
and the top label, while the bottom label stays at the bottom. For
$q_y=-1$ reflect this rule. Fill all gaps between blocked labels in
the same column. These operations only enlarge the forbidden set.
Update the H mask by ordinary exact translation, retaining only the
new four columns and five rows, and inserting the new H at the origin.

Induction proves the invariant. Discarded occupancy columns remain
entirely blocked, and vertical shifts never uncover old reservations.
The new H is distinct from all earlier sites and its P route avoids
them too. The H update can lose genuine sites but cannot invent any.
For each edge credit

$$
 v=\#\{\text{remembered H sites adjacent to }q\}-[k=0],
$$

where $k$ is the flag and brackets denote an indicator. For a zero
gap the current H is among these sites, so the credit is nonnegative
and subtracts precisely the covalent pair. Every credited pair is
counted only when the later H is placed. The actual score is therefore
at least the sum of credits. A state is terminal if $(1,0),(2,0)$
are both unblocked. Since $r\le2$, this permits any rightward tail.

### 3.3. Compression and the optimization algorithm

Enumerate the reachable physical states starting from the stated
initial state. Split terminal from nonterminal states. Refine by
the old class and, for each flag and each destination class, the
maximum edge credit to that class, with absence distinct from zero.
Repeat until no class splits. For each nonempty offer retain an edge
with that credit between classes. The program rechecks equality of
the offer lists for **every** member of every final class. Consequently
any class path lifts from any physical state in its starting class.
At each step choose an edge attaining the prescribed credit into the
prescribed class. Terminal status is constant within a class.

The replay has 207,909 physical states, 4,779,769 physical edges
and 7,227 classes. Write $i_0$ for the initial class. Let $G_i(w)$
be maximum terminal credit for flag word $w$ starting in class $i$,
with $-\infty$ for infeasibility. Then

$$
 G_i(\epsilon)=
 \begin{cases}0&i\text{ terminal},\\-\infty&\text{otherwise},\end{cases}
 \qquad G_i(kt)=\max_{i\xrightarrow{k,v}j}\big(v+G_j(t)\big).       \tag{3}
$$

The maximum of an empty set is $-\infty$. Section 5 proves feasibility
at $i_0$ for every word. Compute (3) backwards and follow maximizing
choices forwards, lifting them to physical moves. The decoder uses
Section 2 and the two reserved tail rays. Also do this for the reversed
input with exchanged tails, reversing the resulting walk back into
chain order. Reversal preserves score and feasibility.

## 4. Additional walks and the output rule

For a few short flag words we use a third candidate. Each line of
[mobile.txt](mobile.txt) consists of three fields.

1. The flag word.
2. The step indices in the six-direction list from Section 1 for
   the representative walk from the first H through the last H.
3. An outward direction from the first H, one direction per long
   gap in order, and an outward direction from the last H.

For this table all six ray directions are permitted. The first H is
at the origin. The [table checker](layouts.py) parses the step counts,
checks the simple representative walk, and checks disjointness of
all reservations as in Section 2. It counts all adjacent pairs of
H sites and subtracts $Z$. Each record also works in reverse by
reversing the gap lengths and exchanging tails before construction,
then reversing the resulting list of sites.

**Finite ray check.** Let $M$ be one more than the number of sites
on the representative walk. All finite sites and ray bases, including extra
corners and the first site of the last tail, have coordinates of
absolute value at most $M$. A point hit on a ray is at distance at
most $2M$ in steps. For two nonparallel directions the determinant
has absolute value one. By solving the two equations for a meeting
point, each ray parameter has absolute value at most $4M$ since the
base differences are bounded by $2M$ per coordinate. For parallel
rays any intersection includes one of the bases, reachable within
$2M$ steps from the other. Thus checking parameters $0,\ldots,4M$
is exact. The 519 records cover 1,008 oriented words of 7 to 25 gaps.
The way in which the records were found has no role in the proof.

For example, the entry

```text
LLLLLSS 4313102055022151553 5422525
```

gives 11 contacts for any lengths of the first five long gaps and
any tails. Here $U=14$, so 10 contacts suffice. The two graph
optimizations each credit 9 in this case.

**Output rule.** [mobile.py](mobile.py) takes the highest actual
score among the two graph candidates and the table candidate if
present. It returns a walk in the original chain order. One may
always check the score by inspecting all pairs. The implementation
looks up earlier H neighbors and subtracts covalent pairs.

**Running time.** The graph and the table are absolute constants.
[mobile_solver.cpp](mobile_solver.cpp) performs $O(N)$ stages for
each orientation, each scanning at most the fixed graph. It saves
the suffix values at block boundaries and repeats the recurrence
on individual blocks to recover choices. With block size
$\max(256,\lfloor\sqrt N\rfloor)$ it needs $O(1+\sqrt N)$ value or
choice vectors. The representative walk has $O(h)$ steps. Expanding
the routes costs linear time in the original input length $n$.
Scores and coordinates require $O(\log(n+2))$ bits. Even checking
all pairs for collisions and contacts gives polynomial time. As
usual the mathematical algorithm uses integers large enough for
the input. The executable uses 64-bit graph scores. Neither the
proof search nor any enumeration of alternate string patterns
is needed on a new input.

## 5. An induction for all lengths

A profile is a vector indexed by the 7,227 classes. An entry is an
integer lower bound or the symbol $\bot$ meaning **no claim**. Use
$\bot$ as $-\infty$ in comparisons and maxima, never adding a finite
number to turn it into a claim. Each profile carries a tag $p$, equal
to one if the suffix starts with a positive flag. The empty suffix
also has tag one.

Set $B(\epsilon)=0$. Count runs of zeros at their right ends. Prepending
a flag $k$ to a suffix $t$ of tag $p$ increases $B$ by exactly

$$
 c(k,p)=4-[k=\mathsf L]-[k=0]p.                                   \tag{4}
$$

For a suffix $t$, we seek a profile $V$ of its tag satisfying
$V_i\le14G_i(t)-5B(t)$ wherever it makes a claim. Start with the
empty profile, zero on terminal classes and $\bot$ elsewhere.
By (3) and (4), a sufficient rule for assigning profile $W$ to $kt$ is

$$
 W_i\ \le\ \max_{i\xrightarrow{k,v}j,\ V_j\ne\bot}
          (14v+V_j)-5c(k,p)
 \quad\text{whenever } W_i\ne\bot,                                 \tag{5}
$$

with new tag $[k\ne0]$. Different coordinates may use different
edges. Those choices are allowed since a fold starts in only one class.

**Finite certificate A.** [mobile_rate.cpp](mobile_rate.cpp) produces
4,442 profiles including the empty one. Its final loop checks that

* every such profile satisfies $V_{i_0}\ge-43$,
* for each of the profiles and each of the three flags, there is a
  profile of the required tag satisfying (5).

The 13,326 inclusions are checked with the original recurrence. For
reproducibility the search starts with the empty profile, applies (5)
with equality, discards entries below $-76$, caps entries above $80$,
and retains coordinatewise minimal vectors per tag, treating $\bot$
as least. It processes newly retained vectors until exhausted and
includes the empty profile explicitly in the final check. The cutoffs
and removal of dominated vectors are search aids. The final loop
recomputes (5) without them, checking every claimed entry. Its comparison
for an absent maximum uses $-10000$, below any possible finite test
threshold. All stored claims fit in signed bytes and the arithmetic
of comparisons uses ordinary integers.

Induction from the empty suffix now gives a profile for every word,
hence $14G_{i_0}(w)\ge 5B-43$. In particular there is a terminal
path. Since the output score dominates this credit, using (1) yields

$$
 14S\ge 5B-43\ge 10\,\mathrm{OPT}-78.                              \tag{6}
$$

For $N\ge72$ this also gives

$$
 14(3S-B)\ge B-129\ge 3N-129\ge87>14\cdot6.
$$

The quantity $3S-B$ is integral. It is therefore at least seven,
which proves $3S\ge2\,\mathrm{OPT}$ by (1) throughout this range.

## 6. Removing the loss for all shorter words

It remains to prove $3S\ge2\,\mathrm{OPT}$ for $1\le N\le71$.
There are more than $10^{33}$ words of 71 flags alone. We certify
families of words by keeping track of which shorter families led to
each profile. This permits splitting only those families whose common
bound loses too much.

### 6.1. A partition of suffixes

Build layers by suffix length, starting with the same empty profile.
Write $b(\epsilon)=0$. Now a node $X$ carries a profile $V(X)$
lower bounding

$$
                     3G_i(t)-B(t)+b(t)                             \tag{7}
$$

for every suffix $t$ in its family. Keep the same tag convention.
For a link from $X$ to the shorter node $Y$ labelled $k$, include
all $kt$ with $t$ in $Y$ in the family of $X$. Define its fee

$$
 d(k,Y)=c(k,p_Y)-[\,|Y|=0\text{ and } k\ne0\,],
$$

where $|Y|$ is the suffix length of the layer. The adjustment when
prepending to the empty word contributes the right endpoint $b$ once.
For every link and every claimed coordinate require

$$
 V_i(X)+d(k,Y)\ \le\
 \max_{i\xrightarrow{k,v}j,\ V_j(Y)\ne\bot}
        \big(3v+V_j(Y)\big).                                       \tag{8}
$$

This implies (7) by induction. The empty node has just the empty word,
so the basis follows from (3).

**Finite certificate B.** In [mobile_cover.cpp](mobile_cover.cpp)
the routine `extend` generates one candidate per shorter node and
flag using (8), dropping claims below $-17$ and clipping above $26$.
It merges into a coordinatewise weaker profile of the same tag when
possible. A newly inserted weaker profile inherits **all** links of
any node it replaces. The routine `validate` checks the resulting
layers directly, with no clipping. It verifies the lengths and tags,
that each shorter node and each flag has exactly one parent, and that
every finite entry in (8) has an actual paying edge. Thus the families
partition all words at every length, regardless of any choices in
merging. All 407,055 links in the 71 layers pass these tests.

At a root node of a given positive length, $p_X=a$. Therefore
$V_{i_0}(X)+a\ge7$ suffices for its entire family by (7) and (1).
This test alone succeeds for **all** families at lengths 35 through 71.

### 6.2. Opening the remaining families

For a root missing the last test, start with the empty exposed prefix
$u$, the root $X$, and threshold $T=7-a$. Let $F_i(u)$ be three
times the maximum credit of a path from $i_0$ to $i$ reading $u$, with
no terminal requirement. Initially only $F_{i_0}=0$ is finite.
Throughout the traversal, $T$ equals $7-a$ plus the fees of all
links exposed along this path. For any $t$ in the current node $X$,
these fees sum to

$$
                    B(ut)-b(ut)-B(t)+b(t).
$$

This follows by telescoping the individual increments.

If $F_i(u)+V_i(X)\ge T$ for some class with both entries present,
then for **every** $t$ in $X$ we can concatenate the prefix path and
a suffix path starting in that class. By (7) their combined credit
times three is at least $B(ut)+7-a-b(ut)$, as required. Otherwise
visit every link $(k,Y)$ with prefix $uk$, threshold $T+d(k,Y)$
and new forward values

$$
                  F_j(uk)=\max_{i\xrightarrow{k,v}j}(F_i(u)+3v).
$$

These children cover the entire family and have shorter suffixes.
At the empty node there is just one word $w=u$. The checker independently
recounts $R,L,a,b$ and confirms $T=B+7-a-b$. It now uses (2).

For each such word it checks in turn whether the largest terminal
forward value, three times the reverse graph credit from (3), or
three times the checked table score is at least $2U(w)$. The output
rule of Section 4 dominates any of these witnesses after division
by three. A missing or insufficient final witness aborts the replay.

The traversal made 3,037,579 calls, reaching 41,754 individual tests.
Of these, 1,328 needed the reverse comparison and 1,008 then needed the
table. All passed. The partition, the prefix test and the tests at
the empty node therefore prove the claim for every flag word through
length 71. The evaluations use only the three gap types, and the
disjoint reservations allow every compatible choice of lengths and
tails. Together with Section 5 and the trivial cases this proves
both inequalities in the theorem. $\square$

## 7. Reproduction and scope of the checks

From the `HP2DTri` directory use a C++20 compiler and Python 3.10 or
later, with assertions enabled in both. Only the standard libraries
are needed. To **fold** a word, run

```sh
mkdir -p .scratch
c++ -std=c++20 -O3 mobile_solver.cpp -o .scratch/mobile_solver
echo PPHHHPHHPPPHHPPH | python3 -B mobile.py
```

Input is one HP string per line. Each output line starts with the
contact count, followed by the integer coordinate pairs in chain
order. This example scores 10. For many strings, use one process so
graph generation is shared. In Python, `mobile.fold(word)` returns
the list of sites alone.

To **verify** the theorem, run

```sh
./replay_mobile.sh
```

The script runs serially. See [the saved output](MOBILE_REPLAY.txt).
The two main finite checks are `mobile_cover` and `mobile_rate`. The
former reads only the word and score pairs freshly verified from the
walk table. It also writes the individual comparisons to
`.scratch/mobile-leaves`. All profile vectors are rebuilt during
replay. The following additional checks challenge different parts of
the argument.

* [mobile_audit.cpp](mobile_audit.cpp) reads the physical graph and
  tests each edge using coordinates rather than the mask transition
  formulas. It checks the initial and terminal conditions, legality,
  preservation of reservations, validity of remembered H sites,
  credit and availability of each class offer from every representative.
  For vertical rays and old occupancy it suffices to test heights from
  $-4$ through $4$. Beyond them both old and translated labels are
  constant because $|q_y|\le1$, and all ray bases lie within two rows.
  The left cutoff is monotone by the frontier check.
* [mobile_leaves.py](mobile_leaves.py) recomputes all 41,754 individual
  upper bounds by enumerating integer partitions and counting letters
  and alternating centers directly. For each word it chooses a
  reproducible mixture of actual gap lengths and tails, constructs
  the output walk and checks all contact pairs using
  [checks.py](checks.py). The least margin $3S-2U$ was zero, with
  1,420 equalities. Equality against this **upper bound** does not
  establish equality against the optimum.
* [mobile_check.py](mobile_check.py) verifies 7,056 table expansions
  and 23,133 walks for 11,056 inputs. Cases include every flag word
  through eight gaps, transitions between proof ranges and between
  reconstruction blocks, and long odd and even runs.
* For a separate optional comparison, run `python3 -B mobile_exact.py`
  after building the solver. [This check](mobile_exact.py) enumerates
  all self-avoiding walks up to translation and rotation of the first
  step, deduplicating contact maps, for every HP input of length at
  most ten. The algorithm returned an optimum for 1,974 of 2,047
  strings. The least ratio among positive optima was $4/5$, first
  seen at `HPHPHPH` with four contacts versus five.

The all-length claims rely on the geometric lemmas and the finite
integer certificates in Sections 5 and 6. The extra physical tests
and exact comparisons are regression evidence. The [Lean proof](Lean/README.md)
certifies both inequalities and polynomial-time output for a single
solver. [Ratio.t13](Lean/Ratio/Final.lean) is a closed theorem about
the unrestricted optimum. The Lean kernel checks the certificate
conditions on generated data. [Nanoda](Lean/NANODA_ACCEPTED.json)
independently checked the exported proofs of both final statements.
The separate C++ and Python implementations
are outside the formal statement.

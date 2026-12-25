# Formula roles, scheduled soundness and the fixed gap

The principal results here are [Dimensions.simultaneous](TriAPX/LevelSound.lean) for a common host, and [Single.Clock.below](TriAPX/OneLoss.lean) for one level. Both are conditional on a schedule. This note separates what the schedule must supply from what the Lean proof constructs.

## Ranking the columns

Take a level of $n$ clauses, with the literals of each clause in strictly increasing variable order. Only variables used by the level are live. Each live variable and each of the $46n$ advancing gates gets a central column and two distinct auxiliary columns.

Give each core a parent variable $v$. For a variable it is the variable itself. For gate $j$ of group $b$ in clause $i$ it is the literal at position $b$ of that clause. The key is
$$
 (46n+1)v + \begin{cases}
 0 &\text{for a variable},\\
 46i+23b+j+1 &\text{for a gate}.
 \end{cases}
$$
All indices start at zero. The offset is strictly below the multiplier, so keys of different parents are ordered. A positive offset determines all three gate indices. This proves uniqueness even when many clauses use the same variable gap. Each group occurs after its parent and before the following literal, with its tests in increasing order.

[FiniteRank](TriAPX/FiniteRank.lean) takes the rank of a key by counting strictly smaller keys. A strictly smaller key has smaller rank since its predecessor set is strictly contained in the other one. The rank is in range and injective, hence bijective by the cardinality equality. Its inverse is the unique member selected by a finite search. [ColumnKey](TriAPX/ColumnKey.lean) and [ColumnRank](TriAPX/ColumnRank.lean) assign positions $3r,3r+1,3r+2$ to the trio of rank $r$. [LevelPart](TriAPX/LevelPart.lean) shifts the result by a level offset and provides a partial inverse for decoding the supply list.

## Reading the rows and disk catalog

The rows of a clause are its main row followed by the 46 short rows in group and gate order. [LevelRoster](TriAPX/LevelRoster.lean) proves that the wall indices at both ends of each row recover the correct shared turns. A turn with repeated anchors can have multiple indices.

In left-to-right order the literal tests are at positions $0,24,48$ and the advancing tests at $24b+1+j$. [TestRoles](TriAPX/TestRoles.lean) numbers these in backbone order by reflecting in 48 when needed. Let $t$ be this test index. Within the level the disk indices in [DiskNumber](TriAPX/DiskNumber.lean) are
$$
\begin{array}{ll}
 95(n-1-i)+45-(23b+j) &\text{short test},\\
 95(n-1-i)+46+t &\text{main test},\\
 95n+N-1-c &\text{supply gate at local column }c.
\end{array}
$$
Here $N$ counts the columns of this level. The first two lines partition each clause's 95 positions. Distinct clauses have disjoint intervals, and the column indices occupy the remaining $N$ positions. Lean proves range, injectivity and invertibility. The reverse order of clauses, short tests and gates accounts for reversing the near-to-far insert.

## What the clock buys

A [Listing](TriAPX/LevelTimes.lean) fixes level and role indices. Its Times predicate relates the common gate and variable tables to the level's roles and specifies the two [stripe schedules](STRIPES.md) and test-entry times for main and short rows. [LevelTests](TriAPX/LevelTests.lean) uses the same column from the [supply list](COORDINATES.md) in both occurrences of a private test. The two auxiliary columns are obtained by the neighboring ranks. Every required order comparison follows from the key order and the proved spacing of columns.

[MakeClause](TriAPX/MakeClause.lean) constructs ClausePlan with the three literal phases, both advancing runs and all 46 checks. [LevelAllocation](TriAPX/LevelAllocation.lean) proves that every one of these stations uses just the appropriate gate trio, disk and turn roles. The earlier incidence proof bounds their impact using the occurrence bound $d$.

On a common scheduled word, one fold of score $S$ produces one assignment simultaneously satisfying
$$
 p\,u_i\le d\big(82p(U-S)+968 n_i\big)
$$
at every level, where $u_i$ counts its failed clauses and $p$ is the label period. This holds for all unrestricted folds, with no closeness-to-optimum hypothesis.

## One level and the clock specification

[OneLevel](TriAPX/OneLevel.lean) computes all dimensions, the column numbering, gate and variable tables and a catalog from a nonempty sorted formula and positive period. There are $N+95n$ disks. The first $95n$ have radius $m$, the others $M$. For a variable unused in the formula the table points to the first literal of the first clause. Its value has no effect on failures.

[OneClock](TriAPX/OneClock.lean) proves the required radii and within-row index order. In particular a test in backbone position $k$ has disk index $95(n-1-i)+46+k$, for both orientations. The following one-level timing obligations are discharged in [the constructed insert](RAIL.md).

1. Construct the near-to-far triples J, with its ordered copies, and the disk intervals U with their reading directions, separation and catalog order.
2. Verify the two [floor clocks](FLOOR.md) and that the scheduled disk intervals end no later than the first left floor socket.
3. Verify the gate-entry time and preceding-supply conditions against the two first turns.
4. Place the disk intervals between the row feet and verify both row duration and test-entry equations in [RowInsert](TriAPX/RowInsert.lean) and [StripeDue](TriAPX/StripeDue.lean).

The last three items are exactly Single.Clock once J and U are constructed. Under that predicate [OneLoss](TriAPX/OneLoss.lean) derives the [negative value gap](GAP.md) for $p\ge1936dg$ whenever every assignment fails at least $n/g$ clauses. It also rules out every fold above the separation threshold. No drawing is used in this implication. [GeneratedHost](TriAPX/GeneratedHost.lean) establishes the schedule. [The matching positive drawing](GAP.md) is proved. The source hardness theorem and running-time guarantees are still necessary for a full fixed-gap proof.

## Timing recursion

The following is the recursion for discharging Clock. See [the insert proof](RAIL.md) for the current verification boundary. Work first in integer time and convert to natural indices after proving nonnegativity. In every occurrence let $w$ be socket span, $e$ the common disk port offset and $\lambda$ the disk word length. Distances are always in steps.

* In the supply sequence set $D_i=\sum_{j<i}(2(T-1)+w_j+\lambda_j-2e)$. The first socket time at column $i$ is $t_i=v_i-c_A+2(T-1)+D_i$, where $v_i$ is the relative left socket. Its first H is at $t_i+1$ and the disk starts at $t_i+2w_i+T+19$. The two extra vertical legs outside the sum are the initial descent and the rise for the present anchor. For turn zero the same formula uses $Z+30M$ in place of $v_i$ and the complete sum. The final rise replaces the rise for an anchor.
* Let $u_t$ be the first socket time of turn $t$. Within that turn the copy times relative to $u_t$ are given by the pitch and the sum of preceding widths. For any singleton turn the duration is $2w$. For the repeated turns it is Turns.duration. Set $u_{t+1}$ equal to $u_t$ plus the group's duration, ten steps to the outer foot, the row duration including all disk extras and another ten steps. For the floor this increment is exactly Turns.cross, so the cut is $u_q$. After the last group only the horizontal distance to the exit remains.
* In the signed left-to-right clock let $a=L+\mathrm{cellTime}(j)-e+\sum_{\mathrm{prior}}(\lambda-2e)$. The near-to-far starting time of this disk is $a$ on an even row and $-a-\lambda$ on an odd row. In either case the signed exit time is $a+\lambda$. The previous test contributions cancel when comparing consecutive intervals. For distinct test cells the remaining separation follows from the step size and the two terminal offsets.
* To avoid a quadratic number of distinct separation lemmas, prove that each supply pair, turn and row lies in its allotted interval, with the necessary endpoint margins. Then use monotonicity of the interval boundaries. For the disk order use the three explicit formulas in DiskNumber. The dummy row when $47n$ is even has the same duration formula with no test extras.

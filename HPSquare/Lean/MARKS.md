# Numbered marks and skipped ranks

This note covers the checked counting and arithmetic parts of Section 3 of [the review](../REVIEW_APX.md). The [enclosure theorem](ENCLOSURE.md) supplies the geometric lower bound on each perimeter. The recovery argument below verifies the identification and upper bounds under the pointwise program rules.

## Indices and alignment

Take one of the [five-row blocks](VISITS.md) with $n$ sites per row, $k$ selected columns and $f_0=n-k$. Write $d$ for the number of non-full sites on the two B rows. In a low-loss fold $f_0\le4d$ and $d\le s$, where $s$ denotes the total score deficit. Number all selected columns in increasing order on the first row. The same enumeration is strictly increasing on each of the other four rows.

On a row let $p_i$ be the zero-based rank of column $i$, also numbered from zero. The interval $i$ contains spacer indices $p_i$ through $p_{i+1}-1$ and skips $p_{i+1}-p_i-1$ ranks. Here spacer $a$ joins H ranks $a$ and $a+1$. Write $S_i$ for the sum of skips strictly before interval $i$. Then $p_i=p_0+i+S_i$, so the total skips are at most $f_0$. An index $a$ in interval $i$ satisfies

\[
 p_0+i+S_i\le a\le p_0+i+S_{i+1}.
\]

The cost of interval $i$ is the sum of skips on the five rows. Total cost is at most $5f_0$. On **any one row** in a range of total cost $E$, spacer displacements differ from interval-index displacements by at most $E$, including both endpoint intervals. If two rows have a synchronized starting mark, offsets from that mark differing by at least $g$ preserve strict order across the rows whenever $2E<g$. These are RankList.Holds.offset, Grid.displacement and Grid.mark_order.

The manuscript counts spacers in the program from one. In the zero-based arm coordinates the incoming guard link is spacer $b=G/2-1$. If $t$ is the number of groups in this list, the outgoing link is $b+(39+33t)g$. The movements of block $j$ are thus at $b+(10+33j)g$ and $b+(29+33j)g$, giving the stated $10g$ clearance at either end. The four numbered spacers are

\[
          b+(18+33j+u)g,\qquad 0\le u\le3,\quad 0\le j\le t .
\]

Use $g=3$ for the mobile list and $g=M$ for either rail. Program.grid_find and Program.grid_unique locate program spacers between the guards in exactly one interval on each row. Program.code_framed specializes this to the four positions in every block. This is a statement about indices. Program.sum_length identifies the exact backbone spacing with the sum over this half-open rank interval in either traversal direction. RankList.contains gives the contribution of any one spacer and RankList.upper bounds the sum by 118n plus one exceptional charge. The final section describes the explicit schedule and its remaining input parameters.

## Counting overlapping ranges together

On one row take the inclusive interval range from the first numbered spacer of each block through the fourth. Declare a range expensive when $4E\ge g$ for its cost $E$. The following estimate incorporates overlap directly.

Charge each interval of cost $c$ in a block's range the amount $\min(g,4c)$. The sum over an expensive range is at least $g$. If an interval belongs to $q\ge2$ ranges, take the smallest and largest such block indices $a,z$. The start of the interval is at or before the last numbered spacer of $a$, and its end is after the first of $z$. It skips at least $(z-a)g\ge(q-1)g$ ranks on this one row. In particular $qg\le2c$. At multiplicity one the charge is at most $4c$ as well. Summing over intervals proves

\[
             g\,\#\{\text{expensive blocks on this row}\}
             \le 20f_0\le80d.
\]

An overlap forces both ranges to be expensive. In particular a surviving range is disjoint from all others. On the two rails $g=M>672s$ excludes every expensive block on every row. This does not yet prove survival of the activation groups. See Grid.overlap_budget, Grid.lost_size, Grid.separate, Program.code_cost and Program.rail_cheap.

In a surviving range the four numbered positions occupy four different intervals. Any two in one interval would force $g$ skips. The first and last interval indices differ by at most $3g$ by their positions on the given row. On any one row the difference of spacer indices in the range is therefore less than $3g+g/4$, by the displacement estimate. See Grid.increasing and Grid.span.

## The numerical synchronization test

Let $D=118N$, $w=10000D(t_{\rm mobile}+1)^2$ and $V(u)=w/4+10Du$. The four choices for a positive block number $j$ are $j,-j,j^2,-j^2$. Size.code_bounds proves $0.249w\le V\le0.251w$ and $V\ge3$ for each such choice, on all three lists.

Suppose a rectangle has $x,y$ interior coordinate counts, accommodates at least $V^2-V-1$ interior sites, and a perimeter $P$ satisfies $4+2(x+y)\le P$. Then $4V<P$, since otherwise $xy\le(V-1)^2<V^2-V-1$. The scale margin excludes paying this much with just $4+2D$ and three times any one width. Code.perimeter and Code.both prove these numerical implications. Program.interval_test now gives the geometric inequality with the two actual interval sums for any three consecutive rows of a local list, from a single covered inner spacer of length at least $V^2-V$.

Suppose inner, outer and center numbers $i,o,c$ satisfy
\[
   4V(i)<4+3V(o)+V(c)+2D
\]
and the three further inequalities obtained by replacing the arguments by their negatives, squares and negative squares. Since $10D>4+2D$, the first two imply $4i=3o+c$ by integrality. The last two give $4i^2=3o^2+c^2$. Thus $3(o-i)^2+(c-i)^2=0$, so all three numbers coincide. This is Code.synchronize. Window.sync supplies the four inequalities using the interval estimates and local distance rules.

## Recovery of the four numbers

Program.recover now proves the five-row coincidence from local spacer rules for every low-loss fold and each block cheap on both inner rows. Program.recover_rail removes the cost condition on either rail. Here is the checked argument.

Measure positions from the left guard link in units of the pitch $g$. The numbered slots have offsets $18+33j+u$ for $0\le u\le3$. The two movement offsets have residues $10,29$ modulo 33. The guard links are at zero and $39+33t$, so residues $0,6$ suffice. The two activation positions following the movement at $29+33j$ add residues $31,0$ on an outer row. These residue sets may overcount the exceptions.

On a cheap inner window each interval has fewer than $g$ skips on each row, leaving at most one slot in that interval on that row. The span estimate above says that two slots anywhere in the window on a fixed row have offsets differing by at most three. The allowed non-numbered exceptions are spaced at least four apart on the center and two apart on the outer row. Thus at most one of the four intervals can have a central exception and at most two can have an outer exception. At least one interval has neither. These are Window.short, unique and clear.

Apply Program.interval_test at that interval. On either boundary, ordinary spacers contribute at most $D$ in total, with at most one further numbered charge. If a boundary lacks a number, the perimeter is at most $4+2D+3\lfloor251w/1000\rfloor$, impossible by Code.both. Thus **both boundaries** carry a number there. On each of those rows the distance to a non-numbered exception exceeds three offset units, clearing the entire window. Repeating the argument forces a number on each boundary at each of the four intervals. On either row the four slots increase strictly, must belong to a single block, and must exhaust its four positions in order. With these identified boundary distances Window.exact_bill gives the four precise comparisons for Code.synchronize. They force the block numbers on both rows to equal the inner number.

Do this for both inner rows. They both agree with the holder of the corresponding central spacer, giving one ordinal for each of the four numbers across all five rows. This last identification uses uniqueness of the holder even when a column interval skips some ranks. The proof does not bound the size of movements or activation spacers using any numerical scale.

## Literal spacer schedule

The generator in Slots, Plan, Lists and Generator takes integer parameters and returns Plan.word. Its shape follows [RAILS](../RAILS.md). The ordinary step is 118. Set $Z=4(\mathrm{scale}+1)$, $FZ=4\,\mathrm{frames}$ and $h=w+4$. Mobile radii are supplied as half their scaled values $z$ and mobile movement entries encode $4+2d$ for unrestricted nonnegative $d$. In particular the two boundary movements need not coincide. This contains each intended schedule for which $Z$ and $FZ$ are positive multiples of four, the scaled mobile radii are even integers, and all mobile movements are even and at least four. It also allows many inputs unrelated to matching instances.

For each list the generator computes the quotient after subtracting the left link position and dividing by the pitch. It checks the original position for exact equality to the reconstructed slot, including when natural subtraction truncates. Slots at $0,39+33t$ are links. Slots $10+33j,29+33j$ are the two movements for $0\le j\le t$. The four numbered slots of that block are $18+33j$ through $21+33j$. Slots $31+33j,33+33j$ are the activations of group $j<t$. The second belongs to quotient $j+1$ with remainder zero. The last movement is followed by no activation. The independent concrete checks in Sanity.lean test these endpoints on a four-group rail.

Plan.legal proves that every distance used by the program is even and at least four. Plan.rules discharges the pointwise rules on each of the three lists. The other six rows have the prescribed bridge at the incoming link index and ordinary spacers elsewhere. The span $S$ is computed as $400Z$ plus the sum of the lower central rail steps between the first and last program ranks. There are exactly $A-1$ such spacers. Plan.rail_sync and Plan.mobile_sync apply the synchronization result directly to folds of this word. The construction of parameter values from an actual matching instance, polynomial-time generation, and correctness of the realizing drawing remain separate obligations.

## From blocks to activations

Write $f_0=n-k$ and let $d$ be the combined deficit on the two local B rows, so $f_0\le4d$. Discard the union of the two inner rows' expensive blocks. Its size times $g$ is at most $40f_0$ by the overlap count. Charging each block to both neighboring groups costs at most $80f_0$ in the same units.

On the lower inner row, form the inclusive interval range from number four of block $j$ through number one of block $j+1$. For groups whose starting block is cheap on both inner rows, these ranges are disjoint. Indeed, for $j<k$ the last ordinal in the former is at most the ordinal of number one of block $k$. This is strictly before number four of block $k$. Thus discarding ranges of cost at least $g/4$ adds at most $20f_0$ to the weighted count. Grid.reject_bound and Program.drop_bound give
\[
   g\,\#\{\text{groups discarded}\}\ \le\ 100 f_0\ \le\ 400d.
\]
The explicit rejection set may include a terminal block index with no following group. The bound even allows this redundant entry. In the low-loss case all eight rail groups are retained, since their pitch exceeds 672 times the total deficit. For the mobile list the count is at most $400s/3$ where $s$ is the total score deficit. This is a group count. Decoding whole pieces and matching witnesses is a later step.

On a retained range both endpoints are synchronized across all rows. Put $E$ equal to its cost. Two spacers at different pitch slots differ by at least $g$. If both are in this range, even on different rows, their holder indices are strictly ordered by the displacement estimate since $2E<g$. Take the holder on an inner row of either activation position $31+33j$ or $33+33j$. It lies in this range, and the two activation ordinals are strictly ordered even when read on different rows. Every other spacer in either interval on any row has ordinary length, by Grid.Kept.isolate and Trigger.ordinary.

The center pays at most $D=118N$. The inner load is at least $z^2+118+2h+2$ steps. If $z\ge D+3$, the perimeter test with $V=z$ forces the activation slot itself on the corresponding outer row. Otherwise the perimeter would be at most $4+2D$. With this slot included, the outer boundary pays at most $D+4(z+1)+2h$, giving perimeter at most $4z+2h+2D+8$. Trigger.recovered states the scale condition explicitly. Trigger.perimeter holds even without it. For the mobile list, Trigger.in_strip puts the whole corresponding face region inside the common strip.

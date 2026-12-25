# From the shortened word to observed rows

This connects the [chord enclosure](CHORDS.md) to the [delay test](DELAY.md). All times below are integer step counts. A row uses the contacts at its two ends, with wall contact $Y$ on the left and $X$ on the right. The insert index of $Y$ may be larger or smaller than that of $X$.

## A clock in either direction

In the insert interval bounded by the two contacts, let $S$ be the set of indices left after removing the open intervals of the shortcut edges. Neither endpoint is lost. Each shortcut endpoint survives, even when two shortcuts meet there. For consecutive members $i<j$ of $S$, either $j=i+1$ or $i+1$ is strictly inside a removed interval. In the latter case that interval must start at $i$ and end at $j$ since its endpoints survive and $i,j$ are consecutive in $S$. Both cases give actual adjacent sites of the fold.

Let $r(i)$ count retained indices strictly smaller than $i$. Consecutive retained indices have ranks differing by one. Induction from the previous retained index and the triangle inequality bound the distance between sites $i,j$ by $|r(i)-r(j)|$. The elapsed time starts at the insert index of $Y$ and is the absolute rank difference from there. Since the starting index is an endpoint, absolute time differences agree with absolute rank differences. This proves the speed requirement in either orientation.

For retained $i\le j$, every removed interval meeting $[i,j)$ in its open part is wholly contained in $[i,j]$. These open parts are disjoint. Subtracting their sizes gives exactly

$$
 r(j)-r(i)=j-i-\sum_{i\le a<b\le j}(b-a-1),
$$

where $(a,b)$ ranges over the chosen shortcuts. Skips.duration handles both orders. Sanity.lean checks both directions on an explicit seven-letter fold with a shortcut bypassing the center.

## Which shortcuts to take

RowTests orders the good test units along the backbone between the two contacted insert letters. For each use the selected $A$ contact of [its local decoder](LEVELS.md). The sizes and terminal checks put those edges inside disjoint local intervals. Both terminals of every unit survive, and exactly its own shortcut contributes savings between its terminals. The elapsed time across the unit is its bypass length, at most the local error allowance. The entry is the earlier terminal in left-to-right reading.

## Working trials

Journey stores the placed chord, its selected shortcuts, registration and size hypotheses. Let $x,y$ be the nominal right and left targets and $t$ the full shortened time. The sufficient word-length test for a clause row is

$$
 100000(t-(x-y)-2M+20E)\le400001 M.
$$

Replace the right side by $M$ for a short row. The $20E$ pays the discrepancy at both contacts. The starting height bound follows from the left contact and the floor scale. For entry time $t_i$, column $s$ and scaled offset $u$, the sufficient test is

$$
 |100000(t_i-(s-y)-2M)-u|+1000000E\le M.
$$

Only the left endpoint correction occurs here. Journey.row and Journey.timed turn these tests into statements about the true positions.

Working.from_supply uses the selected supply marker and its local unit to construct an earlier gate. For the tested gate the earlier interval alone guarantees disjointness from the test disk. The two neighboring working gates give [actual auxiliary passage vertices](OBSTACLES.md). Journey.trial packages these facts, the height band, and the entry schedule into the Trial required for the delay proof. In particular no existence assumption on the path between passages is used.

The construction still needs to verify these length tests, the placement of the required units in each row and their positions relative to the gates. The trial instances must be assembled for the clauses and short rows with the correct shared centers, spacing and incidence bounds.

## Comparing with the nominal word

A free observation is outside every open local interval. It may be a terminal. Both contacted insert indices and every entry terminal are free. Between two free observations the shortcuts used are exactly those of the local units whose full terminal intervals lie between the two observations. This follows from the strict order and disjointness of the local units and the placement of both shortcut endpoints within their unit.

In the nominal clock, start with the absolute difference of word indices and subtract $\lambda_i-w$ for each such unit, where $\lambda_i$ is the terminal-to-terminal word length in steps and $w$ is the chosen nominal width. RowTests.discrepancy proves that actual time minus nominal time is the sum of $\mathrm{bypass}_i-w$. The actual bypass and $w$ both belong to $[0,e]$ for local error allowance $e=E_*$. Hence 49 tests cost at most $49e$ in absolute error, simultaneously for the entire row and any entry time. This applies also when the word runs right to left.

Put $T=T_0$, $j=J_0$, $b=b_i$. The allowance for a nominal estimate is

$$
 A=(30+q)T+(2j+800)b+100e.
$$

Use $j\le10^5(q+1)$ and $b\le6(q+1)m$. Then $(2j+800)b\le1206000(q+1)^2m$. The relations $m=10^6(q+1)T$, $0\le e\le T$, $10\le E\le T$ and $M=10^{24}(q+1)^6m$ imply $100000(A+49e+20E)\le M$. RowScale.budget checks this with exact integers. Timetable.journey, Timetable.short and Timetable.scheduled therefore accept nominal length and time estimates with allowance $A$.

## Phase compensation and clearances

Use the unscaled phase $p$ and spacing $d_0=M/100$. If a test occupies cell $j$ at phase zero, it moves to $j-100p$. Its center time from the left foot at $l$ is

$$
 2M+(20+i)T-1+(j-100p)d_0-l+pM+200pb+(2(j-100p)-1)b.
$$

Both terms involving $p$ cancel exactly. Subtract the socket half-width and add any fixed sum of earlier subword expansions. The result is unchanged, as proved by same_index. The total approach cost is also fixed by the complementary phase on the other end, as proved by row_shift. Given foot errors and contact-to-foot lengths at most $T$, a socket half-width at most $e$, and a phase-zero cell in the specified range, RowScale.total and RowScale.entry give the nominal allowance for these expressions.

Margins.lean checks the numerical clearances of Section 7 relative to the nominal bottom interval. They are $1/4$ for a chosen true literal, $3/4$ for another phase, $0.04$ for an advancing test and $0.01$ on a short row. A released false literal at its own phase is at least $1/4$ inside either end, so a full test for that gate cannot share its cell. These are arithmetic results. The actual spelling, cell routes and their joint injectivity must still be verified.

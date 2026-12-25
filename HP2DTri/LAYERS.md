# Fixed lengths and the last three contacts

**T12.** Let \(M=\lceil2\,\mathrm{OPT}/3\rceil\) be the target
number of nonconsecutive H–H contacts. For the [combined
constructor](best.py) on any finite HP string, the following
bounds hold. Each row supersedes weaker rows where they overlap.

| Number h of H's | Guaranteed score |
|---|---:|
| Every h | \(M-3\) |
| \(h\ge45\) | \(M-2\) |
| \(h\ge63\) | \(M-1\) |
| \(h\ge76\) | \(3S\ge2\,\mathrm{OPT}-1\) |
| \(h\le19\), \(h=81\), or \(h\ge83\) | \(M\) |

The [five-eighths](FIVE.md) and [asymptotic seven-tenths](FLEX.md)
results still apply. For \(h\ge76\), an actual shortfall requires
\(\mathrm{OPT}\equiv2\pmod 3\), since it requires
\(2\,\mathrm{OPT}-3S=1\). These are sufficient guarantees.
Failure of a lower bound to reach M does not give an example
where the algorithm falls short.

## A certificate for each length

Use the [T10 graph](FLEX.md), including its dense block edges and
all physical checks. Work backward as in T10, keeping **separate**
profile families for each length. With the [T5 notation](ENDS.md#1-target)
put \(N=h-1\) and \(B=4N-R-L\). For a nonempty suffix use a
profile of lower bounds on \(3S-B+b\), where S counts subsequent
edge credits and b is the indicator of a positive last gap. Count
zero runs at their right ends, and let p indicate that the first
gap of the old suffix is positive. The empty suffix has the
terminal profile of T10 and tag 1.

For new length j and prepended flag k, subtract the price
\[
                 4-[k=L]-[p=1,\ k=0]-[j=1,\ k\ne0].
\]
Only the first update can credit b. At each state maximize three
times the outgoing k-edge credit plus the destination's previous
entry less this price. Unavailable entries are skipped. Delete
values below −17 and cap the rest at 26. Within each new tag
delete a profile whenever another is coordinatewise at most
as large, with missing the least value.

Induction on j gives a retained profile of the correct tag at
most the real values of each suffix. Indeed, the initial profile
is exact. The update preserves coordinatewise order, and each
deletion or cap only weakens the promise. Therefore the minimum
\(m_N\) of the value at the initial class plus its tag bounds
\(3S-B+a+b\) from below on all words of length N in flags.
Here a is the indicator of a positive first gap. Since
\(2\,\mathrm{OPT}\le B+7-a-b\),
\[
                    2\,\mathrm{OPT}-3S\le 7-m_N.                \tag{1}
\]

[The output](layers.txt) gives N, count retained, count below
seven, the minimum and a search example written in reverse flag
order. Only the minimum enters the bound. For N from 82 through
89 the minima are \(7,7,8,8,8,8,9,9\), respectively. At N = 80
the minimum is seven as well. The minima on the intervals
38–43, 44–61, 62–74 and 75–81 are at least 0, 1, 4 and 6.
For \(N\ge90\) invoke [T10](FLEX.md), and for \(N\le18\)
invoke [T11](SHORT.md). This proves all rows for \(h\ge39\)
and the exact small range.

For \(19\le N\le37\), we have \(\mathrm{OPT}\le2N+3\le77\).
By T9,
\[
            2\,\mathrm{OPT}-3S \le \mathrm{OPT}/8 < 10.
\]
Thus the integer on the left is at most nine. In general
\(2\,\mathrm{OPT}-3S\le3k\) implies \(S\ge M-k\) for integer k.
This proves the remaining assertion.

## Replay

Run with assertions enabled. The first calculation uses one
worker and took about seven minutes during discovery.

```sh
mkdir -p .scratch
c++ -std=c++20 -O3 -Wall -Wextra layers.cpp -o .scratch/layers
.scratch/layers 90 > .scratch/layers.txt
cmp layers.txt .scratch/layers.txt
python3 -B layers_check.py .scratch/layers.txt
```

[The C++ calculation](layers.cpp) supplies the induction.
[The Python check](layers_check.py) separately tests the numerical
implications for all integer optima within the a priori bound.
It can also be run on the saved table alone. The full run used
the same recurrence and graph as the archived source. Formatting
and two precondition assertions were added for archiving.

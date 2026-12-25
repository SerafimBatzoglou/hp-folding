# Two thirds for words with up to nineteen H's

**T11.** For any such word, [the combined algorithm](best.py)
gives a self-avoiding fold of score \(3S\ge2\,\mathrm{OPT}\).
There is no bound on the number of P's. [T10](FLEX.md) separately
proves the same guarantee for \(h\ge91\). The gap between these
statements is open at this checkpoint.

## Candidates

Keep the [T9](FIVE.md) and [T10](FLEX.md) candidates as in T10.
When applicable, also use the short layouts below. Take the
highest true contact count. The additional table has constant
size, and expansion takes linear time. The cases \(h=0,1\)
are immediate.

## A bounded replay

Use the [notation and finite cut argument of T5](ENDS.md#1-target).
The strip family test is now
\[
                      3S-B+a+b\ge7.
\]
It implies the claim by the conflict bound. In the code shared
with T5, use three units per extra edge. For a flag x after
a flag with positive indicator p charge
\[
                  4-[x=L]-[x=0\text{ and }p]-3[x\ne0].
\]
As before, the fictitious predecessor is positive. This accounts
for the baseline of one contact per positive flag. Add a on the
initial prefix and require \(7-b\) after paying all suffix costs.
Lower bounds above 90 are capped, and those below −28 can be
dropped. The [T5 profile and recursion proof](ENDS.md#3-certifying-the-short-inputs)
then applies unchanged with K = 6 for N from 13 through 18.

On N from 1 through 12 test all flag words directly. For these
and the remaining concrete words of the recursion, first compare
the strip score to the minimum of the conflict and line bounds.
If needed apply [the component bound](PORTS.md). Then try the
[T10 graph](FLEX.md) in both directions. Here the verifier uses
forward maximization from the initial class, retaining all
reachable classes. An empty or unreachable entry cannot be used.
If still necessary, test the short layout. At each comparison
the integer test is \(3S\ge2U\) with U the current upper bound.

## Short layouts

The [153 records](short.txt) cover 303 ordered flag words after
reversal. The first H is at the origin. Each digit gives a step
in the [T9 order](FIVE.md#candidates). Read one digit for a zero
gap, two for a singleton, and a sign followed by three digits
for a long gap. The sign specifies the common vertical direction
in the [T10 detour rule](FLEX.md#flexible-detours). All H sites
and the two bases per long gap are now known. Use that rule
including its third ray for a same-column pair. Run the initial
tail left and the terminal tail right, horizontally.

[The layout checker](short.py) tests the representative walk,
all H edges and all reservations. The box extends one column
beyond the representative on both sides and through the full
vertical range of the representative. All bases lie in the box,
including third bases. Two parallel rays that intersect do so
already at one of their bases, and perpendicular rays meet
within the coordinate ranges of their bases. The test includes
both infinite tails, the union of all rays of each gap and
all actual sites of other gaps. Thus the box suffices. The
contacts depend only on the H positions and zero flags.
Reversing a record uses the reversed gaps and exchanged tails
before reading the resulting path backward.

The layouts were found by a search that retained a limited
number of promising partial walks at each step, with wider
backtracking and freer endpoints than T10. Their validity is
checked independently of that search.

## Replay

Use Python 3.10 or later and C++20 with assertions enabled.

```sh
mkdir -p .scratch
python3 -B catalog.py > .scratch/catalog
python3 -B short.py > .scratch/shortcat
c++ -std=c++20 -O3 -Wall -Wextra short.cpp -o .scratch/short
.scratch/short .scratch/shortcat < .scratch/catalog
```

[The verifier](short.cpp) makes 2,674,864 suffix tests including
recursive calls. It checks 1,528,262 concrete words, using
4,001 component tests, 3,876 graph tests and 303 final layouts.
The minimum direct margin is zero. The Python replay also tests
1,818 actual expansions, including mixed lengths, both parities
and nonempty tails. This is a computer-assisted proof.

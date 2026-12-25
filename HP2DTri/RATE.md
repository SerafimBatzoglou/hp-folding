# How far the current strip goes

**T6.** The [same algorithm](algorithm.py) for the [three-fifths
theorem](ENDS.md) has a stronger asymptotic guarantee. For every
word with at least two H's, its score S satisfies
\[
        19S\ \ge\ 6(4N-R-L)-38\ \ge\ 12\,\mathrm{OPT}-80.
\]
Consequently **\(8S\ge5\,\mathrm{OPT}\) for every word with at
least 413 H's**. The all-length guarantee remains three fifths.

## Lower bound

Use the [T4 ordered strip](DEEP.md) with both caps empty. Put
\(B=4N-R-L\) in the notation of [the theorem](ENDS.md#1-target).
For the [T3 prefix invariant](STRIP.md#finite-proof-of-1), charge
5 per gap plus 19 per zero, less 6 per L and less 6 at the
start of a zero run. The first gap has a fictitious positive
predecessor. Pay 19 per extra edge. The invariant now bounds
\[
  19T-(5N+19Z-6R-6L)=19(g+T)-6B.
\]
Keep the two side records ordered. The [replay](rate.py) generates
a list by clipping above 22 and dropping entries below −76,
then checks all successor inclusions without either truncation.
For a move consuming k flags with z zeros, r run starts including
the left boundary, l long gaps and extra payment v, the verifier
adds \(19(v+k-z)-6(4k-r-l)\) to the old value. Thus it uses the
actual change in the displayed expression. The minimum value in
row zero after deducting 19 for a pending edge is −38 across
30,578 profiles and 27 seeds. All 91,815 inclusions pass.
Induction on the cut proves the first inequality. Both empty caps
are always available in the full algorithm. For the second
inequality use \(2\,\mathrm{OPT}\le B+7\).

For the cutoff, combine the same inequalities to get
\[
       38(8S-5\,\mathrm{OPT})\ \ge\ B-1273.
\]
Since \(R\le Z\) and \(L\le N-Z\), \(B\ge3N\). If \(N\ge412\)
the right side is at least −37, and integrality gives the claim.
The cutoff need not be minimal.

## A sharp limitation of these two estimates

Repeat the block `000LLL0000000LSL` m times, where each L has
at least two P's. There are 16 gaps, two zero runs, and five
long gaps per period. Thus \(B=57m\). The smaller of the two
upper bounds used in the finite proof is \(57m/2+O(1)\) as
\(m\to\infty\), since the line-count bound grows as
\(38m-O(\sqrt m)\).

Let Q denote the credited score \(g+T\). In this family, even
the best plan in the algorithm has \(Q\le18m+O(1)\). To see
this, form a graph on the 16 phases and 36 ordered states.
For each legal strip move from phase i of length k with extra
payment v and z zeros, draw a directed edge to the new state
at phase \(i+k\bmod 16\) of weight \(16(v+k-z)-18k\).
The replay finds a potential taking values between 0 and 56
and explicitly checks on all 2,088 edges that the weight is
at most the potential at the destination minus that at the
source. Telescoping gives an upper bound of 56 for any strip
segment, even with arbitrary initial state and phase. Both caps
together affect only a bounded number of flags and credits.

The lower bound above already applies to the credits. Thus the
asymptotic ratio of the credited score to the proof's upper
bound on this family is exactly \(18/(57/2)=12/19\).
This concerns the two estimates. Uncredited geometric contacts or
a sharper bound on OPT could change the ratio. The example
does not prove an approximation hardness result.

## A geometric limitation above two thirds

On all-H inputs the strip uses only three rows, apart from
bounded caps. If h' sites in these rows include M on the middle
row, there are at most h' horizontal edges. Between rows there
are at most \(\min(4M,2(h'-M))\le4h'/3\) edges, by counting
first from the middle and then from the two outer rows.
The two caps contribute only a bounded number of additional
edges. Subtracting the covalent H edges leaves score at most
\(4h/3+O(1)\). On \(h=t^2\) H's one can snake through a
\(t\times t\) coordinate square. It has \(3t^2-4t+1\) H edges,
hence \(2t^2-4t+2\) contacts. So the current algorithm cannot
guarantee a ratio strictly above two thirds on every input.
A compact all-H fold handles that example directly. Extending
this idea to long H runs with prescribed entry and exit points
is a separate design problem.

## Replay

Run `python3 -B rate.py` with assertions enabled in this directory.
The checker reuses the strip moves and seed representation. It
verifies the potential inequalities and the final invariant
inclusions directly. The original all-length proof is unchanged.

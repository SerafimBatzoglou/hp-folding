# Averaging the edited circular cuts

[CutScore](CubicHP/CutScore.lean) proves the reduction from local
edit counts and track payments to the circular inequality in
[ROW_BANDS](../ROW_BANDS.md). It applies to each of the 64 pairs
of choices separately. The marker lists, graph inequalities, physical
drawings and polynomial algorithm realizing the payments are still
required.

## Edited weights

Start with k of each color. A row deleting r centers, inserting d and
promising B bonus contacts has \(m=k+d-r\) markers, signed change
\(r-d\) and gain \(G=B-3(r+d)/2\). Assign a marker of bonus b and
dummy indicator e the weight \(3/2-3e+b\). The sum is
\(3m/2-3d+B=3k/2+G\). [CutLedger](CubicHP/CutLedger.lean) checks
these identities, including composition of consecutive tile counts.
This accounting allows a negative contribution from a dummy.

## Cuts and the exact mean

Merge the edited lists, of positive sizes p and q. Take q successive
markers cyclically from start j. Select the first color in the
window and the second color outside it. If there are t markers of
the second color inside, there are \(q-t\) of the first inside and
\(q-t\) of the second outside. Write a for the common selected size.

[CutWindow](CubicHP/CutWindow.lean) uses the forward distance from
j to i modulo \(p+q\). At fixed start it permutes positions and at
fixed position it permutes starts. Hence each first-color marker is
selected q times and each second-color marker p times. Exchanging
the two finite sums shows the total weight over all starts equals
\[
 q(3k/2+G_0)+p(3k/2+G_1).
\]
[CutAverage](CubicHP/CutAverage.lean) obtains a cut worth at least
\(3k/2+(qG_0+pG_1)/(p+q)\), without a sign restriction on any weight.

## From a retained subset to the score

The selected weight is \(3a-3D+B\) for selected dummy count D and
bonus sum B. Assume each marker has bonus at most 9. If \(a<5\),
then \(3a+B\le21a\le84\), so no drawing estimate is needed.
Otherwise set \(n=\lfloor(a-3)/2\rfloor\). The physical obligation
for a cut is to keep a subset of at least \(4n-16\) selected
positions, including ordinary positions of zero bonus, and earn
\[
 c+4+3D\ \ge\ 6n + B_{\rm kept}
\]
where c is the score of the algorithm's winning fold. This permits
four exceptions per track. Since \(2a\le4n+8\), at most 24 selected
positions are lost, costing at most 216 bonus contacts. Moreover
\(3a\le6n+12\). Thus \(3a-3D+B\le c+232\). The argument only needs
the score of the winner to cover the individual cut payments.
Combining with the mean and the graph inequalities gives
[the required circular comparison](CubicHP/RowTotals.lean).

## Regression

[check_cuts.py](check_cuts.py) tests [Lean](CheckCuts.lean) on every
two-color order of lengths 2 through 9 containing both colors, with
two weight assignments each. It uses literal rotation and sums for
every cut, then compares the maximum and first maximizing start
with the sliding updates in [cyclic.py](../cyclic.py). All 2,008
lists and 16,208 cuts passed, including 274 negative credits.

# An alternative to constructing estimate 32

The purpose of the extra price is to avoid formalizing the separate
sequence of RELEASE bounds leading to 32. The replacement is conditional
in Lean. [LowMatch.lean](HP3D/LowMatch.lean) checks the reduction and the
region below. The [current reduction](HP3D/CompactClearGoal.lean)
includes the new price conditional on the remaining strip tests.
The exceptional regional comparison is now confined to G < .204
and v < 1/20. See [L182](GRAPH.md) for the argument.

## New line and exact checks

Use the limiting variables of [AVAILABILITY](../AVAILABILITY.md).
The same construction gives

\[
 Q\ge M=4.43707-4.14674(G+R)+2.07191R.
\]

For a proof, take the 27 intervals and nonnegative weights in
[low_match_weights.txt](../low_match_weights.txt). On each interval
form the weighted average of Section 3 there. Subtract the five
charges in Section 4, divided by the sum of weights. The result
dominates \(M\). Indeed, use \(1=G+R+\langle m-2\rangle\) and split
the residual into the three nonnegative generators \(G,R-F,F\)
and a sum over runs. In units per total weight the first two minima
(the second taken over both ways of assigning a unit of \(R\)) and
the minimum run residual through length 7800 all exceed 0.00010356.
For longer runs use the lower bound from the even option. On each
residue modulo three the initial residual exceeds 10 and the
three-step increment exceeds 0.00586. These checks therefore cover
all lengths, including mass in runs of unbounded length.

Run `python3 Lean/tools/check_mix.py` from HP3D. Two independent
integer or rational tests reproduce this comparison including all
210,546 finite run tests and 38 return price pairs. The two routines
use different decompositions and independently reconstruct the depth
prices. No floating point solver is needed to check the data.

## Reduction in Lean

Put \(A=3U/4+10^{-5}\) and \(B=7/2+G-A\).
In a deficient limit \(M\le Q<A\). Combining this with the expression
for \(B\) gives

\[
       0.000076+0.777(x+v)<B<9x(G+v).
\]

The first inequality follows by linear arithmetic (weight near 0.364
on \(M-A\)). The second is the certified transverse sheet estimate.
If \(A_{32}\ge A\), then \(A_2<A\) gives \(x<0.052\) by eliminating
the total long rate. The previous display gives \(9(G+v)>0.777\)
and excludes \(x\le 0.000085\) by substituting that upper bound in
\(x(9(G+v)-0.777)\) and using \(B<9(0.000085)(G+v)\) to constrain
\(G\). Substituting 0.052 instead in \(x(9(G+v)-0.57)\) gives
\(G+0.11v+0.61R<0.244\).

Thus it suffices to verify the sheet in this small region under the
other affine constraints and to verify the original comparison with
32 elsewhere. The theorem `Compact.without32` states those dependencies
explicitly. No assertion about the achievability of 32 is required.

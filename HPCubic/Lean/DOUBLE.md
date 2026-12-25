# Long double decisions and the local price inequality

This verifies the counting and payment part of
[SHIFT_DOUBLE §4](../SHIFT_DOUBLE.md) on long pieces.
[Double](CubicHP/Double.lean) uses the original retained indices.
The corresponding unit-step walk and its score still require
geometric proofs.

## The common witness count

Consider a shortest nonnegative suffix piece with b primary sites
and a secondaries. A loan adds zero or one earlier site to the
optimizer input. Write l for the resulting length in sites and
s for the incoming marker rank after allowing for the loan.
Assume \(l\ge191\). By the [piece bounds](MEETING.md),
\(5b-5\le3a\le5b\), so \(a>1\).
For any \(1\le z\le l\) the last z letters are a proper suffix of
the original piece. If m of them are secondary then
\(5(z-m)-3m<0\), so \(m\ge\lfloor5z/8\rfloor+1\). Exactly
\(l-z+m\) available sites lie before this suffix, including any loan.
Thus the early sites and later witnesses are separated in backbone
order. No witness is obtained from the intervening letters around
the loan.

## The prescribed action from 228 original sites

Choose the unique c from 2 through 5 with \(s+c-1\equiv2\pmod4\).
Keep c markers through the branch start and use the final \(z=l\)
letters. Put \(h=m-c-2\). There are \(c+h+2\) early sites and
at least \(h+4\) secondary witnesses. The doubled net payment is
\[
 v=6h-32-3(l-c)\ \ge\ 6\lfloor5l/8\rfloor-3l-53.
\]
Consequently \(10v\ge3a+1\), even at zero price. Lean checks 228
through 233 separately. From 234 the inequality follows from
\(8\lfloor5l/8\rfloor\ge5l-7\) and \(3a\le5l\). This is tight
as an arithmetic bound at \(l=230\).

[LargeDecision](CubicHP/LargeDecision.lean) specifies this action
when \(b\ge228\), without a loan. It proves the local price inequality
and verifies that the marker count lies within the scan guards.
[LargeTime](CubicHP/LargeTime.lean) compiles the decision, threshold
test and marker count on the bit machine. The price is for the
analysis alone. The action also supplies a feasible offer at 227
sites with a loan, where the optimizer makes the choice.

## A four-choice argument from 191 sites

For a small piece with \(l\ge191\) use the cheaper double with two
reserves. Choose the unique c from **3 through 6** with
\(s+c-1\equiv2\pmod4\). Keep the initial \(c-3\) sites ordinary.
The next two are the two reserves in the same block as the branch
start. The omission count \(q=l-c\) is one of just four consecutive
values.

Take \(z=q+2\) and \(h=\lfloor5z/8\rfloor+1-4\). There are at least
\(h+4\) later witnesses. Before them there are at least
\(l-z+h+4=c+h+2\) sites. The doubled payment is \(6h-16-3q\).
Using \(q\ge l-6\) and \(3a\le5l\), Lean proves
\[
 10(6h-16-3q) \ge 3a+1+115 .
\]
This proof works for every \(l\ge191\), with the same margin
as the paper's search on 191 through 227. In particular the
payment is positive and the offer is protected. The lemma
`Double.local_191` yields the local inequality for any
optimizer that dominates the feasible two-reserve offers.
[FinalDouble](CubicHP/FinalDouble.lean) now proves the needed
dominance for the actual [optimizer](OPTIMIZER.md).

[LargeAssembly](CubicHP/LargeAssembly.lean) combines these results
with the rest of the proof. Its remaining local hypotheses concern
decisions on fewer than 228 **original** sites. The shorter finite
certificate initially covers up to 190 sites **including** a loan. The
new [ceiling proof](CubicHP/Ceilings.lean) further reduces it to 138.

## Independent arithmetic regression

Run `python3 -B check_double.py` in this directory. This
checks the Python optimizer against the four-choice argument on
336 instances, including both loan states, clustered and early
secondary runs, and all four phases. It checks 128 large cases
against the phase rule and reproduces minimum margins 115 and 0.
The regression is separate from the kernel proof.

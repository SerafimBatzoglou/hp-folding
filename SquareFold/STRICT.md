# A strict bound for nested opposite-color matching

Consider any circular list with \(A\) tokens of one color and \(B\)
of the other, where \(A\ge B\ge2\). Let \(F\) be the largest number
of disjoint opposite-color pairs that read in nested order around
some cut of the circle.

**Theorem.** Independently of the order,
\[
                         F>B-\frac{B(B-1)}{2(A-1)} .              \tag{1}
\]
The strict inequality matters even for arbitrarily large circles.
For example when \(A=2B-1\) we get \(F>3B/4\), and \(A=2B+1\)
gives \(2F>3B/2+1/2\).

## At least two surplus tokens

Assume \(P=A-B\ge2\). We strengthen the recovery estimate of
[S47](RECOVER.md). Its construction on two compressed rows gives
\[
            2AF\ge 2AB-B^2+E .
\]
We will prove \(E>PB/(A-1)\). Substitution yields (1).

Use the row \(U\) with smaller maximum marked run length, breaking
ties arbitrarily, and call the other row \(V\). Their marked run
counts are \(r_U,r_V\). For a run of length \(t\) in \(U\), let
\(g(t)\) be the number of positions \(j\) in \(V\) that are marked
with \(j+t\) plain, reducing indices modulo \(A\). By S47
\[
                E\ge\sum_{\text{runs of }U}g(t),\qquad
                E\ge r_U r_V.                                    \tag{2}
\]
For the first count, each such position aligns the specified run
with a marked start and a plain slot immediately after the run.
These events for different runs in the same row have distinct
end columns. The second count comes from simultaneous run ends.

Cut \(V\) immediately before \(t\) consecutive marked positions and
number its slots \(0,\ldots,A-1\). Each of the \(t\) chains of
indices with equal remainder modulo \(t\) begins marked and has
at most \(q=\lfloor(A-1)/t\rfloor\) further positions. Each chain
with a plain position contributes a step to \(g(t)\) when first
reaching one. Counting all \(P\) plain positions gives
\[
                      g(t)\ge P/q\ge Pt/(A-1).                    \tag{3}
\]

If any inequality in (3) is strict for any run, we are done since
the lengths total \(B\). Otherwise \(A=qt+1\) for each such length.
The case \(t=1\) is impossible since \(0<P<A-1\) and \(g(1)\)
is integral. Exactly one chain, the one starting at zero, has
\(q\) further positions. Every chain with any plain position
must have \(q\) plain positions for equality. Hence all plain
positions are \(t,2t,\ldots,qt\), giving \(P=q,\ g(t)=1\).
These plain positions are isolated, so \(r_V=P\). The first
sum in (2) is now \(r_U\) while \(r_Ur_V>r_U\), again proving
the desired strict inequality.

## Zero or one surplus token

For \(A=B\) the positive junction term of [S33](JUNCTIONS.md)
gives \(F>B/2\) as required. For \(A=B+1\) the right side of
(1) is \(A/2\). A single run of each color gives \(F=B>A/2\).
For \(r\ge2\) runs per color with lengths \(a_i,b_i\), the
junction sum satisfies
\[
 \begin{split}
 J&=\sum_{i,j}\min(a_i,b_{j-1})\min(b_i,a_j)\\
  &\ge\sum_{i,j}\min(a_i,b_j)
   \ge r^2+B-r>A.
 \end{split}
\]
Indeed after removing one from every run length, the sum of
pairwise minima is at least the smaller residual total. For each
\(b_j-1\) the sum against all \(a_i-1\) is already at least
\(b_j-1\), since their total is \(A-r\). Thus
\(2(A+B)F\ge2AB+J>A(A+B)\), completing the proof.

## Rounding and application

Write \(f(A,B)\) for the floor of the right side of (1) plus one,
using the smaller count as \(B\). For \(B=0,1\) take \(f=B\)
instead. This is a nondecreasing function of either count. In the
range \(A\ge B\ge2\) increasing \(A\) cannot decrease the expression,
and increasing \(B\) by one up to \(A\) changes it by
\(1-B/(A-1)\ge0\). The small counts and the diagonal follow by
symmetry and inspection.

[bridge.estimate](bridge.py) uses this integer function to select
[groups of two contacts](BRIDGE.md). Running `python3 audit_bridge.py`
checks it against an independent interval optimization on 66,034
token circles, including all binary lists through length 15. It
tests the strict recovery count on 21,732 eligible circles and
records 7,288 integer improvements over the former positive-unit
correction alone. These finite checks supplement the proof.

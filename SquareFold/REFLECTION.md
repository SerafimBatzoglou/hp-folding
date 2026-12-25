# Reflect the parity runs and recover contacts from unequal lengths

Consider any selection of H's with no two consecutive in the input.
Color these sites by index parity. Read their list circularly and
divide it into maximal runs of the same color. A run's length is its
**number of selected H's**. The backbone spacings may be arbitrary.
When both colors are present there are \(r\) runs of each color.
Write \(x_i,y_j\) for their lengths. Let \(m\) be the smaller total
count. For the HP approximation theorem take all H's and assume no HH.

**Theorem.** There is a deterministic polynomial-time three-eighths
approximation with free ends whenever the input has no HH and
\[
    \frac1r\sum_{i,j}\left(\min(x_i,y_j)+
                       \frac12[x_i\ne y_j]\right)>\frac{3m}{4}.
    \tag{1}
\]
A single-color input has optimum zero. In particular it is sufficient
that all the run sizes lie in an integer interval \([L,U]\), with
\(L\ge1\), satisfying
\[
          4(U-L-1)<(\sqrt U+\sqrt L)^2.                  \tag{2}
\]
This allows any number of runs, of independently chosen sizes, for
example in 1 through 4, 2 through 7 or 3 through 9. In general
\(U\le 25L/9+1\) suffices. There is no restriction on the locations
of HPH gaps, including those deep inside long runs.

## A reflection

Number the runs modulo \(2r\) in backbone order. Cut just before
run \(s\), pairing run \(s+k\) on the left with run \(s-1-k\)
on the right for \(0\le k<r\). The two lists are read inwards,
the left in increasing index order and the right in decreasing
order, wrapping around the word as needed. The two colors are
opposite in every pair of runs, and both change at every transition
between such pairs. Call each pair of runs a block.

Let \(S\) be the sum of the smaller lengths across these blocks
and \(b\) the number of blocks with unequal lengths.

**Drawing lemma.** For every such reflection we can draw a fold
with at least
\[
                S+\begin{cases}
                         0 & b=0,\\
                         \lfloor b/2\rfloor+1 & b>0
                    \end{cases}                           \tag{3}
\]
distinct contacts. Only the chosen sites are counted. Thus even if
the selection omits other H's or the word has HH, (3) applies to
the score on the original word.

### A drawing from one end

Close the word with four P's if its length is even and five if
odd. The parity colors are preserved. As in the
[capacity construction](CAPACITY.md#drawing-a-list), keep a horizontal
contact called a rung, currently at \((0,0),(1,0)\), with a free
upper half-plane. Record the two outward rays of this row as clear
or blocked. We will draw one rung per H on the shorter side of each
block. In an ordinary block use the first available H's on the
longer side, leaving any unused part for the next switch or end cap.

Within the block use the even single-rung construction of
[capacity.py](capacity.py) and [strip.py](strip.py). This raises the
arms four rows when both lengths are at least four, two otherwise.
It works from any ray state and preserves two clear rays when both
are given. At a change to an ordinary block use the height-three
switch. Both travel lengths are odd and at least three, even when
there were ignored sites. On the left for length \(3+2a\) the
switch visits
\[
            (0,1),(-a,1),(-a,2),(0,2),(0,3)
\]
by straight unit steps, omitting zero steps. Reflect in \(x=1/2\)
on the right. It uses neither the old nor the new outward rays.
An ordinary first block starts with a U below the first rung.
Thus every ordinary block ends with both rays clear.

To **earn an extra contact** in an unequal block, skip its first
H on the longer side, and use the next H's there for the rungs.
This is possible because of strict inequality. When coming from
an ordinary block, say the longer side is the left one. The distance
\(g=2a+1\) from the preceding left H to the skipped H is odd and at
least three. The distance \(w=2+2c\) from there to the first rung
on this arm is even and at least two. Instead of its ordinary switch
draw through
\[
  (-a,0),(-a,1),(0,1),(0,2),(-c,2),(-c,3),(0,3).
\]
The point \((0,1)\) is the skipped H. It contacts the preceding H
at \((0,0)\) in addition to the contact already drawn on that rung.
The path uses a clear incoming ray. The top left ray is blocked if
\(c>0\). The right side uses an ordinary switch, and reflection
handles the other choice of longer side. No step after this
modification requires a clear ray until the next designated extra
contact. The other rungs of this block can be completed from any
state.

If the first block is designated, start instead with the first
double cap of [CAPACITY.md](CAPACITY.md#drawing-a-list). From the
short side to the skipped H to the first rung on the long side the
distances are \(2a+1,2v\) with \(a,v\ge1\). Up to reflection draw
through
\[
          (0,0),(-a,0),(-a,-1),(v,-1),(v,0),(1,0).
\]
The skipped H at \((0,-1)\) contacts the H at \((0,0)\).
Again the later rungs can use any ray state.

These paths lie in disjoint arm columns except for the initial
connection. The added contacts use distinct skipped H's, each
outside the rung list. By the separation hypothesis and padding
none of the counted contacts is covalent.

### Choosing blocks and joining two drawings

Number just the unequal blocks, from one to \(b\). Designate the
odd-numbered ones. Between any two of these is at least one ordinary
block, as required by the ray rule. If \(b\) is zero or odd, draw
as above and finish the remaining odd arc by a U above the last
rung. This already proves (3) in that case.

If \(b>0\) is even, we want one additional contact. Split the
block list just **before** the last unequal block. Draw the prefix
with the odd-numbered designations. Draw the suffix from the other
end, reversing block order, exchanging the two arms and reversing
each reading. Designate the last unequal block in this drawing too.
It is the only unequal block in the suffix. Each drawing has at
least one block. Turn the suffix drawing through 180 degrees and
translate it so its last rung is three rows above the last prefix
rung with identical horizontal extent. The unfilled gaps on the
two arms are odd and at least three, since we split between blocks.
Join by the ordinary height-three switch, which uses no ray on
either boundary. The two drawings occupy disjoint half-planes, and
only the endpoints of these joining paths are on the boundary rows.
This recovers the extra one in (3). Delete the closing P's to obtain
the required injective unit-step fold.

## Averaging and the endpoints

As \(s\) runs from zero through \(r-1\), each pair of opposite runs
occurs exactly once. Its index sum fixes \(2s-1\) modulo \(2r\),
and that reflection uses all runs once. Thus the left hand side of
(1) is the average of \(S+b/2\). Some cut has \(S+b/2>3m/4\).
If \(b=0\), then \(S=m\), enough for \(m\ge3\). Otherwise (3)
gives strictly more than \(3m/4+1/2\). An integer strictly above
this quantity is at least \(3m/4+3/4\) since the latter lies on
the quarter-integer grid. The degree bound is
\(\mathrm{OPT}\le2m+2\). This proves the claim for \(m\ge3\).
Use the [small-count lemma](DIMERS.md#bounds-and-the-two-smallest-positive-counts)
for the rest. The extra block earned by the opposite-end drawing
is useful precisely because we want an exact guarantee.

## A range of run lengths

Pick independent uniform run lengths \(X,Y\), one from each color.
If \(U=L\) the conclusion is immediate. Otherwise let \(w=U-L\),
\(q=m/r\), and assume \(X\) has mean \(q\). Pointwise,
\[
 g(X,Y)=\min(X,Y)+[X\ne Y]/2
 \ge \tfrac12(X+Y)-\tfrac12(1-1/w)|X-Y|.
\]
Also
\[
  |X-Y|\le X+Y-2L-2(X-L)(Y-L)/w
\]
since \(\min(X-L,Y-L)\ge(X-L)(Y-L)/w\).
On taking expectations the resulting lower bound for \(g\) is
nondecreasing in the larger mean, by independence and \(w\ge1\).
Replace that mean by \(q\). This gives
\[
 \frac{\mathbb E g}{q}\ge
 1-\frac{w-1}{w^2}\frac{(q-L)(U-q)}q
 \ge 1-\frac{w-1}{(\sqrt U+\sqrt L)^2}.
\]
The last inequality uses \(q+LU/q\ge2\sqrt{LU}\).
Condition (2) proves (1). Equivalently (2) reads
\(3U-5L-4<2\sqrt{UL}\). It holds at \(U=25L/9+1\)
and hence for smaller \(U\ge L\) since the difference of the
two sides is increasing there.

## Implementation and checks

[reflect_runs.py](reflect_runs.py) tries all reflections, chooses
the largest value of (3), and reconstructs that fold in quadratic
time or better. On words containing HH it uses the first site of
each H block as the selection. The geometric bound is then on that
selection. Additional contacts from other sites are retained.

[check_reflect.py](check_reflect.py) verifies each designated
contact by the actual index locations, checks self-avoidance,
the projection of the sum onto all pairs of runs, and the integer
degree comparison. It tests **every** reflection of every list of two
through nine H's with spacings in 2 through 5, plus 850 longer
examples with varying tails and seams. In total 193,851 drawings
passed. These checks support the direct proof above.

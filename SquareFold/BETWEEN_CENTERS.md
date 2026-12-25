# Recovering several partners between consecutive matched centers

**Square HP result.** The [S71 solver](discount.py) earns a stronger
lower bound on every nonconsecutive selection with more centers
than partner units. The bound can be evaluated in linear time.
It gives a three-eighths theorem with a positive density of short
gaps on **both** parities. The unrestricted guarantee is open.

Here is one illustration. In a word without HH take the cyclic list
of H sites, labelling index parities X and Y. Suppose its form is
\[
                     X^{kt}(X^tY^{2t})^k,\qquad k\ge4,\quad t\ge1 .
\]
In each Y run group sites in order into pairs, requiring actual
distance two within each pair. Use a linear seam outside these
pairs. Allow arbitrary other distances, including up to \(2k-8\)
two-step gaps among the X's, placed anywhere. Then
[solve.best](solve.py) achieves \(3\,\mathrm{OPT}/8\), with both
chain ends free. For fixed \(t\) the improvement over the right
side of [S71, equation (3)](DISCOUNT.md#paying-only-for-used-centers)
after normalization grows linearly with \(k\). This compares two
lower bounds on the same algorithm.

## The two-copy count

As in [S61](SURPLUS.md), consider a circle containing \(A\) centers X
and \(B=s+\ell\) partners, \(s\) of type S and \(\ell\) of type L.
Assume \(A>B>0\). Match X to partners in nested order, using each
token at most once. Write \(F\) for the maximum number of pairs and
\(H\) for the maximum total weight, independently optimized, with
S worth four and L three.

Read two copies in opposite cyclic orders. Independently in each
reading, use X as an opening and a partner as a closing parenthesis.
Start after a minimum partial sum and cancel each partner with the
latest available X. The \(A-B\) uncanceled X's are separate plain
slots. Between successive plain slots put each partner in a marked
slot together with all X's since the previous slot. A marked run
is a maximal interval of marked slots. It has as many X's as
partners, and its first \(i\) slots have at least \(i\) X's,
since canceled pairs cannot straddle an uncanceled X. The rank
of a marked slot or its partner is its index in its run, from one.

For one ordering V, U of the rows, use these counts.

* \(C=\sum_{v,u}\min(v,u)\), over all pairs of marked run lengths.
* \(M\) counts comparisons of one S with one L in opposite rows
  with strictly larger rank on S, including both assignments to rows.
* \(E_V\) counts pairs consisting of an S of V and a marked run
  of U of length at least the rank of that S.
* Number the X's in each marked run of V from one. For \(i\ge2\)
  let \(p\) be the number of partners strictly between X numbers
  \(i-1,i\), of which \(b\) are S. Compare this gap with **every**
  marked slot of U of rank \(j\ge i\). If that slot contains \(c\)
  X's, put
  \[
                      d=\min(p,c),\qquad w=3d+\min(d,b).
  \]
  Let \(I_V,G_V\) sum \(d,w\) respectively over these comparisons.
  Use \(I_V^>,G_V^>\) for just \(j>i\). The subscript always
  specifies the row supplying the gap.

The ordinal \(i\) of the center may be much larger than the rank
of its slot. Using the slot rank instead need not leave enough
centers in the prefix.

Put \(Q=2A(4B-\ell)-4B^2+\ell^2\). For a real parameter \(z\)
write
\[
 R(z)=\max_{(V,U)}
 \left\{ zC+E_V+G_V,\quad G_V+G_U^>\right\},
\]
where the maximum tries both orders and both alternatives.

**Theorem.** The following bounds hold.
\[
\begin{aligned}
2AF&\ge 2AB-B^2+
  \max_{(V,U)}\left\{C+I_V,\ I_V+I_U^>\right\},\\
2AH&\ge Q+M+R(3).                                                 \tag{1}
\end{aligned}
\]

### The matching inside one overlap

Align the \(A\) slots at all cyclic shifts. First use the ordinary
rule, giving V priority at a tie. At a column with one mark, match
it to the opposite plain X. In a maximal interval of \(h\) double
marks, take the row whose run starts there, V in a tie. Call it
the supplier. Pair its first \(h\) centers, in order, with the
opposite \(h\) partners. All these centers are in the prefix by
the parenthesis property. Distinct intervals are disjoint.

For consecutive centers \(i-1,i\) of that prefix, we have two
consecutive base pairs. On the supplying side there are \(p\)
partners between the centers. On the other side there are \(c\)
centers between the partners, exactly the centers in the slot
of the second partner. Between the two pairs insert \(d\) new
pairs. Choose as many S's as possible among the \(p\) partners
and match the chosen partners in order to \(d\) of the \(c\)
centers. This gives exactly \(w\) extra weight. Open intervals
between consecutive pairs are disjoint in both readings. This
also works at several successive gaps.

For a V gap with center number \(i\), line up slot **number \(i\)**
of its run with the specified U slot of rank \(j\ge i\). The
first \(i\) V slots then face marks. The V run starts there
or later than the U run, so the ordinary rule uses V for this
prefix. The gap is thus available at this unique shift. The
same holds with the rows reversed for a strict comparison.
This proves the counts \(I_V+I_U^>\) and \(G_V+G_U^>\).

Over all shifts double marks occur \(B^2\) times. The ordinary
matching therefore retains \(2AB-B^2\) partners. For weight,
subtract four per double mark and rebate one for two L's or
for a mixed column in which S has strictly larger rank. This
last partner is retained since its row starts earlier. The
total before insertions is at least \(Q+M\).

### Keeping the end recoveries

Alternatively reserve intervals exactly as in
[S61](SURPLUS.md#the-extra-pair). Whenever a V run of length
\(v\) starts facing a mark and the remaining U marked length
there is \(h\le v\), reserve columns \(1,\ldots,v+1\) in local
numbering. Column \(v+1\) is plain in V. These reservations
are disjoint.

1. Match the first \(h\) V centers to U partners \(1,\ldots,h\).
2. Match V partners \(h,\ldots,v\) to the first \(v-h+1\)
   U centers in columns \(h+1,\ldots,v+1\). The interval starts
   plain and contains enough centers by the prefix property.
3. If U has a partner at \(v+1\), match it to the plain V
   center there. Even a U center from that column precedes it.

Outside the reservations use the ordinary rule. This keeps the
same rank priority and recovers one extra V partner at column
\(h\). The \(C\) events follow by aligning a V run start with
the last \(\min(v,u)\) slots of a U run of length \(u\).
For every S counted by \(E_V\), take \(h\) equal to its rank
in that alignment. The U partner at \(h\) has at least that
rank, so the deduction at \(h\) was four. These events repay
four units each and all others at least three.

All the \(j\ge i\) insertions from V still work. In a reserved
run they occur in step 1 and their V partners precede the last
center used there, hence precede V partner \(h\). In a run with
no reservation the ordinary rule still uses the required prefix.
This proves the alternative with \(C+I_V\) and \(3C+E_V+G_V\).

At each shift the two-copy matching splits into two nested
matchings by the [S33 cut](JUNCTIONS.md#from-two-readings-to-one-circle).
Indeed an order-reversing circular interpolation between paired
positions has two fixed points and exchanges the open arcs they
cut out. There is no matched fixed point since the colors differ.
Separating pairs by the arc of their first endpoint proves the
split. Summing the bounds for the two parts at every shift
proves (1).

## Paying for physical short gaps

Select H sites with no consecutive indices in a linear HP word.
Use X for one parity, and scan the other parity Y in order to
form disjoint two-step pairs S greedily and singletons L
elsewhere. Keep every selected X as a center. Pad with four
or five P's to even length. For each X gap of length two charge
one for each side on which the same X run has another X. Use
\(D\) for the total. Let \(K\) be the adjusted half-weight of
the [S71 search](DISCOUNT.md) with this choice of X, allowed
to optimize over all selections on the original word.

**Theorem.** With the same \(A>B>0\),
\[
 \boxed{2AK\ge Q+M+R(2)-BD.}                                     \tag{2}
\]
Also \(K\ge H-\lfloor D/2\rfloor\) by S71. The resulting
physical score is at least \(\lfloor K/2\rfloor\). For the full
ratio compare it with the degree bound for the **original** word.

For (2) charge a center in each reading if the preceding selected
site is X two steps away and the next selected site is X. There
are \(D\) such incidences in total across the two readings. In
the two nested matchings from the cut, read both arms in their
respective row directions. A deduction needs a used charged
center. A selected Y before the next center in its block would
supply a hook, and a two-step advance cannot skip a selected
site. Regrouping the Y partners does not change the X list.

Call the use of a center ordinary if **its own slot** faces a
mark. Each center has at most \(B\) such uses over all shifts.
All centers in an ordinary prefix and all plain centers facing
partners qualify. Every inserted center qualifies too, since
its slot lies inside a double mark. For a reservation the
centers of step 1 and the final V plain center qualify. In
step 2 the part through column \(v\) supplies at least \(v-h\)
centers, so at most one center from column \(v+1\) can be
exceptional. Hence the total deductions are at most \(BD\)
with ordinary overlaps, and \(BD+C\) with reservations.
Subtract these costs before dividing (1) into the two plans
at each shift. This proves (2) by the S71 drawing theorem.

In particular (2) always includes S71 equation (3), since taking
V with the smaller maximum run length gives \(E_V\ge s\).
When \(A=y=m\) with \(y=2s+\ell\), the selected counts are
balanced and \(Q=3m^2\). For the full list it suffices that
\[
                        M+R(2)>BD+4m.                             \tag{3}
\]
Indeed \(2K>3m+4\), which gives
\(\lfloor K/2\rfloor\ge\lceil(6m+6)/8\rceil\) in each residue
modulo four. This includes both endpoint allowances.

### The example and a general product rule

In each row mark any occupied marked slot of rank \(i\ge2\)
whose first X is center number \(i\) of its run. If in both
rows each such chosen slot has at least \(t\) centers and the
preceding gap contains at least \(t\) S's, write \(n_V,n_U\)
for the numbers chosen. Then
\[
                         R(2)\ge4t n_V n_U.
\]
For each pair of chosen slots take the gap on the smaller-rank
side, breaking ties in favor of V. This is one of the ordinary
comparisons defining \(G_V+G_U^>\). Requiring just \(t\)
partners of either type gives the same result with three in
place of four.

In the opening family \(m=2kt,\ B=kt\). The tokens in either
direction read \(X^{kt}(X^tS^t)^k\) up to rotation. Both rows
have one marked run and the first slots of the last \(k-1\)
groups in it meet the product rule. Thus \(R(2)\ge4t(k-1)^2\).
With at most \(2k-8\) short X gaps, \(D\le4k-16\), so
\(BD+4m\le4tk^2-8tk<4t(k-1)^2\).
This proves the example. The older contribution \(2C+s\)
is \(3kt\). The new contribution is quadratic in \(k\)
before division by \(2A\).

## Reproduction

[between_centers.py](between_centers.py) sweeps ranks from high
to low. Each occupied slot of width \(c\) contributes once at
each depth \(1,\ldots,c\). Each gap of length \(p\) queries the
first \(p\) depths, paying four for its first \(b\) depths and
three for the rest. Query before and after adding the current
rank to separate strict comparisons and ties. The sum of the
widths and gap lengths is linear. The existing polynomial
optimizer contains all the resulting matchings.

Run [audit_between_centers.py](audit_between_centers.py). It
scans actual spaces between consecutive base pairs independently
of the rank formulas, checking cyclic order, disjointness and
the number of centers outside the allowed slots. A first attempt
to take every spare center even outside double marks exceeded
the ordinary budget on the circle `XXXLXXL`. The replay restricts the extra centers to slots facing
marks as in the proof.

The audit covers 8,460 admissible token strings through length
ten, 240 longer random strings and 49 structured examples.
All 233,024 shift plans passed, with 148,381 insertions found
against 119,746 required. The independent interval optima
dominate (1) throughout. The rounded weight bound increases
on 3,538 circles compared with S63 equation (2). The physical
test verified 666 walks by coordinates and index pairs, 649
with positive \(D\). Compared with S71 equation (3) the
combined bound in the certificate increases the half-weight
on 401 tests and the whole-contact guarantee on 281. These
are comparisons of certificates. External review and formal
verification are pending.

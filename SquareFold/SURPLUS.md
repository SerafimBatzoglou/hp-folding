# One extra pair from the slot after a run

**Update.** [S63](SHARPEN.md) improves both count bounds and
settles more one-omission cases. The selector now uses the stronger
bounds. The original numerical statements below remain valid.

**Square HP theorem.** Take any finite linear HP string with no HH.
Suppose one index parity has no two H's at distance two. The
[polynomial solver](solve.py) gives an injective four-neighbor walk
with both ends free and at least \(3\,\mathrm{OPT}/8\) nonconsecutive
H–H contacts. This closes all cases of [S41](CLOSING.md).

In fact the theorem holds on the entire larger [S59 class](HOOK_PAIRS.md).
Pad the word by four or five P's to even length and read the H's
cyclically. Call the two parities X and Y. Between consecutive Y's
the X sites must either have successive gaps at least four or consist
of **exactly two** sites two steps apart, at distances at least five
from the flanking Y's. Y spacings are arbitrary. The condition needs
to hold for just one choice of X. With no HH and no HPH on the X
parity, every X gap already has length at least four.

The argument also strengthens the score for **selections** on arbitrary
inputs. Apply the condition to selected H's only, requiring no two
selected sites to be consecutive in the original word. Put
\(m=\min(x,y)\) for the two selected counts. If \(x\ne y\) and
\(m>0\), [hook_pairs.fold](hook_pairs.py) attains at least
\[
                   \min\{y,\lceil3(m+1)/4\rceil\}.                 \tag{1}
\]
Thus at \(m\ge3\) we attain the target even for the upper bound
\(2m+2\) on contacts among the selected sites. For the original
optimum use the original counts in its degree bound. Every residue,
including every unselected H, is drawn. In particular the conclusion
for the full list does not assert an unrestricted approximation theorem.

## A circular matching inequality

Consider a circle with \(A\) centers X and \(B=s+\ell\) partners,
\(s\) of type S and \(\ell\) of type L. Assume \(A>B>0\). A matching
pairs distinct X's with distinct partners in nested order, so its
used tokens in some cut order are
\(i_1,\ldots,i_f,j_f,\ldots,j_1\), with pairs \(i_k,j_k\).
Write \(F\) for the largest cardinality. Independently let \(H\)
be the largest weight, counting **four** for S and **three** for L.

Compress the two readings as in [S34](BALANCE.md). Let \(v_i\) and
\(u_j\) be the respective marked run lengths in the two rows V and U.
Put
\[
                        C=\sum_{i,j}\min(v_i,u_j).
\]
Then
\[
\begin{aligned}
        2AF &\ge 2AB-B^2+C,\\
        2AH &\ge 2A(4B-\ell)-4B^2+\ell^2+3C+M,                    \tag{2}\\
          C &\ge B.
\end{aligned}
\]
Here \(M\ge0\) is the [S50](RANKS.md) count of comparisons between
an S and an L of strictly smaller rank in the other row. It may
be dropped throughout this application. In particular
\[
                         F\ge B-\frac{B(B-1)}{2A}.                 \tag{3}
\]

### The two readings

Read X as an opening parenthesis and either partner as a closing
parenthesis. Cut at a minimum of the running sum and pair each closing
parenthesis with the latest unmatched opening. The \(A-B\) remaining
X's separate balanced words with all prefix sums nonnegative. No
matched pair can straddle a remaining X by the last-in first-out rule.
Make every remaining X a plain slot. Within a balanced word end a slot
at each partner, including all X's since the preceding slot. These
are the marked slots. In particular:

* Each row has \(A\) slots, and each marked slot ends in its partner.
* A prefix of \(h\) slots in a marked run contains at least \(h\)
  X's. The whole run contains exactly its length in X's.
* Any interval of slots **starting plain** contains at least its
  length in X's. It consists of plain slots, whole marked runs and
  possibly a final prefix.

Use the two directions independently, then align their slots at any
relative cyclic shift. Temporarily match between the two copies in
increasing order in both readings.

### The extra pair

In row V take a marked run occupying slots \(1,\ldots,t\) in local
numbering. Slot \(t+1\) is plain there. Suppose U starts with
exactly \(h\) successive marks before its first plain slot, where
\(1\le h\le t\). This is the only eligibility requirement.

1. Pair the first \(h\) X's in the V prefix with the U partners
   in \(1,\ldots,h\).
2. Pair the V partners in **\(h,\ldots,t\)** with \(t-h+1\)
   X's from U in **\(h+1,\ldots,t+1\)**, using the first such X's.
3. If U is marked at \(t+1\), pair its partner with the plain
   V slot at \(t+1\).

Step 1 ends before the V partner in slot \(h\). Step 2 has enough
X's because its U interval starts plain. Even if it uses an X from
slot \(t+1\), every X there precedes the partner needed in step 3.
Thus **the same slot can supply an X and then a partner**. This
removes the requirement in [S47](RECOVER.md) that U end plain
at \(t+1\). Both partners at column \(h\) survive and each other
column with a mark keeps one partner. This gains a pair even when
there are no doubly plain columns anywhere in the alignment.

Use every eligible V run with its following plain slot. These
intervals are disjoint. Outside them pair a single mark with the
opposite plain X. In each maximal overlap of marked runs use X's from
the row whose run begins at the overlap against the partners of
the other row. At a tie choose either. No reserved interval splits
an overlap because V is plain just before the interval and in its
last column. All pairs concatenate in cyclic order on each copy.

In a doubly marked column we have always retained a partner of
largest rank, counting rank from one at the start of a marked run.
In the first \(h\) slots of a reserved run, U starts its marked
run no later than V. In the remaining overlap slots it starts later
because U is plain at \(h+1\). The ordinary rule has the same property.

### Summing and cutting

For a V run of length \(t\) and a U run of length \(b\), its first
column can align with exactly the last \(\min(t,b)\) slots of that
U run for eligibility. Across all \(A\) shifts this counts exactly
\(C\) extra pairs. For each fixed \(t\),
\(\sum_j\min(t,u_j)\ge\min(t,\sum_j u_j)=t\), proving \(C\ge B\).

Begin each shift at the number and weight of all partners in both
copies. Deduct one pair and at most four weight units per doubly
marked column. Rebate one weight unit for two L's or for a mixed
column with S of strictly higher rank. At each extra pair restore
one pair and at least three weight units, since even after any
rebate the deduction there was at least three. Across all shifts
each pair of slots meets once, giving \(B^2\) double marks,
\(\ell^2\) double L's and \(M\) of the mixed rebates.

Take the best shift for each objective and use the
[two-copy lemma](JUNCTIONS.md#from-two-readings-to-one-circle).
For clarity, interpolate the correspondence as an order-reversing
homeomorphism of the original circle. Its two fixed points are
unmatched since each pair joins different colors. They divide the
circle into two arcs exchanged by the map. The pairs whose first
positions lie in one of the arcs are nested and distinct on the
original circle. Pick the better arc, retaining at least half the
value. This proves (2).

## Application to square HP

Pair the selected Y's greedily within each two-step cluster into S
units, leaving one L if odd. Hence \(A=x,\ y=2s+\ell,\ B=y-s\).
Define \(G=\lceil3(m+1)/4\rceil\). By the [S60 drawing test](INSIDE.md)
the score is at least
\[
                       \min\{y,G,\lceil H/2\rceil\}.               \tag{4}
\]
There is no geometric change. We increase the lower bound on the
maximum already computed by the interval algorithm.

If \(B\ge m\), keep \(m\) X's and \(m\) units for the matching
estimate. By the [strict balanced bound](STRICT.md) or the one-pair
case, \(F>m/2\). Thus \(H\ge3F\ge3(m+1)/2\), sufficient in (4).
If \(m\le2\) and \(B<m\), we have \(m=y=2,\ B=1\), and a single
S gives \(H=4\). This suffices for (1).

For \(B<m\) put \(P=x-B\). Substitution in (2) gives
\[
             2xH\ge3mx+D+3B,\qquad
 D=\begin{cases}
 d^2+4dP &\text{if }y=x+d,\\
 d(m+2\ell)&\text{if }x=y+d.
 \end{cases}                                                     \tag{5}
\]
Suppose \(d\ge1\). At \(x=m\) we get
\(D+3B=3m+d^2+(4d-3)P>3m\).
At \(y=m\) and \(m\ge5\) we have
\[
               D+3B-2x\ \ge\ d(m-2)-m/2>0
\]
since \(B\ge m/2\). In either case \(2H>3m+2\), so integrality
gives \(2H\ge3(m+1)\). The two smaller values \(m=3,4\)
are already covered by [S60's strict score](INSIDE.md), since
\(\lfloor3m/4\rfloor+1=G\). This proves (1).

For the full-list theorem use
\(\mathrm{OPT}\le\min_i(2h_i+e_i)\le2m+2\), where \(h_i\)
and \(e_i\) count H sites and H endpoints of each parity.
The [unrestricted small-count argument](DIMERS.md#bounds-and-the-two-smallest-positive-counts)
handles \(m\le2\). For \(m\ge3\) we have \(y\ge m\ge G\), so (1)
gives the result when counts differ. Equal counts already follow
from [S60](INSIDE.md#arithmetic-and-free-ends). If the degree bound
exceeds \(2m\), the two H endpoints have opposite parities. Omit
the X endpoint from the selection on the unpadded circle and open
the seam for one extra contact. The resulting score at least
\(2+\lfloor3(m-1)/4\rfloor\) suffices for \(2m+1\). This completes
the proof with no residual endpoint cases.

The solver tries both parities and its selection retains all sites
whenever the full list qualifies. The early return on the
[three-arm family](THREE_ARMS.md) is exact. The S59 and S60
assumptions on two-step pairs and the finite drawing inductions
remain in force. In particular, a chain of three X sites at
successive gaps two is outside this condition for that choice of X.

## Independent checks

~~~sh
python3 check_surplus.py
python3 audit_surplus.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_surplus.cpp -o .scratch/surplus
.scratch/surplus
~~~

* [The alignment audit](check_surplus.py) tested all eligible ternary
  strings through length eleven and 500 longer examples with rows
  exchanged. It checked cyclic order, uniqueness, weight, cardinality
  and the sums in (2) on 30,586 circles and 216,260 shifts. Of 209,093
  recoveries, 103,264 had a marked U slot at \(t+1\).
* [The C++ check](audit_surplus.cpp) computes nested optima directly,
  without constructing compressed rows. Through length 22 it checked
  (3) on 178,351 binary circles with \(A>B>0\), one representative
  per rotation. Through length 16 it checked the weighted bound
  with \(C=B,M=0\) on 257,122 ternary circles with \(A>B>0\), and
  the numerical condition for (1) on 4,132,378 ternary circles with
  positive unequal physical counts.
* [The physical audit](audit_surplus.py) checked 1,000,320 count
  combinations and 1,200 literal walks with both endpoints in the
  smaller parity, including 1,050 with HPH on both parities and 112
  with the earlier excess-X exception pattern. It also checked 400
  selections with unselected H's and 240 calls to the candidate
  optimizing over the two choices of parity.

These checks supplement the proof. It has not been externally
reviewed or formally verified.

# A strict circular matching bound and stronger one-omission results

**Theorem.** On any two-color circle with counts \(A\ge B\ge2\),
the maximum number \(F\) of nested opposite pairs satisfies
\[
 F>B-\frac{B(B-1)}{2A},\qquad
 F\ge\min\left(\lfloor A/2\rfloor,B-\frac{B(B-1)}{2(A+1)}\right). \tag{1}
\]
The first bound makes [S61](SURPLUS.md) strict and improves the
denominator of [S52](STRICT.md). The second can gain another pair.
With \(A>B\), write the majority as X and the other tokens as
\(s\) heavy S's and \(\ell\) light L's. The maximum weight \(H\)
in half-contact units, paying four per X–S and three per X–L, obeys
\[
 2AH\ge 2A(4B-\ell)-4B^2+\ell^2+3C+M+s .                          \tag{2}
\]
Here \(C\ge B\) and \(M\ge0\) are the run and rank terms from S61.

**Square HP consequences.** With the [S59 spacing condition](HOOK_PAIRS.md)
on any padded selection of H sites, let \(z\) be the smaller selected
count by index parity. At \(z\ge3\) we now guarantee
\(\lceil3(z+1)/4\rceil\) contacts even for **equal counts**, without
using an unpadded closure. The algorithm draws the whole linear word
with both ends free. On arbitrary words this is a lower bound for
the score from a selection. Only the original counts bound the
original optimum.

In particular take a linear word with unequal H counts and let \(m\)
be the smaller original count. If ignoring one H makes S59 applicable,
the polynomial solver gives at least \(3\,\mathrm{OPT}/8\) whenever

* the omitted H belongs to the majority parity, or
* \(m\equiv0\) or \(3\bmod4\), or
* the omitted H is a minority Y and either \(m\equiv1\bmod4\)
  or the original counts differ by at least three.

The earlier [S62 cases](SELECTION.md) remain in force, including
all balanced inputs meeting the one-omission hypothesis. The
unrestricted problem remains open.

## Strictness on an unbalanced circle

Use the two readings of [S61](SURPLUS.md#the-two-readings).
Each of V and U consists of \(A\) slots, with \(P=A-B>0\) plain
slots containing a single X each. Every marked slot ends with a
partner, preceded by zero or more X's. Every marked run has as many
X's as slots and each prefix has at least as many. For run lengths
\(v_i,u_j\), S61 gives
\[
             2AF\ge 2AB-B^2+C,\qquad C=\sum_{i,j}\min(v_i,u_j).
\]
With at least two runs on each side, each \(v_i<B\) and
\(\sum_j\min(v_i,u_j)>v_i\). Indeed either some run already
contributes \(v_i\) with a second positive contribution, or the
sum is \(B\). This proves strictness in this case.

Suppose V has just one marked run, occupying columns 1 through
\(B\). For each shift of U, S61 loses exactly one pair per U mark
in columns 2 through \(B\), compared with the \(2B\) partners in
the two copies. In fact every overlap costs one pair except that
a mark at column 1 earns one recovery, since its remaining run
has length at most \(B\). Across shifts the mean loss is
\(B(B-1)/A\). If the window counts differ, some loss is below
this mean. Cutting the two copies into nested matchings then
proves the strict inequality.

### Equal window counts

Suppose every window of \(B-1\) columns in U has the same count.
Sliding one place shows that the mark indicator has period
\(d=\gcd(A,B-1)\). There are at least two periods since \(d<A\),
and each contains a mark and a plain slot. Also \(d\mid P+1\),
so \(d\le P+1\).

The expanded circle has at least \(P+1\) consecutive X's. Indeed
in V the \(P\) consecutive plain slots are followed by a marked
run starting with an X. This same string of X's exists in reverse
in U. Since U has at least two plain runs, at most \(P-1\) of
these consecutive X's are plain. The others lie in one marked
slot, as each such slot ends in a partner. Thus some U slot
contains at least **two** X's before its partner.

Shift this slot to column \(B\). Periodicity makes column 1
marked too. Let \(h\) be the first marked stretch from column 1,
with \(1\le h<B\). There is a plain slot strictly after column
\(B\) in the remaining \(P\) columns, since \(B\) is marked and
the following \(d-1\le P\) positions complete a period.

1. Match the first \(h\) X's of V to U partners 1 through \(h\).
2. Match V partners \(h\) through \(B\) to X's in U columns
   \(h+1\) through \(B\). The interval up to \(B-1\) starts plain
   if nonempty and therefore has at least \(B-h-1\) X's. The
   special slot supplies two more, enough even **before its partner**.
3. Match all U partners from column \(B\) through \(A\) to plain
   X's of V in columns \(B+1\) through \(A\). There are at most
   \(P\) of them by the outside plain slot.

The orders agree on the two readings. In V the \(h\)-th X
precedes partner \(h\), and in U step 2 ends before partner \(B\).
Both partners survive at each of columns \(h\) and \(B\), saving
two pairs in place of one. This beats the mean even for equal
window counts. The [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle)
keeps at least half the size, proving strictness.

## Equal counts

Let \(A=B\) and \(r\) be the number of runs per color on the
uncompressed circle. For \(r=1\) match every token. For \(r=2\)
the longest runs of each color, of lengths \(a,b\), are adjacent.
Pair across their junction and across the junction of the two
remaining runs. This gives
\(B-|a-b|\ge\lceil B/2\rceil+1\), since each length is between
\(\lceil B/2\rceil\) and \(B-1\).

For \(r\ge3\) use [S33](JUNCTIONS.md) with run lengths \(x_i,y_i\).
Set \(K=\sum_{i,j}\min(x_i,y_j)\). Removing one from every run
gives \(K\ge r^2+B-r\), since the remaining sums of lengths are
both \(B-r\) and the sum of pairwise minima is at least that total.
By \(uv\ge u+v-1\) on positive integers, the junction term is
\[
 J=\sum_{i,j}\min(x_i,y_{j-1})\min(y_i,x_j)
 \ge2K-r^2\ge2B+r(r-2)>2B.
\]
Thus \(4BF\ge2B^2+J\) implies \(F>(B+1)/2\), as needed.

## The second denominator

Assume \(F<\lfloor A/2\rfloor\), so the counts are unequal.
Every marked run has length at most \(F\). Otherwise take its
last \(F+1\) slots. This suffix has at most \(F+1\) X's by the
prefix condition. Its partners can all be paired in reverse
order to X's outside the suffix, since \(A\ge2(F+1)\).

For fixed U the contribution of a V run of length \(t\) is
\(\sum_j\min(t,u_j)\), concave in \(t\). Transferring one unit
from a smaller positive length to a larger one below the cap
\(F\) cannot increase the sum. Repeating, the most concentrated
allowed list is \(F,B-F\), ignoring zeros, since \(F>B/2\).
Concentrate U in the same way. Hence
\(C\ge F+3(B-F)=3B-2F\). Substitution into S61 gives
\(2(A+1)F\ge2AB-B^2+3B\), proving (1).

## The extra heavy-token term

Choose V with the shorter maximum marked run, breaking ties
arbitrarily. Fix a longest U run. For every S in V of rank \(h\)
in its run, align that run's start with the start of the final
\(h\) marks in the fixed U run. This is an S61 recovery at the
column of the S. The U partner there has rank at least \(h\).
The deduction at this column was four, since it is neither a
double L nor a mixed column with strictly higher rank on S.
Thus recovering both gives **four** units back. The three-unit
credit in S61 leaves one more. These \(s\) events are distinct
by shift and recovery column even if several occur at one shift.
This proves (2).

## Applying the bounds to the square lattice

Use [S62](SELECTION.md#the-guarantee-from-two-counts) with two
changes. Use the best integer bound from (1) for its \(f\),
taking \(f=B\) when the smaller token count \(B\) is zero or
one. Add \(s\) to the last numerator of its equation (1).
The implementation is [sharpen.py](sharpen.py) and
[selection.py](selection.py). Its guarantee \(g\) still increases
weakly in the Y count. Both unrounded expressions increase
weakly in each of the two ordered counts, as does the cap in
(1). The first uses strict rounding and the second ordinary
ceiling. The small counts follow directly. At fixed positive
number of units, converting an L to an S increases the
last numerator and cannot decrease the other entries. For all L's the lower bound on weight is still \(3f\).
Thus the S62 comparison of successive minima still works, and
the same quadratic optimization suffices.

Let the selected counts be \(x,y\) with \(z=\min(x,y)\ge3\).
For \(x\ne y\) the score claim follows from S61. For \(x=y=z\)
put \(B=y-s\), \(\ell=y-2s\), and consider each possible \(s\).
At \(s=0\) use \(H\ge3F>3(z+1)/2\). Otherwise (2) gives
\[
              2zH\ge3z^2+3B+s=3z^2+2z+\ell .
\]
If \(\ell=0\), use instead \(H\ge4F\) with the strict part
of (1) at \(A=z,B=z/2\), giving \(2H>3z+2\).
Thus in every case the integer lower bound on \(2H\) is at
least \(3z+3\). The [S60 drawing test](INSIDE.md#a-stronger-weighted-drawing-test)
gives \(\lceil3(z+1)/4\rceil\) as claimed.

### One omitted site

Use [S16](UNIVERSAL.md) for original smaller count \(m\le16\).
Otherwise write \(G=\lceil3(m+1)/4\rceil\), sufficient since
the optimum is at most \(2m+2\). A majority omission keeps
\(z=m\), settling that case. S62 already handles residue three.
For a minority X omission when \(m\) is divisible by four,
\(x=m-1<y\) gives \(g>3(x+1)/4\) by S62, hence \(g\ge G\).

For a minority Y omission write \(y=m-1,\ x=y+d,\ d\ge2\).
The caps \(y\) and \(\lfloor3(\lceil x/2\rceil+1)/2\rfloor\)
in S62 both reach \(G\). Substitution into (2) gives
\[
          2xH\ge3yx+(d+2)y+(2d+1)\ell .                          \tag{3}
\]
For \(m\) of residue \(0,1,2\) respectively, it suffices to
show \(2H>3y+c\) with \(c=3,4,5\) respectively. Indeed this
gives \(H\ge2G-1\).

* At residue zero, \((d-1)y>3d\) since \(y\ge16,\ d\ge2\).
* At residue one and \(d\ge3\), \((d-2)y>4d\).
  For \(d=2,\ell>0\), evenness gives \(5\ell\ge10>8\).
  For \(d=2,\ell=0\), write \(y=2B\), so \(B\ge8\) and
  \(x=2B+2\). The second bound in (1) gives
  \(2F\ge2B-B(B-1)/(2B+3)>3B/2+1\) since \(B>6\).
  Therefore \(2H\ge8F>3y+4\).
* At residue two and \(d\ge4\), \(y\) is odd and \(\ell\ge1\).
  Now \((d-3)y+2d+1>5d\) since \(y\ge17\).

Each comparison applies to the actual numerical lower bound used
before minimizing over \(s\). This proves the stated cases.

## Checks

Run [check_sharpen.py](check_sharpen.py) and the C++ replay
[audit_surplus.cpp](audit_surplus.cpp) as in [STATUS](STATUS.md).
The former exercises all 30,282 unequal binary words with at
least two minority tokens through length 15 and a further 30
deliberately periodic examples. On the 50 constant-window cases
it constructs the additional pair explicitly and checks order,
uniqueness and the independent interval optimum. It also checks
53,191 weighted shifts and 8,160 count pairs plus omission cases.
The C++ search uses uncompressed circular intervals. It scans
401,947 binary necklaces through length 22 and 4,181,902 ternary
necklaces through length 16, checking the relevant inequalities
where their hypotheses apply. These are independent computational
checks, pending external review and formal verification.

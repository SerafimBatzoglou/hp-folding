# Extending the plain stretches in a circular matching

[The compression proof](BALANCE.md) spends one position per X token.
Many of the single X's in its plain stretches face other X's and go
unused. We can extend the two rows to a common larger length and
charge only for the occasions on which a stretch actually runs
out of real X's. This works even when the extensions in the two
readings occur at different places. No physical index or backbone
length is changed.

## Matching theorem

There are \(A\) X's and \(B\) partners in a circular list, with
\(A>B>0\). The unweighted objective is the largest number \(F\)
of disjoint nested X–partner pairs. In the weighted objective,
\(s\) of the partners are S of value 2 and \(\ell\) are L of
value \(3/2\), \(s+\ell=B\). Write \(W\) for the maximum value.

Use the two oppositely read rows U and V of [S47](RECOVER.md).
Each of their \(A\) slots is plain with one X, or marked with
some X's followed by a partner. Each prefix of a marked run
contains at least as many X's as slots. In either row call a
maximal plain interval a stretch. Extend each stretch of length
\(p\) by a nonnegative integer \(k\), chosen separately for every
stretch, subject to equal total increase \(K\) in each row.
Denote the new length by \(N=A+K\). Each new slot is plain.
Let \(M\) be [S50's count](RANKS.md) of S versus L comparisons
with S of higher rank. Marked runs are unchanged.

For each of the \(N\) cyclic shifts of the two extended rows,
look at each extended stretch in **both** rows. If its \(p+k\)
positions face \(z\) marked positions, charge
\((z-p)_+=\max(0,z-p)\). Write \(D\) for the total charge across
all stretches and shifts. Then
\[
 \begin{aligned}
       2NF &\ge 2NB-B^2-D,\\
       4NW &\ge 2N(4B-\ell)-4B^2+\ell^2+M-4D.                 \tag{1}
 \end{aligned}
\]
The two optima can use different matchings. In particular an
extension with zero charge allows use of the basic matching
estimates as if there were \(K\) more centers in each reading.

### Proof by projection

At each singly marked column pair the partner to the opposite
plain slot provisionally. For a maximal doubly marked interval
of length \(h\), one row begins a marked run at its start.
Use \(h\) X's of this prefix against all partners in the opposite
interval. The prefix property supplies enough. If both start a
run, either may supply the X's. This rule retains the strictly
higher-ranked partner in a mixed overlap whenever it exists.

In a stretch with charge \(c\) discard any \(c\) provisional
pairs incident to it. The remaining uses, in order along the
stretch, can be assigned in order to its real X's since there
are at most \(p\) of them. Intervals in the two readings are
cyclic. The same rule applies to a stretch spanning a linear
display boundary, starting at its true beginning. These
reassignments preserve cyclic order because no partner is
interspersed among the X's of a stretch. No two stretches try
to discard the same pair, as each provisional pair in a singly
marked column uses exactly one plain slot. The prefix pairs are unaffected.

The result is an order-preserving circular matching **on the
original two copies**. The doubly marked columns subtract one
pair each from \(2B\) before the discards. Their sum over the
shifts is \(B^2\). For value in half-units, start at
\(2(4B-\ell)\) and deduct four per doubly marked column and
at most four per discard. Rebate one on a doubly L column or
when the S of a mixed column has higher rank. These two counts
sum to \(\ell^2+M\) across shifts. For each objective keep the
best shift and apply the [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle).
This proves (1). The proof does not add S54 recoveries, which
could also require X's from extended stretches.

## Finding extensions that cost nothing

For a stretch of original length \(p<B\), take any \(p+1\)
consecutive marks of the opposite row in circular order. Count
all plain slots between the first and last in the **extended**
opposite row. Denote the least such count by \(d(p)\).
A window of \(p+k\) slots could contain \(p+1\) marks exactly
when \(p+1+d(p)\le p+k\). Consequently a stretch has no charge
on any shift precisely when
\[
                              k\le d(p).                          \tag{2}
\]
When \(p\ge B\) its extension is unrestricted. Every right side
is nondecreasing in all the extension lengths. In particular it
suffices to test (2) on the original opposite row.

Here is one polynomial search, used in [stretch.py](stretch.py).
Sort the stretches of each row by decreasing length, breaking
ties by decreasing starting index. Pair them in order to exhaustion
of one row and put increment zero on unpaired stretches. Within
a pair use a common increment. Start all increments at a cap
\(C\), for example \(A\), and simultaneously replace each by
the minimum of itself and its two bounds in (2). Stop when
unchanged.

This gives the componentwise greatest zero-charge vector for
this pairing and cap. Every feasible vector is dominated at the
start and remains dominated after each update by monotonicity.
The final vector is feasible by (2). Each changing round drops
the integer sum, which starts at most \(AC\). Each round needs
only the cyclic mark positions and the minima of their indexed
differences in the opposite row. These operations are polynomial
for a polynomial cap. Formula (1) is also usable for any proposed
extensions with positive charge. [The solver](solve.py) already
computes the actual matching optimum, so it does not run this
auxiliary search to produce a fold.

## Three eighths after omitting centers on arbitrary HP inputs

Let \(m\) be the smaller count of H sites by index parity in the
original word. Apply the results below to either choice of center
parity X. Write \(U\le 2m+2\) for the [degree bound](SPARSE.md#parity-and-ends).
These statements allow HH, HPH and unrestricted endpoints.

**One token per X.** Use [the S51 selection](CHANGES.md) with
all \(y\) Y sites and the greedy \(x\) X sites nonadjacent to Y and
spaced at least four. Write S for the disjoint Y pairs at distance
two and L for the singletons. Suppose \(A=x>B=y-s>0\).
Every extension with \(D=0\) and
\[
                 N\ge m+5,\qquad m\ge21                         \tag{3}
\]
proves three eighths. The alternative \(N\ge m+6,\ m\ge17\)
also suffices. These are sufficient tests for the actual selection,
so the number of omitted X sites may grow linearly.

Indeed write \(N=m+d\) and \(y=m+v\). With \(D=0\), (1) gives
\[
             4NW\ge3Nm+3md+6dv-3v^2+4s(v-d).
\]
The excess over \(3Nm\) is at least \(md\). For \(v\le d\),
use \(s\le(m+v)/2\), giving at least
\(md+2mv+4dv-v^2\). For \(v\ge d\), use \(s\ge v-d\)
since \(B<N\), giving at least
\(3md+(v-d)^2+3d^2\). Under either stated condition
\(md>4(m+d)\), hence \(4W>3m+4\).
Half-integrality now gives
\(\lfloor W\rfloor\ge\lceil3(2m+2)/8\rceil\) in every residue
of \(m\). Use the [two-direction drawing](FLOOR.md).

For balanced full-list S41 inputs, **\(K\ge2\)** with zero
charge already suffices. Only \(m=4a+3\), with degree bound at
most \(2m\), remains by S41 and S48. The same inequality gives
\(4W\ge3m+mK/(m+K)>3m+1\), enough by half-integrality.
If there are no S units, use [S2](SPARSE.md).

**Two tokens per X.** Use [the S55 selection](CARRY.md) chosen
by the solver, with \(A=2x>B=y\ge m\), \(m\ge17\).
Three eighths follows from a zero-charge extension with
\[
                            N\ge 2m+5 .                           \tag{4}
\]
In fact \(2F\ge2B-B^2/N\ge2m-m^2/(2m+5)>3m/2+1\).
Here \(2B-B^2/N\) increases with \(B\) up to \(N\). The last
strict inequality uses \(m>10\). Taking the next integer for
\(F\) suffices even at \(U=2m+2\), since the fractions of
\(3m/4\) are multiples of \(1/4\). S55 attains \(F\).

In particular in the only S55 full-list exception, \(A=2m+2\)
and \(B=m\), **three extra slots per row** suffice, even with
\(D<m/2-5\) at \(K=3\), by direct substitution. One elementary
condition that permits three at zero cost is that the longest
plain stretch of each row be at least the longest marked run of
the other and that all plain stretches have length at least three.
Use a longest plain stretch of each row and apply (2).

## Two physical families with a linear number of omissions

Take positive integers \(r,t,q\) with \(t/2<q<t\). In the
following template X and Y denote individual H sites by parity.
Use \(r\) repetitions of
\[
                 X^t(XYY)^t\, X^q(XYY)^t .                       \tag{5}
\]
There are \(m=4tr\) Y sites and \((3t+q)r\) X sites. Hide
\((t-q)r\) further X's, each between the members of a different
YY pair. Thus the original H counts are equal. The fraction of
X's omitted in using the template is \((t-q)/(4t)\), which
can tend to **one eighth**. All unmentioned residues are P and
P tails are arbitrary.

1. Use any even X gap of at least four within an X run, two
   steps in each YY pair and any odd X–Y join of at least three.
   Hide each extra X in the middle of the two-step Y gap, making
   HHH. The S51 selection keeps exactly the template. The
   resulting partner tokens are all S.
2. Instead use the S55 conditions on the template. Allow arbitrary
   even YY gaps, requiring two, four or six on the pairs with a
   hidden X. Place it one step from the first Y for gaps two and
   four and in the middle for gap six. Each hidden X is within
   three steps of **both** Y's and so cannot coexist with either
   in an S55 selection. This allows many short X gaps, many long
   Y gaps and HH simultaneously.

In case 2 the S55 selection also keeps exactly the template.
To see this, taking \(j\) hidden sites can give at most \(x+j\)
centers and \(m-2j\) partners, with \(x=(3t+q)r\).
The S52 lower bound cannot increase under the exchange
\((2x,m)\mapsto(2x+2j,m-2j)\). Indeed for real \(z\in[0,2j]\)
write \(a=2x+z,\ b=m-z\). The derivative of
\(b-b(b-1)/(2(a-1))\) in \(z\) is
\[
       -1+\frac{2b-1}{2(a-1)}
            +\frac{b(b-1)}{2(a-1)^2}<0 ,
\]
since \(b/(a-1)\le2/3\) in this range. Rounding preserves
the comparison. The actual subset has strictly fewer sites
if \(j>0\), so the tie rule prefers the template. For \(j=0\)
use monotonicity and the same tie rule.

Use \(a=1\) for the first family and \(a=2\) for the second.
The token rows of both readings have alternating plain stretches
of lengths \(at,aq\), each followed by a marked run of length
\(at\). Indeed the intervening balanced token blocks are
\((XS)^t\) or \((XXYY)^t\). In reverse the X's from the next
stretch supply the initial X's of the reversed balanced block,
leaving the same plain lengths up to rotation and reversal.

Extend every length-\(at\) plain stretch by \(aq\). Any \(at+1\)
successive marks in either row span at least one plain stretch
of length at least \(aq\). By (2) there is no charge. Thus
\[
      N=a(3t+2q)r>4atr,\quad B=2atr,\quad F>3atr/2.
\]
The score is at least \(2F/a>3tr=3m/4\). Integrality suffices
for the balanced degree bound \(2m+1\).

There is a direct comparison with the **averaged** S54 estimate
on the same tokens. The \(h\)-th X in a marked run lies no
earlier than slot \(h-a+1\), so an event credits at most \(a\).
A given run can be eligible on at most \(B\) shifts, since
its start must face a mark. There are \(4r\) runs in both rows
combined, giving \(E_*\le8a^2r^2t\). With \(A=a(3t+q)r\),
\[
         \frac{2AB-B^2+E_*}{2A}
           \le 2atr-\frac{2art(t-2)}{3t+q}
           \le \frac{3atr}{2}\qquad(t-q\ge8).
\]
For even \(t\) this last quantity is integral. With both
endpoints H of opposite parities the degree comparison requires
\(3tr+1\). Thus (1) closes a gap of that earlier estimate on
infinitely many words. Other estimates or particular matchings
may also succeed on them.

## Reproduction

Run `python3 check_stretch.py` and `python3 audit_stretch.py`.
The first program reconstructs projected pairs on **real**
token indices, tests uniqueness and cyclic order, and compares
the bounds to separate interval optima. It checked 4,240 circles,
81,672 shifts and 22,480 exhaustive fixed point comparisons,
including deliberately excessive extensions. The second checked
41,624 integer comparisons and 27,008 contacts in 132 physical
walks from (5). They include 1,686 omitted X's and 1,727
two-step gaps in the selected X lists. The calculations supplement
the proofs and are pending external review and formal verification.

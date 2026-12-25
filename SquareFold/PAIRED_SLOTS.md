# Using both partners at a split center

**S97.** Fold a finite linear HP word into the four-neighbor square
lattice by an injective unit-step walk with both ends free. Score one
for each pair of adjacent H sites whose indices are nonconsecutive.
Write \(m\le M\) for the two H counts by index parity and \(V\) for
the score returned by [solve.best](solve.py).

**Theorem.** The polynomial algorithm achieves
\[
 V\ \ge\ \max\{0.34710\,\mathrm{OPT}-2.75,\quad
               0.34700\,\mathrm{OPT}-2.25\}.
\]
Furthermore, **three eighths of optimum without subtraction** holds if
\[
               m\ge384,\qquad M\ge\lceil1.221m\rceil+8.
\]
This extends the previous large-surplus range of [S93](PRIOR_DOUBLE.md).
The unrestricted three-eighths question remains open. We use the
following stronger estimates in terms of \(m\).
\[
\begin{array}{ll}
 V>0.69420m-2.05 & (m\ge512),\\
 V>0.69400m-1.55 & (m\ge640).
\end{array}                                                       \tag{1}
\]

| Minimum \(m\) | Fraction of optimum without subtraction |
|---:|---:|
| 1,362 | 34.62% |
| 1,826 | 34.64% |
| 2,228 | 34.65% |
| 2,496 | 34.656% |
| 2,702 | 34.66% |
| 3,392 | 34.67% |
| 4,530 | 34.68% |
| 6,806 | 34.69% |
| 13,683 | 34.70% |
| 27,303 | 34.705% |
| 136,855 | 34.709% |

Earlier bounds with smaller losses still apply. In particular see
[S94](INNER_TURN.md) and [S96](THREE_SPONSORS.md).

The proof has two improvements. When a split center is offered two
partners of equal size, we can draw against **both** in one move of
the counting argument. The drawing itself may use several physical
moves. This reduces the needed number of sponsors from three to two.
When a backbone adjacency prevents a split, we obtain more credit in
a separate family of folds by distinguishing isolated adjacencies
from those that force marks in both directions.

## 1. Rows and sponsors

Use [S96 Sections 1–3](THREE_SPONSORS.md). Pad the word with four
or five P's to an even circle. Select H sites on opposite index
parities X and Y with counts \(N,L\), allowing adjacent H's. Count
selected backbone edges by \(u\). In each direction group each
parity into maximal clusters at spacing two, pairing sites with
the singleton **first** for odd clusters. A unit is a singleton
or a pair, called a double. Denote the unit counts by \(a,b\), the
double counts by \(x=N-a,\ y=L-b\), and the number of singleton Y's
by \(k=2b-L\). These counts agree in both directions.

For the directed construction assume \(a>b>0\). In direction
\(d=\pm1\) put units in order of their last sites. Call the last
site of an X unit its center. Centers are at least four apart.
An X double is eligible if neither neighbor of its center is a
selected Y. Let \(\gamma_d\) count ineligible X doubles. Let \(B_d\)
count centers \(p\), including singletons, with selected Y at
\(p-d\) and none at \(p+d\). Put
\[
 \gamma=\max_d\gamma_d,\quad B=B_++B_-,\quad
 t=\lfloor(x-\gamma)/3\rfloor,\quad A=a+t .
\]
Choose any \(3t\) eligible X doubles in each direction as active.

A split makes two consecutive X tokens at one unit. An ordinary
unit makes one token. The cyclic row consists of plain X tokens
of rank zero and balanced blocks having as many X as Y, with X
never behind on any prefix. Slot \(j\) of a block uses its \(j\)-th
X and \(j\)-th Y and has rank \(j\). A plain X gets a slot of its
own. Thus the two copies of a split are in successive slots,
including the case of a plain first copy. Cuts are made only
between original units.

**Grouping lemma.** Split \(t\) active doubles in each row. To
each split one can assign two distinct unsplit active doubles of
rank at most its second rank, with no reuse.

**Proof.** We give the change to the S96 grouping proof explicitly.
Before splitting, cancel each Y against the most recent unmatched X,
starting after a minimum of cumulative X minus Y. Begin at a surviving
X. In the backward scan a Y adds one to the pending count, an X
removes one if possible and is plain otherwise. A zero count permits
a cut. Splitting can only lower pending counts at original boundaries,
so the initial survivor remains available.

On reaching an active D with zero or one pending Y, take D as a free
group of key zero or one respectively and cut before it. This is
the rank of D if unsplit or of the second copy if split. Otherwise
tentatively split D, subtract two, and process earlier tokens, keeping
other active doubles whole. Include earlier active doubles until the
group has three members or an X would be plain. At a simultaneous
stop take the three-member case. In this case force the split. The
two preceding members are plain or earlier in the block and have
the required rank bound.

Otherwise stop at the X that would be plain, including it if active,
and cut immediately before it. If there are \(j\) intervening X
tokens between it and D, give the free group key \(j+2\). Under
the split this is the rank of the second copy. Without the split
one extra pending Y reaches the stopping X, which now has rank one
and D still has rank \(j+2\). All earlier group members have at
most this rank and either decision leaves zero pending at the cut.
The initial survivor guarantees termination.

With \(f\) forced groups the remaining \(3(t-f)\) members are in
free groups of size at most two. Choose the \(t-f\) greatest keys,
split D in each chosen group, and use its other members first.
Fill the vacant places with the unchosen members, whose ranks are
no larger. This uses every sponsor once. \(\square\)

## 2. Paying for two uses of one X

For each of the \(A\) relative shifts compare the two rows in
opposite readings. Fix one tie priority throughout. Skip two plain
slots. Otherwise take X from the lower rank and Y from the higher
rank, breaking ties by the fixed priority. In any balanced block
X is taken on a prefix, since the opposing rank increases by at
most one per slot while the block rank increases by one. The prefix
property of the tokens gives physical order within each row.

If center \(p\) has Y at \(p-d\), shorten the X unit to the center.
This affects no split or sponsor. Prices below are in half contacts.
For one use take the [S96 prices](THREE_SPONSORS.md#1-directed-drawing-rule).
Charge 3 against a singleton Y, reduced to 2 at a center counted
by \(B_d\). Against a double Y charge 4 for single X and 5 for
double X. A reduction can be conservative.

When both copies supply X, the two corresponding Y units are
consecutive in the used order. Keep the full X double once and
apply this table.

| Y offers in either order | Retained Y | Price |
|---|---|---:|
| Two singles | Both, with even gap at least four | 4 |
| Single and double | Only the double | 5 |
| Two doubles | Both, with internal gaps \(2,r,2\), even \(r\ge2\) | 6 |

Only the equal-size cases are called joined. The two slots are
consecutive even across the cyclic seam. Keeping either partner,
or using both in order, preserves the cyclic order. Any skipped
sites between the two retained Y units are unused by that row.

### Entry conditions and the ends

Use the first retained site of each side as its representative.
[S87's splitting rule](RESTORE.md#4-splitting-and-paying-the-ends)
gives at most two nested lists. Indeed the representative
correspondence extends to a decreasing circle homeomorphism.
Its lift minus the identity decreases by two turns per turn,
giving two fixed points. No matched representative is fixed by
parity. Cutting there gives the lists.

At the first and last match of a list, trim a joined Y to its
first unit. This leaves its representative unchanged. At an
opening retain the joined price 4 or 6. At the last match instead
lose one, giving the ordinary price 3 or 5, also when it is the
only match. Only the last match can overlap across the inner
turn. In fact every earlier extension ends before the next
representative on that arm, including both Y units when joined.
After the trimming, apply the S96 overlap test to the last match,
dropping it if the inward distance is at most the sum of the
extensions. If dropped, the preceding match already fits, since
its two extensions ended strictly before the two representatives
of the dropped match. It needs no further trimming.

Let \(d_X,d_Y\) denote the incoming advances along the two inward
arms to the first sites of X and Y. With unchanged roles these
are even and at least two, at least four on arriving at a singleton
or at the first of two joined singletons. At a role switch they
are positive odd, with \(d_Y\ge3\). To enter an ordinary singleton
Y at \(d_Y=3\) the previous X must be a double at a match with
only one X copy supplying. If \(d_X=1\) and both arriving units
are singles, the price is at most 2.

Here are the details of the entry assertions that matter for the
change from S96. On either row work in its forward coordinates.
An unsplit supplying center cannot be immediately followed in
token order by a used Y. Such a Y cancels the X, so there is no
cut, and its rank is at most the X ordinal supplied. The prefix
rule keeps that Y unused. This excludes overlap with a Y double
and a one-step advance to Y. The same follows for a split from
eligibility. A Y singleton three steps after a center has no Y
two steps before it, and no intervening X center fits. It therefore
immediately follows the last copy in token order. If that copy
supplied, the same cancellation argument excludes use of this Y.
Only a split with just the first copy supplying can precede it.
This also applies when a final joined pair of singletons is trimmed.

In the other direction a used Y ending at \(p-1\) forces shortening
of the X at \(p\). If Y at \(p+1\) were also selected, the next Y
would end by \(p+3\) and cancel X at \(p\) before another center
could occur. This X could never be plain, even at a tentative
split elsewhere, nor could it be eligible. Thus there is no cut
between the used Y and this X, contradicting the prefix rule.
This proves the \(B_d\) discount suffices. The even advances follow
from center spacing and the singleton-first rule. These arguments
use only the order of retained units, so trimming or omitting one
of the two offers is harmless.

### Drawing lemma

A list satisfying these rules admits a fold scoring at least
\(\lfloor W/2\rfloor-c_1\), where \(W\) is its total price and
\(c_1\) counts outer and inner caps of length one. Use the
[S85 physical moves](UNIT_SWITCH.md#2-the-directed-drawing-lemma)
and the [S96 induction](THREE_SPONSORS.md#1-directed-drawing-rule).
The following describes the whole extension of the induction.

* Carry a bit allowing the next switch into a singleton Y at
  distance three. Set it after ordinary double X only. Clear it
  after a joined match, including an opening at joined price.
* In addition to ordinary openings, allow double X against one
  single or one double at price 4 or 6 with the bit cleared.
* Internally feed the X advances \((d_X,2)\) and either
  \((d_Y,4)\) at price 4 or \((d_Y,2,r,2)\) at price 6.
  The 4 represents any long even gap. Test \(r=2,4\). On a
  switch \(d_Y\ge3\) suffices for either joined feed.

Records have the S85 horizontal free-ray mask or a specified low
arm on a vertical interface, at most one pending advance per arm
at a feed boundary, and a lower bound on twice the gain less price
fed. At the opening consume the first site on each arm for one
contact or both sites of a double on one arm and the first on the
other for two, using the S93 opening masks. Append each feed,
subtracting its price. At switches discard odd pending advances
by discarding their records and add any skipped even advances
to the incoming gaps. Close under moves consuming nonempty prefixes
on both arms, using the last site of one against the last and
optionally an earlier site of the other. Add twice the guaranteed
gain. The shorter pending list has size at most three just after
appending. Every move decreases both lengths. Long gaps permit
increases by two.

Take the greatest balance per key. A state covering a previously
checked one at the same roles and bit, with at least its balances
and ray promises, can use every continuation of that state.
The [forward check](check_paired_slots.py) uses physical arm order,
discards balances below \(-10\) and clips above \(2+(v\bmod 2)\)
for balance \(v\). The [replay](replay_paired_slots.py) uses the
independent S86 move table via the S93 replay, in X coordinates,
discards below \(-12\), clips above one, explicitly weakens masks
and rechecks its final closed family. Every successor has a record
with balance at least \(-1\). This proves the floor bound by
induction for arbitrary lists. Unused sites are included in the
closing arc. Only unit caps can cost covalent edges. Removing the
padding restores the free ends of the original word.

| Check | States with root | Transitions |
|---|---:|---:|
| Forward | 397 | 13,074 |
| Replay, final closure | 71 | 3,124 |

### Total directed score

Give each offered Y a provisional price \(2+|Y|\). Over all
shifts the two rows offer \(2A(L+2b)\). Two Y offers in the same
column lose at most four, at most three for two singles. Each
opposing pair meets once, hence at least \(2A(L+2b)-4b^2+k^2\)
remains. Deduct \(Bk\) for singleton discounts, since each center
in \(B\) has one token and can face each singleton only once.

When both copies supply, the provisional sum is 6, 7 or 8 and
the table always loses exactly two before end trimming. Charge
this to the second copy's partner. If it is a double, both
sponsors supply X against that same Y at their respective shifts
by their rank bounds and the fixed tie priority. Each is a whole
unsplit X double and receives 5 instead of 4, paying the loss.
These payments are distinct since each sponsor is assigned once
and meets each Y slot once. If the second partner is a singleton,
pay two directly, at most \(4tk\) over the two rows.

Over the at most \(2A\) lists, trimming costs at most \(2A\) and
rounding another \(2A\). At a dropped overlap with one double the
inward distance is one and there are two selected backbone edges.
With two doubles the distance is one or three and there are three
edges. Two half contacts per edge cover the lost price, including
a trimmed opening when it is the only match. A unit cap also costs
two on an edge of its own match. The two caps cannot use the same
edge because of the padding. In a fixed supplying direction a
physical edge has fixed original units, which meet at most twice
over all shifts, once per X token. Joining two Y units does not
change which token met each. Thus \(8u\) covers the two directions.
Comparing with \(V\) on each list gives
\[
 4AV\ \ge\ 2A(2L+k)-(L+k)^2+k^2-(4t+B)k-4A-8u .             \tag{2}
\]

## 3. What an excluded center contributes in the other drawings

Use [S94](INNER_TURN.md) on the same selection, now grouping X
in direction \(d\) and Y in direction \(-d\). In coordinates
oriented along X, mark both sites of each selected edge from Y
at \(p-1\) to X at \(p\). The two mark counts \(q_d\) per arm sum
to \(u\). Write \(G_d\) for the S94 bonus, \(\bar G=(G_++G_-)/2\)
and \(V_*=\max(2,V)\) for the single-overlap convention in S94.
We use
\[
\begin{aligned}
 2(a+b)V_*&\ge NL+2ab-(a+b)-2u+\bar G,\\
 \bar G&\ge\max(0,7u^2/64-u),\\
 G_d+5q_d&\ge B_d\min(2B_d,x).
\end{aligned}                                                     \tag{3}
\]
The first two follow from S94 (1)–(2), and the third is
[S96 (3)](THREE_SPONSORS.md#4-the-price-of-exclusions-in-the-symmetric-drawings).
In fact each of those \(B_d\) marks is on a distinct X unit and
a distinct Y unit with a long marked first entry. The corresponding
bound in [S95 (10)](SPLIT_CENTERS.md) applies.

**Incidence lemma.** For \(g=\min(\gamma,y)\),
\[
                    G_++G_-+9u\ge g^2.                         \tag{4}
\]

**A product estimate.** In one reading take the product of the two
unit sets. We may first remove both units of any chosen set of
isolated marked edges, meaning edges with both endpoints of degree
one among selected backbone edges. Do not regroup the sites. In
forward X coordinates an isolated edge has X at \(p\), Y at \(p-1\),
no X at \(p-2\) and no Y at \(p+1\). Both endpoints start their
respective clusters. Any second site in either unit is unmarked.
Thus both units are of type 3 or 4 in the [S91 table](MATCHED_EDGES.md),
and removals are disjoint. Every remaining mark retains its mate.

Write \(q\) for the remaining marks on each side and \(x_0,y_0\)
for the remaining double counts. Put \(h=\min(q,x_0,y_0)\). We
claim that the residual product supplies at least
\[
                              h^2/2-5q                           \tag{5}
\]
credits, counting only nonopenings in the original cuts. S94 pays
at least the usual bonus at every overlap. In any subproduct with
side sizes \(R,S\), at most \(R+S\) pairs are openings by the
[cyclic opening count](MATCHED_EDGES.md#removing-openings-and-overlaps).

Let \(r,s\) count marked units, \(v=2r-q,\ w=2s-q\) count units
with one mark, and \(c,d\) count type 5 units on X and Y. These
are doubles with short entry and only the first site marked.
Let \(e,f\) count type 6 units on X and Y, doubles with long
entry and only the second site marked. Then \(c+e\le v,\ d+f\le w\)
and, as in S91,
\[
                         c+d+f\le s,\qquad d+c+e\le r .
\]
Indeed a type 5 X starting at \(j\) has Y at \(j-1\), none at
\(j+1\), and X at \(j-2\). Its Y mate starts a backward cluster,
is of type 3, 4 or 8, and has two X neighbors, so could not have
been removed. The mates are distinct. Exchange X and Y for the
second inequality.

Count one credit per marked pair except for \(5\times6\) and
\(6\times5\), and a second per pair of fully marked units.
The gross count is
\[
                rs+(q-r)(q-s)-cf-de=(q^2+vw)/2-cf-de .
\]
If \(c\le v/2,\ d\le w/2\), the loss is at most
\(c(w-d)+d(v-c)\le vw/2\). If \(c\ge v/2\), then
\[
 cf+de\le c(q/2-c)+cw/2+d(v-2c)\le c(q/2-c)+vw/2 .
\]
There is no excess to pay if \(c\ge q/2\). Otherwise use the
\(c\) long marked Y mates. A singleton mate earns a second credit
against any marked X. A double mate earns one against any unmarked
X double. There are at least \((x_0-r)_+\) of the latter, writing
\(z_+=\max(0,z)\). Use common subsets of size
\(s_0=\min(r,(x_0-r)_+)\) in each case. These extra credits are
disjoint from the base count. Since
\(q/2\le r=(q+v)/2\le q/2+c\) and \(x_0\ge h\), we have
\(s_0\ge q/2-c-(q-h)\). The unpaid excess is at most
\(c(q-h)\le q(q-h)/2\). The gross total is therefore at least
\(qh/2\ge h^2/2\). The case \(d\ge w/2\) follows by exchanging
the arms. Openings cost at most \(2q\) on the two base products
and at most \(c+2s_0\le3q\) on the extra products, or the
exchanged expression. This proves (5).

**Combining readings.** Take forward to attain \(\gamma\), with
mark counts \(p=q_+\), \(q'=q_-\). Each excluded X double ends at
a center \(s\) and starts at \(s-2\). It gives a reverse edge
from Y at \(s-1\) to X at \(s-2\) if that Y is present, and
otherwise from \(s+1\) to \(s\). These are distinct, so
\(q'\ge\gamma\). To find a forward edge first use \(s-1\) to
\(s\) if possible, then \(s+1\) to \(s+2\) if possible. The
centers are at least four apart, so these assignments too are
distinct. Every remaining exclusion has no Y at \(s-1\) and
no X at \(s+2\). It gives an **isolated** reverse edge from
\(s+1\) to \(s\).

Put \(\delta=(g-p)_+\), \(h_0=g-\delta\). We can remove
\(\delta\) such edges in reverse. Forward, (5) gives at least
\(h_0^2/2-5p\), since \(x,y,p\ge h_0\). In reverse the remaining
\(Q=q'-\delta\) marks per side and both residual double counts
are at least \(h_0\). The residual product gives at least
\(h_0^2/2-5Q\).

Each removed X singleton has two credits against every remaining
marked Y, of which there are at least \(h_0/2\). Choose the same
two nested subsets of those Y's of sizes summing to \(h_0\),
using a unit credit on each. Each removed X double has a credit
against every remaining Y double, so use a common set of \(h_0\)
such doubles. Together these cross products earn at least
\(\delta h_0\) gross, losing at most \(2\delta+2h_0\) at openings.
The other cross products with removed Y earn the same bound. The
removed-by-removed rectangle earns two per pair, losing at most
\(4\delta\). Thus the reverse reading earns at least
\[
 h_0^2/2+2\delta h_0+2\delta^2-5Q-8\delta-4h_0
 \ \ge\ (g+\delta)^2/2-9q' .
\]
Adding the forward bound proves (4). \(\square\)

## 4. Numerical consequences for all sizes

Both the ordinary and surplus comparisons use (2)–(4). Each
contact has one end of each parity. An internal H has capacity
two, a terminal H three. Taking the smaller total capacity yields
\(\mathrm{OPT}\le U=2m+1+[M>m]\) (the one-site case is immediate).
The [three-arm shortcut](THREE_ARMS.md) gives at least \(2m-1\)
when used, sufficient at the sizes below. Any other early exit
before the last candidate earns three eighths of a valid capacity
bound of at least \(2m\). This suffices for (1) and for the claimed
ratio in surplus. In the following comparisons assume the last
candidate is evaluated.

Normalize site counts and scores by \(m\), product credits by
\(m^2\), retaining their names. Thus \(z=1/m\), and a linear
deduction in a product inequality now carries a factor \(z\).
In both applications a proposed upper bound on \(V_*\) yields
an allowance \(C\) as below. The necessary tests from (3)–(4)
are
\[
\begin{aligned}
 0&\le C(2u), & 7u^2/64&\le C(3u),\\
 \sum_d B_d\min(2B_d,x)&\le 2C(4.5u), &
 \min(\gamma,y)^2&\le 2C(6.5u).
\end{aligned}                                                     \tag{6}
\]
Indeed the costs added to the symmetric allowance for the last
two tests are \(5u/2\) and \(9u/2\) times \(z\), respectively.
Also \(B,\gamma\le u\).

### Ordinary selection

Outside the surplus range select the first \(m\) minority H's and
the first \(m+[M>m]\) majority H's. Let X have at least as many
units as Y. When \(a=b\), [S95 Section 4](SPLIT_CENTERS.md)
already gives the unnormalized score
\(\sqrt{(m^2-11)/2}-1/2\) as a lower bound, sufficient for (1).
For \(a>b\) suppose \(V_*\le T-cz\) with \(z\le Z\).

| \(T\) | \(c\) | \(Z\) |
|---:|---:|---:|
| 0.69420 | 2.05 | 1/512 |
| 0.69400 | 1.55 | 1/640 |

Put
\[
\begin{aligned}
 a_0&=1-x,& b_0&=(1+k)/2,\\
 P&=2T(a_0+b_0)-1-2a_0 b_0,&
 C(w)&=P+Z\big(w-(2c-1)(a_0+b_0)\big)_+ .
\end{aligned}
\]
For fixed \(x,k\) the symmetric allowance
\(2T(a+b)-NL-2ab\) increases on reducing \(N,L\) to one,
since \(a=N-x,\ b=(L+k)/2\) and the partial derivatives are
\(2T-L-2b,\ T-N-a\). The linear correction is bounded above
using \(a+b\ge a_0+b_0\). This proves (6) with this \(C\).

For \(H=4-4T-2k>0\) we also need
\[
 4a_0(1-T)-1-2xk-Bk+(x-\gamma)H/3
 \ \le\ Z\big(8u+(4-4c)a_0+2H/3\big)_+ .                    \tag{7}
\]
In (2) first reduce \(L\) to one, since \(4A-2(L+k)\ge0\)
throughout the reduction. Then reduce \(N\) to one, bounding the
term \((4-4c)A\) from above by \((4-4c)a_0\) since \(c>1\).
The remaining coefficient of \(t\) on the left is \(H\).
Use \(3t\ge x-\gamma-2z\), moving the rounding term to the right.
This gives (7).

### Surplus selection

For \(m\ge384\) and \(M\ge\lceil1.221m\rceil+8\), select the
first \(\lceil1.221m\rceil+8\) H's of the majority X and all
minority Y. Then
\[
 N_0=1.221,\quad N_0+8z\le N\le N_0+9z,\quad L=1,\quad Z=1/384.
\]
Suppose \(V_*\le 3/4+z/2\). If \(a\le b\), use the symmetric
drawings, available with either naming order. For \(a\ge3/4\),
\(N+2ab-1.5(a+b)\) is at least \(N-1.125\) by minimizing first
at \(b=a\). For \(a<3/4\) minimize at \(b=1\), giving at least
\(N+0.5a-1.5\ge1.25N_0-1.5=0.02625\). Both exceed
\(8/384\ge z(2(a+b)+2u)\), since \(a\le b\le1,\ u\le2\).
This contradicts (3).

Assume \(a>b\). Define
\[
\begin{aligned}
 a_0&=N_0-x,\qquad a^+=N_0+9Z-x,\qquad b=(1+k)/2,\\
 P&=1.5(a_0+b)-N_0-2a_0 b,\\
 C(w)&=P+Z\big(2(a^++b)+w-8(0.5+k)\big)_+ .
\end{aligned}
\]
The symmetric allowance drops by \((N-N_0)(0.5+k)\) on moving
from \(N_0\) to \(N\), giving (6). Set
\(E=(a_0-1)(1+2k)\). For \(k<1/2\), (2) requires
\[
 E-Bk+(x-\gamma)(1-2k)/3
 \le Z\big(6(a^++x/3)+8u-8(1+2k)+2(1-2k)/3\big)_+ .         \tag{8}
\]
Indeed the uncorrected left side before rounding is
\((a-1)(1+2k)-Bk+t(1-2k)\). Use \(a\ge a_0+8z\),
\(A\le a^++x/3\), and the same lower bound on \(3t\) as before.

We use one further test from [S93 (1), (3)](PRIOR_DOUBLE.md).
Take its two **unsplit** flag counts \(f\ge j\), exchanging their
names if needed. A flag is a run ending in a Y one step before
a plain X center. As in Section 2, a Y on the far side would
force cancellation of this X. Thus \(f+j\le B\).
S94 retains at least the S93 symmetric credits, so
\[
             \min(2f^2,xf+7f^2/16)\le 2C(2u+5.5f).            \tag{9}
\]
Let \(F\) be any upper bound on \(f\), and put
\(p=(x-k-F)_+\), \(q=(x-k-\min(F,B/2))_+\). The S93 directed
estimate gives the necessary condition
\[
 E-k^2+p\min(2q,(1-k)/4)
       \le Z\big(4a^++4u+2x-8(1+2k)\big)_+ .                 \tag{10}
\]
In S93 (1) discard the nonnegative terms
\((k-f)_+(k-j)_++fj\). The remaining minimum is bounded below
using \(j\le\min(F,B/2)\), \(f\le F\), \(p\le q\) and
\(y/2=(1-k)/4\). Subtract the proposed score from the directed
bound, again using \(a\ge a_0+8z\), to get (10).

### Exact enclosures

[check_paired_counts.py](check_paired_counts.py) and
[replay_paired_counts.py](replay_paired_counts.py) exclude all
boxes in the two comparisons. The checks use integer arithmetic
on different scales. We describe their enclosing bounds to make
both computations reproducible.

1. Start with \((x,k)\in[0,1]\times[0,2]\) in ordinary selection,
   \([0,1]^2\) in surplus. Use \(2x\le N,\ k\le L,\ a\ge b\)
   with outward bounds on \(N,L\). The maximum of \(P\) is at a
   corner since \(P\) is affine in each variable separately.
   Bound the positive part in \(C\) from above using the endpoints
   of each term. Use \(u\le2+Z\) in ordinary selection, since at
   least one selected parity has count one, and \(u\le2\) in
   surplus. The first bound is deliberately loose.
2. The first check tightens \(u\) five times with
   \(7u^2/64\le C(3u)\). The replay solves the upper quadratic
   with the positive part active and inactive and uses the
   larger upper root. It works throughout with twice the
   allowance. A negative discriminant gives an empty branch.
   Upper square roots round outwards.
3. Put \(D=2C(4.5u)\) at these upper estimates. If \(l\) is the
   lower endpoint of \(x\), bound the cost in (6) below using
   \(l\) in place of \(x\). When both \(B_d\le l/2\) the cost is
   at least \(B^2\). Otherwise \(2D\ge l^2\) and the cost is at
   least \(lB-l^2/8\), since at most one term loses from the
   linear cost and \(lv-2v^2\le l^2/8\). Take the greater applicable
   upper bound for \(B\), capped at \(u\), using \(u\) when \(l=0\).
4. Write \(R=\sqrt{2C(6.5u)}\). If \(R\) is strictly below the
   lower bound \((1-k_{\max})/2\) on \(y\), then \(\gamma\le R\).
   The same bound holds if \(x\le y\) throughout. Otherwise use
   \(\gamma\le x\) in surplus. In ordinary selection use
   \(\gamma\le R+Z\), since \(x\le y+Z\) and any case with
   \(\gamma>R\) has \(y\le R\). Also \(\gamma\le u\).
5. Use (7) or (8) only when its split coefficient is positive
   throughout the box. Substitute upper bounds for the subtractions
   and use \((x-\gamma_{\max})_+\) for the split difference.
   The ordinary expression decreases in \(x,k\) at fixed bounds
   on \(B,\gamma\), even on the increasing piece of the split
   difference. The replay uses this monotonicity. In surplus use
   the smaller endpoint value of \(E\) in \(k\) at maximal \(x\).
   For (9) start at \(F=B_{\max}\). The first check inverts both
   polynomials five times with \(x=l\) and the previous \(F\) in
   the allowance, keeping the larger root at each refinement.
   The replay solves all four combinations of the two polynomials
   and the two branches of the positive part directly. Bound \(p,q\)
   below using lower \(x\) and upper \(k,F,B\) in (10).
6. Reject only on a contradiction for the entire box. The first
   program quarters surviving boxes. The replay bisects a longer
   axis. Both assert that subdivision terminates before any loss
   of the precision required for endpoint operations.

| Selection | First check, boxes | Replay, boxes |
|---|---:|---:|
| Ordinary from 512 | 12,041 | 9,479 |
| Ordinary from 640 | 5,841 | 4,877 |
| Surplus from 384 | 14,261 | 17,915 |

Thus all proposed upper scores are impossible. Each exceeds two
in original units, so using \(V_*\) has no effect. In surplus an
integer strictly above \(3m/4+1/2\) is at least \(3(m+1)/4\).
This proves the claimed three eighths against \(U\le2m+2\), and
also (1) for surplus inputs. The previous surplus selection at
\(M\ge\lceil1.227m\rceil+7\) is retained below \(m=384\).

For the all-word estimates use (1) and \(U\le2m+2\) at the
indicated sizes. Below them apply S94, since
\(1.081+0.00088\cdot1024<2.75\) and
\(1.081+0.00078\cdot1280<2.25\). For each ratio \(r\) in the
table compare the largest applicable \(\lceil Tm-c\rceil\)
to \(2r(m+1)\) until \(m\ge(c+2r)/(T-2r)\) for an applicable
row with \(T>2r\). From there no rounding is needed. The first
program includes these finite integer comparisons. \(\square\)

## 5. Implementation and adversarial checks

[paired_slots.py](paired_slots.py) uses the grouping routine of
[three_sponsors.py](three_sponsors.py) with group size three.
The default remains four for S96. It tries all shifts and both
tie priorities, joins equal-size partners, splits the lists,
trims their ends and calls the S89 overlap and cap routine.
[matched_edges.py](matched_edges.py) takes the best certified
candidate and reconstructs a physical walk. The scheduler in
[swing.py](swing.py) keeps up to two pending sites per arm and
uses actual gaps. The shorter pending list after adding a match
has length at most four even with four Y sites, since X supplies
at most two. The scheduler therefore includes every move used
in the drawing induction. No physical move has changed. There
are linearly many shifts with at most a sort and linear scans per
shift and a bounded number of pending records per feed. This
preserves polynomial time.

The checks below test the correspondence between the proof and
implementation. They supplement the finite inductions and
continuous box exclusions.

* [audit_paired_slots.py](audit_paired_slots.py) reconstructs the
  token order, sponsor ranks, cyclic entries, nested lists and end
  losses. It includes symbolic rows of lengths 5–12 with positive X
  excess and a positive multiple of three active doubles, every
  binary mask of lengths 3–12 in both naming orders when applicable,
  and longer seeded examples. The whole run checked 229,177 rows,
  301,229 splits and 123,340 lists. It encountered 8,112 joins of
  two doubles, 5,489 joins of two singles and 9,050 switches into
  an ordinary singleton Y at distance three. The physical recount
  inspected 4,776 walks and 134,869 contacts. On the seeded
  comparison with S96 there were 114 strict improvements of the
  directed score. These compare directed candidates only.
* [audit_paired_credits.py](audit_paired_credits.py) builds the
  two products from actual indices, debits **all** opening bonuses,
  checks the incidence bounds, and tests the residual and cross
  products after removing isolated edges. It uses every binary mask
  of lengths 3–14 with both naming orders and 450 seeded longer
  masks. It checked 128,460 readings with 1,938 isolated pairs
  removed in 1,936 comparisons. It separately recounts the final
  candidate's walks just below, at and above the new threshold for
  \(m=383,384,385\), including both orders of unit counts at the
  threshold. At \(m=384,M=477\) the two scores were 392 and 415.
  The balanced checks at \(m=512,640,768,1024\) across the two
  scripts returned 471, 590, 717 and 949.
* The exact comparison for all 65,520 words of lengths 4–15 passed.
  The lowest observed ratio with positive optimum was one half.
  This finite observation gives no guarantee at other sizes.

Run in SquareFold with assertions enabled. See [the handoff](STATUS.md#reproduction)
for generation of the small exact tables.

```sh
python3 check_paired_slots.py
python3 replay_paired_slots.py
python3 check_paired_counts.py
python3 replay_paired_counts.py
python3 audit_paired_slots.py
python3 audit_paired_credits.py
python3 check_small.py 15
```

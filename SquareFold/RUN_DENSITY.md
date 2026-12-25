# A three-eighths theorem from the number of parity runs

Consider a finite linear HP word on the ordinary square grid with
both ends free. Folds are injective unit-step walks. Only adjacent
H pairs at nonconsecutive indices score. Write \(a\ge m\) for the
numbers of H sites on the two index parities X and Y. The case
\(m=0\) is trivial. Set
\[
                    \rho=(\sqrt5-1)/4=0.30901699\ldots .
\]

Read the H sites in circular order, retaining their original index
parities. A run is a maximal sequence of sites of one parity in
this list. Write \(r\) for the number of runs **of each parity**.
Call a run eligible if it contains an H with no immediate H neighbor
on the original linear backbone. Write \(s\) for the smaller of
the two counts of eligible runs.

**Theorem.** The polynomial-time [solver](solve.py) achieves at
least \(3\,\mathrm{OPT}/8\) under either condition.

* On **arbitrary words**, it suffices that \(s\ge\rho m+3\).
* With **no consecutive H's**, it suffices that \(r\ge\rho m+13/8\).

Both conclusions allow unbounded run lengths and arbitrary spacings
within and between runs. In the second case all runs are eligible.
For balanced words the second threshold is a fraction \(\rho\) of
the H list in parity changes, plus the stated rounding allowance.
The proof below is direct. The final section gives additional
computer-assisted tests for arbitrary words. The unrestricted
three-eighths guarantee remains open.

## The drawing for one cut

Form the even circle of [S44](MARKED.md) by adding two P's for
even length and three for odd length. Thus no new backbone HH
edge or H-to-H gap of length two crosses the seam. Let \(h=a+m\).
After any cut of the circular H list take the next \(m\) sites.
Use their X sites in forward order against all Y sites of the
complement in reverse order. The counts agree, say \(q\).
For \(q>0\) make these \(q\) pairs horizontal rungs as in
[the strip construction](STRIP.md). The first and last rungs
close below and above by U's, allowing length one. Deduct one
per covalent rung, of which there are \(c\). Every arm advance
is even and uses consecutive H sites of the given parity.

Call an advance of length two short, any other long. A long
advance has a **hook** if an intervening H lies at odd distances
at least three from each end. Assign the following number \(P\)
to each of the \(q-1\) transitions.

| Advances | \(P\) |
|---|---:|
| One short, one long | −1 |
| Both short, or both long without hooks | 0 |
| Both long, exactly one with a hook | 1 |
| Both long, both with hooks | 5 |

We can earn a score \(V\) with
\[
                 2V\ \ge\ 3q-1-2c+\sum P .                         \tag{1}
\]

### Local paths

Translate the current rung to \((0,0),(1,0)\), with all rows
above empty. A clear state promises the two outer rays on this
row free. A spent state promises neither. The lower U gives
a clear start. Use the following moves, always counting the new
rung separately.

* On a mixed transition use the [ordinary height-two link](STRIP.md#geometric-transitions).
  It preserves the clear state if present and needs no promise.
* On a zero-price transition, from clear use a slide for one bonus
  and go to spent. From spent use a link and go to clear. This is
  a straight two-row climb on two short sides and a height-four
  rise on two long sides. The slide's diagonal touches a new H to
  the old H on the other arm. Both arcs separating those indices
  have at least one even advance and a further step.
* When both advances are long and at least one has a hook, use
  height four. Each hooked arm earns one bonus. If both have
  hooks they give a further bonus by meeting across the two
  columns. The state is preserved.

For the last rule a left hook at distance \(z\) on an advance
of length \(d\), starting clear, uses \(p=(z-1)/2\ge1\),
\(t=(d-z-3)/2\ge0\). Draw through
\[
 (0,0),(-p,0),(-p,1),(0,1),(0,2),
 (-t,2),(-t,3),(0,3),(0,4).
\]
Join corners by unit steps and omit zero segments. At \((0,1)\)
the chosen H touches the starting H. The outgoing ray is free.
From spent, reverse this path with parameter \(d-z\) in place
of \(z\) and reflect vertically about height two. It needs no
incoming ray. The H at \((0,3)\) touches the ending H. For the
right arm reflect horizontally about \(x=1/2\). Use the same
choice of near or far on both arms, and the ordinary height-four
rise if a side has no hook. This gives the promised additional
contact when both have hooks. The code also allows different
choices when the two ray promises differ, counting no cross
bonus in that case.

Each detour is simple, has the required length and stays on its
own side of \(x=1/2\). Its same-arm contact spans at least three
steps. Both arcs between the two hooks include the intervening
portions to the old or new rung. Thus even at unit caps the
hook contacts score. Only promised rays and empty higher rows
are used. The same checks for links and slides are in the strip
proof. Deleting the added P's yields the full linear walk.

### Counting

Mixed transitions earn zero bonus, single hooks one, double
hooks three. These give exactly \((1+P)/2\) each. Over the
zero-price transitions we earn one bonus on every other one,
starting with the first, since all other transitions preserve
the state. Thus we earn at least \(\sum(1+P)/2\) beyond the
\(q-c\) scoring rungs. This proves (1).

[marked.plan](marked.py) with hooks enabled searches all such
lists and their prefixes, retaining all four ray masks and
maximizing directly. It uses [hook_credit.py](hook_credit.py)
and is enabled in [solve.best](solve.py). The first hook in each
parity gap suffices. Their locations can be computed in linear
time by scanning disjoint gap interiors in each reading. There
are at most \(4am\) states, sorted by interval length, with
constant work per transition. The paths use actual residue
indices. The earlier exact return on its special family suffices
independently.

## Sum over the cuts

Write \(x,y\) for the counts of long gaps on the forward X and
reverse Y lists, and \(p,q'\) for their counts of gaps with hooks.
An X gap contains a hook exactly if it crosses a Y run containing
a site with no immediate H neighbor. Indeed inside this gap
every H is Y. It can have an immediate H neighbor only among
the two X endpoints. The analogous assertion holds for the
other parity. Thus \(\min(p,q')=s\).

Every ordered X–Y pair is a rung exactly once by the
[S44 cut bijection](MARKED.md#every-ordered-pair-appears-once).
For clarity, number the H sites from zero, continuing periodically.
For an X at H rank \(i\) let \(A(i)\) count earlier X's. The
\(m\) starting ranks \(j=i-m+1,\ldots,i\) pair it to Y ranks
\(j-1-A(i)\bmod m\) in forward numbering. They are all different.

Apply (1) at all \(h\) cuts. There are \(am\) rungs and \(u\)
covalent rungs in total, where \(u\) is the number of HH edges
in the original word. Over all ordered pairs the outgoing prices
sum to
\[
                    3p q'+p y+q'x-mx-ay+2xy .                    \tag{2}
\]
Indeed the mixed count is \(mx+ay-2xy\), and a double hook
gets three extra units beyond the two individual credits.

### Terminal corrections for arbitrary words

Only the prices of last rungs of nonempty cuts are omitted.
Place a boundary between the two arcs of a cut. The last pair
is the preceding X and following Y nearest that boundary.
A price of five needs an X gap and a Y gap both with hooks.
In particular the boundary must separate runs. Inside an X
run the X advance cannot contain a Y, and inside a Y run the
Y advance cannot contain an X. A given hooked X gap can thus
occur at most twice for such terminal prices, at the two ends
of its intervening Y run. The same holds for a hooked Y gap.
At most \(2s\) of the omitted prices can be five. All others
are at most one, so the total omitted is at most \(h+8s\).

Each hooked X gap contains a distinct Y with neither neighbor H.
Hence \(u\le2(m-s)\). With \(V\) now the best score over cuts,
(1) and (2) give
\[
\begin{aligned}
 2hV &\ge 3am-2h-2u-8s + 3p q'+p y+q'x-mx-ay+2xy\\
     &\ge 3am-8m-2d-4s+3s^2+s(x+y)-mx-ay+2xy ,                  \tag{3}
\end{aligned}
\]
where \(d=a-m\). Charging the opening loss of one even on empty
cuts is safe.

### Exact correction without HH

Assume \(r\ge2\). Now \(s=p=q'=r\), and no cut is empty since
all Y sites would then be consecutive in the H list. All \(2r\)
boundaries between runs have terminal price five. This includes
a boundary Y to X, where the preceding X gap spans the Y run
and the reverse Y gap spans the X run. Within a run there is
one hooked advance facing an internal gap of that run. Its
terminal price is one for an internal long gap and minus one
for an internal short gap. There are \(x+y-2r\) and \(h-x-y\)
such boundaries respectively. Thus the omitted sum equals
\(8r+2(x+y)-h\), giving
\[
       2hV\ge 3am+3r^2-8r+(r-2)(x+y)-mx-ay+2xy .                 \tag{4}
\]

## The four corners

Let \(G=\lceil3(2m+1+[d>0])/8\rceil\). This suffices including
the two free ends because each H has contact capacity two, plus
one at an endpoint. Each contact uses one of each parity, so
\(\mathrm{OPT}\le2m+2\), and at equal counts at most \(2m+1\).
We will prove a **strict** lower bound above \(2h(G-1)\) for
\(2hV\), using the integer score to obtain \(V\ge G\).

For either (3) or (4), take the last right side, using \(s=r\)
for (4). The expressions are affine separately in \(x,y\), hence
minimized at corners of \([s,a]\times[s,m]\). First compare with
\(3mh/2\), then account for the remaining endpoint and rounding
allowance. At \(d=0\) the differences from \(3mh/2\) are as follows.

| Corner | Arbitrary words | Without HH |
|---|---|---|
| \((s,s)\) | \(7s^2-2ms-4s-8m\) | \(s(7s-12-2m)\) |
| \((m,s),(s,m)\) | \(4s^2+2ms-m^2-4s-8m\) | \(4s^2+2ms-m^2-10s-2m\) |
| \((m,m)\) | \(3s^2+2ms-4s-8m\) | \(3s^2-8s+2m(s-2)\) |

These differences increase with \(s\) at and above the respective
thresholds for the ranges \(m\ge6\) and \(m\ge17\) used below.
For example the first derivatives in the top row are
\(14s-2m-4\) and \(14s-2m-12\), both positive there.

At fixed \(m,s\), increasing \(d\) from zero increases each
difference by at least \(m/2-2\) per unit. In fact \(3am-3mh/2\)
contributes \(3m/2\), the slope of \(s(x+y)-mx-ay+2xy\) is
\(-y\) for \(x=s\) and \(s-m+y\) for \(x=a\), and the other
terms cost at most two. These slopes are nondecreasing in \(s\)
except for the \(x=s,y=s\) corner, where the slope decreases
by one per additional unit of \(s\). For the comparison at
\(d=1\) the top row derivatives above still exceed one.

By the four residues of \(m\), the additional amount
\(2h(G-1)-3mh/2\) is at most \(m\) at \(d=0\), and at most
\(2m+d\) for \(d>0\). Consequently at \(m\ge6\) a difference
strictly above \(3m/2+3\) at \(d=0\) suffices for every imbalance.
For a direct comparison to the exact target, it suffices to
check \(d=0,1\) since the remaining difference is nondecreasing
for \(d\ge1\).

### Large counts

Take \(m\ge60\). In the arbitrary case use \(s\ge\rho m+3\).
The top entry is at least
\(0.050367m^2-2.258m+51\) using \(\rho>0.309\). The middle
is at least \((20\rho-2)m+24\) using \(4\rho^2+2\rho=1\).
The bottom exceeds or equals the middle since \(s\le m\).
These bounds strictly exceed \(3m/2+3\) at 60 and increase
faster thereafter. Decimal constants here are exact rationals.

Without HH, substitute \(s\ge\rho m+13/8\) in the right column.
For the top entry a lower bound is
\((0.309m+13/8)(0.163m-5/8)\). The middle is at least
\((3\rho+5/4)m-91/16\). For the bottom entry use \(s\ge7\),
giving at least \(91+10m\). Again all three exceed \(3m/2+3\)
at 60 and increase faster thereafter.

### Small counts

Here is the full arithmetic check for the remaining corners.
For each integer \(m\) in the indicated range set \(k=24\)
for arbitrary words or \(k=13\) without HH. Set
\[
      s=1+\left\lfloor(\lfloor\sqrt{20m^2}\rfloor+k-2m)/8\right\rfloor.
\]
This is the least allowed integer since \(\sqrt{20}\) is irrational.
For \(d=0,1\) evaluate the right side of (3) or (4) at the four
corners with \(a=m+d\). Subtract \(2h(G-1)\). The minima of
these integers, with a minimizing \(m\) in parentheses, are

| Case | Range | Equal counts | One surplus |
|---|---|---:|---:|
| Arbitrary words | 6–59 | 3 (29) | 8 (42) |
| Without HH | 17–59 | 4 (17) | 22 (17) |

The table can be reproduced with the function
[thresholds](audit_hook_credit.py). This is a calculation on
integer counts alone.

For the no-HH assertion with \(m\le16\), use
[the run reflection](NINE.md#payment-on-reflected-runs).
One rung from each pair of runs and a square between successive
pairs of blocks give \(r+2\lfloor r/2\rfloor\) contacts. If
\(r<m\), each parity has a run of length at least two. Choose
a reflection matching those two runs and use one more rung,
giving at least \(2r\). Every opposite pair of runs occurs
in some reflection. All these schedules are available to
[chain.py](chain.py). Since \(2r\ge2\rho m+13/4\) and
\(2\rho m+13/4>3(m+1)/4\) on this range, this suffices.
If \(r=m\), already \(2m-1\) suffices for \(m\ge2\).
The no-HH hypothesis on \(r\) cannot hold at \(m=1\).

For the arbitrary assertion with \(m\le5\), the threshold is
possible only at \(m=5\), where it requires all five Y sites
to be in distinct eligible runs. Thus none is immediately
adjacent to an H. Every HH would use a Y, so this reduces to
the no-HH case. This completes the two proofs.

## Stronger tests using all the marks

For every word we also use the [S73](BLOCK_ENDS.md) labels and
both of its counter capacities. Allow capacity zero as well,
using the rule of capacity two with every long gap overflowing.
On a hooked gap, one may substitute label R for the existing
long-gap label. For updating counters R is long. Against
\(0,1,2,3,\mathrm S,\mathrm T,\mathrm R\) respectively its
gross credits are
\[
 (1,1,1,2,0,0,5)\quad\text{at capacity one},\qquad
 (1,1,1,1,0,0,5)\quad\text{at capacities zero and two}.
\]
Deduct the S73 overflow charge, using exclusive or at zero and
two. All choices on each transition have the same effect on
the counters. Maximize the credit pointwise. When two hooks
are available the maximum is attained using both. Ignoring a
mark is valid for an ordinary move because its path still places
the actual residue, and any extra contact may be ignored.

Use exactly the [two-drawing induction](BLOCK_ENDS.md#finite-proof)
with seven labels and the near and far paths above. The two
independent implementations both verify all successors.

| Capacity | Unordered states | Transitions | Ordered states | Transitions |
|---|---:|---:|---:|---:|
| 0 | 52 | 2,548 | 1,885 | 92,365 |
| 1 | 68 | 3,332 | 1,165 | 57,085 |
| 2 | 255 | 12,495 | 4,689 | 229,761 |

The ordered replay uses a subset of the detours, namely the
near choice whenever possible and otherwise far, plus the joint
far move with two hooks. A weaker reward of two on joint far
is also permissible. S73 equation (3) applies with the new
credit tables, as computed in [boundary_marks.py](boundary_marks.py)
with hooks enabled. The direct argument for (3) and (4) above
does not require these finite computations.

## Audit

[audit_hook_credit.py](audit_hook_credit.py) checked 15,552 local
paths, 192,675 cut bounds and 8,139 optimizer walks, including
1,516 hook moves. The optimizer improved its certified score in
253 cases. Arithmetic checks covered 1,599,488 corners without HH
and 1,599,840 general corners. The full solver passed all 65,520
exact comparisons on words of lengths four through fifteen.
The minimum ratio among positive optima was 1/2. External review
and formal verification are pending.

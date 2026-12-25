# Tipped singles with a genuine first primary

[TipBranch](CubicHP/TipBranch.lean) proves the tipped family including
the polynomial-time evaluator. Given a starting H at time zero, let
\(u_0<\dots<u_n\) be \(r=n+1\) even primary times, followed by
\(v_0<\dots<v_{n+2}\) at odd secondary times. All are H and strictly
before the next marker at even time D. The goal is \(2r\) contacts
in the ascending single region. Other intervening residues are free.

The Lean proof uses the extra corner of [FOUR](../FOUR.md) and a
simplification for a late first primary. The same rule works for
one primary. The construction can therefore differ from the original
Python tipped drawing. All cases below have a direct evaluator, with
no additional path search.

## Last secondary at D minus one

Use the [raised pair](CLIMB.md) with all r outgoing primaries and
\(v_1,\ldots,v_{n+1}\) on the return. The skipped \(v_0\) makes the
tip noncovalent. The exit from \(v_{n+1}\) has at least three steps
and odd length. The \(2r-1\) arm contacts plus the ground corner
contact with the starting H give \(2r\).

[TipShort](CubicHP/TipShort.lean) also verifies the original variant
when \(r\ge2\) and \(D-v_{n+2}=3\). Here the same arm leaves at
least five steps. The final secondary at \(D-3\) lies directly below
the second outgoing H and earns the extra contact. This variant
still works if an artificial first anchor is paid by a bend H.

## Spare level when the first primary is late

Assume \(D-v_{n+2}\ge3\) and \(u_0\ge4\). Prepend a virtual primary
at time two and use \(v_1,\ldots,v_{n+2}\) on the return. These two
arms each have \(r+1\) anchors. Skipping \(v_0\) gives at least
three steps at the tip. All \(2r+1\) paired and cross links are
nonconsecutive. Discard the very first paired link. It is the only
one that uses the virtual primary. The remaining \(2r\) links
use only real H's. In particular no assumption on the letter at
time two is required. This argument needs the original first
primary to be real.

The result follows from the injective link numbering in CLIMB by
using numbers 1 through \(2r\). It works even for one genuine
primary and a final gap of three. For this family it avoids the
depth-three drawing and the exceptional one-primary template of
[TIP_RUNS](../TIP_RUNS.md).

## Extra bend for the earliest first primary

It remains to take \(u_0=2\) and \(D-v_{n+2}\ge3\). Reserve
\(e=v_1\), so \(e-u_n\ge3\). In this section use
\(b_i=v_{n+2-i}\) for the ordinary return anchors. Thus \(b_n\)
is at least two steps later than e. At depth one the extra H
at time e must be on the outgoing corner
\(W_{n+1}=(-n-1,n+1,-1)\). It touches the outgoing anchor
\(U_n=(-n,n+1,-1)\) nonconsecutively.

To place the corner choose the two outermost levels
\[
    L=n+\lfloor(b_n-e+2)/4\rfloor,\qquad
    R=n+\lfloor(b_n-e+1)/4\rfloor .
\]
Since \(b_n-e\) is positive and even, \(L>n\), \(R\ge n\) and
\(L=R\) or \(L=R+1\). Use the ordinary reversed arm, extended
by \(R-n\) virtual levels, with duration
\(B=b_0-b_n+2(R-n)\). The final outgoing time is
\(A=e-1+2(L-n)\). Direct arithmetic gives \(A+1+B=b_0\).

[ExtraBend](CubicHP/ExtraBend.lean) implements the outgoing part
using the already checked reversed climb. Translate it by
\((0,-2,0)\). Its anchor ray k becomes the outgoing corner ray k.
Its corner ray \(k+1\) becomes the outgoing anchor ray k.
Use the following increasing even times in the translated climb.
\[
   a_k=\begin{cases}
      u_k-2 & k\le n,\\
      e-1+2(k-n-1) & n<k\le L.
   \end{cases}
\]
The clock starts at zero because \(u_0=2\). Take one step from
the origin to the translated start, then use the climb with
one step of time offset. Each real outgoing anchor occurs on the
step after its corner, at \(a_k+2=u_k\). The extra corner occurs
at \(1+a_{n+1}=e\). The last corner occurs at \(A-1\). Take one
step to the unused anchor \(U_L\) at A, then one step to the
terminal return anchor at level R.

[WristRun](CubicHP/WristRun.lean) checks that every site of the
translated part has strictly positive depth and that its outgoing
anchor projections all have level strictly below L. This proves
clearance of the first and last added sites. [BonusRun](CubicHP/BonusRun.lean)
joins the two arms and proves simplicity, steps, spatial bounds
and exact timestamps. The shared ground return finishes the interval.

[BonusPay](CubicHP/BonusPay.lean) first forbids time e in the H
predicate. The \(2r-1\) ordinary contacts are still valid because
all earlier times precede e, all return times follow e and the
tip is noncovalent. Reinstate e and insert \((u_n,e)\). Its later
endpoint was excluded from the old witness set. This proves \(2r\)
distinct contacts.

## Evaluation and independent replay

The three choices depend only on the first primary and the last
secondary. All modified sample sequences require an arithmetic
index map, one original sample query or a linear expression.
[TipBranch](CubicHP/TipBranch.lean) compiles the two new climb
lengths, the translated arm and the original exit in the checked
machine model. The proof of the assembled reduction now depends
on both the geometric and the timing theorems.

Run `python3 -B check_tip.py` after building. The check reads
the actual Lean sites from [CheckTip](CheckTip.lean), independently
constructs each expected path using the original MIXED primitives,
and checks every named contact, adjacency, simplicity, region and
score. All 852 paths matched this construction over 97,140 sites.
The test checked 24,456 named contacts. The older Python tipped
routine chose different paths in 522 cases. Its score and legality
passed the same tests.

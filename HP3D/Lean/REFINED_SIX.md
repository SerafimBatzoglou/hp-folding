# A six-class proof of the refined strip inequality

This gives a second derivation of offer 35. The statement needed by
the comparison is the limiting version of [REFINED](../REFINED.md).
The original lookahead calculation checks 1,336,104,000 cut entries
and a separate periodicity test. The calculation below has 14,812
stopping words of length at most 92. It does not use the lookahead
prices.

## Charge

Write \(m\) for the number of flags of a binary word \(f\), \(g\)
for the number of ones, and \(r\) for the number of occurrences of
01. Thus \(r\) differs from the number of positive groups by at most
one. Define
\[
                  B(f)=360m-408g-1256r.
\]
A cut loses at most one occurrence of 01. Consequently
\(B(uv)\le B(u)+B(v)\) even if either charge is negative. In the
units of the six-class calculation,
\[
  1280m+480g+B(f)=8(205m+9g-157r).
\]
It suffices to realize a strip of geometric payment \(P\) on a
substring of \(f\) with
\(480P-1760m\ge B(f)-O(1)\). Indeed the translation to contacts
subtracts \(m-g\) up to bounded endpoint costs, giving the desired
denominator 60.

## One stop

Use the first 113 shapes and the 62 additional shapes in the extended
menu of [STEEP](../STEEP.md). A row of length \(k\) consumes \(k-1\)
interior flags and one unrestricted exit flag. No widening on a right
join is used. A row of standalone meter \(p\) followed by a fixed
neighbor earns \(p\) plus their actual extra-site crossing count.
At the end of a piece omit the crossing and require the prescribed
entrance coordinate of the next piece. Thus the computed payment
holds for every allowed continuation. The largest row payment in
the certificate is 107.

Keep two phases and offsets \(0,1,2\) in a three-flag overlap. At
a stop \(v\), input class \(a\) starts at offset \(a\bmod3\) in
phase \(\lfloor a/3\rfloor\). The three overlap flags are arbitrary,
and the next \(|v|\) flags are fixed by the stop. A path transferring
to class \(b\) ends at \(|v|+(b\bmod3)\) and has next phase
\(\lfloor b/3\rfloor\). Its entrance and final interface are at
coordinate 0 for phase zero and 2 for phase one. The empty path is
permitted when these requirements already hold. The unknown flags
at the beginning are checked in all their possible assignments.
All later interior flags are checked exactly. In particular, no
closure of the ARCHES menu under arbitrary submasks is needed.

The certificate specifies a permutation of the six classes and one
path for each input class. The aggregate gain of these paths must be
at least \(6B(v)\), where a row of payment \(p\) contributes
\(480p-1760k\). Summing the six lengths cancels the changes of offset.
Finding a permutation uses a subset computation on six elements.
Checking it needs only injectivity and the displayed inequality.

## Induction

Place the frontier immediately after the overlap. A six-class account
holds one path for each class. Its gain is 480 times the payment
less 1760 times the input length from that class's start, including
any unused tail. For any overlap and suffix \(f\), the mean of the
six gains can be made at least \(B(f)-210000\).

For fewer than 96 suffix flags take six empty paths. The sum of the
worst loss \(1760(95+3)\) and the maximum charge \(360\cdot95\)
is below 210000. Otherwise choose a certified stopping prefix \(v\).
Write \(f=vt\) and take the last three flags of the old overlap
concatenated with \(v\) as the new overlap. Apply induction to \(t\)
and prepend the prescribed paths. Their outputs use each of the six
continuations once, so the new mean is at least
\(B(v)+B(t)-210000\), as required.

For a whole word, losing the charge on the initial three flags costs
at most 1080. A uniform allowance of 212000 also covers shorter
words. One account reaches the mean. At most two flags precede
its start. The paired-row conversion loses only a bounded payment
at either end, which proves the stated limiting estimate.

## Reproduction and independent check

From HP3D run the following commands in order.

```sh
PYTHONPATH=. python3 Lean/tools/strip_refined.py
PYTHONPATH=. python3 Lean/tools/check_strip_refined.py
```

The search emits 5,392 distinct instructions and 599,202 row uses.
The independent check reads the emitted instructions and paths,
reconstructs the row shape, port coordinates and masks, computes
contacts in cubic coordinates, and checks the permutation, class
lengths and charge at every stop. There are 71 exact equalities.
It checks prefix freeness and counts the depth-96 extensions of
all the stops, obtaining exactly \(2^{96}\). Neither the optimizer
nor this separate replay is a premise of the Lean proof.

## Lean proof

The [induction](HP3D/RefinedCost.lean), [route checker](HP3D/RefinedRoute.lean)
and [tree checker](HP3D/RefinedTree.lean) apply to every proposed
certificate. The 15 RefinedData modules verify the instruction dictionary
in contiguous blocks. The 78 RefinedStops modules check the prefix
subtrees, with their input prefixes written explicitly.
[RefinedProof](HP3D/RefinedProof.lean) joins these subtrees and discharges
the dictionary hypothesis. The result is `Refined.paid`.
[RefinedGoal](HP3D/RefinedGoal.lean) proves all three limiting scores
35–37 and removes them from the remaining hypotheses.

In the Lean directory, `lake build HP3D.RefinedGoal` checks this portion.
Rerunning the command after an interruption reuses completed modules.

# Three quarters on the FCC lattice

**Verified in Lean 4.36.0 on 2026-12-20.** There is a single
deterministic polynomial-time algorithm that folds every finite linear
HP word into the face-centered cubic lattice and achieves at least
three quarters of the maximum number of nonconsecutive H–H contacts.

**Independently checked by Nanoda 0.4.33 on 2026-12-23.**
The [full replay](NANODA.md) checked the four statements below and
their exported dependencies from d47acfb6. Its [receipt](NANODA_ACCEPTED.json)
and [coverage record](NANODA_PROGRESS.json) account for all 555,567
declarations and all 113,974 strip links with only `propext`,
`Classical.choice` and `Quot.sound`. The dispatcher used Nanoda's
original checking rules and temporarily adjusted unfolding priorities
for twelve declarations.

## What to check

The [public theorem file](HP3D/ThreeQuarters.lean) gives four ways to
read the result.

| Lean name in HP3D | Conclusion |
|---|---|
| three_quarters | The [original formal target](HP3D/Target.lean), with no hypotheses |
| three_quarters_against_all | A timed solver with \(3S(y)\le 4S(x)\) for every competing fold \(y\) and output \(x\) |
| three_quarters_optimum | The same comparison with the [attained maximum](FccHP/Optimum.lean) |
| three_quarters_machine | The [coordinate and tape statement](HP3D/Paper.lean) with a finite state type |

The last statement quantifies the state set, initial state, machine
and polynomial **before** the input. For a word of length \(n\), the
machine reads one bit per residue and outputs \(4\max(n-1,0)\) bits.
Each group of four specifies a step. Starting at zero for nonempty
words, these determine distinct even-sum integer triples. Consecutive
sites have squared distance two. The [geometry proof](STATEMENT.md)
identifies exactly twelve neighbors. A contact is a pair \(i+1<j\)
of H indices at squared distance two. Competitors may start anywhere.
The integer inequality covers empty words and zero optima directly.

## How the proof reaches every length

1. Remove the terminal P tails and write one gap per H, ending
   in a zero. For \(h>0\) H's, let \(g,r,l\) be the number of
   positive gaps, runs of positive gaps and gaps of length at least
   two. The [HALO bound](HP3D/Halo.lean) and [incidence identity](HP3D/Charged.lean)
   give \(5876 S(y)\le P\) for each competitor, where
   \(P=29380h+5876-2926g-4338r-4464l\).
2. A bridge uses a slab of heights strictly above its starting
   height and ends at the maximum. Concatenating bridges preserves
   their contacts in disjoint slabs. Let \(V\) be the best score of
   a bridge with at most \((k+1)h\) straight runs. The [gain](HP3D/Blocks.lean)
   \(G=23504V-3P\) increases by at least 4614 above the sum of
   the two gains at a join. Indeed, at most one pair of positive
   runs merges, so the two prices together exceed the combined
   price by at least \(5876-4338=1538\).
3. The [layout estimates](README.md#proof-map) and the
   [comparison on limiting profiles](HP3D/CompactScanThroughG.lean)
   force a positive surplus on sufficiently uniform blocks. The
   eight strip certificates below supply the last estimates in this
   comparison. The [subdivision argument](FIXED_BLOCKS.md) uses the
   squared deviations of mark frequencies to show that a deficient
   block cannot have arbitrarily many levels of nonuniform children.
   It produces fixed \(k,M\) with \(M>0\) and nonnegative gain
   on **every** block of \(M\) H's. The algorithm need not find
   the marks or compute any limiting profile.
4. For \(h\ge (20M+4)M\), [stack](HP3D/Stack.lean) maximizing
   bridges for the complete blocks and use a straight final piece.
   With \(t=\lfloor h/M\rfloor\) and \(s=h-tM\), the gain is at
   least \(4614t-88140s-17628\), nonnegative since \(t\ge20M+4\)
   and \(s<M\). [Adding the tails](HP3D/Large.lean) preserves the
   score. Thus \(4\cdot5876 S(x)\ge 3P\ge 3\cdot5876 S(y)\).
5. Below the fixed H threshold the [routing lemma](HP3D/Turns.lean)
   supplies a fixed run budget containing an optimal free-end fold,
   even for arbitrarily long P gaps. This branch searches exactly.
   The empty word is included.
6. For fixed budget \(B\), the [search](HP3D/Enumerate.lean) tries
   at most \((12(n+1))^B\) direction and length lists, using zero
   lengths for padding. The [time proof](HP3D/SearchTime.lean)
   includes feasibility, scoring, selection, assembly and the actual
   output on a single tape. [Reduction](HP3D/Reduction.lean) combines
   both branches. [Finite control](HP3D/FiniteControl.lean) restricts
   the machine to a finite state type without changing the time or
   halt tape.

## Certificate coverage and trust

Each strip plan has a finite start table and a sequence of proved
implications called links. A link takes previously justified
summaries to new ones. The interval proof joins these implications
without gaps. The restart proof matches every one of the 256 starts
to a justified continuation. This permits all finite flag words.
The proof of the computation rules and the individual links is in
Lean. The numerical tables are inputs to checked propositions.

| Plan | Links | Assembly |
|---|---:|---|
| BURST | 1,082 | [Offer 3](HP3D/StripBurstPaid.lean) |
| STEEP | 60,520 | [79 parts](HP3D/StripFlex1Paid.lean) |
| PLAIN | 15,335 | [Base estimate](HP3D/StripFlex2Paid.lean) |
| 5 | 10,890 | [Offer 5](HP3D/StripFlex5Paid.lean) |
| 6 | 8,496 | [Offer 6](HP3D/StripFlex6Paid.lean) |
| 7 | 637 | [Offer 7](HP3D/StripFlex7Paid.lean) |
| 19 | 1,107 | [Offer 19](HP3D/StripFlex19Paid.lean) |
| 20 | 15,907 | [Offer 20](HP3D/StripFlex20Paid.lean) |
| **All eight** | **113,974** | [Last application](HP3D/StripFlexAfter1.lean) |

The [audit](Audit.lean) checks the axioms of each local declaration.
It also follows kernel dependencies from the machine theorem alone,
requiring all 113,974 named links, the eight start, coverage and
restart proofs, their assemblies, the upper and lower estimates,
the routing lemma and the time proof. It then extends the traversal
to all local declarations. Only the three standard Lean axioms
propext, Classical.choice and Quot.sound occur. An admitted proof
or an axiom trusting external evaluation would fail the audit.

A text search for `admit` finds a [proved vacancy lemma](HP3D/EndVacancy.lean)
of that name and its [application](HP3D/EndSites.lean). Both are
included in the axiom audit. Neither uses the tactic.

| Final check | Result |
|---|---:|
| Local modules audited | 24,053 |
| Local declarations audited | 541,661 |
| Declarations reached from the machine theorem | 554,748 |
| Declarations reached from all local declarations | 571,993 |

Follow the [reproduction commands](README.md#reproduction).
The final build reused the modules checked during staged Lean builds.
The final audit ran directly on the checkout. The optional
[index counter](tools/strip_counts.py) reports the sizes of the
certificates. No external checker or search output is trusted as
proof.

The constants in the fixed-block existence proof may be enormous.
The theorem gives no practical cutoff. The [Python solver](../three_quarters.py)
uses dyadic scales and has separate implementation tests. Its source
code is outside the scope of this verification.

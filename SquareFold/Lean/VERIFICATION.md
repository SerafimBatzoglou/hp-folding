# Final Lean verification record

**Passed on 22 December 2026 UTC.** The [full theorem](SquareFold/FinalTheorem.lean)
is unconditional. The [named algorithm](SquareFold/Algorithm.lean) has a
polynomial time proof and a correctness proof against the unrestricted
optimum. The ratio is 69/200 with upward rounding and no additive loss.

| Item | Checked revision |
|---|---|
| Proof, statement and independent Lean audit | `6b3fc7ccc3f43f75b4be439c1874cbf062a6b68c` |
| Additional axiom report script | `708b0bc0836b1a2113e1654895e0a8c73657469a` |
| Lean 4.36.0 release | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |

[Build and audit instructions](README.md#rebuild) include the relative
Lake dependency and the private dependency in the pinned manifest.
The committed Lean proofs can be checked without the search data streams
or the Python and C++ candidate generators.

## Independent kernel verification

On 23 December 2026 [Nanoda 0.4.33](NANODA.md) accepted the same Lean
theorem and its full transitive dependencies. The [audit](NANODA_RESULT.json)
confirmed coverage of all 191,513 exported declarations. The
[dependency trace](NANODA_CLOSURE.json) attributes 191,449 of them to the
main theorem including the theorem itself. The other 64 are required by
companion results. The axiom set agrees with the Lean report below.

## Check results

* The Lake build completed successfully with 11,939 jobs, including
  `SquareFold.ShortNinth`, `SquareFold.FinalTheorem` and `SquareFold`.
* All 20 [public tests](AuditPublic.lean) passed. The
  [independent statement](AuditTheorem.lean) checks the output of
  one supported deterministic machine against all paths using the
  four explicit unit vectors. It has no coverage assumptions.
* The [report checker](audit_reports.py) verified every name and
  transitive axiom list for 5,134 distinct declarations. Of these, 29
  used no axioms, 129 used only propositional extensionality, one used
  only quotient soundness, 519 used both, and 4,456 used those two
  and classical choice. No additional axiom was used.
* The [ledger](PROGRESS.md) records the checked endpoints of the last
  two finite tables. All 1,100 modules passed both Lean and independent
  scalar replay. The drawing samples provide additional tests.

Selected output from the independent Lean audit follows.

```text
SquareFold.beyond_one_third : Public.Theorem
'IndependentAudit.direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFold.beyond_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Fresh kernel replay

The replay started at 20:37:17 UTC on 21 December and finished at
15:25:49 UTC on 22 December. The command below ran in `SquareFold/Lean`
on Apple silicon. It used Lean's own kernel in a fresh environment to
recheck the root module and its imports. The two standalone audit files
were checked separately. No Lean sources or Lake pins changed during
the replay.

```sh
LEAN_NUM_THREADS=1 /usr/bin/time -l nice -n 10 lake env leanchecker --fresh -v SquareFold
```

Selected output and the recorded exit status follow. The resident size
is in bytes on this platform, about 19.9 GiB.

```text
replaying SquareFold with --fresh
    67711.47 real     61500.65 user      3813.21 sys
         21351268352  maximum resident set size
status 0
```

The formal result applies to the Boolean row optimizer with the
12-crossing comparison argument. It does not establish equivalence
of the archived Python program and the Lean function.

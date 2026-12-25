# An absolute 34.5 percent approximation on the square lattice

**S146 theorem.** For every finite linear HP word there is a
deterministic polynomial-time algorithm that constructs a self-avoiding
unit-step walk on the ordinary four-neighbor square lattice with
both ends free and score at least
\(\lceil 69\operatorname{OPT}/200\rceil\). Only adjacent H pairs
at nonconsecutive indices score.

**Proof.** Take the better of [the previous algorithm](solve.py)
and [the sublist construction](sublist.py), already among its
candidates outside an exact early return. By [S140](EXCEPT.md)
this suffices unless the optimum is 58. At that optimum, the
smaller H count by index parity is at least 28, since \(2m+2\)
bounds the score. Choose any 26 H's of each parity. Apply
[S101](PREFIX.md) with the partition of [S110](PREFIX_SHARDS.md)
and the two additional tests of [S138](RAY_PREFIX.md). All
64 classes passed. The absolute lower bound is
\(\lceil3(2\cdot26+2)/8\rceil=21\) contacts, independently of
the order and the spacings. Every site omitted from the selection
is drawn. Restoring H labels preserves every credited contact.
Since \(69\cdot58/200=20.01\), this finishes the proof.

The same calculation extends the three-eighths conclusion
through optimum 56 by S110 and \(8\cdot21=3\cdot56\).
The [direct proof](DIRECT.md) gives a shorter route to the
main theorem using a smaller set of plan searches.

## Verification of the last absolute bound

The 16-bit prefixes with leading zero are partitioned by their
last six bits. Each group underwent search and independent scalar
replay. The combined final audit repeated the scalar replay of
every residual leaf, checked the summaries and leaf files again,
and sampled 192 literal walks, all successful.

| Item | Count |
|---|---:|
| Prefix probes | 2,429,851,283 |
| Successful projections | 1,783,128,569 |
| Full orders reaching the spacing test | 27,990 |
| Unit-decision nodes | 953,360 |
| Refinement roots | 41,143 |
| Refinement nodes | 3,368,405 |
| Consecutive-slide leaves | 23,917 |
| Two-ray leaves | 520,851 |
| Path leaves | 1,160,006 |
| Unresolved | 0 |

The tree identity is \(2(23\,917+520\,851+1\,160\,006)-41\,143
=3\,368\,405\). See the [per-class totals and leaf hashes](proof/manifest26.txt)
and the [reproduction guide](proof/README.md).
This is a computer-assisted mathematical proof. It has not undergone
external peer review or formal proof-assistant verification.

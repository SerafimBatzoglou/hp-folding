# From an arbitrary circuit to a fixed contact gap

[Decision.gapAtCeiling](TriAPX/CircuitGap.lean) proves the value separation
for every circuit, and [Decision.witness](TriAPX/CircuitGap.lean) recovers
a satisfying circuit input from any fold above the cut. All constants are
fixed before the circuit is chosen. These statements concern the actual
triangular word. The [NP source and time proof](NP.md) connects them
to the chosen NP language model and proves the full many-one reduction.

## Removing the satisfiability premise

Use the [direct amplifier](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/AMPLIFICATION.md)
from the simple-cubic project pinned in lakefile.toml. This replaces
the assignment tester argument of Section 10. Its circuit construction
imposes a test for each gate and one for the output. A wire may be
queried more than once. There is always at least one test. The amplifier
works on arbitrary ternary Boolean relations. No cubic folding theorem
is used in the triangular geometry or its score analysis.

The companion's general recovery theorem assumes that the input has a
perfect assignment. Applying that theorem in a NO instance would be
circular. Instead [DirectAmplifier](TriAPX/DirectAmplifier.lean) uses
the concrete one-step proof Normalizer.contracts. Write $e_i$ for the
number of failed rows of the backwards-decoded assignment after $i$
rounds, $m_i$ for the total number there, and $R$ for the fixed threshold
$131072$ times the compression constant. Whenever $R e_{i+1}<m_{i+1}$,

$$
2e_i m_{i+1}\le e_{i+1}m_i.
$$

This implies $R e_i<m_i$, so all backwards steps are justified.
With $k=\lceil\log_2 m_0\rceil$ we get

$$
2^k e_0 m_k \le e_k m_0 < m_k m_0.
$$

Since $2^k\ge m_0$ and $m_k>0$, integrality forces $e_0=0$.
This also works for $m_0=1$. In the forward direction the amplifier
preserves perfect assignments.

## Sorted clauses without repeated variables

Use the [bounded occurrence construction](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/BOUNDED_MACHINES.md)
on the final problem. Its clauses may have repeated variables, including
those introduced by equality tests at a loop. For each signed clause
$(L_0,L_1,L_2)$ allocate three private proxies $x_j$ and three private
padding bits $z_j$. Emit seven clauses

$$
(x_0\vee x_1\vee x_2),\qquad
(L_j\vee\neg x_j\vee z_j),\quad
(L_j\vee\neg x_j\vee\neg z_j) \quad(0\le j<3).
$$

Put all original variables first, then the proxies in clause and position
order, then the padding bits. Every row has three strictly increasing
addresses. A variable of old degree at most $D$ occurs in at most $D$
packets and each fresh variable belongs to one, giving the safe bound
$7(D+1)$. See [SortedPacket](TriAPX/SortedPacket.lean) and
[PacketDegree](TriAPX/PacketDegree.lean).

Set $x_j$ to the truth of $L_j$ to extend a satisfying assignment.
Conversely, if all seven rows are true, a true proxy exists and its two
padding tests force the corresponding literal. Thus every old clause
false under projection costs a distinct failed row. This remains valid
for a tautology or several identical literals. [PacketTruth](TriAPX/PacketTruth.lean)
proves the count by mapping failed rows to their parent indices.

## Combining the constants

For $p$ ports in the bounded occurrence construction, [SourceRows](TriAPX/SourceRows.lean)
gives exactly $b m_k$ final clauses, where $b=7(40+40\cdot3\cdot p\cdot2)$.
The degree parameter is $d=7(1+6(2p)+1)$. If $u$ output clauses fail,
then $e_k\le 2u$. Choose $g=2Rb$. Then $gu<bm_k$ implies $Re_k<m_k$,
and the backwards decoder is exact. Thus every NO instance is far,
and every YES instance still has zero failures.

[TernaryGap](TriAPX/TernaryGap.lean) applies the [one-level theorem](GAP.md)
at this single pair $(d,g)$. For the circuit word let $U>0$ be its
ceiling. There is one fixed $K>1$ with optimum $U$ on YES instances and
$K\,\mathrm{OPT}\le(K-1)U$ on NO instances. A fold within $1+1/K$
passes the strict score cut exactly on YES instances. The converse
direction from a passing score to an actual witness needs no approximation
hypothesis.

## Reproducibility

The pin is 42f60441904eb694d8ff1333297d51cdd4f435d7 in the same Git repository,
subdirectory HPAPX/Lean. Lake fetches the package even when the triangular
branch has different local content there. For checkpoint 78 the local
build reused Lake artifacts for 599 matching companion modules after
source comparison. A fresh kernel replay of CubicHP.StackBoundedFamily
passed separately. Audit.lean also checks the axiom closure of each
imported CubicHP declaration and of all triangular declarations.

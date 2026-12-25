# Graded approximation transfer on one word

[Tripartite.graded_word](FccHP/GradedWord.lean) proves the specialization of Sections 3 and 4 of [REDUCTION](../REDUCTION.md) used for threshold recovery. It bypasses the intermediate asymptotic inequality (4) by keeping all integer constants. Let $r$ be a power of two at least 4096. A tripartite graph with $g\ge2^{2r}$ edges of each kind has vertex IDs with at most 36 endpoint occurrences each. Choose the word and decoder of [Tripartite.reduction_word](FINITE_PROOF.md). For every fold of ratio at most $1+2/2^r$ and every nonnegative integer $e$ put
$$
Y=r^{2500+20e},\qquad K=r^{50+e},\qquad W=r^{1+e}.
$$
If $Y\le2^r$ and a packing missing $j$ triangles with $Yj\le4g$ exists, then **the decoded packing misses at most $g/W$ triangles**. The same code and decoder work for all such exponents. The proof uses $R=r^{100+e}$ and $T=r^{600+5e}$ only when analyzing the fold.

## From letters to packets

Write $P\ge2^{2r}$ for the packet count and $A=gP$. The [size estimates](FccHP/GapSizes.lean) give $q\le r^5$, $M+1\le r^6$, $F\le r^{14}$, $(4F+1)^3\le r^{45}$, $12\,\mathrm{tipCost}(M)\le r^{15}$ and $h\le r^{12} A$ for the H count. Since $Y\lfloor\sqrt g\rfloor\le g$ and $Y\le P$, the finite realization allowance multiplied by $Y$ is at most $r^{13} A$. For a fold of ratio at most $1+a/b$ with $b>0$ and $2^r a\le2b$, the scaled deficit satisfies
$$
Yd\le r^{13}A+48h\le r^{14}A.
$$
[GapAllowance](FccHP/GapAllowance.lean) clears the positive denominator and uses the score comparison on the identical word.

For the first exception count in [Family.Loss](FccHP/MatchBound.lean) the dirty term is at most $d(rT)^3$. The other numerator is at most $r^5 hR^4$ with denominator $T+1$. After multiplying by $K$, each contributes at most $A$ by
$$
Kr^{17}T^3\le Y,\qquad Kr^{17}R^4\le T.
$$
The second exception count is at most $h r^{15}/(2\lfloor R/1000\rfloor+1)$. Since $R\le r(2\lfloor R/1000\rfloor+1)$ and $Kr^{28}\le R$, its scaled cost is at most $A$. The remaining $20g$ seeds cost at most $A$ on the same scale because $20K\le Y\le P$.

Hence the exceptional packet count $n$ satisfies $Kn\le4Ar^{45}$. Since $24Wr^{45}\le K$, this gives $6Wn\le A$. Also $1152\cdot36W\le Y\le 2^r$. For $m$ missing decoded triangles and multiplicity $D\le36$ the [final cancellation](FccHP/GapTransfer.lean) is
$$
mP2^r\le3(n2^r+192DA)\quad\Longrightarrow\quad Wm\le g.
$$
The two terms contribute at most half the allowed loss each. All divisions above are justified by the positive factors used in Lean.

## Finite threshold family

Take $E_0=0$, $E_{i+1}=2500+20E_i$ and $Q_i=r^{E_i}$. For $J$ levels, a fixed integer recovery constant $C$ and index $\ell$, [GradeIndex](FccHP/GradeIndex.lean) gives the explicit sufficient choice $r=2^t$ with $t=12+E_J+4C+\ell$. Indeed $t^2\le2^t$ and $E_{i+1}\le t$ give $Q_{i+1}\le2^r$ for $i<J$. Also $4C<r$, and increasing $\ell$ strictly increases $r$ for nondecreasing $J$. These constants are very large. The claim is for fixed precision.

For positive graph sizes $s_i$ the implementation uses
$$
Z=2^{2r}+\sum_{i<J}Q_i s_i,\qquad c_i=\left\lfloor Z/(Q_i s_i)\right\rfloor+1,\qquad m_i=c_i s_i .
$$
The sum and extra copy simplify the integer argument compared with the maximum and ceiling in the manuscript. Since $Q_i s_i\le Z$, one has $Z\le Q_i m_i\le2Z$ even at exact divisibility. The denominators at least double, so backward induction gives $Q_i\sum_{j\ge i}m_j\le4Z$. At the first level $Z\le g=\sum m_i\le4Z$. Also $Z\le2^{2r}+Q_J\sum_i s_i$. Thus the total edge count is linear in the sum of input sizes for fixed parameters.

[Tripartite.threshold_word](FccHP/ThresholdWord.lean) uses these integer counts. If there exists a packing missing at most the tail after $i$, then $Q_{i+1}j\le4g$. Apply the theorem with $e=E_i$. The decoded deficit in triangles satisfies $rQ_i m\le g\le4Q_i m_i$. Since $r>4C$ and $m_i>0$, **$Cm<m_i$**. This is the strict aggregate bound for a recovery procedure tolerating fewer than a $1/C$ fraction of missing triangles.

Run `python3 -B graded_check.py` to compare the original integral decoder estimates at three exponents and ten rounded schedules. These tests do not materialize the words. The [graph family proof](GRAPH_FAMILY.md) builds the repeated graph and restricts the packing. [Circuit recovery](VERIFIER_PROOF.md) now uses this result with [explicit packet arithmetic](TOWER_PROOF.md). See the [machine proof](TIME_PLAN.md) for the polynomial running times.

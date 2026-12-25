# Delay and the clause implication

This is the soundness direction of Section 7, in lattice units. Let $M$ and $m$ be the gate and test radii with $M\ge10^6m>0$. Use $\epsilon=m/(1000M)$ and $\tau=10^{-5}$. For legibility the proof below divides time and distance by $M$. Lean keeps the lattice integers and multiplies delays and prescribed offsets by $100000$. Thus the error allowance $\tau$ becomes $M$ in the integer inequalities.

## Observations on one row

Transit records a finite set of observations of time and position. It requires the two endpoints, times between them, and norm distance at most elapsed time between any two observations. Write $a(t)=t-(x(t)-x_L)-2$. The horizontal and diagonal forms of the norm imply

$$
 a(v)-a(u)\ge\max(0,y(u)-y(v))\qquad(u\le v).
$$

The delay lies between $-2$ and $4+\tau$ throughout. On a short row the upper bound is $\tau$. A [passage](OBSTACLES.md) at abscissa $s$ has $|x-s|\le2$ and $y\le-2+3\epsilon$. From the initial height at least $-\epsilon$ it follows that the delay at every passage is at least $-4\epsilon$. Its time lies between $s-x_L-2$ and $s-x_L+8+\tau$. A test scheduled at offset $u$ with $|u|\le5$ has time within $\tau$ of $s-x_L+2+u$. Hence a spacing of 40 guarantees the relative order of a test and either adjacent passage. This uses no monotonicity of horizontal motion.

## One obstruction for both types of row

A Trial records the gate, the test disk and its entry observation, and a following passage at least 40 units further right in column order. Suppose the entry delay is at least $l$ and the following passage delay at most $h$, with $h-l\le0.17$. Write the gate center as $(s+\gamma,-1+\beta)$. The entry has height at most $-2+3\epsilon+0.17$ and first coordinate relative to the center between $u-h-\gamma-\tau$ and $u-l-\gamma+\tau$.

The following wider interval suffices for both types of test in the reduction.

$$
             -0.992\le u-h-\gamma,\qquad u-l-\gamma\le-0.008.
$$

Indeed the high site of the test disk is above $-2+c$, where $c=m/M$, and within $3c$ of the entry. Its horizontal coordinate relative to the center is between $-0.99201-3c$ and $-0.00799+3c$. Its vertical coordinate relative to the center is greater than $-1+c-\epsilon$ and at most $-0.83+4\epsilon+3c$. These bounds put both coordinates and their difference in $[-1+\epsilon,1-\epsilon]$. Gate.hit places the site in the gate, contradicting disjointness. Thus Trial.force makes the exit delay strictly greater than $h$.

## Advancing and rounding

On the short row for a private column take $u=-0.01$, $l=-4\epsilon$, $h=\tau$. If $\gamma\le0.98$, the displayed inequalities hold and force delay exceeding the short row's total allowance. Thus $\gamma>0.98$. Trial.checked requires the very same center and column on the corresponding clause row.

At a literal of phase $p=0,2,4$ take $u=p-1/4$ for a positive sign and $p+1/4$ for a negative sign. Round to true exactly when $\gamma>1/2$. A false literal makes the obstruction applicable between $p-0.08$ and $p+0.08$.

Between successive literals a Bridge uses 23 advancing tests. For $k=0,\ldots,22$ write $l_k=0.08(k+1)$, $h_k=l_k+0.08$, $u_k=\min(1.96,\max(1.04,l_k+0.54))$. The offset is $p+u_k$. Since $0.04\le u_k-h_k\le u_k-l_k\le0.96$, the obstruction applies between $p+l_k$ and $p+h_k$. Bridge.step inducts on the actual finite index and uses the following passage before the next test. Bridge.cross yields delay greater than $p+1.92$ at the next literal, sufficient to repeat the argument.

A passage before the first literal supplies the initial lower bound. If all literals were false, the final exit would have delay above $4.08$, contradicting the upper bound $4.00001$. This proves ClauseRow.satisfied.

## Verification boundary

Roof.assignment first recovers the common frame, then reads one center per successfully decoded variable unit and rounds once. Missing results default to false. Each observed literal must refer to the same variable data. Incidence.decode_budget combines the implication with [the loss account](LEVELS.md). It requires a ClauseRow for each unaffected clause in the small-deficit case. Constructing these observations from the actual row intervals and proving their schedules on the generated word remain separate obligations. The positive drawing and complexity claims are also separate.

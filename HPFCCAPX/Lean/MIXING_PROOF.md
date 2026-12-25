# Mixing and the second moment for every directed marking

The [walk plan](TESTER_PLAN.md) uses a reversible regular graph with a fixed contraction on all positive orders. The first result below constructs the mixing part of this graph. The second proves a uniform bound on the squared number of marked traversals. No independence assumption is made about successive marks. [Mix.from_first](FccHP/MixEstimate.lean) makes explicit what remains to be shown about the actual powered constraints.

## Arbitrary graph orders

Use uniform rational averages throughout and write $E(f)=\mathbb E f^2$. As in the [expander proof](EXPANDER_PROOF.md) a regular directed graph has a permutation $P$ on vertex-port pairs. For $e=(x,i)$ put $x'=P(e)_1$ and
\[
  L_P(f)=\mathbb E_e (f(x)-f(x'))^2 .
\]
Write $T_P$ for its averaging operator. Let $c=449^8$ and $D=449^4$. On the next power $m$ of $c$ above or equal to $n>0$, the existing tower has $D$ ports and squared contraction $1/4$. It satisfies $E(f)\le 4L_P(f)$ for mean-zero $f$.

The padding construction uses $n\le m\le cn$. Pull a mean-zero $f$ on $n$ vertices back to the $m$ vertices by the residue map and subtract its new average, obtaining $g$. The first $n$ vertices still have the original values minus one constant. Their sum of squares is at least $nE(f)$ by the original zero mean. Therefore $nE(f)\le mE(g)$. All active ports embed into the padded permutation $G$ without changing the difference of values along a port, so $mD L_P(g)\le ncD L_G(f)$. The two injection proofs give
\[
 nD E(f) \le mD E(g) \le 4mD L_P(g) \le 4ncD L_G(f).
\]
This is [Mix.padded](FccHP/MixPadding.lean). The padded graph has degree $cD$.

## Adding arbitrary constraints and reversibility

Take any two permutations $P,Q$ on the same vertex-port set as $G$. They can eventually serve as the constraint and copy-equality families. [Mix.regular](FccHP/MixRegular.lean) uses four extra bits per port.

* Choose uniformly among $G,G,P,Q$.
* A direction bit chooses the forward permutation or its inverse. Flip that bit on exit, so traversing the output port reverses the step.
* A holding bit selects this move or the identity, equally often.

Before holding, the resulting permutation $U$ has $L_U(f)\ge L_G(f)/2$, since inversion preserves the mean squared difference and the other terms are nonnegative. Thus $E(f)\le8c L_U(f)$ for mean-zero $f$. The final walk $T$ averages the identity and $T_U$. Jensen's inequality on every starting vertex and the elementary squared midpoint identity give
\[
 4E(Tf) \le \mathbb E_{e}(f(x)+f(U(e)_1))^2 = 4E(f)-L_U(f).
\]
[Mix.mixing](FccHP/MixRegular.lean) therefore proves $E(Tf)\le bE(f)$ with $b=1-1/(32c)$. The final degree is $16cD$. This theorem allows arbitrary $P,Q$. Proving that the particular families for splitting constraints and comparing copies represent the required source graph is a separate step.

## A recurrence for the second moment

Mark any directed ports with their indicator $B$ and put $\delta=\mathbb E B=E(B)$. A length-$n$ walk starts uniformly and uses independent uniform port labels. Let $Z_n$ count all marked steps, including repeated traversals. Write $m_n(x)=\mathbb E[Z_n\mid x]$, $s_n(x)=\mathbb E[Z_n^2\mid x]$, and $d(x)=\mathbb E_i B(x,i)$. In this section $P$ denotes the actual walk permutation and $T$ its averaging operator. [Peeling the first port](FccHP/MixPath.lean) gives
\[
 m_{n+1}=d+Tm_n,\qquad
 s_{n+1}(x)=d(x)+2\mathbb E_i [B(x,i)m_n(x')]+Ts_n(x).
\]
The permutation preserves uniform measure. Thus $\mathbb E m_n=n\delta$. Put $u_n=m_n-n\delta$, so $u_{n+1}=d-\delta+T u_n$. We have $E(d-\delta)\le\delta$ by averaging each fiber and subtracting its mean.

Take $K>1$ with $bK^2\le(K-1)^2$. Here $K=64c$ works. For functions $a,v$, expanding the nonnegative square $((K-1)a-v)^2$ gives
\[
 (K-1)E(a+v) \le K(K-1)E(a)+K E(v).
\]
Starting at $u_0=0$, substitute $a=d-\delta$ and $v=Tu_n$. If $E(u_n)\le K^2\delta$, then $E(v)\le(K-1)^2\delta$, and the inequality gives [the same bound at the next length](FccHP/MixFluctuation.lean). Also $E_e(u_n(x'))=E(u_n)$, where $E_e$ means the average **square** over ports. The nonnegative square $(K B(e)-u_n(x'))^2$ now yields
\[
 \mathbb E_e B(e)m_n(x') \le K\delta+n\delta^2.
\]
Using the recurrence for $s_{n+1}$ and summing, [Mix.count_moment](FccHP/MixMoment.lean) proves
\[
 \boxed{\mathbb E Z_n^2\ \le\ (1+2K)n\delta+(n\delta)^2.}
\]
This uses stationarity, contraction and two square inequalities. No eigenbasis or exchange of infinite sums is needed.

## From a first moment to rejection

For a full length-$2t$ walk and any extra finite uniform choice, let $Y$ be a nonnegative count bounded above by $Z_{2t}$ and equal to zero on every accepted sample. Suppose $t\delta\le a\,\mathbb E Y$ for a specified constant $a$. With $z=t\delta$ and $p$ the probability of rejection, Cauchy–Schwarz applied to $Y$ and the rejection indicator gives
\[
 z^2 \le a^2 p\,\mathbb E Y^2 \le a^2 p\big(2(1+2K)z+4z^2\big).
\]
For $z>0$ divide by $z$ and use $\min(1,z)(c'+4z)\le (c'+4)z$ for $c'=2(1+2K)$. The zero case is immediate. [Mix.from_first](FccHP/MixEstimate.lean) concludes
\[
  \min(1,t\delta) \le a^2 (6+4K)p .
\]
**Application.** [Power.amplify](FccHP/PowerAmplify.lean) now supplies $Y$ and discharges the support, domination and first-moment conditions for the [actual endpoint test](POWER_PROOF.md).

## Independent checks

Run `python3 -B mix_check.py` on the built package. This checks all 144 ports of a small graph with a complete global component and two explicit permutations, including a nonsymmetric permutation. The Python rotations and traversal counts agree with Lean on 720 sample paths of lengths zero to 31. For 26 directed markings, including the empty, full and singleton cases, Python separately propagates exact integer histograms through lengths zero to 16 and checks the moments and the hit probability. The complete component has $L_G(f)=2E(f)$ at zero mean, giving $b=3/4$ and $K=8$ for these 442 histogram tests.

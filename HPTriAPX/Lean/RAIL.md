# From step counts to the near-to-far insert

This is a timing proof for Sections 8–9. It uses the [computed dimensions](DIMENSIONS.md) and [socket coordinates](COORDINATES.md). All counts are numbers of edges. In a triples word of size $s$ the sites have indices $0,\ldots,s$.

## Supply and turns

[SupplyClock](TriAPX/SupplyClock.lean) takes lengths $\lambda_i\ge 2e$ for the gates and nonnegative traversal lengths $L_t$ for row $t+1$. Here $e$ denotes the common port offset. Only indices $i<N$ and $t<q$ matter. Write $v_i$ for the relative left socket on the supply path and $w_i$ for the horizontal span of its anchor. Define
\[
 D_i=\sum_{j<i}\big(2(T-1)+w_j+\lambda_j-2e\big),\qquad
 s_i=v_i-c_A+2(T-1)+D_i .
\]
The extra legs before the current socket are the initial descent and its own rise. Traversing the anchor takes $2w_i$ steps. Ten steps on each side of the descent give the disk start $a_i=s_i+2w_i+T+19$. A completed anchor adds $w_i$ steps relative to horizontal progress, and a disk adds $\lambda_i-2e$. Substituting the increment of $D_i$ into $s_{i+1}-(a_i+\lambda_i)$ cancels the possibly very large $\lambda_i$. The supply spacing makes the result positive. The end of every gate precedes
\[
 u_0=Z+30M-c_A+2(T-1)+D_N.
\]

[TurnClock](TriAPX/TurnClock.lean) computes the first socket $u_t$ for all singleton turns and the first repeated turn. For $t<q$ put
\[
 b_t=u_t+2w(t)+10,\qquad u_{t+1}=b_t+L_t+10,
\]
where $w(t)$ is the anchor span. The cut is $u_q$. The first right floor socket is at $u_q+\mathrm{cross}$, using the [exact floor timing](FLOOR.md). For a repeated group add the horizontal displacement from its first socket and the sum of the spans of earlier copies. Each new copy advances by at least $1000E$ in displacement alone, so its socket interval starts strictly after the previous interval. The final time is the end of the right group plus the distance to the exit, $W-\mathrm{outward}(q+1)-\mathrm{span}_{R}$, proved positive.

## Marker and disk separation

[SocketTimes](TriAPX/SocketTimes.lean) classifies each anchor index by supply, singleton turn or repeated group. The socket intervals are strictly ordered on each side. Across sides, the singleton turn numbers have opposite parity, and the two terminal groups are separated by the floor. [CopyClock](TriAPX/CopyClock.lean) assigns the first H to time $s+1$ for a socket at time $s$. For label $k$ the last H is at $s+1+4k+6=s+2w-1$. Strict separation of inclusive socket intervals therefore leaves at least two intervening P letters. Lean converts the positions to natural numbers after checking nonnegativity and constructs the actual Insert. The repeated groups satisfy EndTimes, including the first socket of the left group at the cut.

[ClearSlots](TriAPX/ClearSlots.lean) and [InstallDisks](TriAPX/InstallDisks.lean) accept each disk in its entire gate interval or contained in $[b_t,b_t+L_t]$ for $t<q$. Every such interval is clear of every anchor triple and ends by the cut. Once the disk order and separation between levels are proved, these times and direction bits define Insert.Disks. A gate at the prescribed start with its stated length satisfies Linked and ends before both first turns.

[LaneClock](TriAPX/LaneClock.lean) substitutes the actual marker times into the signed foot formulas. When the backbone reads left to right the signed endpoints are $-(b_t+L_t),-b_t$. In the other direction they are $b_t,b_t+L_t$. This includes the last ordinary row, whose far endpoint is ten steps before the cut. In both cases the signed duration is exactly $L_t$.

The timing proof by itself does not construct a self-avoiding positive drawing. Agreement with its paths and disk orientations must be proved separately.

## Row programs

[CellIntervals](TriAPX/CellIntervals.lean) puts every nominal port interval strictly between the feet. In fact the left foot lies to the left of $-20M$, the right foot beyond $Z+20M$, and $(J_0+1)d_0=Z$. The step $d_0$ exceeds $2e$. Hence if $j<k$ then the displacement to the next nominal entry is at least $d_0>2e$, even before allowing for the nonnegative cell lifts.

[RowProgram](TriAPX/RowProgram.lean) numbers the tests by increasing backbone index. In the left-to-right traversal let $E_i$ be the set of earlier indices, a prefix or a suffix depending on the orientation. For test $i$ let $c_i$ be the nominal time to the left port at phase zero, and $\lambda_i$ the exact length of its disk. Put
\[
  d_i=c_i+\sum_{j\in E_i}(\lambda_j-2e),\qquad
  L=L_{\rm nominal}+\sum_j(\lambda_j-2e).
\]
All excesses are nonnegative by the disk length and scale estimates. If $i$ precedes $k$ from left to right, $E_i\cup\{i\}\subseteq E_k$. Thus $c_i+2e<c_k$ implies $d_i+\lambda_i<d_k$. The same comparison with all indices gives $0<d_i$ and $d_i+\lambda_i<L$. In particular even a disk much longer than a nominal cell fits in the elapsed time.

Measure from $b_t$ in the near-to-far insert. Use $L-d_i-\lambda_i$ on odd rows, where the insert goes right to left, and $d_i$ on even rows. In both cases the disks have strictly decreasing backbone indices. Substitution into the signed foot formulas proves both Lengths and AtCell in [RowTiming](TriAPX/RowTiming.lean).

## From a formula to the disk table

[TestSequence](TriAPX/TestSequence.lean) proves the order of test centers using the strictly increasing three variable indices and the key order within a variable block. The perturbations in cell units lie between $-500$ and $500$, so the separation of centers leaves at least 9000 cells. Inverting testNumber accounts for the two ways to read a row.

[RowTable](TriAPX/RowTable.lean) inverts the numbering of the $47n$ rows. It uses a program with empty test list and zero phase budget for the possible last dummy. [DiskTimes](TriAPX/DiskTimes.lean) reads every catalog entry by its inverse role. The near-to-far direction flag is false for a gate. For an upward test the half-turn reverses the two ports, so the flag is false for an odd row and true for an even one.

For clause $i$ (zero based), let $u$ be the row number within the clause, with zero for its main row. Write $k$ for the test index within the row in backbone order. The disk index is
\[
  95(n-1-i) + (46-u+k).
\]
Here $0\le k<49$ for $u=0$, and $k=0$ otherwise. A larger disk index therefore means a smaller row number $47i+u$ or the same row and larger $k$. Gate indices start at $95n$ and decrease along the supply path. [CatalogOrder](TriAPX/CatalogOrder.lean) and [OneLocations](TriAPX/OneLocations.lean) use the strict interval comparisons above to prove reverse order for every pair in the single level. This completes the disk table and all gate equations.

## The generated word

[GeneratedHost](TriAPX/GeneratedHost.lean) proves Single.clock for the constructed tables, so no clock data occur in Single.sound. In particular, given a nonempty formula with increasing variable indices in each clause, a positive period $p$, and an occurrence bound $d$, the generated binary word and decoder satisfy
\[
 p\cdot\#\mathrm{failures}\le d(82p(U-S)+968n)
\]
on **every unrestricted fold** of score $S$. [FixedHost](TriAPX/FixedHost.lean) takes $p=1936dg$ for positive $d,g$ and fixes $K$ as in [the gap calculation](GAP.md). The alphabet, $p$ and $K$ depend only on $d,g$. If every assignment fails at least $n/g$ clauses, then $K\,\mathrm{OPT}\le(K-1)U$. More directly, any fold satisfying $KS>(K-1)U$ yields an assignment failing strictly fewer than $n/g$ clauses. For the latter statement apply the gap calculation to the decoded assignment itself.

This establishes the negative direction and a quantitative transfer on explicit inputs. [The matching positive construction](GAP.md) is now proved. Computational complexity and the source hardness statement remain open.

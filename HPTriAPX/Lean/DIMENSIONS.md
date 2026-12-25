# Choosing the integer dimensions

[Dimensions](TriAPX/Dimensions.lean) begins with $n\ge1$ clauses, $N\le147n$ columns and the label palette $D$ with enough wall labels. Set $q=47n$ when that number is odd and $q=47n+1$ otherwise. Use $k=200n$ and $g=100n$ final anchors on each wall. For maximum label $b$ set
$$
 B_0=8000(4b+6)n.
$$
This is a conservative choice allowed by Section 5. It avoids counting actual H letters before laying out the insert. Indeed for any word with the required inventory its ceiling is at most $B_0$, and the number of H block starts is at most the number of H letters. Hence the ceiling bounds the H count. The frame uses the manuscript's $K$ and $E$ with this reserve.

## No search for the spacing

[ChooseSpacing](TriAPX/ChooseSpacing.lean) uses the local error $E_*=D.\mathrm{error}$ and chooses
$$
 r=q+1,\quad A=(g+1)(E+E_*+1)+K,\quad F=10^{30}r^7,
 \qquad T=10^{12}(A+E_* F).
$$
Then $T$ is divisible by 100, $T>10^6A$, $m=10^6rT$ is divisible by $10^8r$ and $m\ge10^{18}E_*$. The large radius is $M=FT=10^{24}r^6m$. For $d=\lceil\sqrt{E_* M}\rceil$ the proved integer square-root bounds give $d\ge10$ and $(d-1)^2<E_*M$. Consequently
$$
 10^{10}d^2\le4\cdot10^{10}(d-1)^2<10^{12}E_*M\le T^2.
$$
This proves the strict scale inequality for the [decoder plan](FLOOR.md).

## Frame and cells

Set $Z=100(N+2)M$, $a=(100+20q)M$, $b'=Z+a$, $H=4M$. The reserved rectangle has area $L=H(b'+a+1)$ in sites. [ChooseFrame](TriAPX/ChooseFrame.lean) chooses $R=10^{30}(E+L)$, even. Since $L\ge b'+a+1$ and $L\ge H$, all the frame margins hold, including $10L\le ER$. The actual window spans $R/2-a$ through $R/2+b'$.

[ChooseRows](TriAPX/ChooseRows.lean) uses $d_0=M/100$, divisible by four. The number of cells $J=10000(N+2)-1$ satisfies $(J+1)d_0=Z$ and $J<10^5(q+1)$. For each row up to the floor, the height $-2M-(20+i)T$ and lift $b_i=6(q+1-i)m$ meet the timing budget. The base lies above $-H$ and even adding $b_i+2m$ leaves the height below $-M$. The raised levels differ by exactly $6m+T$.

[CellRoom](TriAPX/CellRoom.lean) verifies the detour space and checks $0\le pM+200pb_i<5M$ and evenness for every integer $0\le p\le4$. For a [thin release](RELEASE.md) use thickness $h=T/2$, even and between four and $m$. Its width parameter satisfies
$$
 h W <4m^2+3h,\qquad W<8000000(q+1)m+3.
$$
Since $M\ge10^{24}(q+1)m$ and the port offset $e_*$ satisfies $4000e_*=E_*$, one gets $20(e_*+1+W)<d_0$. [SizedCatalog](TriAPX/SizedCatalog.lean) applies this bound to every visited site of the actual replacement and instantiates the catalog from a list of gate/test choices at each level.

All dimensions are given by fixed arithmetic expressions. The formulas use polynomially bounded sizes in the counts and palette parameters. A formal time bound for producing the reduction, including the discrete lists and word, is still required.

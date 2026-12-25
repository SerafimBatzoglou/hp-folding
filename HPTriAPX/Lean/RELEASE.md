# A thin replacement of exactly the required length

This is the release construction in Section 6. Let $e>0$ be the terminal offset, $H$ an even height at least four and $W\ge0$ the maximum excursion width. We first prove the result for every integer length
$$
                 2e+2H\le\lambda\le 2e+2H+HW.
$$
Set $t=\lambda-(2e+2H)$, $b=t\bmod 2$ and $u=\lfloor t/2\rfloor$. There are $n=H/2$ pairs of rows and $0\le u\le nW$.

Start at $(-e,0)$ and rise to $(-e,H)$. For $b=1$ take the extra site $(-e-1,1)$ after $(-e,1)$, then step diagonally to $(-e,2)$. Continue right to $(e,H)$. The approach takes $H+b+2e$ steps and reaches the column $x=e$ only at its last site.

For a pair of rows at heights $h+2,h+1$ start at $(e,h+2)$. Go right $w$ steps, down one, left $w$, and down one. [ReleaseRow](TriAPX/ReleaseRow.lean) verifies simplicity and the exact step count $2w+2$ including $w=0$. The only site at height $h$ is $(e,h)$. For a nonempty stack choose $w=\min(W,u)$ at the top and recurse with $u-w$ on the remaining pairs. This leaves at least zero and at most $(n-1)W$ to distribute. The new top pair and the remaining stack meet only at their common endpoint. Starting from the singleton $(e,0)$, [ReleaseTail](TriAPX/ReleaseTail.lean) gives an injective path of $2n+2u$ steps within $e\le x\le e+W$, touching the baseline only at $(e,0)$.

The stack touches the approach only at $(e,H)$. Joining gives length $2e+2H+2u+b=\lambda$. [Thin.exactLength](TriAPX/ThinRoute.lean) verifies the entire path. Except for the two terminals its sites satisfy $-e-1\le x\le e+W$ and $1\le y\le H$.

For a local disk of radius $R\ge K$ choose $4\le H\le R$ even and $W=\lceil4R^2/H\rceil+2$. [ThinDisk](TriAPX/ThinDisk.lean) verifies $4R^2\le HW<4R^2+3H$ with integer division. Since $e=K/4$, the minimum length is at most $2R^2$. The actual subword length lies strictly between $2R^2$ and $4R^2$, so the construction applies.

A half-turn followed by time reversal gives the [downward path](TriAPX/ReleaseFlip.lean) at the same ordered endpoints. [ReleasePlug](TriAPX/ReleasePlug.lean) applies the displacement, placement and reading conventions used for the original disk. The two terminal sites and length agree exactly in every case. Relative to the selected midpoint the horizontal displacement is at most $e+W$ and the vertical displacement lies between $0$ and $H$ on the selected side. Only the terminals can lie on the baseline. The surrounding row must still supply an empty region of this size.

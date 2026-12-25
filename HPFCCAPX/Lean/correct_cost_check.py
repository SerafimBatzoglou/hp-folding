"""Compare exact stored matrices and solutions, including inconsistent and singular inputs."""
from pathlib import Path
from subprocess import run


def unary(xs):
    return "".join("1"*x + "0" for x in xs)


def rows(t, m, n, k):
    p = {1: 3, 2: 5, 3: 11, 5: 17}[t]
    def cell(i, j):
        if (k+i) % 4 == 0 or (k+j) % 5 == 1:
            return 0
        return (k+7*i+j*j+(2*i+k+1)*j) % p
    return p, [[cell(i, j) for j in range(n)] + [(k*k+3*i+i*i) % p] for i in range(m)]


def eliminate(p, a, steps, full=False):
    # Reduce each pivot column above too when computing the final answer.
    a = [row[:] for row in a]
    pivots = {}
    for i in range(steps):
        row = a[i]
        j = next((z for z, c in enumerate(row[:-1]) if c), None)
        if j is None:
            continue
        pivots[j] = i
        a[i] = [c*pow(row[j], -1, p) % p for c in row]
        for r in range(0 if full else i+1, len(a)):
            if r != i:
                a[r] = [(x-a[r][j]*y) % p for x, y in zip(a[r], a[i])]
    if full:
        return {col: a[r][-1] for col, r in pivots.items()}
    return a[steps:]


def check(text):
    seen = set()
    inconsistent = 0
    for line in text.splitlines():
        *dims, tape, sol = line.split()
        t, m, n, k, j = map(int, dims)
        seen.add((t, m, n, k, j))
        p, initial = rows(t, m, n, k)
        a = eliminate(p, initial, j)
        rhs = unary([r[-1] for r in a])
        coeff = unary([c for r in a for c in r[:-1]])
        assert tape == unary([0, len(rhs)]) + rhs + coeff, line
        values = eliminate(p, a, len(a), full=True)
        v = [values.get(i, 0) for i in range(n)]
        assert sol == "X" + unary(v), line
        inconsistent += any(sum(x*y for x, y in zip(r, v)) % p != r[-1] for r in a)
    assert seen == {(t,m,n,k,j) for t in [1,2,3,5] for m in [0,1,3,5]
                    for n in [0,1,2,4] for k in range(6) for j in range(m+1)}
    print(f"Checked {len(seen)} matrix tapes and solutions, including {inconsistent} inconsistent systems.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "CorrectCostCheck.lean"], cwd=Path(__file__).resolve().parent,
                 text=True, stdout=-1, check=True)
    check(result.stdout)

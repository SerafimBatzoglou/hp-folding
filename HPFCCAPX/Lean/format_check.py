"""Test canonical syntax, prerequisites, objective decoding and the easy branch of the maps."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run


def predict(a):
    p = 0

    def bit():
        nonlocal p
        x = int(a[p])
        p += 1
        return x

    def nat():
        k = 0
        while bit():
            k += 1
        return k

    try:
        t, n, m = nat(), nat(), nat()
        direction = "max" if bit() else "min"
        left, right = ([nat() for _ in range(n)] for _ in range(2))
        tables = [[bit() for _ in range(4)] for _ in range(n)]
        gate = nat()
        output = [nat() for _ in range(m)]
        values = [bit() for _ in range(t)]
        if p != len(a) or max([gate] + output) >= t+n:
            return "malformed"
        for i, (x, y, table) in enumerate(zip(left, right, tables)):
            if max(x, y) >= t+i:
                return "malformed"
            values.append(table[2*values[x] + values[y]])
        if not t or not values[gate]:
            return "rejected"
        score = sum(values[x] << i for i, x in enumerate(output))
        return f"{direction} {score} 1001 {a[-t:]}"
    except IndexError:
        return "malformed"


def nat(k):
    return '1'*k + '0'


def cases():
    for k in range(11):
        for word in product('01', repeat=k):
            yield ''.join(word)
    g = Random(7123)
    for j in range(600):
        t, n, m = g.randrange(1, 9), g.randrange(9), g.randrange(13)
        dims = nat(t) + nat(n) + nat(m) + g.choice("01")
        args = [nat(g.randrange(t+i)) for _ in range(2) for i in range(n)]
        ops = ''.join(g.choices('01', k=4*n))
        out = ''.join(nat(g.randrange(t+n)) for _ in range(m+1))
        tail = ops + out + ''.join(g.choices('01', k=t))
        a = dims + ''.join(args) + tail
        yield a
        yield a[:-1]
        yield a + "0"
        yield a + "1"
        i = g.randrange(len(a))
        yield a[:i] + str(int(a[i]) ^ 1) + a[i+1:]
        if n:
            i = g.randrange(n)
            args[i + (j % 2)*n] = nat(t+i)
            yield dims + ''.join(args) + tail


def check():
    strings = sorted(set(cases()))
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "FormatCheck.lean"],
                 input='\n'.join(strings)+'\n', cwd=Path(__file__).resolve().parent,
                 text=True, stdout=-1, check=True)
    counts = Counter()
    for a, got in zip(strings, result.stdout.splitlines(), strict=True):
        want = predict(a)
        assert got == want, (a, got, want)
        counts[want.split()[0]] += 1
    print(f"Checked {len(strings)} distinct strings. {dict(counts)}")


if __name__ == "__main__":
    check()

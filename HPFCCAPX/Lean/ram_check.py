"""Interpret Lean's actual two BoundedWhile programs with separate Python semantics."""
from operator import add, mul
from pathlib import Path
from subprocess import run

from scan_check import examples
from step_code_check import score


OPS = {"+": add, "*": mul, "-": lambda x, y: max(x-y, 0),
       "=": lambda x, y: int(x == y), "<": lambda x, y: int(x < y)}


def parse(tokens):
    tag = next(tokens)
    if tag == 'C':
        x = int(next(tokens))
        return lambda m: x
    if tag == 'R':
        r = int(next(tokens))
        return lambda m: m.get(r, 0)
    if tag == 'I':
        x = parse(tokens)
        return lambda m: m.get(x(m), 0)
    if tag in OPS:
        f, x, y = OPS[tag], parse(tokens), parse(tokens)
        return lambda m: f(x(m), y(m))
    if tag == 'S':
        return lambda m: None
    if tag == 'A':
        r, x = int(next(tokens)), parse(tokens)
        return lambda m: m.__setitem__(r, x(m))
    if tag == 'D':
        x, y = parse(tokens), parse(tokens)
        return lambda m: m.__setitem__(x(m), y(m))
    if tag == 'Q':
        first, then = parse(tokens), parse(tokens)

        def seq(m):
            first(m)
            then(m)

        return seq
    if tag == 'B':
        x, t, f = parse(tokens), parse(tokens), parse(tokens)
        return lambda m: t(m) if x(m) else f(m)
    if tag == 'F':
        count, body = parse(tokens), parse(tokens)

        def loop(m):
            for _ in range(count(m)):
                body(m)

        return loop
    raise ValueError(tag)


def program(text):
    tokens = iter(text.split())
    p = parse(tokens)
    assert next(tokens, None) is None
    return p


def initial(u, a):
    data = ''.join('1'+b for b in u)+'0'+a
    return {0: len(data), **dict(enumerate(map(int, data), 1))}


def check():
    result = run(["lake", "env", "lean", "-M3700", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "RamProbe.lean"],
                 cwd=Path(__file__).resolve().parent, text=True, stdout=-1, check=True)
    width, code, test = result.stdout.splitlines()
    assert int(width) + 6 < 100
    compute, decide = program(code), program(test)
    corpus = sorted(set(examples()))
    good = 0
    for u, a in corpus:
        k = -1
        if len(a) == 4*max(0, len(u)-1):
            k = score(u.replace('1', 'H').replace('0', 'P'), int(a[::-1] or '0', 2))
        m = initial(u, a)
        decide(m)
        assert m[6] == int(k >= 0), (u, a, k, m[6])
        m = initial(u, a)
        compute(m)
        want = [0]*(k+2) + [1]
        assert m[0] == 8 and m[1] == len(want), (u, a, k, m[0], m[1])
        assert [m[m[0]+i] for i in range(m[1])] == want, (u, a, k)
        good += k >= 0
    print(f"Verified both programs on {len(corpus)} pairs, {good} accepted. "
          f"Highest scratch register {int(width)+6}.")


if __name__ == "__main__":
    check()

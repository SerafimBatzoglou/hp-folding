"""Independent prime-field concatenated code with adversarial bit flips."""
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import run


def code(word):
    t = len(word)
    q = 4*(1 << (t-1).bit_length())
    p = next(x for x in range(q//2+1, q+1) if all(x % d for d in range(2, isqrt(x)+1)))
    bits = []
    for i in range(q):
        y = sum(int(a)*i**j for j, a in enumerate(word)) % p if i < p else 0
        for mask in range(q):
            bits.append(str((y & mask).bit_count() % 2))
    assert q*q <= 64*t*t
    return p, q, "".join(bits)


def adversaries(p, q, r, rng):
    yield r
    budget = (q*q-1)//32
    if not budget:
        return
    yield flip(r, rng.sample(range(q*q), budget))
    yield flip(r, range(q*q-budget, q*q))
    # Drive as many active blocks as possible beyond their unique inner radius.
    ids = []
    for j in range(p):
        mask = 1 << (j % (q.bit_length()-1))
        ids.extend(j*q+k for k in [k for k in range(q) if k & mask][:q//4+1])
    yield flip(r, ids[:budget])


def flip(r, ids):
    s = list(r)
    for i in ids:
        s[i] = str(1-int(s[i]))
    return "".join(s)


def main():
    words = ["".join(w) for t in range(1, 5) for w in product("01", repeat=t)]
    words += ["10101", "011101", "0000001", "01100101", "101001101"]
    cases = []
    rng = Random(1945)
    for w in words:
        p, q, encoded = code(w)
        for r in adversaries(p, q, encoded, rng):
            assert 32*sum(x != y for x, y in zip(encoded, r)) < q*q
            cases.append((w, r, str(p), encoded))
    data = "".join(f"{w} {r}\n" for w, r, *_ in cases)
    out = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", "ProtectCheck.lean"], input=data, stdout=-1, text=True, check=True,
              cwd=Path(__file__).resolve().parent)
    lines = out.stdout.splitlines()
    assert len(lines) == len(cases)
    for (w, r, p, encoded), row in zip(cases, lines):
        field, sent, got = row.split()
        assert p == field and encoded == sent, (w, "encoding mismatch")
        assert w == got, (w, got, "recovery failure")
    print(len(cases), "recovery cases for", len(words), "messages across",
          len({p for _, _, p, _ in cases}), "prime fields")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()

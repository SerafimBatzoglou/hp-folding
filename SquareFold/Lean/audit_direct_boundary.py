"""Recompute the area boundary without the Lean priority cutoffs.

Enumerate *actual* twice charges G, rather than using only an upper bound.
Pass all surviving mark triples to the Lean returns test, bypassing Direct.row.
"""

from collections import Counter
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json


def triples(N, L, W, b, a, J):
    m = min(N, L)
    x, y = N - a, L - b
    M = max((m + 1) // 2, 2 * (W - 1) // 3, W - 1 - min(x, y))
    H = max(W - 1 - y, (W - 1 + x) // 2)
    assert H <= M
    for q in range((23 + isqrt(529 - 12 * J)) // 2 + 1):
        for I in range(q + 1):
            for G in range(0, 12 * q + 1):
                if (
                    2 * G + 6 * I > 24 * q - 3 * J
                    or 2 * G + 18 * I > 48 * q - 3 * J - 12 * (m - M)
                ):
                    continue
                if M < m - 2 * q + I and 2 * G + 4 * I > 16 * q - 2 * J:
                    continue
                if q * q - 3 * q > 2 * G:
                    continue
                if q >= 7:
                    if q * q + q > 2 * G + 6 * I:
                        continue
                    if 4 * (q * q + q) + (3 * q - 20) * (q - 2 * I) > 8 * G + 24 * I:
                        continue
                break
            else:
                continue
            for l in range(q - I + 1):
                for r in range(q - I + 1):
                    if max(l, r) != q - I:
                        continue
                    yield [
                        W,
                        q,
                        x,
                        y,
                        b - y,
                        4 * q + 2 * m - J,
                        H,
                        M,
                        l,
                        r,
                        N - q - r,
                        L - q - l,
                    ]


def candidates(stats):
    for N, L, W in [(30, 30, 22), (31, 32, 23), (32, 31, 23)]:
        T = 2 * W - 1
        m = min(N, L)
        assert T * T + 88 >= 2 * N * L + 4 * m
        for a in range((N + 1) // 2, N + 1):
            for b in range((L + 1) // 2, min(L, a) + 1):
                J = N * L + 2 * m + 2 * a * b - T * (a + b)
                if J > 44:
                    continue
                if b < a and b < W:
                    if (L + 2 * b - T) * a > 2 * b * b + 2 * L:
                        continue
                    assert (N * L + 2 * m - T * b - 45) // (T - 2 * b) < a
                    assert a <= (4 * L + 4 * b * b) // (2 * (L + 2 * b - T))
                    stats["interior"] += 1
                    continue
                stats["boundary"] += 1
                stats["tie"] += int(a == b)
                stats["nonpositive denominator"] += int(T <= 2 * b)
                yield from triples(N, L, W, b, a, J)


probe = """
import SquareFold.ReturnScan
open SquareFold.Middle
def passed (r : List Int) : Bool :=
  match r with
  | [W,q,x,y,k,B,H,M,l,r,E,F] => returns W q x y k B H M l r E F
  | _ => false
#eval do
  let s ← IO.FS.readFile "INPUT"
  let .ok j := Lean.Json.parse s | throw (IO.userError "parse")
  let .ok rows := Lean.fromJson? (α := List (List Int)) j | throw (IO.userError "decode")
  IO.println (rows.length,rows.all passed)
"""
if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    rows = list(candidates(stats))
    print(stats, len(rows), flush=True)
    with TemporaryDirectory() as d:
        path = Path(d) / "check.json"
        path.write_text(json.dumps(rows))
        r = run(
            ["lake", "env", "lean", "--stdin"],
            input=probe.replace("INPUT", str(path)),
            text=True,
            capture_output=True,
        )
        print(r.stdout, r.stderr)
        assert r.returncode == 0 and r.stdout.strip() == f"({len(rows)}, true)"

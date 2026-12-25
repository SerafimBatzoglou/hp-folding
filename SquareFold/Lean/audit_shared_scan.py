"""Feed independent partitions with all three charges tight into the actual Lean test."""

from random import Random
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
from audit_bin_pair import partitions
from audit_shared_pack import excess

probe = """
import SquareFold.SharedScan
open SquareFold.Middle
def checkRow (r : List Int) : Bool :=
  match r with
  | [R,T,S,b,d,B,E,F,l,z,C,h,c,H,K,u,k] =>
    sharedFail R T S b d B E F l z C h c H K u k
  | _ => true
#eval do
  let s ← IO.FS.readFile "INPUT"
  let .ok j := Lean.Json.parse s | throw (IO.userError "parse")
  let .ok rows := Lean.fromJson? (α := List (List Int)) j | throw (IO.userError "decode")
  IO.println ((rows.filter checkRow).length,
    (rows.filter fun (r : List Int) => checkRow (r.set 5 (r[5]! - 1))).length)
"""


def generate(x, y, rng):
    p, q = len(x), len(y)
    E, F = sum(x) - rng.randrange(min(4, sum(x))), sum(y) - rng.randrange(
        min(4, sum(y))
    )
    z = sum(min(i, j) for i in x for j in y)
    h, c = max(2, x[0]), max(2, y[0])
    H, K = rng.randint(1, h + 1), rng.randint(1, c + 1)
    S = rng.randint(0, p + 2)
    delta = rng.randint(0, 6)
    B = 2 * z + 2 * p * q + delta
    C = 8 * (B - 2 * z + min(p, S) * q)
    T = sum(x[:2])
    return [
        B - 2 * z + 2 * p * q,
        T,
        S,
        p - q + (F + 1) // 2,
        delta,
        B,
        E,
        F,
        max(0, q - p),
        0,
        C,
        h,
        c,
        H,
        K,
        excess(x, H),
        excess(y, K),
    ]


if __name__ == "__main__":
    assert __debug__
    rng = Random(345)
    small = [xs for n in range(1, 10) for xs in partitions(n, n)]
    larger = [xs for n in range(10, 23) for xs in partitions(n, n)]
    rows = [generate(x, y, rng) for x in small for y in small]
    rows.extend(
        generate(rng.choice(larger), rng.choice(larger), rng) for _ in range(5000)
    )
    with TemporaryDirectory() as d:
        path = Path(d) / "data.json"
        path.write_text(json.dumps(rows))
        r = run(
            ["lake", "env", "lean", "--stdin"],
            text=True,
            input=probe.replace("INPUT", str(path)),
            capture_output=True,
        )
        print(len(rows), r.stdout, r.stderr)
        assert (
            r.returncode == 0
            and r.stdout.strip().startswith("(0, ")
            and "(0, 0)" not in r.stdout
        )

"""Compare Lean's mixed winner with exhaustive circular subsets and all seams."""

from random import Random
from collections import Counter
from subprocess import run
import json

probe = """import SquareFold.MixedSweep
open SquareHP SquareHP.Letter SquareFold
def runTest (s : String) : Int :=
  let w : Word := s.toList.map (fun c => if c == 'H' then H else P)
  match Mixed.search (Sites.board false (hs w)) with
  | none => -1
  | some l => Mixed.load l

#eval IO.println (Lean.toJson (INPUT.map runTest)).compress
"""


def brute(word):
    n = len(word) + 4 + len(word) % 2
    hs = {i for i, x in enumerate(word) if x == "H"}
    maximum = 0

    # Pick the physical marks in circular order. C uses i, S uses i-1
    # and D uses i-1 and i+1. A seam pairs the two ends inwards.
    def visit(L):
        nonlocal maximum
        if L and len(L) % 2 == 0:
            x, first = L[0]
            y, last = L[-1]
            if n + x - y >= (2 if last == "S" and first == "C" else 4):
                for k in range(len(L) // 2):
                    R = L[k:] + L[:k]
                    if all(
                        (u == "C") != (v == "C")
                        for (_, u), (_, v) in zip(R, reversed(R))
                    ):
                        maximum = max(
                            maximum, sum({"C": 0, "S": 3, "D": 4}[c] for _, c in R)
                        )
                        break
        for i in range(L[-1][0] + 2 if L else 0, n, 2 if L else 1):
            near = L and i - L[-1][0] == 2
            if i in hs and (not near or L[-1][1] == "S"):
                visit(L + [(i, "C")])
            if i - 1 in hs and not near:
                visit(L + [(i, "S")])
                if i + 1 in hs:
                    visit(L + [(i, "D")])

    visit([])
    return maximum


if __name__ == "__main__":
    rng = Random(69)
    words = ["H" * n for n in range(18)]
    words.extend(
        "".join(rng.choices("HP", weights=[d, 10 - d], k=n))
        for n in range(5, 19)
        for d in (3, 5, 6, 7, 8, 9)
    )
    answers = list(map(brute, words))
    result = run(
        ["lake", "env", "lean", "--stdin"],
        text=True,
        capture_output=True,
        input=probe.replace("INPUT", json.dumps(words)),
    )
    assert result.returncode == 0, (result.stdout, result.stderr)
    got = json.loads(result.stdout)
    assert got == answers, [(s, i, j) for s, i, j in zip(words, answers, got) if i != j]
    print(len(words), Counter(got))

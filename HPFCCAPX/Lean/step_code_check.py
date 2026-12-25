"""Independently decode every short four-bit step sequence and score all nonconsecutive HH pairs."""
from itertools import product
from pathlib import Path
from subprocess import run


MOVES = []
for i, j in [(0, 1), (0, 2), (1, 2)]:
    for x, y in product((1, -1), repeat=2):
        a = [0, 0, 0]
        a[i], a[j] = x, y
        MOVES.append(tuple(a))


def score(word, k):
    seen = [(0, 0, 0)] if word else []
    for _ in range(1, len(word)):
        k, step = divmod(k, 16)
        if step >= 12:
            return -1
        new = tuple(x+y for x, y in zip(seen[-1], MOVES[step]))
        if new in seen:
            return -1
        seen.append(new)
    return sum(word[i] == word[j] == 'H' and
               sum((x-y)**2 for x, y in zip(seen[i], seen[j])) == 2
               for i in range(len(word)) for j in range(i+2, len(word)))


def check(data):
    tested = set()
    valid = 0
    for row in data.splitlines():
        word, k, got = row.split()
        if word == 'empty':
            word = ''
        k, got = int(k), int(got)
        expected = score(word, k)
        assert expected == got, (word, k, expected, got)
        valid += got >= 0
        tested.add((word, k))
    assert tested == {(w, k) for w in ['', 'P', 'HH', 'HPH', 'HHHH', 'HPPH']
                      for k in range(16**max(0, len(w)-1))}
    print(f"Checked {len(tested)} step strings, {valid} legal and {len(tested)-valid} rejected.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "StepCodeCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)

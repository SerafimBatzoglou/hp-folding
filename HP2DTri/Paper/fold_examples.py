"""Actual solver walks for Figure 4. The first site is translated to the origin."""
from dataclasses import dataclass
from pathlib import Path

DIRECTIONS = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


@dataclass(frozen=True)
class Fold:
    word: str
    steps: str
    scores: tuple[int, int]  # Actual forward and reverse scores, in solver order.

    @property
    def path(self):
        path = [(0, 0)]
        for digit in self.steps:
            dx, dy = DIRECTIONS[int(digit)]
            x, y = path[-1]
            path.append((x + dx, y + dy))
        return path

    @property
    def hs(self):
        return [i for i, letter in enumerate(self.word) if letter == "H"]

    @property
    def long_gaps(self):
        h = self.hs
        return {j+1: range(a+1, b) for j, (a, b) in enumerate(zip(h, h[1:])) if b-a >= 3}

    @property
    def contacts(self):
        # Use the lattice norm, independently of the score reported by mobile.py.
        h, path = self.hs, self.path
        pairs = set()
        for u, i in enumerate(h):
            for v, j in enumerate(h):
                if i + 1 >= j:
                    continue
                dx = path[j][0] - path[i][0]
                dy = path[j][1] - path[i][1]
                if max(abs(dx), abs(dy), abs(dx-dy)) == 1:
                    pairs.add((u+1, v+1))
        return pairs


FOLDS = (
    Fold("HP"*12 + "H",
         "404002131320023131150404", (20, 20)),
    Fold("HPHPPHHPHPHPHHPHPHPHPPHPHPHPHPPHPHPH",
         "24245053534212435532450404044313131", (27, 28)),
    Fold("HPHPPPPPPHHPHPHPHHPHPHPHPPPPPHPHPHPHPPPPPPPHPHPH",
         "24222455505353421243553223555040404455422213131", (27, 28)),
)


def validate():
    if not __debug__:
        raise RuntimeError("Enable assertions to validate the drawings")
    for f in FOLDS:
        assert len(f.word) == len(f.path) == len(set(f.path))
        assert set(f.word) == {"H", "P"} and f.word[0] == f.word[-1] == "H"
        assert len(f.contacts) == max(f.scores)
    a, b, c = FOLDS
    assert len(a.word) == 25 and len(b.word) == 36 and len(c.word) == 48
    assert {j: len(r) for j, r in b.long_gaps.items()} == {2: 2, 11: 2, 15: 2}
    assert {j: len(r) for j, r in c.long_gaps.items()} == {2: 6, 11: 5, 15: 7}
    assert len(b.hs) == len(c.hs) == 18 and b.contacts == c.contacts
    assert [b.path[i] for i in b.hs] == [c.path[i] for i in c.hs]
    assert len(a.contacts) == 20 and all((j, j+1) in a.contacts for j in range(1, 13))
    assert b.hs[3] == b.hs[2] + 1 and (3, 4) not in b.contacts
    assert b.scores == c.scores == (27, 28)


def check_solver(executable):
    from mobile import plans
    validate()
    words = [f.word for f in FOLDS]
    runs = list(plans(words, executable))
    assert len(runs) == len(FOLDS)
    for f, options in zip(FOLDS, runs):
        assert tuple(s for s, _ in options) == f.scores
        score, path = max(options, key=lambda item: item[0])
        x0, y0 = path[0]
        assert [(x-x0, y-y0) for x, y in path] == f.path
        print(f"Verified Figure 4 fold of {len(path)} letters with {score} contacts.")


if __name__ == "__main__":
    import sys
    root = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(root))
    check_solver(root / ".scratch/mobile_solver")

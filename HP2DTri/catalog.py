"""Write the complete finite offer tables used by the C++ checker to stdout."""

from itertools import product
from caps import library
from deep import moves
from strip import INITIAL

states = list(product(product(range(-1, 2), range(2)), repeat=2))


def encode(w):
    return "".join("0SL"[x] for x in w)


def export():
    assert states[14] == INITIAL
    for size in range(1, 5):
        for w in product(range(3), repeat=size):
            for i, s in enumerate(states):
                for t, r, _, _ in moves(s, w):
                    print("M", encode(w), i, states.index(t), r)
    for w, table in sorted(library().items()):
        if w:
            for s, (v, _) in sorted(table.items()):
                print("A", encode(w), states.index(s), v)
    print("END")


if __name__ == "__main__":
    export()

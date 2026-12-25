"""Compare the Lean routing-coordinate visits to the manuscript's s,t,z stack."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from strips import Stack, near


def cart(x, y, z):
    return (x+y+z, y-z, x)


def check(widths, radius):
    stack = Stack(widths)
    used = set()
    starts = {}
    finishes = {}
    bonds = 0
    for i, u, v in product(range(-3, 4), range(-radius, radius+1), range(-radius, radius+1)):
        m = u + i//2
        middle = stack.at(i)
        lo, hi = stack.at(i-1), stack.at(i+1)
        y = 5*m-i-1
        # Assemble a visit from the end and start of two infinite passages.
        first = list(stack.part(m-1, i-2, 2*v))[-2*(middle-lo):]
        last = list(stack.part(m, i, 2*v))[:2*(hi-middle)+1]
        path = first+last
        assert all(near(p, q) for p, q in zip(path, path[1:]))
        assert len(set(path)) == len(path)
        assert used.isdisjoint(path)
        used.update(path)
        word = "".join("H" if stack.black(p) else "P" for p in path)
        assert word == "PH"*(middle-lo) + "H" + "HP"*(hi-middle)
        assert {p for p, letter in zip(path, word) if letter == "H"} == {
            cart(x, y, v) for x in range(lo, hi+1)}
        expected = {(cart(x, y, v), cart(x, y + (1 if x > middle else -1), v))
                    for x in range(lo, hi+1) if x != middle}
        mixed = {(p, q) if l == "H" else (q, p)
                 for p, q, l, r in zip(path, path[1:], word, word[1:]) if l != r}
        # Only the pairs in the central matching are required. Consecutive
        # alternating pairs also have mixed edges between them.
        assert expected <= mixed
        assert path[0] == cart(lo, y-1, v) and path[-1] == cart(hi, y+1, v)
        starts[i, u, v] = path[0]
        finishes[i, u, v] = path[-1]
    for i, u, v in starts:
        if (i+2, u, v) in starts:
            assert near(finishes[i, u, v], starts[i+2, u, v])
            bonds += 1
        if (i, u, v+1) in starts:
            for tips in (starts, finishes):
                assert near(tips[i, u, v], tips[i, u, v+1])
                bonds += 1
    return len(starts), len(used), bonds


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    tests = [check(w, 1) for w in product((3, 4, 5), repeat=3)]
    tests.append(check([5000, 5002, 5004], 0))
    visits, sites, bonds = map(sum, zip(*tests))
    print(f"{len(tests)} periods, {visits} visits, {sites} sites, {bonds} PP steps")

"""Compare the incidence proof with all graph triangles before gluing."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "HPAPX"))
from source_checks import base, edges, face_edges, p, triangles


def check():
    adj, holes = base()
    actual = triangles(adj)
    uses = defaultdict(set)
    for t in actual:
        for e in face_edges(t):
            uses[e].add(t)

    def up(x, y):
        return frozenset([p(x, y), p(x+1, y), p(x, y+1)])

    def down(x, y):
        return frozenset([p(x+1, y), p(x, y+1), p(x+1, y+1)])

    reached, marked, known = defaultdict(set), set(), set()
    for x, y in product(range(18), repeat=2):
        u, v = up(x, y), down(x, y)
        assert (u in actual) == (not (y == 0 and x%6 <= 1 or y == 1 and x%6 == 0))
        assert (v in actual) == (not (y == 0 and x%6 == 0))
        known.update({u, v} & actual)
        if v not in actual:
            continue
        for side, neighbor in enumerate([u, up(x+1, y), up(x, y+1)]):
            key = v & neighbor
            assert len(key) == 2 and uses[key] == ({v, neighbor} & actual)
            rim = [(x%6, y) in [(1, 0), (0, 1)],
                   x%6 == 5 and y <= 1, x%6 <= 1 and y == 17][side]
            assert rim == (len(uses[key]) == 1)
            if rim:
                marked.add(key)
            else:
                reached[v].add(neighbor)
                reached[neighbor].add(v)
    assert known == actual and set(uses) == edges(adj)
    assert marked == {frozenset([u, v]) for h in holes for u, v in zip(h, h[1:]+h[:1])}
    color, queue = {down(0, 2): 1}, [down(0, 2)]
    while queue:
        a = queue.pop()
        for b in reached[a]:
            if b not in color:
                queue.append(b)
                color[b] = 1-color[a]
            assert color[b] != color[a]
    assert set(color) == actual and sum(color.values()) == 321
    assert all(color[next(iter(uses[e]))] == 1 for e in marked)
    # Each class alone covers every internal edge once. Flip one face and
    # require an internal violation, including when the face touches a hole.
    for chosen in (0, 1):
        coverage = {e: sum(color[t] == chosen for t in faces) for e, faces in uses.items()}
        assert all(n == (chosen if e in marked else 1) for e, n in coverage.items())
        for face in actual:
            delta = -1 if color[face] == chosen else 1
            assert any(e not in marked and coverage[e] + delta != 1 for e in face_edges(face))
    print(len(uses)-len(marked), "internal edges,", len(marked), "rim edges,",
          len(actual), "triangles reached,", 2*len(actual), "single flips detected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()

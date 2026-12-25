"""Regenerate the SIX tree and instruction book. Run from HP3D with
PYTHONPATH=. and NumPy. This search is outside the Lean trust boundary.
"""

from relay import values
from switches import shapes, switches
from pathlib import Path
from itertools import permutations
import numpy as np


def closed(z):
    return max(0, 288 * z - 1184, 275 * z - 1080)


def construct():
    # Submask-closed interior masks support every triple in the overlap.
    masks, length = [], []
    for i, (w, h, d) in enumerate(shapes()):
        M = set(d) | switches().get(i, set())
        ok = set()
        for m in sorted(M):
            if all(m ^ (1 << j) in ok for j in range(m.bit_length()) if m >> j & 1):
                ok.add(m)
        masks.append(ok)
        length.append(len(h))
    N = len(masks)
    C = np.array(
        [
            [
                [-30000 if x is None else 3 * x - 8 * length[j] for x in row]
                for j, row in enumerate(values(p, True))
            ]
            for p in range(2)
        ],
        dtype=np.int32,
    )
    H = 45
    F = np.full((H, 2, N, 6), -30000, dtype=np.int32)
    B = np.zeros_like(F)
    for a in range(6):
        F[a % 3, a // 3, 0, a] = 0
    G = np.arange(6)
    P = np.array(list(permutations(G)))
    T = {}

    # F[d,p,j,a] is the best 3b-8k excess, ending exactly at d with
    # next phase p and preceding shape j, starting at class a.
    def extend(d, word):
        F[d].fill(-30000)
        for j, k in enumerate(length):
            if d < k or (word >> (d - k)) % (1 << (k - 1)) not in masks[j]:
                continue
            w = C[:, j, :, None] + F[d - k]
            F[d, ::-1, j] = w.max(axis=1)
            B[d, ::-1, j] = w.argmax(axis=1)

    def route(a, b, m, j):
        d = m + b % 3
        p = b // 3
        path = []
        while d > a % 3:
            i = int(B[d, p, j, a])
            d -= length[j]
            p = 1 - p
            path.append(j + 723 * p)
            j = i
        assert d == a % 3 and j == 0 and p == a // 3
        return tuple(path[::-1])

    # Match the six starts to the exact three frontier positions in
    # both phases. Bare rows permit waiting in steps of length three.
    def visit(v, word, debt, z):
        m = len(v)
        assert m <= 40, (m, v)
        ends = np.concatenate([F[m : m + 3, 0], F[m : m + 3, 1]])
        scores = ends.max(axis=1)
        w = scores[P, G].sum(axis=1)
        ind = w.argmax()
        if 160 * w[ind] >= 6 * (debt + 288 * z):
            final = ends.argmax(axis=1)
            T[v] = tuple(
                (int(b), route(a, b, m, int(final[b, a]))) for a, b in enumerate(P[ind])
            )
            return
        extend(m + 3, word)
        visit(v + "0", word, debt, z + 1)
        visit(v + "1", word | (1 << (m + 3)), debt + closed(z), 0)

    extend(3, 7)
    visit("1", 15, 0, 0)
    visit("0", 7, 0, 1)
    return T


def encode(T):
    from collections import defaultdict

    lengths = [len(h) for _, h, _ in shapes()]
    from relay import extras, touch, BAR

    def pieces(v, a, b, route):
        u = int(("111" + v)[::-1], 2) >> (a % 3)
        remain = len(v) + b % 3 - a % 3
        for pos, index in enumerate(route):
            i = int(index)
            p, j = divmod(i, 723)
            k = lengths[j]
            n = k - 1
            m = u % (1 << n)
            u >>= k
            remain -= k
            x = (shapes()[j][0] - 1) * p
            q = extras(j, p, True)
            pay = 11 + touch(q, q, 0) // 2 + sum(touch(q, BAR, t) for t in (-1, 0, 1))
            if pos + 1 < len(route):
                r = int(route[pos + 1])
                # touch takes the upper row first.
                pay += touch(extras(r % 723, 1 - p, True), q, 1)
                dest = r + 4
            else:
                dest = (1 - p) * 2
            assert pay <= 100
            yield (i, n, x, pay, dest), m
        assert remain == 0

    used = defaultdict(set)
    for v, rs in T.items():
        for a, (b, r) in enumerate(rs):
            for key, m in pieces(v, a, b, r):
                used[key].add(m)

    # A mask also permits any of its submasks. Keep only maximal
    # masks for each fixed combination of row, price and successor.
    def maximal(s):
        return sorted(x for x in s if not any(x != y and (x & y) == x for y in s))

    db = {}
    for key, ms in sorted(used.items()):
        i, n, x, pay, dest = key
        for m in maximal(ms):
            code = i + (n << 10) + (m << 14) + (x << 27) + (pay << 29) + (dest << 36)
            db[key, m] = code
    vals = list(db.values())
    paths = {}
    for v, rs in T.items():
        routes = []
        for a, (b, r) in enumerate(rs):
            lst = []
            for key, m in pieces(v, a, b, r):
                M = next(x for x in maximal(used[key]) if x & m == m)
                lst.append(vals.index(db[key, M]))
            routes.append((b, lst))
        paths[v] = routes
    return vals, paths


def tree(paths, v=""):
    if v in paths:

        def line(b, l):
            return f"({b},[" + ",".join(map(str, l)) + "])"

        return ".leaf [" + ",".join(line(b, l) for b, l in paths[v]) + "]"
    assert len(v) < 40
    return ".split (" + tree(paths, v + "0") + ")\n    (" + tree(paths, v + "1") + ")"


BOOK = "module\n\npublic import HP3D.StripSixBook\n\n/-! Instruction data proposed by Lean/tools/strip_six.py and checked against the physical rows in Lean. -/\n@[expose] public section\nnamespace HP3D.Profile.Runs.Strip\nopen Finset Filter Topology\nopen scoped Classical\nopen Grid Lower FccHP Returns.Layout Tiles\n\n\nnamespace Detour.Library.Six\n\nset_option maxRecDepth 24000\nset_option maxHeartbeats 12000000\n\ndef data : ℕ := @bits@\n\ntheorem data_ok : checked data 380 = true := by decide +kernel\n\nend Detour.Library.Six\n\nend HP3D.Profile.Runs.Strip\n"
START = "module\n\npublic import HP3D.StripSixTree\npublic import HP3D.StripSixData\n\n/-! The 827 terminal assignments for both SIX inequalities. Generated by Lean/tools/strip_six.py. -/\n@[expose] public section\nnamespace HP3D.Profile.Runs.Strip.Detour.Library.Six\n\nset_option maxRecDepth 24000\nset_option maxHeartbeats 12000000\n\ndef witness : Fork :=\n  "
END = "\n\ntheorem tree : Tree := empty (sound data_ok (p:=witness) (by decide +kernel))\n\ntheorem paid : Affine.Paid 36 ∧ Affine.Paid 37 := tree.both\n\nend HP3D.Profile.Runs.Strip.Detour.Library.Six\n"


def main():
    database, paths = encode(construct())
    assert len(database) == 380 and max(database) < 2**46
    assert len(paths) == 827 and max(map(len, paths)) == 36
    bits = hex(sum(x << (46 * i) for i, x in enumerate(database)))
    dst = Path(__file__).resolve().parents[1] / "HP3D"
    for name, code in [
        ("Data", BOOK.replace("@bits@", bits)),
        ("Proof", START + tree(paths) + END),
    ]:
        path = dst / ("StripSix" + name + ".lean")
        if not path.exists() or code != path.read_text():
            path.write_text(code)
        print(path, len(code))


if __name__ == "__main__":
    main()

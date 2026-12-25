"""Produce Lean proof terms for the nested interval exclusions.

Run from Lean with python3 make_nested_edges.py to reproduce the examples.
The solver only suggests witnesses. NestedReplay translates each reference
to an application of the lemmas in NestedEdges. Lean checks those terms.
"""

from pathlib import Path
from collections import Counter
from functools import lru_cache
import time


class Solver:
    def __init__(self, n, a, t, peak=0, gap=0, limit=0, last=True):
        self.weighted = False
        self.labels = {}
        self.n, self.a, self.t, self.peak, self.gap = n, a, t, peak, gap
        m = n + 1 - t
        mat = [[0 if i == j else 1000 for j in range(2 * n)] for i in range(2 * n)]
        self.keys = []
        self.paths = []

        def rule(i, j, b, lo=0, hi=0):
            return (i % n + lo * n, j % n + hi * n, b - (j // n - i // n) * a)

        def add(*r):
            i, j, b = rule(*r)
            mat[i][j] = min(mat[i][j], b)
            self.labels[i, j, b] = r

        for i in range(n):
            if i != n - 1 or last:
                add(i + 1, i, 0, 0, 1)
            add(i, i, 1, 0, 1)
            add(i, i, 0, 1, 0)
            add(i, i + m, t)
            add(i, i + m, t, 1, 1)
        if peak:
            add(1, 0, -peak, 0, 1)
        if gap:
            add(0, gap - 1, 0, 0, 1)
        self.base = mat

        @lru_cache(None)
        def make(i, d, s, orient, outer=False, left=0):
            """All possible first blocks of a route. Store children before parents.

            An edge (x,y,b) stands for row[y] <= row[x] + b. It expresses
            failure of supply. Its negation gives enough room to take the block.
            """
            j = i + d
            edges = []
            for k in range(s, 0 if left != 1 else s - 1, -1):
                end = s == k
                for width in range(1, d + 2 - s) if not end else [d + 1 - s]:
                    I, J = (i, i + width) if orient else (j - width, j)
                    L, R = (outer, not end) if orient else (not end, outer)
                    grant = (I % n == 0 or I < n < J) and k <= peak
                    x, y, b = (
                        rule(I, J, k + int(L) + int(R) - 1, 1 - int(L), int(R))
                        if not grant
                        else (0, 0, -1)
                    )
                    ch = (
                        -1
                        if end
                        else make(
                            (i + width if orient else i + k - 1) % n,
                            d - width - k + 1,
                            s - k,
                            not orient,
                            False,
                            min(s - k, left - 1) if left else 0,
                        )
                    )
                    edges.append((x, y, b, ch, k, width))
            name = len(self.paths)
            self.paths.append(edges)
            self.keys.append((i, d, s, orient, outer))
            return name

        self.roots = [
            make(i, n, t, o, True, limit) for i in range(n) for o in (False, True)
        ]
        self.stats = Counter()

    def prop(self, A, M):
        """Close difference inequalities and propagate forced wins and losses.

        A winning child and a losing parent imply failure of the supply test.
        If no edges change, prefer to split on a frequently used comparison.
        """
        size = len(A)
        N = len(self.paths)
        while True:
            self.stats["round"] += 1
            for k in range(size):
                z = A[k]
                for i, row in enumerate(A):
                    d = row[k]
                    for v, b in enumerate(z):
                        if row[v] > d + b:
                            row[v] = d + b
                            M[i][v] = self.mk(
                                (i, v, d + b), "sum", None, M[i][k], M[k][v]
                            )
                            if i == v:
                                return self.mk(None, "neg", None, M[i][v])
            wins = [None] * (N + 1)
            wins[-1] = ((), ())
            lost = [None] * N
            for i in self.roots:
                lost[i] = (i, (), ())
            for i, L in enumerate(self.paths):
                for x, y, b, c, k, w in L:
                    if wins[c] is not None and A[y][x] < -b:
                        seq, deps = wins[c]
                        wins[i] = (((k, w),) + seq, (M[y][x],) + deps)
                        break
            change = False
            force = []
            for i in reversed(range(N)):
                pre = lost[i]
                if pre is None:
                    continue
                orig, pseq, pdeps = pre
                if wins[i] is not None:
                    seq, deps = wins[i]
                    return self.mk(
                        None,
                        "route",
                        (self.keys[orig], pseq + seq, -1),
                        *(pdeps + deps),
                    )
                for x, y, b, c, k, w in self.paths[i]:
                    if A[x][y] <= b:
                        continue
                    if wins[c] is not None:
                        A[x][y] = b
                        seq, deps = wins[c]
                        M[x][y] = self.mk(
                            (x, y, b),
                            "route",
                            (self.keys[orig], pseq + ((k, w),) + seq, len(pseq)),
                            *(pdeps + deps),
                        )
                        change = True
                        if A[y][x] < -b:
                            return self.mk(None, "cross", None, M[x][y], M[y][x])
                    elif A[y][x] < -b:
                        if lost[c] is None or len(lost[c][1]) > len(pseq) + 1:
                            lost[c] = (orig, pseq + ((k, w),), pdeps + (M[y][x],))
                    else:
                        force.append((x, y, b, c))
            if not change:
                break
        # split failure of a rule vs some other rule
        cand = Counter()
        cache = {}

        def pick(c):
            if c in cache:
                return cache[c]
            out = []
            for x, y, b, d, k, w in self.paths[c]:
                if A[x][y] <= b:
                    continue
                if wins[d] is not None:
                    out.append((x, y, b))
                elif A[y][x] < -b:
                    out.extend(pick(d))
            cache[c] = out
            return out

        for x, y, b, c in force:
            v = pick(c)
            if v:
                cand[x, y, b] += len(v)
                cand.update(v)
        if not cand:
            cand.update((x, y, b) for x, y, b, c in force)
        if not cand:
            return False
        if self.gap or self.weighted:
            # Weight a comparison by both widths left after splitting.
            def weight(v):
                x, y, b = v
                left = A[x][y] - b
                right = A[y][x] + b + 1
                if self.weighted:
                    return cand[v] * left * left * right / (left + right) ** 2
                return cand[v] * left * right / (left + right)

            return max(cand, key=weight)
        return cand.most_common(1)[0][0]

    def mk(self, t, k, data=None, *deps):
        """Record a deduction and the branch assumptions it still needs."""
        if k == "assume":
            scope = frozenset([t])
        else:
            scope = frozenset().union(*(self.nodes[d][4] for d in deps))
        if k == "split":
            x, y, b = data
            if data not in self.nodes[deps[0]][4]:
                return deps[0]
            if (y, x, -b - 1) not in self.nodes[deps[1]][4]:
                return deps[1]
            scope = scope.difference([data, (y, x, -b - 1)])
        n = len(self.nodes)
        self.nodes.append((t, k, data, deps, scope))
        return n

    def solve(self, cap=5000):
        start = time.time()
        self.nodes = []

        def dfs(A, M, d):
            self.stats["nodes"] += 1
            self.stats["depth"] = max(d, self.stats["depth"])
            if self.stats["nodes"] > cap:
                raise TimeoutError
            s = self.prop(A, M)
            if isinstance(s, int):
                if s is False:
                    raise ValueError
                return s
            x, y, b = s
            C = [row.copy() for row in A]
            D = [row.copy() for row in M]
            C[x][y] = b
            D[x][y] = self.mk(s, "assume")
            l = dfs(C, D, d + 1)
            if s not in self.nodes[l][4]:
                return l
            A[y][x] = -b - 1
            M[y][x] = self.mk((y, x, -b - 1), "assume")
            r = dfs(A, M, d + 1)
            return self.mk(None, "split", s, l, r)

        A = [r.copy() for r in self.base]
        M = [
            [
                self.mk((i, j, b), "seed", self.labels.get((i, j, b)))
                for j, b in enumerate(row)
            ]
            for i, row in enumerate(A)
        ]
        try:
            root = dfs(A, M, 0)
        except (ValueError, TimeoutError):
            return None, self.stats
        self.root = root
        seen = set()

        def visit(i):
            if i in seen:
                return
            seen.add(i)
            for v in self.nodes[i][3]:
                visit(v)

        visit(root)
        assert not self.nodes[root][4]
        self.used = sorted(seen)
        self.stats.update(self.nodes[i][1] for i in seen)
        self.stats["steps"] = sum(
            len(self.nodes[i][2][1]) for i in seen if self.nodes[i][1] == "route"
        )
        return len(seen), self.stats, round(time.time() - start, 3)


def output(q, seed=None):
    lut = {i: k for k, i in enumerate(q.used)}
    openrefs = {}
    for i in q.used:
        t, k, data, deps, scope = q.nodes[i]
        ds = list(map(lut.get, deps))
        if t:
            x, y, b = t
            row = [x, y, 64 + b]
            assert b >= -64
        else:
            row = [99, 0, 0]
        refs = set().union(*(openrefs[d] for d in deps))
        if k == "seed":
            if x == y:
                assert b == 0
                row += [0]
            elif seed is not None:
                row += seed(data)
            elif data[2] == q.t:
                row += [5, data[0], x // q.n]
            elif b < 0 or (q.gap and x == 0 and y == q.n + q.gap - 1):
                row += [1]
            elif data[0] == data[1]:
                row += [2 + b, data[0]]
            else:
                assert data[0] == data[1] + 1
                row += [4, data[1]]
        elif k == "sum":
            row += [7] + ds
        elif k == "neg":
            row += [8] + ds
        elif k == "cross":
            row += [9] + ds
        elif k == "assume":
            row += [6]
            refs.add(i)
        elif k == "split":
            x, y, b = data
            ids = []
            for e, d in zip((data, (y, x, -1 - b)), deps):
                (v,) = [v for v in openrefs[d] if q.nodes[v][0] == e]
                ids.append(lut[v])
                refs.remove(v)
            row += [10] + ds + ids
        elif k == "route":
            (h, n, s, o, _), seq, pos = data
            row += [11, h, int(o)]
            it = iter(deps)
            for j, (take, w) in enumerate(seq):
                if j == pos:
                    ref = 1
                else:
                    d = next(it)
                    ref = 0 if q.nodes[d][0] == (0, 0, 0) else lut[d] + 2
                row += [take, w, ref]
        else:
            raise Exception(k)
        openrefs[i] = refs
        yield " ".join(map(str, row))
    assert not openrefs[q.root]


def module(n, a, h, cap=5000, weighted=False):
    q = Solver(n, a, 12, h)
    q.weighted = weighted
    res = q.solve(cap)
    print(res, flush=True)
    assert res[0]
    cert = "\n".join(output(q))
    return f"""module

public import SquareFold.NestedReplay

/-! Exclude a cleared group of size {h} at the first slot with {a} centers
and {n} midpoints. The trace expands to an ordinary Lean proof. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
variable {{X Y : ℕ → ℕ}}

set_option maxHeartbeats 32000000
set_option maxRecDepth 20000

theorem Wheel.noPeak{n}_{a}_{h} (p : Wheel X Y {n} {a} 11)
    (q : NoRoutes X Y (gain {n} 0 {h}) {n} 11) (mark : Y 0 + {h} ≤ X 1) : False := by
  have m : Proof.Le X Y {n} 1 {n} {64-h} := by
    simp only [Proof.Le,Proof.read,show ¬ {n} < {n} by decide,show 1 < {n} by decide,
      ite_true,ite_false,Nat.sub_self]
    omega
  nested_replay p q m "
{cert}
"

end SquareFold.Swing.Arcs
"""


def gap_module(n, a, count, cap=8000, weighted=False):
    q = Solver(n, a, 12, gap=count)
    q.weighted = weighted
    res = q.solve(cap)
    print(res, flush=True)
    assert res[0]
    cert = "\n".join(output(q))
    j = count - 1
    return f"""module

public import SquareFold.NestedFlat

/-! Exclude {count} represented midpoints in one gap at {a} centers
and {n} midpoints. All route supplies come from the two prefix rows. -/
@[expose] public section
namespace SquareFold.Swing.Arcs

set_option maxHeartbeats 32000000
set_option maxRecDepth 20000

theorem empty{n}_{a}_{count} : EmptyStop {n} {a} 11 {j} := by
  intro X Y p q mark
  have m : Proof.Le X Y {n} 0 {n+j} 64 := by
    norm_num [Proof.Le,Proof.read]
    exact mark
  nested_replay p q m "
{cert}
"

end SquareFold.Swing.Arcs
"""


gaps = [(13, 29, 6), (13, 30, 5), (14, 28, 5), (16, 27, 4)]


extra = [
    (15, 26, 8, 0),
    (14, 26, 10, 0),
    (14, 25, 0, 6),
    (14, 27, 7, 0),
    (15, 27, 5, 0),
    (15, 27, 0, 4),
    (14, 28, 0, 4),
    (14, 27, 0, 4),
    (15, 28, 0, 3),
    (14, 29, 0, 3),
]


def expanded(case):
    n, a, h, g = case
    assert bool(h) != bool(g)
    out = Path(f"SquareFold/NestedX{n}A{a}H{h}G{g}.lean")
    emit = module if h else gap_module
    print(out, flush=True)
    return out, emit(n, a, h or g, cap=50000, weighted=True)


if __name__ == "__main__":
    for case in extra:
        file, contents = expanded(case)
        file.write_text(contents)
    for n, a, g in gaps:
        Path(f"SquareFold/NestedGap{n}A{a}.lean").write_text(gap_module(n, a, g))
    for n, a, h in [(15, 27, 7), (14, 28, 7), (14, 29, 6)]:
        Path(f"SquareFold/Nested{n}A{a}.lean").write_text(module(n, a, h))

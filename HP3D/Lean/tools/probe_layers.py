"""Rejected shortcut, independent of all Lean certificates.
Can a specific menu of compact horizontal layers pay the signed
geometric price on the cyclic list 2^15 0^45? Exact integer test.
"""
from itertools import product

PARAMETERS = """
02031 11121 01032    12021 03031 11032    02032 12031 12121
12131 02042 03032    12032 13031 22121    12042 12132 03042
12142 13032 13141    13132 22132 12043    13042 23131 23032
13142 13052 03053    13152 13043 23042    23052 14142 13143
14052 23142 13053    14152 23152 14062    23053 14162 23143
14053 24052 24142    23153 14153 24062
"""
A, B = (0, 0), (0, 1)
PERIOD = [2]*15 + [0]*45


def shape(code):
    a, b, c, d, e = map(int, code)
    return {(x, y) for x in range(b+1) for y in range(-a, e+1) if -c <= x+y <= d}


def neighbors(v):
    x, y = v
    return {(x+1, y), (x-1, y), (x, y+1), (x, y-1), (x-1, y+1), (x+1, y-1)}


def profiles(s):
    graph = {v: neighbors(v) & s for v in s}
    ext = {v: neighbors(v) - s - {(-1, 0), (-1, 1)} for v in s}
    options = {}
    for u in s:
        for v in graph[u]:
            options[u, v] = [{p, q} for p in ext[u] & ext[v]
                             for q in neighbors(p) & (ext[u] | ext[v])
                             if (q[0]-p[0], q[1]-p[1]) in
                             [(v[0]-u[0], v[1]-u[1]), (u[0]-v[0], u[1]-v[1])]]
    # Only internal gaps count. The outgoing seam is unrestricted.
    words = set()
    for i, phase in product(range(60), range(2)):
        part = (PERIOD*2)[i:i+len(s)-1]
        words.add(tuple(reversed(part)) if phase else tuple(part))
    avail = set()

    def recurse(u, unused, path):
        if u == B:
            if unused:
                return
            for mask in words - avail:
                need = [opts for b, opts in zip(mask, path) if b]
                if all(need) and can_assign(need, set()):
                    avail.add(mask)
            return
        for v in graph[u] & unused:
            rest = unused - {v}
            # All future nonterminal vertices must still have two
            # neighbors among themselves, B and the new current vertex.
            if any(len(graph[w] & unused) < 2 for w in (graph[u] & rest) - {B}):
                continue
            recurse(v, rest, path + [options[u, v]])

    recurse(A, s - {A}, [])
    return avail


def can_assign(need, used):
    if not need:
        return True
    return any(not (p & used) and can_assign(need[1:], used | p) for p in need[0])


def cross(s, t):
    return max(sum((x+i, y+j) in s for x, y in t
                   for i, j in [(d, 0), (d+1, 0), (d, 1)]) for d in [0, -1])


def main():
    shapes = [shape(s) for s in PARAMETERS.split()]
    assert [len(s) for s in shapes] == [i for i in range(6, 23) for _ in range(3)]
    shapes.extend(set(product(range(k), range(2))) for k in range(4, 12))
    n = len(shapes)
    cost = [[5*(cross(s, t) + sum(len(neighbors(v) & t) for v in t)//2)
             - 21*len(t) for t in shapes] for s in shapes]
    moves = [[] for _ in range(120)]
    for j, s in enumerate(shapes):
        valid = profiles(s)
        for i, phase in product(range(60), range(2)):
            gaps = (PERIOD*2)[i:i+len(s)-1]
            if (tuple(reversed(gaps)) if phase else tuple(gaps)) in valid:
                moves[2*i+phase].append((j, 2*((i+len(s)) % 60) + 1-phase))

    def update(v):
        return [[max([0] + [cost[i][j] + v[y][j] for j, y in following])
                 for i in range(n)] for following in moves]

    v = [[0]*n for _ in moves]
    for _ in range(100):
        w = update(v)
        if w == v:
            break
        v = w
    assert update(v) == v
    edges = 0
    for x, following in enumerate(moves):
        for j, y in following:
            for i in range(n):
                assert cost[i][j] <= v[x][i] - v[y][j]
                edges += 1
    print(n, "shapes,", edges, "inequalities,", max(map(max, v)), "maximum potential")
    print("Verified 5*edges <= 21*h + maximum potential")
    target = 1116440*60-322820*15-130140-133920*15
    assert 5*target > 21*60*235040
    print("Required geometric edges per period in units of 1/235040:", target)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    main()

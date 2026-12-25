"""Exact HP folding with running time f(h) + O(n) in word operations. See SHELLS.md."""

from collections import deque
from functools import lru_cache
from itertools import chain, product

from fold import O, STEPS, diff, ladder, move, split

AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
DIRECT = tuple(sorted(STEPS))
FORWARD = tuple(step for step in DIRECT if step > O)
UNIT = tuple(tuple(s*c for c in u) for u in AXES for s in (1, -1))


def norm(p):
    return max(map(abs, p))


def radius(m):
    """Bound on the largest connector shell, where m counts retained letters."""
    return m*(2*m+1)+5*m+3


def threshold(m):
    """Minimum length in backbone STEPS of a gap classified as long here."""
    return 2*(2*m+1)**3+40*radius(m)+2


def blocks(word):
    """Keep H's, both chain ends and the interiors of the bounded gaps."""
    split(word)
    if not word:
        return []
    anchors = sorted({0, len(word)-1} | {i for i, c in enumerate(word) if c == 'H'})
    todo = sorted((j-i, i, j) for i, j in zip(anchors, anchors[1:]))
    m = len(anchors)
    cuts = []
    for length, i, j in todo:
        if length < threshold(m):
            m += length-1
        else:
            cuts.append((i, j))
    starts, stops = [0], []
    for i, j in sorted(cuts):
        stops.append(i+1)
        starts.append(j)
    return list(zip(starts, stops+[len(word)]))


def kernel(word):
    """Cap all cut gaps at the same bounded length, preserving the optimum."""
    intervals = blocks(word)
    if len(intervals) < 2:
        return word
    m = sum(b-a for a, b in intervals)
    return ('P'*(threshold(m)-1)).join(word[a:b] for a, b in intervals)


def arms(occupied, ends, m):
    """Unit-capacity vertex-disjoint paths from repeated endpoints to a cube boundary."""
    if not ends:
        return []
    # Each interior empty vertex p is split into (0,p) and (1,p).
    # Individual sources are integers and each starts at its own fixed endpoint.
    source, sink = -1, -2
    graph = {source: set(), sink: set()}
    residual = {source: set(), sink: set()}

    def arc(a, b):
        graph.setdefault(a, set()).add(b)
        residual.setdefault(a, set()).add(b)
        residual.setdefault(b, set())

    for j, p in enumerate(ends):
        arc(source, j)
        for step in DIRECT:
            v = move(p, step)
            if v not in occupied:
                arc(j, (0, v))
    for p in product(range(-m, m+1), repeat=3):
        if p in occupied:
            continue
        arc((0, p), (1, p))
        if norm(p) == m:
            arc((1, p), sink)
        else:
            for step in DIRECT:
                v = move(p, step)
                if v not in occupied:
                    arc((1, p), (0, v))

    for _ in ends:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b in residual[a]:
                if b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            return None
        b = sink
        while b != source:
            a = parent[b]
            residual[a].remove(b)
            residual[b].add(a)
            b = a

    out = []
    for j, p in enumerate(ends):
        seq = [p]
        node = j
        while node != sink:
            node, = graph[node]-residual[node]
            if node != sink and node[0] == 0:
                seq.append(node[1])
        out.append(seq)
    return out


def placements(indices, m):
    """Enumerate coordinates of all retained letters in a box, first letter fixed."""
    # The explicit stack also covers long bounded blocks without a recursion limit.
    def choices(i):
        if i == 0:
            return iter((O,))
        if indices[i] == indices[i-1]+1:
            return (move(path[-1], d) for d in DIRECT)
        other = (v for v in product(range(1-m, m), repeat=3) if v not in STEPS)
        return chain(DIRECT, other)

    path, used = [], set()
    stack = [choices(0)]
    while stack:
        p = next(stack[-1], None)
        if p is None:
            stack.pop()
            if path:
                used.remove(path.pop())
        elif p not in used and norm(p) < m:
            path.append(p)
            used.add(p)
            if len(path) == len(indices):
                yield dict(zip(indices, path))
                used.remove(path.pop())
            else:
                stack.append(choices(len(path)))


def component(word, intervals, ids, m):
    indices = [a for i in ids for a in range(*intervals[i])]
    ports = {(j, side): i for j in range(len(intervals)-1)
             for side, i in enumerate((intervals[j][1]-1, intervals[j+1][0]))
             if (j+side) in ids}
    hydrophobic = [i for i in indices if word[i] == 'H']
    best, witness = -1, None
    for path in placements(indices, m):
        sites = {path[i] for i in hydrophobic}
        value = sum((x+i, y+j, z+k) in sites for x, y, z in sites for i, j, k in FORWARD)
        if value <= best:
            continue
        routes = arms(set(path.values()), [path[i] for i in ports.values()], m)
        if routes is not None:
            best, witness = value, (path, dict(zip(ports, routes)))
            if best == len(sites)*(len(sites)-1)//2:
                break
    return best, witness


def assemble(word, intervals, m):
    """Stream partitions of blocks to keep the space bound linear in input length."""
    size = len(intervals)
    h = word.count('H')
    best = -1
    # Restricted growth strings index partitions by the order of first occurrence.
    labels = [0]*size
    while True:
        total, body, starts, centers = 0, {}, {}, {}
        for group in range(max(labels)+1):
            ids = {j for j, label in enumerate(labels) if label == group}
            value, witness = component(word, intervals, ids, m)
            if witness is None:
                break
            total += value
            path, paths = witness
            center = (group*(2*m+1),)*3
            body.update((i, move(p, center)) for i, p in path.items())
            for label, route in paths.items():
                starts[label] = [move(p, center) for p in route]
                centers[label] = center
        else:
            if total > best:
                best, result = total, (total, body, starts, centers)
                if best == h*(h-1)//2:
                    return result
        for j in range(size-1, 0, -1):
            if labels[j] <= max(labels[:j]):
                labels[j] += 1
                labels[j+1:] = [0]*(size-j-1)
                break
        else:
            assert best >= 0
            return result


def frame(a, b, r):
    """A simple route on the twelve edges of the cube."""
    parent = {a: None}
    queue = deque([a])
    while b not in parent:
        v = queue.popleft()
        for step in UNIT:
            p = move(v, step)
            if p not in parent and norm(p) == r and sum(abs(x) == r for x in p) >= 2:
                parent[p] = v
                queue.append(p)
    out = [b]
    while out[-1] != a:
        out.append(parent[out[-1]])
    return out[::-1]


def emit(seq, axis, target):
    p = seq[-1]
    u = 1 if target >= p[axis] else -1
    seq.extend(move(p, AXES[axis], u*i) for i in range(1, abs(target-p[axis])+1))


def connect(m, starts, centers, lengths):
    """Relocate ports into separate lanes. Realize every requested length in steps."""
    count = len(starts)
    B = m*(2*m+1)
    lanes = []
    for label, path in starts.items():
        tip = path[-1]
        local = diff(tip, centers[label])
        axis = next(j for j in range(3) if abs(local[j]) == m)
        sign = local[axis]//m
        lanes.append((tip[(axis+1) % 3], label, axis, sign))

    tips = {}
    for i, (_, label, axis, sign) in enumerate(sorted(lanes, reverse=True)):
        seq = starts[label].copy()
        across, along = (axis+1) % 3, (axis+2) % 3
        r = B+2*count+2+label[0]
        emit(seq, axis, sign*(B+count+1+i))
        emit(seq, across, B+count-i)
        emit(seq, axis, sign*r)
        port = len(seq)-1
        emit(seq, along, r)
        tips[label] = seq, port, move(O, AXES[axis], sign)

    for i, length in enumerate(lengths):
        left, port, step = tips[i, 0]
        right = tips[i, 1][0]
        edge = frame(left[-1], right[-1], norm(left[-1]))
        link = left+edge[1:]+right[-2::-1]
        extra = length+1-len(link)
        assert extra >= 2
        a, b = link[port:port+2]
        detour = ladder(extra, move(a, step), move(b, step), step)
        yield link[:port+1]+detour+link[port+1:]


def restore(intervals, m, body, starts, centers):
    lengths = [c-b+1 for (_, b), (c, _) in zip(intervals, intervals[1:])]
    out = [None]*intervals[-1][1]
    for i, p in body.items():
        out[i] = p
    for i, path in enumerate(connect(m, starts, centers, lengths)):
        j = intervals[i][1]-1
        assert path[0] == body[j] and path[-1] == body[j+lengths[i]]
        out[j+1:j+lengths[i]] = path[1:-1]
    return out


def resize(word, path, target):
    """Transfer any legal walk between strings with identical uncut blocks."""
    from fold import score
    score(word, path)
    old, intervals = blocks(word), blocks(target)
    if [word[a:b] for a, b in old] != [target[a:b] for a, b in intervals]:
        raise ValueError('Expected identical uncut blocks')
    if len(old) < 2:
        return list(path)
    m = sum(b-a for a, b in intervals)
    groups = {j: set() for j in range(len(old))}
    sites = {path[i]: j for j, (a, b) in enumerate(old) for i in range(a, b) if word[i] == 'H'}
    for p, j in sites.items():
        for step in DIRECT:
            k = sites.get(move(p, step))
            if k is not None:
                groups[j].add(k)

    body, starts, centers = {}, {}, {}
    todo = set(groups)
    while todo:
        first = min(todo)
        origin = path[old[first][0]]
        center = (len(body)*(2*m+1),)*3
        shift = diff(center, origin)
        queue = [first]
        while queue:
            j = queue.pop()
            if j not in todo:
                continue
            todo.remove(j)
            queue.extend(groups[j])
            a, b = old[j]
            body.update((intervals[j][0]+i-a, move(path[i], shift)) for i in range(a, b))
            for label, i, step in (((j-1, 1), a, -1), ((j, 0), b-1, 1)):
                if 0 <= label[0] < len(old)-1:
                    seq = [move(path[i], shift)]
                    while norm(diff(seq[-1], center)) < m:
                        i += step
                        seq.append(move(path[i], shift))
                    starts[label], centers[label] = seq, center
    return restore(intervals, m, body, starts, centers)


def exact(word):
    """Return an optimum walk. The finite search is intended for tiny retained cores."""
    intervals = blocks(word)
    if word.count('H') < 2:
        return [(i, 0, 0) for i in range(len(word))]
    m = sum(b-a for a, b in intervals)
    _, body, starts, centers = assemble(word, intervals, m)
    return restore(intervals, m, body, starts, centers)


def surface(h):
    """Ceiling of 6*h^(2/3), a lower bound on the lost geometric edges."""
    low, high = -1, 6*h
    while low+1 < high:
        k = (low+high)//2
        if k**3 >= 216*h*h:
            high = k
        else:
            low = k
    return high


@lru_cache(maxsize=1)
def _small_reference(word):
    """SEVENTY certifies its own score through 153 H's."""
    from fold import score
    import seventy
    return score(word, seventy.solve(word))


def passes(word, contacts, ratio=(1473, 2000)):
    """Fast branch of the all-length theorem. The fallback may be very expensive."""
    from contract import scan
    _, gs, _ = split(word)
    h = word.count('H')
    if h <= 153:
        a, b = ratio
        return 4*a <= 3*b and contacts >= _small_reference(word)
    g = sum(m > 0 for m in gs)
    r = sum(m > 0 and (not i or not gs[i-1]) for i, m in enumerate(gs))
    l = sum(m >= 2 for m in gs)
    upper = min((20*h-8-2*g-3*(r+l))//4, 5*h+1+g-surface(h))
    if 1000*len(scan(gs, False)) <= 51*h:
        return 4*contacts >= 3*upper
    a, b = ratio
    return b*contacts >= a*upper


def solve(word):
    """All lengths. See SHELLS.md for the non-practical worst-case constant."""
    import trio
    from fold import score
    candidate = trio.solve(word)
    return candidate if passes(word, score(word, candidate)) else exact(word)


if __name__ == '__main__':
    import sys
    from fold import score
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)

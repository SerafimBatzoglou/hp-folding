"""Sharp upper bound and exact octahedral HP families. See OCTAHEDRAL.md."""

from collections import Counter, defaultdict
from math import isqrt

import consistency
from fold import ladder, move, score, split
from shells import AXES, emit, frame, norm


def oblique(p):
    x, y, z = p
    return (x-y+z)//2, (x+y-z)//2, (-x+y+z)//2


def sign(x):
    return 1 if x >= 0 else -1


def surface(n):
    """All cubic sites on the octahedral surface, each with two marked edges."""
    if n < 4 or n % 2:
        raise ValueError('Use even n >= 4')
    for x in range(-n, n+1):
        width = n-abs(x)
        for y in range(-width, width+1):
            z = width-abs(y)
            for u in ([z, -z] if z else [0]):
                p = x, y, u
                s = tuple(map(sign, p))
                a = tuple(map(abs, p))
                active = [i for i in range(3) if p[i]]

                def out(i, j, direction=s):
                    return move(p, tuple(direction[k] if k in (i, j) else 0 for k in range(3)))

                if len(active) == 1:
                    i, = active
                    yield p, out(i, (i+1) % 3), out(i, (i+2) % 3)
                elif len(active) == 2:
                    i, j = active
                    k = 3-i-j
                    if min(a[i], a[j]) == 1:
                        # Assign the four adjacent edge sites cyclically at the corner.
                        major, minor = sorted(active, key=a.__getitem__, reverse=True)
                        turn = s[minor] if minor == (major+1) % 3 else -s[minor]
                        other = out(major, k, tuple(turn if l == k else s[l] for l in range(3)))
                    else:
                        toward = (s[1]*s[2], -s[0]*s[2], 1)[k]
                        other = out(k, int(k == 0),
                                    tuple(toward if l == k else s[l] for l in range(3)))
                    yield p, out(i, j), other
                elif a[:2] == (1, 1):
                    yield p, out(0, 2), out(1, 2)
                else:
                    yield p, out(0, 1), out(int(s[0]*s[1]*s[2] < 0), 2)


def inside(n):
    """Traverse the filled octahedron of radius n-2, ending on the positive x axis."""
    r = n-2
    i0 = j0 = 0
    for x in range(-r, r+1):
        a = r-abs(x)
        for t in range(a+1):
            i = a-t if i0 else t
            for d in range(a+1):
                j = a-d if j0 else d
                yield x, i+j-a, i-j
            j0 ^= 1
        i0 ^= 1


def components(n):
    """Cut two redundant edges and order the remaining marked paths."""
    start, finish = (n-2, 1, 1), (2-n, -1, 1)
    adj = defaultdict(list)
    for p, a, b in surface(n):
        for q in ([b] if p in (start, finish) else [a, b]):
            adj[p].append(q)
            adj[q].append(p)
    seen = set()

    def collect(x):
        nodes = []
        while x not in seen:
            seen.add(x)
            nodes.append(x)
            nxt = [v for v in adj[x] if v not in seen]
            if not nxt:
                break
            x, = nxt
        return nodes

    first = collect(start)
    last = collect(finish)[::-1]
    assert len(first) == len(last) == 2
    middle = [collect(x) for x in adj if len(adj[x]) == 1 and x not in seen]
    assert len(seen) == len(adj)
    return [first, *middle, last]


def bridges(n, paths, lengths=None):
    """Join successive white ends on separate shells, following SHELLS Section 3."""
    B = n//2+2
    tips = {}
    for t in range(len(paths)-1):
        for side, p in enumerate((paths[t][-1], paths[t+1][0])):
            ray = sign(p[0]), sign(p[1]), 0
            route = [oblique(p)]
            while norm(route[-1]) < B:
                p = move(p, ray)
                route.append(oblique(p))
            q = route[-1]
            axis = next(i for i in range(3) if abs(q[i]) == B)
            tips[t, side] = q[(axis+1) % 3], axis, sign(q[axis]), route
    M = len(tips)
    order = sorted(tips, key=lambda e: tips[e][0], reverse=True)
    ports = {}
    for j, label in enumerate(order):
        _, axis, direction, seq = tips[label]
        radius = B+2*M+2+label[0]
        emit(seq, axis, direction*(B+M+1+j))
        emit(seq, (axis+1) % 3, B+M-j)
        emit(seq, axis, direction*radius)
        ports[label] = len(seq)-1, tuple(direction*u for u in AXES[axis])
        emit(seq, (axis+2) % 3, radius)
    for t in range(len(paths)-1):
        left = tips[t, 0][-1]
        right = tips[t, 1][-1]
        rim = frame(left[-1], right[-1], norm(left[-1]))
        link = left+rim[1:]+right[-2::-1]
        if lengths is not None:
            more = lengths[t]-len(link)
            if more < 2:
                raise ValueError('Insufficient room to extend connector')
            i, step = ports[t, 0]
            a, b = link[i:i+2]
            link[i+1:i+1] = ladder(more, move(a, step), move(b, step), step)
        yield link[1:-1]


def build(n, paths, lengths=None):
    sites = list(map(oblique, inside(n)))
    word = ['H']*len(sites)
    links = bridges(n, paths, lengths)
    for i, path in enumerate(paths):
        if i:
            connector = next(links)
            sites.extend(connector)
            word.extend(['P']*len(connector))
        for point in path:
            sites.append(oblique(point))
            word.append('H' if sum(map(abs, point)) == n else 'P')
    return ''.join(word), sites


def construct(n):
    return build(n, components(n))


def minimum(n):
    """Sufficient P count for any long connector, in any order."""
    return 40*(n//2+4+5*(16*n-1))


def profile(n):
    """Multiplicity of the number of single-P gaps on each marked path."""
    if n < 4 or n % 2:
        raise ValueError('Use even n >= 4')
    if n == 4:
        return Counter({0: 62, 1: 2})
    return Counter({0: 8*n+24, 1: 4, n-4: 14, n-3: 6,
                    **{a: 8 for a in range(2, n-4)}})


def recognize(word):
    """Construct an optimum if the string has the profile of Section 5."""
    if not word or word[0] != 'H' or word[-1] != 'H':
        return None
    _, gaps, _ = split(word)
    g = sum(k > 0 for k in gaps)
    if g < 65:
        return None
    n = isqrt((g-1)//4)
    if n % 2 or g != 4*n*n+1:
        return None
    h = 1+n+sum(4*i*i for i in range(2, n+1, 2))
    if len(gaps) != h-1:
        return None
    reverse = gaps[0] != 0
    if reverse:
        gaps.reverse()
    parts, lengths = [0], []
    for k in gaps[-g:]:
        if k == 1:
            parts[-1] += 1
        elif k >= minimum(n):
            parts.append(0)
            lengths.append(k)
        else:
            return None
    if parts[0] or parts[-1] or Counter(parts) != profile(n):
        return None
    paths = components(n)
    bins = defaultdict(list)
    for path in paths[1:-1]:
        bins[len(path)//2-1].append(path)
    ordered = [paths[0]]+[bins[a].pop() for a in parts[1:-1]]+[paths[-1]]
    text, walk = build(n, ordered, lengths)
    assert text == (word[::-1] if reverse else word)
    return walk[::-1] if reverse else walk


def upper(word):
    h, g, r, long = consistency.stats(word)
    if h <= 1:
        return 0
    return min(consistency.upper(word), (20*h-14-2*g-3*(long+r))//4)


def fast(word):
    path = recognize(word)
    return path if path is not None else consistency.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    ratio = (3, 4) if consistency.covered(word) else (7403, 10000)
    if ratio[1]*value >= ratio[0]*upper(word) or consistency.passes(word, value, ratio):
        return path
    return consistency.shells.exact(word)

"""Full mixed catalogue with arbitrary H relabeling. See RETAINED.md."""

from functools import cache
import sys

from fold import diff, score, STEPS
import lookahead
import ports
import shells
import subsequence

N = 723
LOSS = 116


@cache
def catalogue():
    """All SWITCH masks and the short steps in the ARCHES witnesses."""
    result = []
    for j, (k, _, words, _) in enumerate(lookahead.catalogue()):
        masks = sorted(words)
        if j >= 113:
            path, lanes = lookahead.layer(j, 0, 0, ())
            for t, (a, b, lane) in enumerate(zip(path, path[1:], lanes)):
                if lane and diff(b, a) in STEPS:
                    masks += [m ^ (1 << t) for m in masks]
        result.append((k, tuple(masks)))
    return result


@cache
def trie():
    """Share the calculation of the earliest possible end of each run."""
    nodes = {(): 0}
    children, labels = [[]], [[]]
    for j, (k, words) in enumerate(catalogue()):
        for bits in words:
            runs = [1]
            for a in range(k-1):
                if bits >> a & 1:
                    runs.append(0)
                runs[-1] += 1
            route = ()
            for size in runs:
                new = route+(size,)
                if new not in nodes:
                    children[nodes[route]].append((size, len(nodes)))
                    nodes[new] = len(nodes)
                    children.append([])
                    labels.append([])
                route = new
            labels[nodes[route]].append(j)
    return children, labels


def starts(positions):
    """For each H rank, find the next run of each required length."""
    h = len(positions)
    span = [0]*h
    row = [h]*25
    after = [row]*(h+2)
    for t in reversed(range(h)):
        span[t] = 1
        if t+1 < h and positions[t+1] == positions[t]+1:
            span[t] += span[t+1]
        row = row.copy()
        for k in range(1, min(24, span[t])+1):
            row[k] = t
        after[t] = row
    return span, after


def placements(positions, index, t, trace=False):
    """Run assignments from fixed start t. Each yields the next unused rank."""
    span, after = index
    children, labels = trie()
    h = len(positions)
    stack = [(v, t+k, 0, ((t, t+k),) if trace else ())
             for k, v in children[0] if span[t] >= k]
    while stack:
        v, end, count, path = stack.pop()
        if labels[v]:
            yield labels[v], end, count, path
        if end < h and children[v]:
            first = end+(positions[end] == positions[end-1]+1)
            nxt = after[first]
            for k, child in children[v]:
                start = nxt[k]
                if start < h:
                    stack.append((child, start+k, count+1,
                                  path+((start, start+k),) if trace else ()))


@cache
def columns(size, growth=False, *, count=N, credit=lookahead.credit):
    """Pack one integer lane per predecessor. A zero multiplier forbids a join."""
    groups = []
    for p in range(2):
        group = []
        for j in range(count):
            pay = credit(p, j, True) if growth else credit(p, j)
            assert len(pay) == count
            legal = [b for b in pay if b != 255]
            base = int.from_bytes(b''.join((b if b != 255 else 0).to_bytes(size, 'little')
                                           for b in pay), 'little')
            mask = int.from_bytes(b''.join(int(b != 255).to_bytes(size, 'little')
                                           for b in pay), 'little')
            group.append((min(legal) if 255 not in pay else -1, max(legal), base, mask))
        groups.append(group)
    return groups


def maximum(a, b, high, shift):
    """Exact parallel maxima on unsigned lanes with a reserved top bit."""
    marks = ((a | high)-b) & high
    return b ^ ((a ^ b) & (marks-(marks >> shift)))


def enter(options, group, high, shift):
    """Max over next rows, for every possible preceding shape at once."""
    top = max((value+lo for value, (lo, _, _, _) in zip(options, group)
               if value and lo >= 0), default=0)
    result = 0
    for value, (_, hi, base, mask) in zip(options, group):
        if value and value+hi >= top:
            result = maximum(result, base+mask*value, high, shift)
    return result


def layer(positions, index, need, lower, *, growth=False, moves=placements, triples=None,
          count=N, credit=lookahead.credit, unit=1, bridge_credit=None):
    """Suffix values. Zero denotes impossible. A finite entry stores one plus score."""
    if triples is not None and need:
        raise ValueError("Three-level moves require the unrestricted recursion")
    h = len(positions)
    assert unit in (1, 2)
    size = max(2, ((175*unit*h+4).bit_length()+8)//8)
    shift = 8*size-1
    ones = ((1 << (8*size*count))-1)//((1 << (8*size))-1)
    high = ones << shift
    group = columns(size, count=count, credit=credit)
    extended = columns(size, True, count=count, credit=credit) if growth else group
    if size in (2, 4, 8) and sys.byteorder == 'little':
        fmt = {2: 'H', 4: 'I', 8: 'Q'}[size]
        def unpack(value):
            return memoryview(value.to_bytes(size*count, 'little')).cast(fmt)
    else:
        def unpack(value):
            raw = value.to_bytes(size*count, 'little')
            return [int.from_bytes(raw[i:i+size], 'little') for i in range(0, len(raw), size)]
    end = unpack(ones if not need else 0)
    values = [(end, end)]*(h+1)
    later = [0, 0]
    suffix = lower if need else values
    following = None
    for t in reversed(range(h-3*max(1, need)+1)):
        a, b = [0]*count, [0]*count
        for rows, u, internal, _ in moves(positions, index, t):
            if h-u < 3*(need-1):
                continue
            left, right = suffix[u]
            for j in rows:
                x, y = right[j]+unit*internal, left[j]+unit*internal
                if x > a[j]:
                    a[j] = x
                if y > b[j]:
                    b[j] = y
        if triples is not None:
            # A three-level move, like a single row, changes the phase.
            for p, options in enumerate((a, b)):
                for u, first, marked, internal in triples.get((t, p), ()):
                    v = suffix[u][1-p][marked[-1]]+internal
                    options[first] = max(options[first], v)
        gap = t == 0 or positions[t] > positions[t-1]+1
        extra = bridge_credit(positions, t) if following and t and bridge_credit else None
        pair = []
        for p, options in enumerate((a, b)):
            raw = enter(options, extended[p], high, shift)
            old = later[p]
            later[p] = maximum(old, raw+unit*ones, high, shift)
            if growth and p and not gap:
                raw = enter(options, group[p], high, shift)
            at = later[p] if gap else maximum(old, raw, high, shift)
            if extra is not None:
                # The immediately following start skips exactly one H.
                # A longer skip does not inherit this payment.
                special = columns(size, True, count=count, credit=extra)
                fixed = enter(following[p], special[p], high, shift)
                at = maximum(at, fixed+unit*ones, high, shift)
            pair.append(unpack(at))
        if bridge_credit:
            following = (a, b)
        values[t] = pair
    return values


def trace(positions, index, layers, *, growth=False, moves=placements, triples=None,
          credit=lookahead.credit, unit=1, bridge_credit=None):
    """Recover one optimum by reevaluating the choices on the path."""
    need, t, p, i = len(layers)-1, 0, 0, 0
    rows, kept = [], []
    optimum = layers[need][0][0][0]-1-unit
    while (target := layers[need][t][p][i]) > 1:
        nxt = max(0, need-1)
        selected = None
        for s in range(t, len(positions)):
            bridge = int(s > t or t == 0 or positions[t] > positions[t-1]+1)
            extra = bridge_credit(positions, t) if t and s == t+1 and bridge_credit else None
            entry = extra or credit
            if triples is not None:
                for u, first, marked, internal in triples.get((s, p), ()):
                    rest = layers[0][u][1-p][marked[-1]]
                    b = entry(p, first, bool(growth and bridge))[i]
                    if b != 255 and rest+b+internal+unit*bridge == target:
                        selected = marked
                        break
                if selected:
                    break
            for choices, u, internal, runs in moves(positions, index, s, True):
                for j in choices:
                    b = (entry(p, j, True) if growth and bridge else entry(p, j))[i]
                    rest = layers[nxt][u][1-p][j]
                    if rest and b != 255 and rest+b+unit*(internal+bridge) == target:
                        break
                else:
                    continue
                break
            else:
                continue
            break
        else:
            raise RuntimeError('Missing maximizing row')
        if selected:
            rows.extend(selected)
            kept.extend(positions[s:u])
            t, p, i = u, 1-p, selected[-1]
            continue
        rows.append(j)
        for start, stop in runs:
            kept.extend(positions[start:stop])
        t, p, i, need = u, 1-p, j, nxt
    return optimum, rows, kept


def plan(word):
    positions = [i for i, c in enumerate(word) if c == 'H']
    if len(positions) < 24:
        return None
    index = starts(positions)
    layers = [layer(positions, index, 0, None)]
    result = trace(positions, index, layers)
    if len(result[1]) >= 8:
        return result
    for n in range(1, 9):
        layers.append(layer(positions, index, n, layers[-1]))
    return trace(positions, index, layers)


def best(word):
    if word.count('H') < 24:
        return None
    return max(((plan(word), False), (plan(word[::-1]), True)), key=lambda a: a[0][0])


def direct(word, choice=None):
    if choice is None:
        choice = best(word)
    return subsequence.direct(word, choice)


def sufficient(word):
    h, g, r, long = subsequence.stats(word)
    choice = best(word)
    upper = (20*h-8-2*g-3*r-3*long)//4
    return choice is not None and 4*(choice[0][0]-LOSS) >= 3*upper


def guarded(word):
    """Keep the two arms outside the retained H's. Both ends are free for SCALES."""
    positions = [t for t, a in enumerate(word) if a == 'H']
    if len(positions) < 2*ports.GUARD+24:
        raise ValueError('Need 224 H sites for the guarded candidate')
    a, b = positions[ports.GUARD], positions[-ports.GUARD-1]
    _, rows, kept = plan(word[a:b+1])
    gs = [y-x-1 for x, y in zip(kept, kept[1:])]
    rows = rows+[0]*((3-len(rows)) % 4)
    points, lanes = lookahead.build(gs, rows)
    middle = [points[0]]
    for m, lane, end in zip(gs, lanes, points[1:]):
        middle.extend(ports.detour(m, lane))
        middle.append(end)

    def arm(site, count, sign):
        x, y, z = site
        return ([(x, y, z-i) for i in range(1, z+2)]
                +[(x+sign*i, y, -1) for i in range(1, count-z)])

    left = arm(middle[0], a+kept[0], -1)
    right = arm(middle[-1], len(word)-1-a-kept[-1], 1)
    return [(z, y, x) for x, y, z in left[::-1]+middle+right]


@cache
def prices():
    from pathlib import Path
    path = Path(__file__).with_name('retained_guarantees.txt')
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def residual(j, z, u):
    """Scale is 48 per contact. Period inequalities cover unbounded runs."""
    if z < 2 or u < 1:
        raise ValueError('Expected at least two zeros and one positive')
    if z > 156:
        z = 121+(z-121) % 36
    pairs = max(0, (u-22)//6)
    return prices()[155*j+z-2][u-6*pairs-1]+84*pairs


LOSSES = (1348, 1446, 1612, 1711)


def groups(word):
    """Pairs of zero-run and positive-run lengths, then the trailing zero count."""
    from fold import split
    _, gs, _ = split(word)
    result, z, u = [], 0, 0
    for gap in gs:
        if gap:
            u += 1
        else:
            if u:
                result.append((z, u))
                z, u = 0, 0
            z += 1
    if u:
        result.append((z, u))
        z = 0
    return result, z, sum(gap >= 2 for gap in gs)


def margins(word):
    """Yield group count, total slack before end costs, slack after all costs."""
    runs, tail, long = groups(word)
    if not runs:
        return
    r = len(runs)
    for threshold in (2, 8, 9, 13):
        blocks, waste = [], 0
        for z, u in runs:
            if blocks and z < threshold:
                blocks[-1][1] += u
                waste += z
            else:
                blocks.append([z, u])
        first = blocks[0][0]
        for width in {first, max(13, first)}:
            if width < 2:
                continue
            blocks[0][0] = width
            trim = 104*(6*(width > first)+8*(tail > 0))+96*(width > first)
            for j, end in enumerate(LOSSES):
                pay = sum(residual(j, z, u) for z, u in blocks)
                pay += 27*(long+r-len(blocks))-180*waste
                yield r, pay, pay-end-5676-48*trim


def covered(word):
    return (any(5*pay >= r for r, pay, _ in margins(word))
            or any(thirteen(s) is not None for s in (word, word[::-1])))


def thirteen(word):
    """Slack from the 26-site template on variable groups of mean length at most 16."""
    runs, tail, long = groups(word)
    n = len(runs)
    g = sum(u for z, u in runs)
    if n and not tail and g <= 16*n and all(z == 13 and u >= 13 for z, u in runs):
        return 877*n-54*g+9*long-2388
    return None


def finite(word):
    """Sufficient three-quarter test for the direct strip without optimizing."""
    return (any((v := thirteen(s)) is not None and v >= 0 for s in (word, word[::-1]))
            or (word.count('H') >= 273 and any(net >= 0 for _, _, net in margins(word))))


def block(word, w, t):
    import contour
    return max((contour.block(word, w, t), guarded(word)), key=lambda q: score(word, q))


def improve(word, path):
    import vacancy
    return vacancy.improve(word, path, lambda s, w, t: direct(s), block)


def fast(word):
    import flank
    path = subsequence.fast(word)
    if shells.passes(word, score(word, path), (3, 4)):
        return path
    h, _, r, _ = subsequence.stats(word)
    if h >= 154*r+545:
        return max((path, flank.flank(word)), key=lambda q: score(word, q))
    if h >= 24:
        path = max((path, direct(word)), key=lambda q: score(word, q))
    if not shells.passes(word, score(word, path), (3, 4)) and h >= 512:
        path = improve(word, path)
    return path


def solve(word):
    """As in ONE_STRIP, the exact fallback can be very expensive."""
    candidate = fast(word)
    three = covered(word) or subsequence.one_strip.covered(*subsequence.one_strip.counts(word))
    if shells.passes(word, score(word, candidate), (3, 4) if three else (37, 50)):
        return candidate
    return shells.exact(word)

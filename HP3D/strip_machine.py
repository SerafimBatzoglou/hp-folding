"""A bounded-memory exact transducer for the WIDENING objective."""

from collections import defaultdict, deque
from fractions import Fraction as F
from struct import Struct

import retained

SPAN = 57
N = retained.N
READ = Struct('<'+'H'*N)
BIAS = 8192
ONES = (65536**N-1)//65535
HIGH = ONES*32768
EMPTY = ((), ((0, (0, 0, 0, 0)),))


def unpack(v):
    return READ.unpack(v.to_bytes(2*N, 'little'))


def advance(state, bit):
    """Prepend an H with the given outgoing flag. Return new state and M increment."""
    if bit not in (0, 1):
        raise ValueError('Expected a binary flag')
    tail, history = state
    bits = (bit,)+tail
    h = len(history)
    positions = [0]
    for x in bits[:h-1]:
        positions.append(positions[-1]+1+x)
    current = history[0][1]
    # An immediate skip makes the next bridge positive.
    skip = [BIAS*ONES-current[p+2] for p in (0, 1)]
    if h < 3:
        return (bits, ((0, current),)+history), 0

    options = [[0]*N for p in (0, 1)]
    rest = {}
    for labels, u, c, _ in retained.placements(positions, retained.starts(positions), 0):
        if u not in rest:
            delta, values = history[u-1]
            idx = 2*bits[u-1]
            rest[u] = delta, unpack(values[idx+1]), unpack(values[idx])
        delta, left, right = rest[u]
        gain = BIAS+c-delta
        for j in labels:
            options[0][j] = max(options[0][j], gain-left[j])
            options[1][j] = max(options[1][j], gain-right[j])
    packed = []
    for bridge in (0, 1):
        columns = retained.columns(2, True) if bridge else retained.columns(2)
        for p in (0, 1):
            start = retained.enter(options[p], columns[p], HIGH, 15)
            packed.append(retained.maximum(skip[p], start+bridge*ONES, HIGH, 15))
    high = max(max(unpack(x)) for x in packed[2:])
    increase = high-BIAS
    values = tuple(high*ONES-x for x in packed)
    if not 0 <= increase <= 104:
        raise ArithmeticError('Bad height increment')
    keep = tuple((d+increase, a) for d, a in history[:SPAN-1])
    return (bits[:SPAN-1], ((0, values),)+keep), increase


ROOT = advance(EMPTY, 0)[0]


def value(flags):
    """Exact relaxed optimum, including empty and one-flag words."""
    state = ROOT
    height = 0
    for flag in reversed(flags):
        state, inc = advance(state, int(flag))
        height += inc
    return max(0, height-(state[1][0][1][2] & 65535)-1)


def cycle(flags):
    """Exact limiting objective per copy, transient and return length in copies."""
    if not flags:
        raise ValueError('Give a nonempty period')
    seq = tuple(map(int, flags[::-1]))
    seen = {}
    step = height = 0
    state = ROOT
    while state not in seen:
        seen[state] = step, height
        for bit in seq:
            state, increment = advance(state, bit)
            height += increment
        step += 1
    first, initial = seen[state]
    return F(height-initial, step-first), first, step-first


def price(flags, row):
    """For a repeated binary word return the slack of the two-direction mean."""
    k, a, b, c, d = row
    text = ''.join(map(str, flags))
    n = len(text)
    g = text.count('1')
    r = (text+text[0]).count('01')
    triples = sum((text*3).startswith('111', i) for i in range(n))
    left, right = cycle(text)[0], cycle(text[::-1])[0]
    return k*(left+right)/2+a*n+b*g+c*r+d*triples


def discover(start=ROOT, step=advance, bound=None):
    """Enumerate the reachable one-direction machine. Raises at a resource bound."""
    ids = {start: 0}
    pending = deque([start])
    out = []
    while pending:
        state = pending.popleft()
        line = []
        for bit in (0, 1):
            target, change = step(state, bit)
            if target not in ids:
                if bound is not None and len(ids) >= bound:
                    raise RuntimeError('State bound reached, no conclusion')
                ids[target] = len(ids)
                pending.append(target)
            line.append((ids[target], change))
        out.append(line)
    return out


def product_graph(machine, row):
    """Forward/backward product, trimmed to paths from an initial to a final."""
    k, a, b, c, d = row
    back = defaultdict(list)
    for i, edges in enumerate(machine):
        for bit, (target, pay) in enumerate(edges):
            back[target, bit].append((i, pay))
    nodes = set(range(len(machine)))
    reachable = {(0, j, 0) for j in nodes}
    forward = defaultdict(list)
    reverse = defaultdict(list)
    pending = deque(reachable)
    while pending:
        x = pending.popleft()
        i, j, run = x
        for bit, (ii, gain) in enumerate(machine[i]):
            next_run = min(2, run+1) if bit else 0
            local = a+bit*(b+c*(run == 0)+d*(run == 2))
            for jj, other in back[j, bit]:
                y = ii, jj, next_run
                forward[x].append((y, k*(gain+other)+2*local, bit))
                reverse[y].append(x)
                if y not in reachable:
                    pending.append(y)
                    reachable.add(y)
    keep = {x for x in reachable if x[1] == 0}
    pending = deque(keep)
    while pending:
        for x in reverse[pending.popleft()]:
            if x not in keep:
                keep.add(x)
                pending.append(x)
    return {x: [e for e in forward[x] if e[0] in keep] for x in keep}


def decide(machine, row):
    """Return (True, potential) or (False, negative cyclic bit string)."""
    graph = product_graph(machine, row)
    dist = dict.fromkeys(graph, 0)
    prev = {}
    for _ in graph:
        changed = None
        for x, edges in graph.items():
            for y, cost, bit in edges:
                if dist[x]+cost < dist[y]:
                    dist[y] = dist[x]+cost
                    prev[y] = x, bit, cost
                    changed = y
        if changed is None:
            return True, dist
    x = changed
    for _ in graph:
        x = prev[x][0]
    first, total, bits = x, 0, []
    while True:
        x, bit, cost = prev[x]
        bits.append(str(bit))
        total += cost
        if x == first:
            break
    if total >= 0:
        raise ArithmeticError('Expected a negative cycle')
    return False, ''.join(reversed(bits))

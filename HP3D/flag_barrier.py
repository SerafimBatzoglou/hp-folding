"""Upper potentials and tight cycles on the entire 723-shape retained strip."""

import lookahead
import retained

if not __debug__:
    raise RuntimeError('Use assertions')

CASES = [('0'*8+'1'*12, 68), ('11110010000000000000000000001001111110101010111', 160)]


def menu(bits):
    """Earliest one-past-end for every literal row word at each residue."""
    m = len(bits)
    span = [next(z for z in range(1, m+1) if bits[(i+z-1)%m]) for i in range(m)]
    assert all(span)
    nxt = []
    for k in range(1, 25):
        nxt.append([next((t for t in range(m) if span[(i+t)%m] >= k), None) for i in range(m)])

    out = [[] for _ in bits]
    for j, (k, masks) in enumerate(retained.catalogue()):
        for mask in masks:
            starts = [0]+[i+1 for i in range(k-1) if mask >> i & 1]+[k]
            sizes = [b-a for a, b in zip(starts, starts[1:])]
            for t in range(m):
                if span[t] < sizes[0]:
                    continue
                u = t+sizes[0]
                for a in sizes[1:]:
                    i = u+1-bits[(u-1)%m]
                    d = nxt[a-1][i%m]
                    if d is None:
                        break
                    u = i+d+a
                else:
                    out[t].append((j, u, len(sizes)-1))
    return out


def options(bits, pay, paths, potential, t, p):
    """Dominant continuation before counting entry credit, with a witness."""
    m = len(bits)
    result = [None]*723
    for j, u, c in paths[t]:
        for wait in (0, 1):
            v = u+wait
            bridge = max(wait, bits[(u-1)%m])
            gain = c+bridge+potential[v%m][1-p][j]-(v*pay//m-t*pay//m)
            if result[j] is None or gain > result[j][0]:
                result[j] = gain, v, c+bridge
    return result


def prove(s, pay):
    bits = tuple(map(int, s))
    m = len(bits)
    paths = menu(bits)
    # Compare the independent mask scan against the retained optimizer's
    # trie. Each new run waits at most one whole period.
    from collections import Counter
    positions = [0]
    for i in range(10*m+32):
        positions.append(positions[-1]+1+bits[i%m])
    index = retained.starts(positions)
    for t in range(m):
        other = Counter((j, u, c) for labels, u, c, _ in retained.placements(positions, index, t)
                        for j in labels)
        assert Counter(paths[t]) == other
    potential = [[[0]*723 for p in range(2)] for t in bits]
    group = retained.columns(2)
    high = (65536**723-1)//65535*32768
    # Search with packed lanes. The proof below does not rely on packing.
    for iteration in range(80):
        changed = False
        for t in reversed(range(m)):
            for p in (0, 1):
                opts = options(bits, pay, paths, potential, t, p)
                raw = retained.enter([1000+o[0] if o else 0 for o in opts], group[p], high, 15)
                a = potential[t][p]
                b = potential[(t+1)%m][p]
                w = (t+1)*pay//m-t*pay//m
                for i in range(723):
                    z = max(b[i]-w, ((raw >> (16*i)) & 65535)-1000)
                    if z > a[i]:
                        a[i] = z
                        changed = True
        if not changed:
            break
    else:
        raise ValueError('No potential found')

    # Unpacked scalar proof at every state. Record a tight outgoing choice
    # whenever possible. A repeated state on a tight path proves attainability.
    maximum = max(max(v) for pair in potential for v in pair)
    tight = {}
    for t in range(m):
        for p in (0, 1):
            a = potential[t][p]
            w = (t+1)*pay//m-t*pay//m
            for i, v in enumerate(potential[(t+1)%m][p]):
                assert a[i] >= v-w
                if a[i] == v-w:
                    tight[t, p, i] = (t+1)%m, p, i, 1, 0
            for j, opt in enumerate(options(bits, pay, paths, potential, t, p)):
                if opt is None:
                    continue
                gain, u, c = opt
                for i, b in enumerate(lookahead.credit(p, j)):
                    if b == 255:
                        continue
                    assert a[i] >= b+gain
                    if a[i] == b+gain:
                        tight[t, p, i] = u%m, 1-p, j, u-t, b+c

    done = set()
    for state in tight:
        if state in done:
            continue
        prev = {}
        length = score = 0
        while state not in done and state in tight:
            prev[state] = length, score
            done.add(state)
            i, j, k, d, reward = tight[state]
            length += d
            score += reward
            state = i, j, k
        if state in prev:
            length -= prev[state][0]
            score -= prev[state][1]
            assert length > 0 and length%m == 0 and pay*length == m*score
            print(m, pay, 'potential', maximum, 'cycle', length, score, flush=True)
            return True
    print(m, pay, 'potential', maximum, 'upper only', flush=True)
    return False


if __name__ == '__main__':
    for s, pay in CASES:
        assert any([prove(s, pay), prove(s[::-1], pay)])

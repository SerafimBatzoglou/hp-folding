"""Exact cyclic upper and lower certificates with growth and arbitrary skips."""

from collections import Counter

import flag_barrier
import lookahead
import retained

if not __debug__:
    raise RuntimeError('Enable assertions')

WORD = '000000000000000001011111101010111111101'


def prove(word, pay, *, supplement=None, witness=None, triples=None, crossing=None,
          upper_only=False):
    if not isinstance(pay, int):
        raise ValueError('Repeat the period to make the price integral')
    bits = tuple(map(int, word))
    m = len(bits)
    menus = flag_barrier.menu(bits)
    n = retained.N
    # Cross-check the run decomposition with the implementation's trie.
    positions = [0]
    for i in range(10*m+32):
        positions.append(positions[-1]+1+bits[i % m])
    index = retained.starts(positions)
    for t in range(m):
        other = Counter((j, u, c) for labels, u, c, _ in retained.placements(positions, index, t)
                        for j in labels)
        assert Counter(menus[t]) == other
        if supplement is not None:
            extra = list(supplement(bits, t))
            assert all(0 <= j < n and t < u and 0 <= c <= 28 for j, u, c in extra)
            menus[t].extend(extra)

    def charge(t, u):
        return u*pay//m-t*pay//m

    def state(t, p, skipped):
        return t % m, p, bool(skipped or bits[(t-1) % m])

    potential = {(t, p, bit): [0]*n for t in range(m) for p in range(2)
                 for bit in range(bits[t-1], 2)}
    ones = (65536**n-1)//65535
    high = ones*32768
    both = retained.columns(2), retained.columns(2, True)
    jumps = [[list(triples(bits, t)) if triples else [], []] for t in range(m)]
    if crossing is not None:
        for t in range(m):
            for p, j, last, u, c in crossing(bits, t):
                jumps[t][p].append((j, last, u, c))

    def options(t, p):
        out = [None]*n
        for j, u, c in menus[t]:
            dest = state(u, 1-p, False)
            val = c-charge(t, u)+potential[dest][j]
            if out[j] is None or val > out[j][0]:
                out[j] = val, u, c, dest, j
        for j, last, u, c in jumps[t][p]:
            dest = state(u, 1-p, False)
            val = c-charge(t, u)+potential[dest][last]
            if out[j] is None or val >= out[j][0]:
                out[j] = val, u, c, dest, last
        return out

    # Packed search only. No packed operation in the proof below.
    for sweep in range(100):
        changed = False
        for t in reversed(range(m)):
            for p in (0, 1):
                opt = options(t, p)
                after = potential[state(t+1, p, True)]
                for bit in range(bits[t-1], 2):
                    lane = retained.enter([q[0]+1000 if q else 0 for q in opt], both[bit][p], high, 15)
                    target = potential[t, p, bit]
                    for i in range(n):
                        new = max(after[i]-charge(t, t+1), ((lane >> (16*i)) & 65535)-1000+bit)
                        if new > target[i]:
                            target[i] = new
                            changed = True
        if not changed:
            break
    else:
        raise ValueError('No potential found')

    # Check each predecessor and every legal next shape, maximizing over
    # every internal mask before adding the mask-independent entry credit.
    tight = {}
    for (t, p, bit), height in potential.items():
        skip = state(t+1, p, True)
        for i, a in enumerate(potential[skip]):
            value = a-charge(t, t+1)
            assert height[i] >= value
            if height[i] == value:
                tight[t, p, bit, i] = (*skip, i), 1, 0
        for j, opt in enumerate(options(t, p)):
            if opt is None:
                continue
            gain, u, c, dest, last = opt
            for i, b in enumerate(lookahead.credit(p, j, bool(bit))):
                if b == 255:
                    continue
                value = b+bit+gain
                assert height[i] >= value
                if height[i] == value:
                    tight[t, p, bit, i] = (*dest, last), u-t, b+bit+c

    if upper_only:
        assert witness is None
        result = len(potential)*n, max(map(max, potential.values())), pay
        print('States, maximum and upper bound', result, flush=True)
        return result
    if witness is not None:
        # Ties can lead to a sink of height zero. Check the prescribed
        # cycle even if its edges lost the tie-break above.
        t, rows = witness
        start = t
        assert rows and not len(rows) % 2
        i = rows[-1][0]
        value = 0
        for r, move in enumerate(rows):
            j, d = move[:2]
            x, p, bit = state(t, r % 2, False)
            if len(move) == 3:
                assert r < len(rows)-1
                last = move[2]
                c = max(c for a, b, u, c in jumps[x][p] if (a, b, u) == (j, last, x+d))
            else:
                assert len(move) == 2
                last = j
                c = max(c for a, u, c in menus[x] if a == j and u == x+d)
            b = lookahead.credit(p, j, bit)[i]
            assert b != 255
            end = state(t+d, 1-p, False)
            assert potential[x, p, bit][i]+charge(x, x+d) == potential[end][last]+b+bit+c
            value += b+bit+c
            t += d
            i = last
        assert t-start == m and value == pay
        result = len(potential)*n, max(map(max, potential.values())), m, value
        print('States, maximum, tight length and reward', result, flush=True)
        return result
    done = set()
    for initial in tight:
        pos = initial
        steps = {}
        d = reward = 0
        while pos in tight and pos not in done:
            done.add(pos)
            steps[pos] = d, reward
            pos, jump, value = tight[pos]
            d += jump
            reward += value
        if pos in steps:
            d -= steps[pos][0]
            reward -= steps[pos][1]
            assert d > 0 and d % m == 0 and reward*m == pay*d
            result = len(potential)*n, max(map(max, potential.values())), d, reward
            print('States, maximum, tight length and reward', result, flush=True)
            return result
    raise AssertionError('No tight cycle')


if __name__ == '__main__':
    prove(WORD, 131)
    prove(WORD[::-1], 131)

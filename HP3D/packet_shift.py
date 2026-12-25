"""Shear six interfaces of a fourteen-level strip. See RIGID_LAYERS.md."""

from fold import score, split, STEPS, diff, move, gap
import lookahead
import rigid_layers
import shells
import tube_rows as old
from tube_rows import RATIO, passes, upper

PACKET = (2, 0, 0, 1, 64, 81, 72, 2, 0, 0, 1, 79, 72, 66)
EXAMPLE = '011111111111011110000000000000000000000011111'
CUTS = (1, 4, 6, 8, 11, 13)


def accepts(bits, *, priced=True):
    """The last bit of a packet is the outgoing bridge."""
    if len(bits) != 90:
        return False
    if priced and 22*bits.count('1')+9*bits.count('01') < 857:
        return False
    at = 0
    for j in PACKET:
        k, _, allowed, _ = lookahead.catalogue()[j]
        if int(bits[at:at+k-1][::-1], 2) not in allowed:
            return False
        at += k
    return True


def bonus(gaps, offset, n):
    """Minimum additional geometric edges apart from the two end pieces."""
    def odd(j):
        return sum(gaps[i] % 2 for i in range(offset+j, offset+90*n, 90))
    return 3*max(0, odd(44)-odd(68))+max(0, n-odd(22)-odd(89))


def match(word):
    """Certify a concatenation, allowing incomplete blocks at both ends."""
    gaps = split(word)[1]
    bits = ''.join('1' if x else '0' for x in gaps)
    price = 22*bits.count('1')+9*('0'+bits).count('01')+9*sum(x >= 2 for x in gaps)
    for reverse, s in enumerate((bits, bits[::-1])):
        lengths = gaps[::-1] if reverse else gaps
        for offset in range(min(90, len(s)-89)):
            n = (len(s)-offset)//90
            whole = 90*(price+16*bonus(lengths, offset, n)) >= 857*(len(bits)+1)
            if all(accepts(s[j:j+90], priced=not whole) for j in range(offset, offset+90*n, 90)):
                return bool(reverse), offset, n
    return None


def displacement(z):
    t, r = divmod(z, 14)
    return 6*t+sum(r >= cut for cut in CUTS)


def shift(p):
    x, y, z = p
    return x-displacement(z), y, z


def assemble(word, offset, n):
    """Take 2t+1 full packets and the first five rows of the next one."""
    if n < 2:
        raise ValueError('Use at least two complete packets')
    t = (n-2)//2
    h = 180*t+113
    kept = [i for i, a in enumerate(word) if a == 'H'][offset:offset+h]
    rows = PACKET*(2*t+1)+PACKET[:5]
    gaps = [b-a-1 for a, b in zip(kept, kept[1:])]
    points, lanes = lookahead.build(gaps, rows)
    mid = [shift(points[0])]
    for a, b, length, lane in zip(points, points[1:], gaps, lanes):
        p, q = mid[-1], shift(b)
        if length:
            if a[2] != b[2] and displacement(a[2]) != displacement(b[2]):
                u = lane[3]
                left, right = move(p, u), move(q, u)
                one = left if diff(left, q) in STEPS else right
                mid.extend(gap(length, one, left, right, u))
            else:
                mid.extend(gap(length, *map(shift, lane[:3]), lane[3]))
        mid.append(q)
    left, right = mid[0], mid[-1]
    before = [(left[0], left[1], z) for z in range(-kept[0], 0)]
    after = [(right[0], right[1], -z) for z in range(1, len(word)-kept[-1])]
    return before+mid+after


def direct(word, data=None, *, optimize=True):
    if data is None:
        data = match(word)
    if data is None:
        raise ValueError('No compatible decomposition')
    rev, start, count = data
    s = word[::-1] if rev else word
    walk = assemble(s, start, count)
    moved = rigid_layers.optimize(s, walk) if optimize else walk
    return moved[::-1] if rev else moved


def covered(word):
    return match(word) is not None or old.covered(word)


def fast(word):
    """Retain the earlier guarantees, then improve any remaining failures."""
    data = match(word)
    trial = None
    if data is not None and data[2] >= 2:
        trial = direct(word, data)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = old.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        path = trial
    if not passes(word, score(word, path), (3, 4)):
        path = rigid_layers.refine(word, path)
    return path


def solve(word):
    path = fast(word)
    v = score(word, path)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return path
    return shells.exact(word)

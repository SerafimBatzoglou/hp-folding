"""Polynomial two-arm dynamic program for ordinary square HP folding."""

from functools import lru_cache
import concentration
import open_cycle
import reset_gap
import junction_bonus
import solid_caps
import marked_inserts
import target_counts
from adjacent import adjacent
from bilateral import candidate as bilateral
from swing import improve as swing_improve
from unit_switch import candidate as unit_switch
from long_entry import candidate as long_entry
from restore_centers import candidate as restore_centers
from coupled_marks import candidate as coupled_marks
from switch_ends import candidate as switch_ends
from flag_pairs import candidate as flag_pairs
from matched_edges import candidate as matched_edges
from repack import improve as repack_improve
from dimers import dimers
from capacity import capacity
from bridge import candidate as bridge
from carry import candidate as carry
from surrogate import candidate as surrogate
from hook_pairs import candidate as hook_pairs
from selection import improve
from paired import improve as paired_improve
from cluster_pairs import improve as cluster_improve
from dense_partners import improve as dense_improve
from mixed_partners import improve as mixed_improve
from spare_partners import improve as spare_improve
from paired_neighbors import improve as neighbor_improve
from turn_pair import improve as turn_improve
from side import improve as side_improve
from discount import improve as discount_improve
from sparse import ceiling
from chain import chain
from sublist import sublist
from sync_arms import synced
from turns import turns
from pivot import candidate as pivot
from priced import candidate as priced
from run_groups import reflected_groups
from weighted import weighted
from three_runs import three_runs
from segments import segments
from two_runs import two_runs
from mixed_runs import mixed_runs
from reflect_runs import reflect_runs
from run_slides import candidate as run_slides
from ten import improve as ten_improve
from rails import triple
from ledger import ledger
from expand import expand
from marked import marked
from gap_product import opposite as opposite_marked
from bundles import bundled
from offset import offset
from stagger import stagger, applicable
from strip import switch, link, zig, reflect, mixed, cap, score


def edges(sites):
    return sum(((x + 1, y) in sites) + ((x, y + 1) in sites) for x, y in sites)


@lru_cache(maxsize=30000)
def end_score(s):
    return edges({v for c, v in zip(s, [(0, 0)] + cap(len(s) - 1)) if c == "H"})


def gain(a, b, m):
    # The incoming rung is the only old edge counted here.
    hs = {(0, 0), (1, 0)}
    for s, p in ((a, m.left), (b, m.right)):
        hs.update(v for c, v in zip(s, p) if c == "H")
    return edges(hs) - 1


def moves(s, i, j, f):
    def next_h(a, sign, k=1):
        return [t for t in range(2, j - i, 2) if s[a + sign * t] == "H"][:k]

    a = next_h(i, 1, 2)
    b = next_h(j, -1, 2)
    x = next((t for t in range(1, j - i, 2) if s[i + t] == "H"), j - i)
    y = next((t for t in range(1, j - i, 2) if s[j - t] == "H"), j - i)
    if x + y < j - i and (min(x, y) >= 3 or ((x == 1 or f & 1) and (y == 1 or f & 2))):
        yield switch(x, y)
    if not a or not b or a[0] + b[0] >= j - i:
        return
    d, e = a[0], b[0]
    yield link(d, e, f)
    if f & 2 and (f & 1 or d == 2):
        yield zig(d, e)
    if f & 1 and (f & 2 or e == 2):
        yield reflect(zig(e, d))
    if d > 2 and e == 2 and len(b) > 1 and d + b[1] < j - i:
        yield mixed(d, b[1] - 2)
    if e > 2 and d == 2 and len(a) > 1 and e + a[1] < j - i:
        yield reflect(mixed(e, a[1] - 2))


def solve(word, cycle=True):
    assert set(word) <= set("HP")
    n = len(word)
    ring = word + "P" * (n % 2)
    N = len(ring)
    s = ring * 2
    dp = {}
    top = -1
    start = None
    for length in range(1, N, 2):
        for i in range(N if cycle else max(0, n - length)):
            j = i + length
            if s[i] != "H" or s[j] != "H":
                continue
            base = end_score(s[i : j + 1]) - 1
            for f in range(4):
                best, choice = base, None
                for m in moves(s, i, j, f):
                    x, y = i + len(m.left), j - len(m.right)
                    v = (
                        gain(s[i + 1 : x + 1], s[y:j][::-1], m)
                        + dp[x % N, y - x, m.free][0]
                    )
                    if v > best:
                        best, choice = v, m
                dp[i, length, f] = best, choice
            if cycle:
                u = end_score(s[j : i + N + 1])
            else:
                u = sum(s[i - t] == s[j + t] == "H" for t in range(min(i + 1, n - j)))
            # Both slots are free at either kind of start.
            value = dp[i, length, 3][0]
            if u + value > top:
                top = u + value
                start = i, j
    if start is None:
        return [(i, 0) for i in range(n)]
    i, j = start
    out = [None] * N
    if cycle:
        for k, (x, y) in enumerate([(0, 0)] + cap(i + N - j)):
            out[(i - k) % N] = (x, -y)
    else:
        for k in range(i + 1):
            out[i - k] = (0, -k)
        for k in range(j, n):
            out[k] = (1, j - k)
    X = Y = 0
    f = 3
    while True:
        m = dp[i % N, j - i, f][1]
        if m is None:
            break
        for x, y in m.left:
            i += 1
            out[i % N] = (X + x, Y + y)
        for x, y in m.right:
            j -= 1
            out[j % N] = (X + x, Y + y)
        X, Y = out[i % N]
        f = m.free
    for k, (x, y) in enumerate(cap(j - i), 1):
        out[(i + k) % N] = (X + x, Y + y)
    result = out[:n]
    actual = score(word, result)
    assert top <= actual + sum(a == b == "H" for a, b in zip(word, word[1:]))
    return result


def best(word):
    rails = triple(word)
    if rails is not None and word[0] == word[-1] == "P":
        return rails
    candidates = [
        adjacent(word),
        capacity(word),
        chain(word, extended=True),
        sublist(word),
        synced(word),
        turns(word),
        pivot(word),
        priced(word),
        reflected_groups(word),
        weighted(word),
        reflect_runs(word),
        ledger(word),
        expand(word),
        marked(word, hooks=True),
        bundled(word),
        offset(word),
        solve(word, False),
        solve(word, True),
    ]
    hooked = hook_pairs(word)
    if hooked is not None:
        candidates.append(hooked)
    pair_walk = bridge(word)
    if pair_walk is not None:
        candidates.append(pair_walk)
    carried = carry(word)
    if carried is not None:
        candidates.append(carried)
    bonus = surrogate(word)
    if bonus is not None:
        candidates.append(bonus)
    three_walk = three_runs(word)
    if three_walk is not None:
        candidates.append(three_walk)
    two_walk = two_runs(word)
    if two_walk is not None:
        candidates.append(two_walk)
    segment_walk = segments(word)
    if segment_walk is not None:
        candidates.append(segment_walk)
    mixed_walk = mixed_runs(word)
    if mixed_walk is not None:
        candidates.append(mixed_walk)
    if rails is not None:
        candidates.append(rails)
    if "HHH" not in word and "HPH" not in word:
        candidates.append(dimers(word))
    elif applicable(word):
        candidates.append(stagger(word))
    winner = max(candidates, key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, opposite_marked(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word) and solid_caps.dense(word):
        winner = max((winner, solid_caps.fold(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, reset_gap.candidate(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, junction_bonus.candidate(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = paired_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = cluster_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = dense_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = mixed_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = spare_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = neighbor_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = turn_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = side_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = discount_improve(word, winner)
        if "HH" not in word and 8 * score(word, winner) < 3 * ceiling(word):
            winner = max((winner, run_slides(word)[1]), key=lambda v: score(word, v))
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = ten_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = max((winner, bilateral(word)), key=lambda v: score(word, v))
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = swing_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = repack_improve(word, winner)
        if 8 * score(word, winner) < 3 * ceiling(word):
            winner = max((winner, unit_switch(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, long_entry(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, restore_centers(word)), key=lambda v: score(word, v))
    if "HH" in word and 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, coupled_marks(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, switch_ends(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, flag_pairs(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        winner = max((winner, matched_edges(word)), key=lambda v: score(word, v))
    if open_cycle.applicable(word) and 104*score(word, winner) < 35*(word.count("H")+1):
        winner = max((winner, open_cycle.candidate(word)), key=lambda v: score(word, v))
    if 8 * score(word, winner) < 3 * ceiling(word):
        request = target_counts.request(word)
        if request is not None and score(word,winner)<request[1]:
            winner = max((winner, matched_edges(word,request=request)), key=lambda v: score(word, v))
    if 104*score(word,winner)<35*ceiling(word):
        m,M = sorted((word[::2].count("H"),word[1::2].count("H")))
        if (m,M) in marked_inserts.SIZES:
            want = (2*m+2)//3+1
            winner = max((winner, marked_inserts.candidate(word)), key=lambda v: score(word,v))
            if score(word,winner)<want:
                full = matched_edges(word,request=(M,want))
                winner = max((winner,full),key=lambda v:score(word,v))
    return concentration.improve(word,winner)

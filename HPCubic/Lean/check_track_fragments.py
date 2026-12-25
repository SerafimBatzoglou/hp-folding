"""Replay physical word timing and owner clipping for every cut of each test pair."""
from collections import Counter
from itertools import product

from check_calendar import fields
from check_cut_grid import words
from check_intervals import times
from check_row_opt import fixed_rules, offers, run
import cyclic
import tiles


def physical(keep, parity, rev, period):
    oriented = [period-t for t in reversed(keep)] if rev else keep
    ranks, codes = tiles.row(oriented, parity)
    atoms = [c + 10*(b-a >= 4 or (c == 0 and oriented[b]-oriented[a] > 2))
             for a, b, c in zip(ranks[:-1], ranks[1:], codes, strict=True)]
    return tuple(atoms), [oriented[r] for r in ranks]


def independent(l, h, w, rules):
    # A suffix DP run directly on the offers. The last catalogue
    # entry wins fee ties. Use the longest width on a total-price tie.
    n = len(w)
    dp = [(0, [])]*(n+1)
    for i in reversed(range(n)):
        for j in range(i+1, n+1):
            choices = offers(l, h, w[i:j], rules)
            order = sorted(t for t in choices if t <= 8) + [t for t in choices if t > 8]
            tag = max(reversed(order), key=choices.get)
            price = choices[tag]
            score = price + dp[j][0]
            if score >= dp[i][0]:
                dp[i] = score, [(j-i, tag, price)] + dp[j][1]
    return dp[0][1]


def plans(samples):
    rows = {}
    requests = set()
    for word in samples:
        keep = cyclic.retain_turns(word)
        period = len(word)+2+len(word)%2
        for o, rev in product(range(2), repeat=2):
            w, ts = physical(keep, o, rev, period)
            rows[word, o, rev] = w, ts
            requests.update(product(range(2), range(2), [w]))
    requests = sorted(requests)
    lines = run("CheckFragmentOpt", "".join(" ".join(map(str, [l, h, *w]))+"\n"
                                      for l, h, w in requests))
    rules, _ = fixed_rules()
    answers = {}
    for key, line in zip(requests, lines, strict=True):
        it = iter(map(int, line.split()))
        answers[key] = list(zip(it, it, it, strict=True))
        assert answers[key] == independent(*key, rules), key
    return rows, answers


def slots(word, o, rev, w, ts, actions, recipes):
    dates = []
    info = {}
    period = len(word)+2+len(word)%2
    base = 0
    for owner, (size, tag, _) in enumerate(actions):
        a, b, direct, pad, deleted = recipes[tag]
        start = len(dates)
        for j in range(size):
            if j in deleted:
                continue
            tick = ts[base+j]
            date = period-tick if rev else tick
            bonus = b*(j == a) + direct*(j == size-1)
            assert word[date] == "H" and date % 2 == o
            info[date] = owner, tick, bonus, False
            dates.append(date)
        base += size
        if pad and ts[base]-ts[base-1] > 2:
            tick = ts[base-1]+2
            date = period-tick if rev else tick
            info[date] = owner, tick, 0, True
            dates.append(date)
        for date in dates[start:]:
            info[date] += (start, len(dates), tag)
    assert base == len(w)
    end = period-ts[-1] if rev else ts[-1]
    info[end] = (len(actions), ts[-1], 0, False, len(dates), len(dates)+1, 0)
    dates.append(end)
    assert sorted(info, reverse=rev) == dates
    return rev, dates, info


def check(word, row, track, counts):
    rev, dates, info = row
    n = len(track)
    P = len(word)+2+len(word)%2
    counts["tracks"] += 1
    runs = [0]
    wraps = False
    due = [0]
    for j, (x, y) in enumerate(zip(track, track[1:])):
        i = dates.index(x)
        assert dates[(i+1) % len(dates)] == y
        wraps |= i+1 == len(dates)
        due.append(due[-1]+info[x][2]*(0 < j < n-3))
        if info[x][0] != info[y][0] and j+1 < n-1:
            runs.append(j+1)
    runs.append(n-1)
    counts["wraps"] += wraps
    for a, z in zip(runs, runs[1:]):
        if due[a] == due[z]:
            continue
        counts["positive"] += 1
        counts["on wrapping tracks"] += wraps
        counts["reverse"] += rev
        _, origin, _, _, lo, hi, tag = info[track[a]]
        assert tag
        i = dates.index(track[a])
        j = i+z-a
        assert lo <= i < j <= hi < len(dates)
        assert i == lo or a == 0
        assert j == hi or z == n-1
        assert track[a:z+1] == dates[i:j+1]
        counts["left clips"] += i > lo
        counts["right clips"] += j < hi
        counts["with dummies"] += any(info[x][3] for x in dates[i:j+1])
        counts["reverse to zero"] += rev and track[z] == 0
        assert due[z]-due[a] == sum(info[dates[k]][2] for k in range(i, j)
                                    if 0 < a+k-i and a+k-i+3 < n)
        step = -1 if rev else 1
        for x in track[a:z+1]:
            assert (step*(x-track[a])) % P == info[x][1]-origin
        for k in range(info[track[z]][1]-origin+1):
            raw = (track[a]+step*k) % P
            finite = P-(origin+k) if rev else origin+k
            assert raw == finite and 0 <= finite < len(word)
            counts["letters"] += 1


def adversarial():
    # Separate long runs on the two sides. This exposes one edited
    # row in a wide window and makes its clips reachable at actual cuts.
    for middle in [(2, 2, 2, 6), (1, 1, 5, 6), (4, 10, 10, 10, 10, 1), (10, 2, 10)]:
        ts = times((0,)*8 + middle*2 + (0,)*9)
        missing_odd = sum(1-2*(t % 2) for t in ts)
        ts += [ts[-1]+2*i+1 for i in range(missing_odd)]
        yield "".join("H" if i in ts else "P" for i in range(ts[-1]+1))


def main():
    samples = [*words(), *adversarial()]
    rows, answers = plans(samples)
    recipes = fields()
    counts = Counter()
    for word in samples:
        choices = [[], []]
        for o, rev, l, h in product(range(2), repeat=4):
            w, ts = rows[word, o, rev]
            choices[o].append(slots(word, o, rev, w, ts, answers[l, h, w], recipes))
        for pair in product(*choices):
            cal = sorted(pair[0][1]+pair[1][1])
            q = len(pair[1][1])
            counts["pairs"] += 1
            for j in range(len(cal)):
                counts["cuts"] += 1
                circ = cal[j:]+cal[:j]
                windows = [[t for t in circ[:q] if not t % 2], [t for t in circ[q:] if t % 2]]
                m = len(windows[0])
                assert len(windows[1]) == m
                if m < 5:
                    continue
                n = (m-3)//2
                for x, row in zip(windows, pair, strict=True):
                    for track in (x[:n], x[-n:]):
                        check(word, row, track[::-1] if row[0] else track, counts)
    print("words", len(samples), "optimizer runs", len(answers), dict(counts))
    assert all(counts[k] for k in ("reverse to zero", "right clips", "left clips",
                                  "on wrapping tracks", "with dummies"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()

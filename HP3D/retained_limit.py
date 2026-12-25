"""Adversarial test for the 532-form comparison using all retained H choices."""

from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import forced_ratio as fr
import forced_replay
import group_strip
import skip_strip
from coupled_checks import observations, totals
from shortcut_ratio import tighten

if not __debug__:
    raise RuntimeError("Use assertions")

ROOT = Path(__file__).resolve().parent
PART = '0'*19+'101222221010010122222101'
VARIANT = PART[:19]+'2'+PART[20:]
GAPS = list(map(int, VARIANT*2+PART))
FLAGS = [int(x > 0) for x in GAPS[:43]]


def point():
    assert len(GAPS) == 129 and [int(x > 0) for x in GAPS] == FLAGS*3
    for gaps in (GAPS, GAPS[::-1]):
        counts = totals(observations(gaps*3)[129:258])
        assert counts == (129, 54, 18, 30, 2, 48, 0, 0, 34, 32), counts
    y = [F(a, b) for a, b in zip(
        (1, 30, 56, 18, 2, 24, 1680, 1344, 0, 432, 2016, 0, 0, 0, 96, 435, 435, 0),
        (1, *([129]*5), *([129**2]*4), 129**3, 1, 1, 1, 129**2, 129, 129, 1),
        strict=True)]
    spec = (None, 75000, ((710, 274, 82), (736, 350, 109), (704, 243, 192),
                         (712, 272, 112), *skip_strip.RATES[1:], *group_strip.RATES))
    box = [(a, a) for a in y[1:6]]
    assert tighten(box) == box
    assert all(l <= a <= u for a, (l, u) in zip(y[6:], fr.LIMITS, strict=True))
    table, _ = fr.program(box, contour=True)
    e, _, m, r, v, _, _, _, V, *_, q, diff = fr.BASIS
    table.append(2*r-v)
    for a, b, c in spec[2]:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    table.extend((r+v-diff-2*V/y[2], 2*v-diff-2*V/y[2]))
    assert len(table) == 532
    u = 5*129-27-F(3*50, 4)-F(57*32-69*18-12*54, 8500)
    assert u == F(1233579, 2125) and 435/u == F(308125, 411193) < F(3, 4)
    gap = y[16]-3*u/(4*129)
    for j, row in enumerate(table):
        slack = sum(a*b for a, b in zip(row, y, strict=True))
        assert slack >= 0, (j, slack)
        rem = forced_replay.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=spec,
                                     coupled=True, consistency=True)
        assert rem == gap-slack, j
    print('All 532 forms twice, gap', gap, 'ratio', 435/u, flush=True)


def verify(program, data, masks, credit, gaps):
    flags = [int(x > 0) for x in gaps]
    assert len(gaps) == 43
    txt = ' '.join(map(str, flags))+'\n'+data
    rows = run([program], input=txt, check=True, text=True, stdout=-1).stdout.splitlines()
    assert len(rows) == 43*4
    label = {}
    for a, row in enumerate(rows):
        values = list(map(int, row.split()))
        assert len(values) == 723 and min(values) >= 0
        label[a//4, a//2 % 2, a % 2] = values
    # Actual chain indices instead of a mask compression table. For each
    # positive step try all starts of its next run in chronological order.
    pos = [0]
    for m in gaps*12:
        pos.append(pos[-1]+m+1)

    def span(t, pattern):
        start = t
        run_start = 0
        for i in range(len(pattern)+1):
            if i < len(pattern) and not pattern[i]:
                continue
            width = i-run_start
            if run_start == 0:
                if pos[start+width]-pos[start] != width:
                    return
            else:
                last = start
                for u in range(last+1, last+45):
                    if pos[u]>=pos[last]+2 and pos[u+width]-pos[u]==width:
                        start = u
                        break
                else:
                    return
            start += width
            run_start = i+1
        return start+1-t

    fit = transitions = 0
    for t in range(43):
        moves = []
        for j in range(723):
            choices = [(d, sum(pattern)) for pattern in masks[j]
                       if (d := span(t, pattern)) is not None]
            fit += len(choices)
            if choices:
                moves.append((j, choices))
        for p in (0, 1):
            unpaid, paid = label[t, p, 0], label[t, p, 1]
            skip = label[(t+1) % 43, p, 1]
            minpay = []
            for x, y, z in zip(unpaid, paid, skip, strict=True):
                assert y >= x >= z-145
                minpay.append(min(x-43*flags[t-1], y-43))
            for j, choices in moves:
                best = max(43*c-145*d+label[(t+d) % 43, 1-p, 0][j] for d, c in choices)
                for i, b in enumerate(credit[p][j]):
                    if b >= 0:
                        transitions += 1
                        assert minpay[i] >= best+43*b, (t, p, i, j)
    print('Patterns', fit, 'columns expanded', transitions, 'maximum',
          max(max(v) for v in label.values()), 'start', label[0, 0, 0][0], flush=True)
    return label


def replay():
    import retained_checks
    data, masks, credit = retained_checks.geometry()
    scratch = ROOT/'.scratch'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        program = Path(tmp)/'prices'
        run(['clang++', '-std=c++17', '-O3', '-Wall', '-Wextra',
             ROOT/'retained_limit.cpp', '-o', program], check=True)
        for s, start, price in ((PART, 40, 43), (PART[::-1], 21, 94)):
            gaps = list(map(int, s))
            label = verify(program, data, masks, credit, gaps)
            assert label[0, 0, 0][0] == price
            # A tight cycle with no skips.
            sequence = (31, 36, 41, 0, 0, 0, 0, 0)
            t, total = start, 0
            for i, j in enumerate(sequence):
                k = len(next(iter(masks[j])))+1
                flags = tuple(int(gaps[u % 43] > 0) for u in range(t, t+k))
                assert flags[:-1] in masks[j]
                b = credit[i % 2][j][sequence[i-1]]
                assert b >= 0
                total += b+sum(flags)
                t += k
            assert t == start+43 and total == 145
            print('Tight cycle from', start, total, flush=True)


if __name__ == '__main__':
    point()
    replay()

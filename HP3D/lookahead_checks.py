"""Independent geometry, integer prices, physical folds and exact dual replay."""

from functools import cache
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import arches
import arches_checks
import forced_ratio
import forced_replay
import lookahead as alg
import ports_checks as bends
import scales
import switches
import window_checks
from arches_checks import BAR, hits
from fold import score
from patterns import crossing, edges, fcc
from pivot import turn
from walk_checks import DELTAS, audit

if not __debug__:
    raise RuntimeError('Use assertions')

ROOT = Path(__file__).resolve().parent


def witnesses():
    # The two older audits use the original unbounded ladders.
    window_checks.catalogue()
    _, constant = arches_checks.geometry()
    assert constant == 359
    # Check all turned routes including ARCHES and the ten longer caps.
    bends.geometry()
    for j in arches.MOVES:
        for p in (0, 1):
            data = arches.layer(j, p, 0)
            for path, specs in (data, bends.reflect(*data)):
                bends.witness(path, specs, None, True)
                bends.stats['oriented arches'] += 1
    for x, k in product((2, 3), range(15, 25)):
        a, b = (x, 0, 4), (2, 1, 4)
        path, lanes = turn(a, b, k, 5)
        bends.witness([a]+path+[b], lanes)
        for spec in (lanes[0], lanes[-1]):
            assert all(z != 4 or (y in (0, 1) and xx >= 3) or xx == 64
                       for xx, y, z in bends.trace(spec))
        bends.stats['caps'] += 1
    print('Combined port audit', dict(bends.stats), flush=True)


def geometry(*, growth=False, model=alg):
    # Reconstruct masks from the earlier witnesses, including suffix lanes.
    n = len(model.catalogue())
    shapes, index, ids, table = [], {}, [[], []], [str(n)]
    assert len(switches.shapes()) == 113 and n == (723 if model is alg else 736)
    for j, (k, w, masks, phases) in enumerate(model.catalogue()):
        if j < 113:
            width, h, paths = switches.shapes()[j]
            assert width == w and len(h) == k
            assert masks == set(paths) | switches.switches().get(j, set())
        for p in (0, 1):
            gaps = [(min(masks) >> b) & 1 for b in range(k-1)]
            path, lanes = model.layer(j, p, 0, gaps)
            if j >= 113:
                assert masks == {sum(1 << l for l, s in enumerate(lanes) if s)}
            assert k == len(set(path)) == len(path) == len(lanes)+1
            assert {x for x, y, z in path if y == 0} == set(range(w))
            assert all(y <= 0 and z == 0 for x, y, z in path)
            q = tuple(sorted(set(path)-set(BAR)))
            assert frozenset(q) == phases[p]
            if q not in index:
                index[q] = len(shapes)
                shapes.append(q)
            ids[p].append(index[q])
        table.append(' '.join(map(str, [k, w, len(masks), *sorted(masks)])))

    assert not shapes[0] and ids[0][0] == ids[1][0] == 0
    widths = [3+int((3, 0, 0) in q) for q in shapes]
    base = [8-len(q)+edges(BAR+q)-9+crossing(BAR, q)+crossing(q, BAR) for q in shapes]
    assert max(crossing(BAR, q) for q in shapes) == 3
    assert max(crossing(q, BAR) for q in shapes) == 1
    upper = [{fcc((x, y, 1)) for x, y, z in q} for q in shapes]
    mat = []
    for q in shapes:
        neighbors = [{(x+a, y+b, z+c) for a, b, c in DELTAS} for x, y, z in map(fcc, q)]
        mat.append([sum(len(t & u) for t in neighbors) for u in upper])
    for p in (0, 1):
        for j, b in enumerate(ids[p]):
            column = [-1 if p and widths[a] < widths[b] and not growth else base[b]+mat[a][b]
                      for a in ids[1-p]]
            actual = model.credit(p, j, True) if growth else model.credit(p, j)
            assert actual == bytes(i if i >= 0 else 255 for i in column)
            table.append(' '.join(map(str, column)))

    # Maximize the ARCHES cap loss over the enlarged set of extras.
    losses = {}
    for t in sorted({len(q)+3 for q in shapes}):
        cap, _ = turn((2, 0, 0), (2, 1, 0), t, 1)
        assert turn((3, 0, 0), (2, 1, 0), t, 1)[0] == cap
        before = [crossing(q, BAR)-hits(q, cap) for q in shapes]
        after = [crossing(BAR, q)-hits([(2-x, 1-y, z) for x, y, z in q], cap)
                 for q in shapes]
        losses[t] = max(
            base[j]+t + max(mat[i][j]+a for i, a in enumerate(before) if growth or widths[i] >= widths[j])
            + max(mat[j][i]+a for i, a in enumerate(after))
            for j, q in enumerate(shapes) if len(q)+3 == t)-edges(tuple(cap))-hits(BAR, cap)

    deletion = []
    for d in range(12):
        lost = [(x if z % 2 == 0 else 2-x, 1, z) for i in range(d) for z, x in [divmod(i, 3)]]
        fixed = set(product(range(3), range(2), range(5)))-set(lost)
        fixed.update((3, 0, z) for z in range(5))
        other = max(hits(lost, [(2-x, 1-y, (d+2)//3) for x, y, _ in q]) for q in shapes)
        deletion.append(edges(tuple(lost))+hits(lost, fixed)+other)
    print('Combined extra sets', len(shapes), 'caps', losses, 'deletion', deletion, flush=True)
    assert max(losses.values()) == 84
    assert max(3*v-11*d for d, v in enumerate(deletion)) == 59
    return '\n'.join(table)+'\n'


def replay(data, refined=False):
    flags = ['-DREFINED'] if refined else []
    prices = 'refined_prices.txt' if refined else 'lookahead_prices.txt'
    with TemporaryDirectory() as folder:
        binary = Path(folder)/'lookahead'
        run(['c++', '-std=c++17', '-O3', *flags, str(ROOT/'lookahead_replay.cpp'),
             '-o', str(binary)], check=True)
        run([str(binary), str(ROOT/prices)], input=data, text=True, check=True)


def backward(gs):
    # Separate orientation and mask computation. Test each reachable position.
    flags = list(map(bool, gs))+[False]
    @cache
    def choices(t):
        out = []
        for j, (k, w, codes, phases) in enumerate(alg.catalogue()):
            if t+k <= len(flags):
                bits = 0
                for b in reversed(flags[t:t+k-1]):
                    bits = 2*bits+b
                if bits in codes:
                    out.append((j, k))
        return out

    @cache
    def value(t, p, i):
        best = 0
        for j, k in choices(t):
            b = alg.credit(p, j)[i]
            if b != 255:
                best = max(best, 3*b-8*k+value(t+k, 1-p, j))
        return best
    return value(0, 0, 0)


def physical():
    rng = Random(80519)
    samples = mixed = compared = guards = 0
    for trial in range(84):
        if trial < 6:
            gs = [0, 1, 2, 3, 130, 301][trial:trial+1]*168
        elif trial < 48:
            gs = [rng.choice([0]*(trial % 8 + 1)+[1, 2, 3, 145])
                  for _ in range(rng.randrange(168, 212))]
        else:
            gs = []
            while len(gs) < (190 if trial < 64 else 500):
                gs.extend([0]*rng.choice([1, 3, 4, 6, 10, 16, 29, 81]))
                gs.extend(rng.choice([1, 1, 2, 5, 119, 306]) for _ in range(
                    rng.choice([1, 4, 5, 8, 9, 16, 22, 33])))
        rows, M = alg.plan(gs)
        mixed += any(1 <= j < 113 for j in rows) and any(j >= 113 for j in rows)
        if trial % 5 == 0 and len(gs) < 300:
            assert backward(gs) == M
            compared += 1
        h = len(gs)+1
        g, r, ell = alg.counts(gs)
        assert 20*M >= 45*h-51*g-161*r-740
        word = 'P'*trial+'H'+''.join('P'*m+'H' for m in gs)+'P'*(84-trial)
        path = alg.strip(word)
        s = audit(word, path)
        assert s == score(word, path) and 3*s >= 8*h+3*g+M-359
        assert 60*s >= 205*h+9*g-161*r-7920
        if alg.sufficient(word):
            assert 16*s >= 3*(20*h-8-2*g-3*(r+ell))
        samples += 1
        if h >= 369:
            core = word.strip('P')
            joint = alg.guarded(core)
            assert audit(core, joint) == score(core, joint)
            assert all(joint[0][2] < q[2] < joint[-1][2] for q in joint[1:-1])
            a, b = alg.counts(gs[100:-100])[:2]
            assert 60*score(core, joint) >= 205*(h-200)+9*a-161*b-7920
            guards += 1
    assert mixed and guards
    # A family outside the regular ranges of SPLITS.
    gs = ([2]*28+[1]*22+[0]*50)*57
    word = 'H'+''.join('P'*q+'H' for q in gs)
    assert alg.sufficient(word)
    actual = audit(word, alg.strip(word))
    assert 16*actual >= 3*(20*5701-8-2*2850-3*(57+1596))
    indices = [i for i, c in enumerate(word) if c == 'H']
    audit(word, scales.join(word, indices, 512, alg.guarded))
    print('Strip walks', samples, 'mixed', mixed, 'backward', compared, 'ports', guards,
          '5701-H example', actual, flush=True)


def local():
    data = geometry()
    replay(data)
    witnesses()
    physical()


if __name__ == '__main__':
    local()
    assert forced_ratio.check(lookahead=True) == forced_replay.check(lookahead=True)

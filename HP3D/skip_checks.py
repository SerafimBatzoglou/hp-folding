"""Audits of the two one-skip prices, the rational comparison and actual walks."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import octahedral
import retained
import skip_strip as alg
from shelf import stats
from walk_checks import audit

if not __debug__:
    raise RuntimeError("Use assertions")

ROOT = Path(__file__).resolve().parent
COVERS = {
    (714, 272, 112): ('dense', (495945424, 247974520, 135, 9354, 3094)),
    (738, 350, 109): ('sparse', (166210216, 83106916, 143, 9810, 3094)),
}


def prefix():
    from window_checks import catalogue
    data = catalogue()
    rows = data.splitlines()
    assert len(rows) == 340 and rows[0] == '113'
    reverse = rows[:114]
    for start in (114, 227):
        mat = [line.split() for line in rows[start:start+113]]
        reverse.extend(' '.join(row) for row in zip(*mat, strict=True))
    scratch = ROOT/'.scratch'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        programs = []
        for source in ('skip_forward', 'skip_replay'):
            path = Path(tmp)/source
            run(['clang++', '-std=c++17', '-O3', '-Wall', '-Wextra',
                 ROOT/(source+'.cpp'), '-o', path], check=True)
            programs.append(path)
        v = (ROOT/'switch_labels.txt').read_text()
        for coeff, (name, expected) in COVERS.items():
            header = ' '.join(map(str, coeff))+'\n'
            w = (ROOT/('tariff_'+name+'.txt')).read_text()
            midpoint = [(int(i)+int(j))//2 for i, j in zip(v.split(), w.split(), strict=True)]
            assert len(midpoint) == 3616
            sources = (data+v+'\n'+w, '\n'.join(reverse+[' '.join(map(str, midpoint))]))
            for program, text in zip(programs, sources, strict=True):
                value = run([program], text=True, input=header+text, stdout=-1, check=True)
                answer = tuple(map(int, value.stdout.split()))
                print(program.name, coeff, answer, flush=True)
                assert answer == expected and 2*answer[1]-answer[0] == 3616


def arithmetic():
    weights = (16377, 1941461, 75076)
    total = [0]*4
    assert alg.RATES[1:] == tuple(COVERS)
    assert alg.ERROR == (9318, *(t[3] for _, t in COVERS.values()))
    for (a, b, c), w in zip(alg.RATES, weights, strict=True):
        # Basis h,g,r,l. Apply CONSISTENCY (7) directly.
        k = 16
        den = 16*k*k+14*k+35
        for j, (strip, upper, correction) in enumerate(zip(
                (a, 200-b, -c, 0), (20, -2, -3, -3),
                (0, -12, -6*k-3, 6*k-9), strict=True)):
            total[j] += w*(Fraction(strip, 200)-Fraction(3, 16)*(upper-Fraction(correction, den)))
    assert [y/sum(weights) for y in total] == [
        Fraction(k, 33881900) for k in (-5954049, 0, 0, 19185480)]
    assert (9*total[3]/29+total[0])/sum(weights) == Fraction(1899, 982575100)
    loss = sum(w*(e+200*239) for e, w in zip(alg.ERROR, weights, strict=True))
    assert (Fraction(loss, 600*sum(weights))+Fraction(1, 2))*33881900 == 3245352390
    for a, b, h in ((9, 29, 49560411), (311, 1000, 256849), (312, 1000, 101989),
                    (315, 1000, 36311), (32, 100, 17514), (325, 1000, 11540),
                    (1, 3, 7358), (335, 1000, 6860), (34, 100, 5704),
                    (35, 100, 4266), (40, 100, 1887)):
        slope = 19185480*a-5954049*b
        assert (h-1)*slope <= 3245352390*b < h*slope
    print('Weighted cancellation and 11 thresholds', flush=True)


def chain(gs):
    return 'PPH'+''.join('P'*g+'H' for g in gs)+'PPP'


def walks():
    from fold import score
    # The indicator 29*l >= 9*h switches on one additional P.
    for ell in (899, 900):
        word = chain([2]*ell+[1]*(905-ell)+[0]*1994)
        assert alg.new_class(word) == (ell == 900)
    for h, ell in ((7358, 2453), (1887, 755)):
        # Place positives two at a time, usually between four zeros.
        flags = ([1, 1, 0, 0, 0, 0] if h == 7358 else [1, 1, 0, 0, 0]) * (h//4)
        gs = flags[:h-1]
        missing = ell
        for i, gap in enumerate(gs):
            if gap and missing:
                gs[i] = 2+i%5
                missing -= 1
        assert missing == 0
        word = chain(gs)
        assert alg.sufficient(word)
        H, g, r, l = stats(word)
        assert (H, l) == (h, ell)
        choice = alg.plan(gs)
        path = alg.direct(word, choice)
        s = audit(word, path)
        assert s == score(word, path) and 3*s >= 8*h + 3*g + choice[0] - 239
        upper = octahedral.upper(word)
        assert s*4 >= 3*upper
        for (a, b, c), err in zip(alg.RATES, alg.ERROR, strict=True):
            assert 200*(8*h+choice[0]) >= 3*(a*h-b*g-c*r)-err
        print('Direct', h, g, r, l, choice[0], len(choice[1]), s, upper, (3*upper+3)//4,
              flush=True)

def enumerated(gaps):
    """Forward DP using actual H indices before and after one deletion per row."""
    from relay import values
    sizes = [(k, set(d)) for k, d in retained.catalogue()[:113]]
    pos = [0]
    for gap in gaps:
        pos.append(pos[-1]+1+gap)
    h = len(pos)
    # The virtual endpoint lets the final bridge and the previous one
    # be treated by exactly the same distance rule.
    pos.append(pos[-1]+1)
    tab = [{} for _ in pos]
    tab[0][0, 0] = 0
    best = 0
    for i, row in enumerate(tab):
        if not row:
            continue
        original = sum(bool(g) for g in gaps[:i])
        best = max(best, 3*(max(row.values())-original)-8*i)
        for k in {k for k, _ in sizes}:
            for skip in range(k+1):
                end = i+k+bool(skip)
                if end > h:
                    continue
                sub = pos[i:end+1]
                if skip:
                    sub.pop(skip)
                flags = [a+1 < b for a, b in zip(sub, sub[1:])]
                code = sum(1 << t for t, f in enumerate(flags[:-1]) if f)
                for j, (length, allowed) in enumerate(sizes):
                    if length != k or code not in allowed:
                        continue
                    for (p, a), val in row.items():
                        b = values(p, True)[j][a]
                        if b is not None:
                            index = (1-p, j)
                            tab[end][index] = max(tab[end].get(index, 0), val+b+sum(flags))
    return best


def plans():
    from itertools import product
    from random import Random
    from pivot_checks import forward
    from fold import split
    rng = Random(990714)
    tests = [list(s) for n in range(9) for s in product((0, 1), repeat=n)]
    tests.extend([rng.choice((0, 0, 0, 1, 2, 17)) for _ in range(rng.randrange(11, 54))]
                 for _ in range(60))
    tests.extend([([0]*29+[1, 0]+[1]*14)*2, ([0]*13+[1]*16)*3])
    saved = 0
    for gs in tests:
        value, omitted = alg.plan(gs)
        assert value == enumerated(gs)
        assert len(set(omitted)) == len(omitted) <= (len(gs)+1)//4
        assert all(0 < i < len(gs) for i in omitted)
        kept = [i not in omitted for i in range(len(gs)+1)]
        red = split(alg.selective.relabel(chain(gs), kept))[1]
        adjust = 3*(sum(map(bool, red))-sum(map(bool, gs)))-8*len(omitted)
        assert forward(red)+adjust >= value >= forward(gs)
        saved += int(value > forward(gs))
    assert saved
    print('Prefix tests and strict improvements', len(tests), saved, flush=True)
    for gs in ([0]*131, [1]*131, ([0]*29+[2, 0]+[3]*14)*4,
               ([0]*52+list(map(int, '10001012222210100100001')))*2,
               [rng.choice((0, 0, 0, 1, 2, 41)) for _ in range(278)]):
        word = chain(gs)
        h, g, r, _ = stats(word)
        choice = alg.plan(gs)
        path = alg.direct(word, choice)
        value = audit(word, path)
        assert value == alg.score(word, path)
        assert 3*value >= 8*h+3*g+choice[0]-239
        print('Walk', h, forward(gs), choice[0], len(choice[1]), value, flush=True)
    for word in ('', 'PPPP', 'H', 'PHP', 'HH', 'HPH', chain([2, 0, 3, 1]*5)):
        path = alg.solve(word)
        assert audit(word, path) == alg.score(word, path)

def dual(which='both'):
    from collections import Counter
    import forced_ratio
    import forced_replay
    spec = ('skip_dual.txt', 74125, ((710, 274, 82), (736, 350, 109),
                                   (704, 243, 192), (712, 272, 112), *alg.RATES[1:]))
    assert spec[1]*alg.RATIO[1] == 100000*alg.RATIO[0]
    assert which in ('ratio', 'replay', 'both')
    target = Fraction(23972806421830464467, 133178345914368000000000000)
    if which != 'replay':
        assert forced_ratio.check(strips=spec, consistency=True, coupled=True) == target
    if which != 'ratio':
        assert forced_replay.check(strips=spec, consistency=True, coupled=True) == target
    usage = Counter()
    count = 0
    for line in (ROOT/spec[0]).read_text().splitlines():
        support = {int(token.split(':')[0]) for token in line.split()[1:]}
        usage.update(support)
        count += bool(support & {526, 527})
    assert (usage[526], usage[527], count) == (28121, 27418, 48598)
    print('New strip uses', usage[526], usage[527], count, flush=True)


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        arithmetic()
        plans()
        walks()
    elif sys.argv[1:] == ['--prefix']:
        prefix()
    elif sys.argv[1:2] == ['--dual']:
        dual(*sys.argv[2:])
    else:
        raise SystemExit('Use no options, --prefix or --dual [ratio|replay|both]')

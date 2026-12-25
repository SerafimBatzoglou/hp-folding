"""Replay the two grouped prefix certificates and audit the resulting walks."""

from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Use assertions")

ROOT = Path(__file__).resolve().parent
IDS = (*range(113), 651, 652, 659, 660, 667, 668, 669, 670, 675, 676,
       683, 684, 685, 686, 703, 704, 695, 696, 705, 706, 713, 714,
       719, 720, 124, 128, 132, 134)


def catalogue():
    import lookahead
    import retained_checks
    data = retained_checks.geometry()[0].splitlines()
    catalog = lookahead.catalogue()
    for j in range(723):
        words = data[j+1].split()
        words.insert(1, str(catalog[j][1]))
        data[j+1] = ' '.join(words)
    return data


def inputs(data, sparse):
    assert len(IDS) == len(set(IDS)) == 141
    forward = [str(sparse)]
    replay = [str(sparse)]
    sizes = []
    for j in IDS:
        k, w, n, *masks = map(int, data[j+1].split())
        sizes.append(k)
        assert sorted(set(masks)) == masks and len(masks) == n
        assert 3 <= k <= (14 if j < 113 else 24)
        if j >= 113:
            assert k >= 15 and (not masks[-1] or k >= 16)
        forward.append(data[j+1])
        flipped = [int(format(x, f'0{k-1}b')[::-1], 2) for x in masks]
        replay.append(' '.join(map(str, (k, w, n, *flipped))))
    for p in (0, 1):
        matrix = []
        for k, j in zip(sizes, IDS, strict=True):
            values = list(map(int, data[724+p*723+j].split()))
            line = [values[i] for i in IDS]
            assert all(b == -1 or 8 <= b <= min(5*k, 96) for b in line)
            assert j or set(line) == {8}
            matrix.append(line)
        forward.extend(' '.join(map(str, row)) for row in matrix)
        replay.extend(' '.join(map(str, col)) for col in zip(*matrix, strict=True))
    label = (ROOT/'switch_labels.txt').read_text()
    tariff = (ROOT/('tariff_sparse.txt' if sparse else 'tariff_dense.txt')).read_text()
    forward.extend((label, tariff))
    prices = [(int(a)+int(b)+24)//50 for a, b in zip(label.split(), tariff.split(), strict=True)]
    assert len(prices) == 3616
    replay.extend(str(prices[(p*113+i)*16+x]) for p in (0, 1) for x in range(16) for i in range(113))
    return '\n'.join(forward)+'\n', '\n'.join(replay)+'\n'


def dual(which='both'):
    from collections import Counter
    import forced_ratio
    import forced_replay
    import group_strip as alg
    import skip_strip
    spec = ('group_dual.txt', 74170, ((710, 274, 82), (736, 350, 109),
                                      (704, 243, 192), (712, 272, 112),
                                      *skip_strip.RATES[1:], *alg.RATES))
    assert spec[1]*alg.RATIO[1] == 100000*alg.RATIO[0]
    assert which in ('ratio', 'replay', 'both')
    target = Fraction(2376814112812504039017299, 11371729796598857728000000000000)
    if which != 'replay':
        assert forced_ratio.check(strips=spec, consistency=True, coupled=True) == target
    if which != 'ratio':
        assert forced_replay.check(strips=spec, consistency=True, coupled=True) == target
    usage = Counter()
    either = 0
    for line in (ROOT/spec[0]).read_text().splitlines():
        support = {int(token.split(':')[0]) for token in line.split()[1:]}
        usage.update(support)
        either += bool(support & {528, 529})
    assert (usage[528], usage[529], either) == (9569, 10651, 18615)
    print('New strip uses', usage[528], usage[529], either, flush=True)


def arithmetic():
    import group_strip as alg
    import skip_strip
    from skip_checks import chain
    from shelf import stats
    weights = (16377, 1941461, 75076)
    result = [0]*4
    for rate, weight in zip((*skip_strip.RATES[:2], alg.RATES[1]), weights, strict=True):
        a, b, c = rate
        for i, (s, u, loss) in enumerate(zip((a, 200-b, -c, 0), (20, -2, -3, -3),
                                             (0, -12, -99, 87), strict=True)):
            result[i] += weight*(s-Fraction(75, 2)*(u-Fraction(loss, 4355)))
    k = Fraction(98640, 871)
    assert [x/sum(weights) for x in result] == [-k*Fraction(8921689, 28778220), 0, 0, k]
    assert k*(Fraction(40, 129)-Fraction(8921689, 28778220)) == Fraction(23684, 3362127)
    assert Fraction(23684, 3362127) > Fraction(1, 1000)
    assert tuple(x+25*124+200*118 for x in alg.ERROR) == (28152, 28178)
    costs = tuple(Fraction(e+47800, 3) for e in skip_strip.ERROR[:2])+(28178,)
    avg = sum(a*b for a, b in zip(weights, costs, strict=True))/sum(weights)
    assert avg == Fraction(59122079032, 3049371)
    for a, b, h in ((40, 129, 2766514), (9, 29, 522240), (311, 1000, 174761),
                    (8, 25, 17235)):
        slope = k*(Fraction(a, b)-Fraction(8921689, 28778220))
        assert (h-1)*slope <= avg+100 < h*slope
    for d in range(1, 128):
        h = 129*d
        word = chain(([2, 0, 1, 2, 0, 0]*20+[0]*9)*d)
        word = word[:word.rfind('H')]
        assert stats(word) == (h, 60*d, 40*d, 40*d)
        assert alg.new_class(word) and not skip_strip.new_class(word)
    print('Weights and threshold at 40/129', flush=True)


def walks():
    from random import Random
    import group_strip as alg
    import retained
    from skip_checks import chain
    from shelf import stats
    from walk_checks import audit
    from template_checks import GAPS
    rng = Random(772)
    tests = [GAPS*6, GAPS[::-1]*6, [0]*272, [2]*272,
             [0]*14+[1]*15+[0]*14+[1]*8+[0]*221,
             [0]*269+[1, 0, 17]]
    for population in ([0]*7+[1, 2, 9], [0, 1, 1, 2, 4, 25]):
        tests.append(rng.choices(population, k=272))
    for gs in tests:
        word = chain(gs)
        h, g, r, ell = stats(word)
        plan = retained.plan(word)
        val, rows, kept = plan
        assert h >= 273 and len(rows) >= 8
        path = alg.direct(word, (plan, False))
        s = audit(word, path)
        assert s == alg.score(word, path) and s >= val-116 >= alg.lower(word)
        for (a, b, c), err in zip(alg.RATES, alg.ERROR, strict=True):
            assert 200*val >= a*h-(b-200)*g-c*r-400-25*124-err
        print('Physical', h, g, r, ell, h-len(kept), val, s, flush=True)
    for word in ('', 'P', 'H', 'PPHPP', 'HH', 'HPH', chain(GAPS)):
        path = alg.solve(word)
        assert audit(word, path) == alg.score(word, path)


def prefix(which='both'):
    import group_strip as alg
    assert which in ('forward', 'replay', 'both')
    expected = ((291286036, 145643146, 118, 1452, 124),
                (685512578, 342756417, 164, 1478, 124))
    assert alg.RATES == ((726, 300, 140), (739, 350, 109))
    assert tuple(t[-2] for t in expected) == alg.ERROR
    data = catalogue()
    sources = [inputs(data, s) for s in (0, 1)]
    scratch = ROOT/'.scratch'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        for i, side in enumerate(('forward', 'replay')):
            if which not in ('both', side):
                continue
            name = 'group_'+side
            path = Path(tmp)/name
            run(['clang++', '-std=c++17', '-O3', '-Wall', '-Wextra',
                 ROOT/(name+'.cpp'), '-o', path], check=True)
            for s in (0, 1):
                out = run([path], input=sources[s][i], text=True, check=True, stdout=-1)
                result = tuple(map(int, out.stdout.split()))
                print(name, alg.RATES[s], result, flush=True)
                assert result == expected[s] and 2*result[1]-result[0] == 256


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        arithmetic()
        walks()
    elif sys.argv[1:2] == ['--prefix']:
        prefix(*sys.argv[2:])
    elif sys.argv[1:2] == ['--dual']:
        dual(*sys.argv[2:])
    else:
        raise SystemExit('Use no options, --prefix [forward|replay] or --dual [ratio|replay]')

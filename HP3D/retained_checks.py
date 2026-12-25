"""Independent cubic checks, interval recurrences and retained-subset tests."""

from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import lookahead
import periodic_checks
import retained as alg
import scales
import subsequence_checks
from patterns import adj
from shelf import stats
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')

ROOT = Path(__file__).resolve().parent
FILES = ['retained_'+s+'.txt' for s in ('8_4', '9_5', '13_5', '13_9')]


def geometry():
    rows, pay = periodic_checks.read()
    out = [str(len(rows))]
    masks = {}
    for j, (k, accepted) in enumerate(rows):
        actual = accepted.copy()
        if j >= 113:
            # Determine permitted shortcuts independently in the two orientations.
            for phase in (0, 1):
                path, lanes = lookahead.layer(j, phase, 0, ())
                choices = {()}
                for a, b, route in zip(path, path[1:], lanes):
                    allow = ([0] if adj(a, b) else [])+([1] if route else [])
                    choices = {prefix+(bit,) for prefix in choices for bit in allow}
                assert accepted <= choices
                if not phase:
                    actual = choices
                else:
                    assert choices == actual
        numbers = sorted(sum(bit << i for i, bit in enumerate(s)) for s in actual)
        count, data = alg.catalogue()[j]
        assert (count, sorted(data)) == (k, numbers)
        masks[j] = actual
        out.append(' '.join(map(str, (k, len(numbers), *numbers))))
    assert len(rows) == 723 and sum(map(len, masks.values())) == 18125
    assert len(set().union(*masks.values())) == 4135
    assert max(sum(bits) for accepted in masks.values() for bits in accepted) == 7
    assert len(alg.trie()[0]) == 4679
    for phase in pay:
        for line in phase:
            out.append(' '.join(map(str, line)))
    assert max(b for phase in pay for line in phase for b in line) == 96
    print('723 rows, 18125 interiors, 4135 distinct binary strings', flush=True)
    return '\n'.join(out)+'\n', masks, pay


def tables(geom, tmp):
    def compile_cpp(suffix):
        name = 'retained_'+suffix
        path = Path(tmp)/name
        run(['clang++', '-O3', '-std=c++17', str(ROOT/(name+'.cpp')), '-o', path], check=True)
        return path

    def replay(name):
        paths = [str(ROOT/s) for s in FILES]
        return run([compile_cpp(name), *paths], check=True, text=True,
                   input=geom, stdout=-1).stdout

    first = replay('prices')
    assert replay('replay') == first
    lines = iter(first.splitlines())
    for j, (d, m, b, small, ratio, units) in enumerate((
            (8, 4, 18, 4, 66, 40), (9, 5, 18, 19, 63, 20),
            (13, 5, 16, 26, 55, 70), (13, 9, 0, 2, 0, 200))):
        assert next(lines) == f'{ROOT/FILES[j]} loss {alg.LOSSES[j]}'
        assert len((ROOT/FILES[j]).read_text().split()) == 11568
        residuals = []
        finish = []
        for u in range(1, 28):
            for z in range(2, 157):
                a, c, slack = map(int, next(lines).split())
                assert (a, c, slack) == (z, u, alg.residual(j, z, u))
                if u >= 22:
                    assert alg.residual(j, z, u+6) == slack+84
                if z >= 121:
                    assert alg.residual(j, z+36, u) == slack
                if u == 10 and z >= 13:
                    finish.append(slack+162*u-27)
                if z >= d and u >= m and (j != 3 or u <= 15):
                    residuals.append((slack, u))
        assert min(finish) >= 1500
        assert min(v+b*u for v, u in residuals) == small
        assert min(100*v+27*ratio*u for v, u in residuals) == units
        assert next(lines) == 'period 0 144'
        print(FILES[j], 'loss', alg.LOSSES[j], 'minima', small, units, flush=True)
    assert next(lines, None) is None and len(alg.prices()) == 620
    assert all(len(r) == 27 for r in alg.prices())
    return compile_cpp('forward')


def template(masks, credit):
    bits = (0,)*13+(1,)*13
    for n in (3, 4, 9):
        pattern = bits*n
        rows = [0, 1, 110]+[109, 110]*(n-1)+[0, 0]
        pos = value = prev = 0
        for t, j in enumerate(rows):
            k = len(next(iter(masks[j])))+1
            assert pattern[pos:pos+k-1] in masks[j]
            b = credit[t % 2][j][prev]
            assert b >= 0
            value += b
            pos += k
            prev = j
        assert pos == 26*n and value == 90*n-30 and sum(pattern[:pos-1]) == 13*n-1
    assert (2387//13+1, 2387//67+1, 2387//157+1) == (184, 36, 16)
    print('26-site template checked', flush=True)


def validate(word, result, masks, credit):
    value, rows, kept = result
    assert len(rows) >= 8 and kept == sorted(set(kept))
    assert all(word[i] == 'H' for i in kept)
    flags = tuple(int(i+1 < k) for i, k in zip(kept, kept[1:]))
    total, prev, pos = sum(flags), 0, 0
    for t, j in enumerate(rows):
        k = len(next(iter(masks[j])))+1
        assert flags[pos:pos+k-1] in masks[j] and credit[t % 2][j][prev] >= 0
        total += credit[t % 2][j][prev]
        prev, pos = j, pos+k
    assert pos == len(kept) and total == value
    h, g, r, long = stats(word)
    if h >= 273:
        assert all(net+9*(20*h-8-2*g-3*(r+long)) <= 48*(value-116)
                   for _, _, net in alg.margins(word))
    path = alg.subsequence.realize(word, result)
    keep = set(kept)
    raw = audit(''.join('H' if i in keep else 'P' for i in range(len(word))), path)
    actual = audit(word, path)
    assert actual >= raw >= value-116
    if alg.finite(word):
        assert 4*(value-116) >= 3*((20*h-8-2*g-3*r-3*long)//4)
    return actual


def examples(geom, masks, credit, forward):
    rng = Random(72190)
    typed = subsequence_checks.TYPED
    tests = [[0]*23, [0]*45, [1]*82, [0]*86, list(typed)*6,
             ([0]*13+[1]*16)*10, ([0]*14+[1]*7+[0]+[1]*7)*15]
    for i in range(12):
        tests.append(rng.choices([0]*(i % 5+1)+[1, 2, 3, 19], k=75+i*3))
    for z, u, longs, n in ((10, 6, 4, 49), (18, 11, 7, 14), (13, 16, 6, 36),
                            (14, 12, 9, 18), (16, 14, 7, 24)):
        tests.append(([0]*z+[1]+[2]*longs+[1]*(u-longs-1))*n)
    tests.append([1, 2]*6+[0]*14+[1, 2]*7+[0]*278+[2]*42+[0]*148)
    tests.append(([0]*3+[1]*4+[0, 2, 2, 1])*37)
    words = [subsequence_checks.chain(gs) for gs in tests]
    flags = [''.join(str(int(x > 0)) for x in gs)+'0' for gs in tests]
    check = run([forward], text=True, input=geom+'\n'.join(flags)+'\n', stdout=-1, check=True)
    results = list(map(int, check.stdout.split()))
    small = [64, 148, 296, 1066, 1015, 1669]
    assert [results[i] for i in (0, 1, 2, 4, 5, 6)] == small
    endings = set()
    for i, (word, expected) in enumerate(zip(words, results, strict=True)):
        result = alg.plan(word)
        assert expected == result[0], (i, expected, result[0])
        endings.add(len(result[1]) % 4)
        physical = validate(word, result, masks, credit)
        if 19 <= i <= 23:
            assert alg.finite(word) and alg.covered(word)
        if i >= 19 or i == 4:
            print('Walk', i, word.count('H'), expected, physical, alg.finite(word), flush=True)
    assert endings == {0, 1, 2, 3}
    assert alg.plan('H'*23) is None
    print(len(words), 'independent maxima and cubic walks', flush=True)


def guards():
    rng = Random(9048)
    sets = [[0]*223, list(subsequence_checks.TYPED)*6, ([0]*13+[1]*16)*10,
            rng.choices([0]*4+[1, 2, 5, 83, 149], k=234)]
    for gs in sets:
        word = subsequence_checks.chain(gs)
        path = alg.guarded(word)
        audit(word, path)
        assert all(path[0][2] < q[2] < path[-1][2] for q in path[1:-1])
    word = subsequence_checks.chain(([0]*10+[1, 2, 2, 2, 2, 1])*65)
    indices = [i for i, c in enumerate(word) if c == 'H']
    joined = scales.join(word, indices, 512, alg.guarded)
    print('Four guarded cores and joined score', audit(word, joined), flush=True)


def classes():
    def test(z, u, longs, n=5):
        return subsequence_checks.chain(([0]*z+[1]+[2]*longs+[1]*(u-longs-1))*n)
    for z, u, long in [(8, 4, 3), (9, 5, 4), (13, 16, 9), (13, 14, 0)]:
        word = test(z, u, long)
        assert alg.covered(word) and alg.covered(word[::-1])
    for z, u, long, n in [(10, 6, 4, 49), (18, 11, 7, 14), (13, 16, 6, 36),
                           (13, 16, 0, 184)]:
        assert alg.finite(test(z, u, long, n))
        assert not alg.finite(test(z, u, long, n-1))
    word = test(10, 6, 4)
    assert not alg.subsequence.one_strip.covered(*alg.subsequence.one_strip.counts(word))
    assert not alg.covered(test(3, 3, 1, 30))
    for word in ('', 'H', 'PHHPPH', 'HPPH'*12):
        assert audit(word, alg.fast(word)) == audit(word, alg.solve(word))
    print('Count and boundary tests passed', flush=True)


if __name__ == '__main__':
    classes()
    geom, masks, pay = geometry()
    template(masks, pay)
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as tmp:
        forward = tables(geom, tmp)
        examples(geom, masks, pay, forward)
    guards()

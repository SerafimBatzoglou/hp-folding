"""Independent path and orbit audit of printed Lean tables.

No generator imports. Draw three gap completions per leaf, then one
lifted path for each canonical full order if --orbits is requested.
These are diagnostics. The proof for every length is in the Lean files.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import re

from replay_books import check

BASE = Path(__file__).with_name('SquareFold')
PATTERN = (r'\.(?:leaf|simple) ⟨[^\]]*\]⟩|\.(?:branch|odd|even|drop|dual) \d+|'
           r'\.split \d+ \d+|\.single (?:true|false)|\.rich \w+|'
           r'\.(?:dead|fork|row|impossible)|⟨\d+,(?=\()')


def numbers(s):
    return list(map(int, re.findall(r'\d+', s)))


def decode(s):
    return re.findall(r'\d+|link|low|high|swap|slide|right', s.replace('.right', '.slide'))


def unpack(entry):
    size, data = re.match(r'\(\.packed (\d+) \[([^\]]*)\]\)', entry[0]).groups()
    stack = []
    for token in numbers(data):
        if token == 0:
            stack.append('.impossible')
        elif token < 64:
            no, yes = stack.pop(), stack.pop()
            stack.append(f'(.branch {token-1} {yes} {no})')
        else:
            w = token-64
            count, a, b = 1+(w&31), (w>>5)&63, (w>>11)&63
            w >>= 17
            steps = []
            for _ in range(count):
                mode = ['link','low','swap','slide'][w&3]
                x, y = (w>>2)&63, (w>>8)&63
                steps.append(f'⟨.{mode},{x},{y}⟩')
                w >>= 14
            assert not w
            stack.append(f'(.leaf ⟨{a},{b},{steps[0]},['+','.join(steps[1:])+']⟩)')
    assert len(stack) == 1
    return f'⟨{int(size)+1},{stack[0]}⟩'


def read_chain(path):
    """Read only the numbered parts reached by the final theorem's imports."""
    blocks = [path.read_text()]
    prefix = 'public import SquareFold.'+path.stem+'Part'
    seen = set()
    while prefix in blocks[-1]:
        part, = [s[len(prefix):] for s in blocks[-1].splitlines() if s.startswith(prefix)]
        assert part.isdigit() and part not in seen
        seen.add(part)
        blocks.append(path.with_name(path.stem+'Part'+part+'.lean').read_text())
    if seen:
        assert sorted(map(int, seen)) == list(range(len(seen)))
        assert 'public import SquareFold.ShortRegion' in blocks[-1]
    return '\n'.join(reversed(blocks))


def replay(m, orbits, score=None):
    n = 2*m
    target = score or (3*(n+2)+7)//8
    path = BASE/f'Compact{m}.lean'
    if not score and not path.exists():
        path = BASE/f'Projected{m}.lean'
    if score:
        path = BASE/f'Short{m}W{score}.lean'
    source = re.sub(r'\(\.packed \d+ \[[^\]]*\]\)', unpack, read_chain(path))
    if score:
        assert f'theorem covered : AtScore {m} {score} :=' in source
        source = source.replace(f'ShortRegion {score} ', 'Region ').replace(
            'apply ShortRegion.regular', 'apply Region.regular (by decide)')
    total = Counter()
    regions, orders = [], set()
    plans = {}

    def draw(gaps, steps):
        score = check(gaps, steps)
        assert score >= target, (gaps, steps, score, target)
        total['drawings'] += 1

    def tree(q, marks):
        op = next(tokens)
        if op == '.impossible':
            assert all(marks.get(i) == 1 for i in range(len(q)))
            return None
        if op.startswith(('.branch', '.odd', '.even')):
            i, = numbers(op)
            cut = 2 if op.startswith('.even') else 1
            assert i not in marks and (cut == 2) == (q[i] == q[(i+1) % len(q)])
            yes = tree(q, {**marks, i: cut})
            no = tree(q, {**marks, i: cut+2})
            return lambda gaps: (yes if gaps[i] == cut else no)(gaps)
        if op.startswith('.rich'):
            steps = plans[op.split()[1]]
            total['two-ray'] += 1
        else:
            assert op.startswith(('.leaf', '.simple')), op
            steps = decode(op)
        total['paths'] += 1
        for case in range(3):
            gaps = []
            for i, b in enumerate(q):
                even = b == q[(i+1) % len(q)]
                x = marks.get(i, (1+even) + 2*(case > 0))
                if case == 2 and x > 2:
                    x += 2*((7*i+5) % 13)
                gaps.append(x)
            if max(gaps) == 1:
                gaps[next(i for i in range(len(q)) if i not in marks)] = 3
            draw(gaps, steps)
        return lambda _: steps

    def ticket(q):
        assert numbers(next(tokens)) == [len(q)]
        return q, tree(q, {})

    def audit(k, r, suffix, choices):
        total['terminal orders'] += comb(k, r)
        if not orbits:
            return
        for pos in combinations(range(k), r):
            word = ''.join('1' if i in pos else '0' for i in range(k))+suffix
            # Least integer reads ranks from highest to lowest.
            rev = word[::-1]
            other = rev.translate(str.maketrans('01', '10'))
            orbit = {s[i:]+s[:i] for s in (rev, other) for i in range(n)}
            if min(orbit) != rev:
                continue
            assert word not in orders
            orders.add(word)
            total['orbit mass'] += len(orbit)
            # Embed greedily. Draw on all H sites, including the skipped
            # ones. Merged lengths are actual circular distances.
            for q, pick in choices:
                keep, at = [], 0
                for b in q:
                    idx = word.find(b, at)
                    if idx == -1:
                        break
                    keep.append(idx)
                    at = idx+1
                else:
                    break
            else:
                raise AssertionError(('not embedded', word))
            gaps = [1+(word[i] == word[(i+1) % n])+2*((i*3+1) % 4) for i in range(n)]
            big = gaps+gaps
            merged = [sum(big[a:b]) for a,b in zip(keep, keep[1:]+[keep[0]+n])]
            assert sum(merged) == sum(gaps)
            steps = pick(merged)
            draw(gaps, [str(keep[int(x)]) if x.isdigit() else x for x in steps])

    def visit(k, r, suffix):
        op = next(tokens)
        if op == '.dead':
            assert r > k
        elif op == '.fork':
            assert k and r
            visit(k-1, r, '0'+suffix)
            visit(k-1, r-1, '1'+suffix)
        elif op.startswith(('.drop', '.dual')):
            shift, = numbers(op)
            fixed = '0'*k+suffix
            high = ('1' if r else '0')*k+suffix
            if op.startswith('.dual'):
                high = fixed.translate(str.maketrans('01', '10'))
            assert (high[shift:]+high[:shift])[::-1] < fixed[::-1]
            total['pruned orders'] += comb(k, r)
        else:
            if op == '.row':
                assert r == 0
                q = '0'*k+suffix
                choices = [(q, tree(q, {}))]
            elif op.startswith('.single'):
                ones = op.endswith('true')
                choices = [ticket(('1'*r if ones else '0'*(k-r))+suffix)]
            else:
                assert op.startswith('.split'), op
                i, j = numbers(op)
                assert 1 <= i <= k-r and 1 <= j <= r
                choices = [ticket('0'*i+'1'*j+suffix),
                           ticket('1'*(r-j+1)+'0'*(k-r-i+1)+suffix)]
            audit(k, r, suffix, choices)

    header = (r'Region (\d+) (\d+) (\d+) (\d+) \[([^\]]*)\] := by\s+'
              r'apply Region.regular .*?\s+refine ⟨(.*?), \?_⟩')
    for entry in re.finditer(header, source, re.S):
        nn, mm, k, r = map(int, entry.groups()[:4])
        fixed = numbers(entry[5])
        assert (nn, mm) == (n, m) and len(fixed)+r == m
        suffix = ''.join('1' if i in fixed else '0' for i in range(k, n))
        regions.append(suffix)
        tokens = iter(re.findall(PATTERN, entry[6]))
        visit(k, r, suffix)
        assert next(tokens, None) is None

    extra_path = BASE/('Ten.lean' if m == 10 else f'Complete{m}.lean')
    if extra_path.exists():
        extra = extra_path.read_text()
        for name, data in re.findall(r'def (\w+) : Plan \d+ :=\s*(.*?)\n\n', extra, re.S):
            values = decode(data)
            steps = values[:2]
            for op,i,j,x,y in zip(*[iter(values[2:])]*5, strict=True):
                assert (i,j) == (x,y)
                steps.extend((op,i,j))
            plans[name] = steps
    for block in extra_path.read_text().split('def lastTree')[1:] if extra_path.exists() else []:
        tokens = iter(re.findall(PATTERN, block.split('theorem')[0]))
        fixed = numbers(re.search(r'finalRow\d* : Row \d+ \d+ \[(.*?)\]', block)[1])
        q = ''.join('1' if i in fixed else '0' for i in range(n))
        regions.append(q)
        pick = tree(q, {})
        assert next(tokens, None) is None
        audit(0, 0, q, [(q, pick)])
        # All odd bits, crossed with both even tests, using
        # nonuniform long gaps to stress the two-ray restoration.
        odd = [i for i in range(n) if q[i] != q[(i+1) % n]]
        if len(odd) > 12:
            continue
        for x in range(1 << (len(odd)+2)):
            gaps = [4+2*((x+i) % 7) for i in range(n)]
            for j, i in enumerate(odd):
                gaps[i] = 1 if (x>>j)&1 else gaps[i]+1
            for i in (0, 1):
                if (x>>(len(odd)+i))&1:
                    gaps[i] = 2
            draw(gaps, pick(gaps))

    prefixes = sorted(s[::-1] for s in regions)
    assert all(not b.startswith(a) for a,b in zip(prefixes, prefixes[1:]))
    assert total['pruned orders']+total['terminal orders'] == comb(n, m)
    if orbits:
        total['representatives'] = len(orders)
        assert total['orbit mass'] == comb(n, m)
    return total


if __name__ == '__main__':
    assert __debug__
    parser = argparse.ArgumentParser()
    parser.add_argument('m', type=int, nargs='+')
    parser.add_argument('--orbits', action='store_true')
    parser.add_argument('--score', type=int)
    args = parser.parse_args()
    for size in args.m:
        print(size, dict(replay(size, args.orbits, args.score)), flush=True)

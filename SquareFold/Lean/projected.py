"""Generate a checked tree of subsequence projections for a balanced sample.

The helper paths.cpp generates candidate data only. Every choice has
to pass Forest.test. Run this program from the Lean project directory.
"""
import argparse
from math import comb
from collections import Counter
from pathlib import Path
import subprocess
import re


def encode(t):
    """Postorder numbers, using six bits per rank and two per move."""
    nodes = iter(re.findall(r'\.leaf ⟨[^\]]*\]⟩|\.branch \d+|\.impossible', t))
    words = []

    def walk():
        node = next(nodes)
        if node == '.impossible':
            words.append(0)
        elif node.startswith('.branch'):
            walk()
            walk()
            words.append(int(node.split()[1])+1)
        else:
            terms = re.findall(r'\d+|link|low|swap|slide', node)
            head, tail = terms[:2], terms[2:]
            steps = list(zip(*[iter(tail)]*3, strict=True))
            assert 1 <= len(steps) <= 32
            w = 0
            for mode, x, y in reversed(steps):
                w = 16384*w+256*int(y)+4*int(x)+['link','low','swap','slide'].index(mode)
            words.append(64+131072*w+2048*int(head[1])+32*int(head[0])+len(steps)-1)

    walk()
    assert next(nodes, None) is None
    return words


def generate(m, helper, budget=1, write=True, packed=False, score=None):
    assert 7 <= m <= (29 if score else 26)
    if score:
        assert 1 < score <= m and packed
    n = 2*m
    target = score or (3*(2*m+2)+7)//8
    name = f'Projected{m}' if not packed else f'Compact{m}'
    module = 'Packed' if packed else 'Region'
    flags = ' --packed' if packed else ''
    if score:
        name = f'Short{m}W{score}'
        module = 'ShortRegion'
        flags += f' --score {score}'
    stats = Counter()
    proofs, hard = [], []
    mask = (1 << n)-1

    def lookup(seq, limit):
        assert 2 <= len(seq) <= n
        stats['probes'] += 1
        proc.stdin.write(f'{target} {limit} {seq}\n')
        proc.stdin.flush()
        result = proc.stdout.readline().strip()
        if not result:
            raise RuntimeError("interval helper closed its output")
        if result == '-':
            return None
        return result

    def emit(size, tree):
        if packed:
            return f'(.packed {size-1} {encode(tree)})'
        return f'⟨{size},{tree}⟩'

    def ticket(q):
        if len(q) < max(4, 2*(target//3+1)):
            return None
        t = lookup(q, budget)
        return None if not t else emit(len(q), t)

    def project(k, r, suffix):
        a, b = k-r, r
        for flag, count in sorted(((0, a), (1, b)), key=lambda t: -t[1]):
            result = ticket(str(flag)*count+suffix)
            if result:
                return f'(.single {str(bool(flag)).lower()} {result})'
        if a and b and k >= 3:
            i, j = (a+1)//2, b//2+1
            x = ticket('0'*i+'1'*j+suffix)
            if x:
                y = ticket('1'*(b-j+1)+'0'*(a-i+1)+suffix)
                if y:
                    return f'(.split {i} {j} {x} {y})'
        return None

    def branch(k, r, selected, lo, suffix):
        if k < r:
            return '(.basic (.use .dead))'
        if lo:
            hi = lo | ((1 << k)-1 if r else 0)
            opp = mask ^ lo
            for a in range(n):
                if ((hi >> a) | ((hi << (n-a)) & mask)) < lo:
                    return f'(.basic (.drop {a}))'
                if ((opp >> a) | ((opp << (n-a)) & mask)) < lo:
                    return f'(.dual {a})'
        if not r or k == r:
            seq = str(int(r>0))*k+suffix
            t = lookup(seq, 0)
            if not t:
                if r:  # Finish assigning all the remaining ones.
                    return None
                hard.append(selected)
                return f'#row{len(hard)-1}'
            if score:
                return f'(.single {str(bool(r)).lower()} {emit(n,t)})'
            if not r:
                return f'(.basic (.use (.row {t})))'
            return f'(.single true {emit(n,t)})'
        if k <= m+1:
            hit = project(k, r, suffix)
            if hit:
                stats['prefixes'] += 1
                stats['orders covered before symmetry'] += comb(k, r)
                return hit
        return None

    def build(k, r, selected, lo, suffix):
        terminal = branch(k, r, selected, lo, suffix)
        if terminal:
            return terminal, (k, r, selected, terminal, [])
        zero, z = build(k-1, r, selected, lo, '0'+suffix)
        one, o = build(k-1, r-1, [k-1]+selected, lo+(1 << (k-1)), '1'+suffix)
        space = '\n' + ' '*(n-k+2)
        value = '(.fork'+space+zero+space+one+')'
        return value, (k, r, selected, value, [z, o])

    def prove(desc):
        k, r, selected, literal, children = desc
        if literal.startswith('#row'):
            return f'(Region.exactRow {literal[1:]})'
        if children and ('#' in literal or len(literal)>24000 or literal.count('.leaf')>260):
            left, right = map(prove, children)
            return f'(Region.join {left} {right})'
        decl = f'part{len(proofs)}'
        region = f'ShortRegion {target}' if score else 'Region'
        header = f'theorem {decl} : {region} {n} {m} {k} {r} {selected} := by'
        body = f'  apply Region.regular (by decide)\n  refine ⟨{literal}, ?_⟩\n  decide +kernel'
        if score:
            body = body.replace('Region.regular (by decide)', 'ShortRegion.regular').replace('(.basic (.use .dead))','(.dead)')
            body = re.sub(r'\(\.basic \(\.drop (\d+)\)\)',r'(.drop \1)',body)
        proofs.append(header + '\n' + body + '\n')
        return decl

    with subprocess.Popen([str(helper)], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        data, desc = build(n, m, [], 0, '')
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('interval helper failed')
    joined = prove(desc)
    args = ''.join(f'\n    (row{i} : Row {n} {m} {bits})' for i,bits in enumerate(hard))
    print('Residual rows', hard)
    for op in ('row', 'drop', 'dual', 'single', 'split', 'branch', 'leaf', 'impossible'):
        stats[op] = data.count('.'+op)
    if packed:
        for group in re.findall(r'\.packed \d+ \[([^\]]*)\]',data):
            for code in map(int,group.split(',')):
                stats['leaf' if code >= 64 else 'branch' if code else 'impossible'] += 1
    print(name, 'budget', budget, 'bytes', len(data.encode()), 'declarations', len(proofs), dict(stats))
    if write:
        text = '\n'.join(proofs)
        close = f'theorem covered{args} : Search.Covered {m} := by\n  apply Region.sufficient (by decide)\n  exact {joined}'
        if score:
            if hard:
                raise ValueError('residual orders need separate proofs')
            close = f'theorem covered : AtScore {m} {score} := by\n  apply ShortRegion.sufficient\n  exact {joined.replace("Region.join","ShortRegion.join")}'
        Path('SquareFold', name + '.lean').write_text(f"""module

public import SquareFold.{module}

/-! Data from projected.py {m} --budget {budget}{flags}. The statements of all
subtree checks include their exact remaining counts and assigned ranks. -/
@[expose] public section
namespace SquareFold.Circle.Orbit.{name}

{text}
{close}

end SquareFold.Circle.Orbit.{name}
""")


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('m', type=int)
    parser.add_argument('--helper', type=Path, default=Path('../.scratch/paths'))
    parser.add_argument('--budget', type=int, default=1)
    parser.add_argument('--dry-run', action='store_true')
    parser.add_argument('--packed', action='store_true')
    parser.add_argument('--score', type=int)
    args = parser.parse_args()
    generate(args.m, args.helper, args.budget, not args.dry_run, args.packed, args.score)

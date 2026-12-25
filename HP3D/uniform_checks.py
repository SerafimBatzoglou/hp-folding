"""Recheck the all-input dual and independently audit finite walks."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

from fold import score
from octahedral import upper
import shells
from triple_obstruction import BOTH
import uniform
from walk_checks import audit, DELTAS

if not __debug__:
    raise RuntimeError('Enable assertions')

SOURCE = Path(__file__).with_name('uniform_dual.txt')
DIGEST = '1c3c329f8640e97b7e24b5c311459c5ac47be37069a5d77f87450d669164b42d'


def integrity():
    assert sha256(SOURCE.read_bytes()).hexdigest() == DIGEST
    assert uniform.RATIO == (3719, 5000)


def dual(which='both'):
    import profile_ratio
    import profile_replay
    integrity()
    assert which in ('ratio', 'replay', 'both')
    for tag, module in [('ratio', profile_ratio), ('replay', profile_replay)]:
        if which in ('both', tag):
            margin = module.check(SOURCE, 0, 0, mean=True, numerator=74380)
            assert margin == Fraction(3784532527435660233521523,
                                      19599665578316398592000000000000)


def small(limit=8, *, solver=uniform):
    """Exact optima for every word, fixing only the first edge by symmetry."""
    assert not shells.passes('HHHH', 2, (3, 4))
    assert shells.passes('HHHH', 3, (3, 4))
    assert not shells.passes('HHHHHH', 4, solver.RATIO)
    maps = [set() for _ in range(limit+1)]
    maps[0].add(0)
    paths = [0]*(limit+1)

    def visit(sites, contacts):
        n = len(sites)
        paths[n] += 1
        maps[n].add(contacts)
        if n == limit:
            return
        x, y, z = sites[-1]
        for dx, dy, dz in (DELTAS[:1] if n == 1 else DELTAS):
            u = x+dx, y+dy, z+dz
            if u in sites:
                continue
            value = contacts
            for i, v in enumerate(sites[:-1]):
                if sum((a-b)**2 for a, b in zip(u, v)) == 2:
                    value |= 1 << (limit*n+i)
            visit(sites+[u], value)

    visit([(0, 0, 0)], 0)
    checked = 0
    for n, options in enumerate(maps):
        for bits in product('HP', repeat=n):
            word = ''.join(bits)
            allowed = sum(1 << (limit*j+i) for j in range(n) for i in range(j-1)
                          if word[i] == word[j] == 'H')
            optimum = max((allowed & e).bit_count() for e in options)
            path = solver.solve(word)
            value = audit(word, path)
            assert value == score(word, path) <= optimum
            assert 4*value >= 3*optimum, (word, value, optimum)
            checked += 1
    print('Exact checks', checked, 'words, walk counts by length', paths, flush=True)


def physical(*, solver=uniform):
    word = 'H'+''.join('PPH' if x == '1' else 'H' for x in BOTH*16)
    path = solver.fast(word)
    value = audit(word, path)
    assert value == score(word, path)
    assert (value, upper(word)) == (2034, 2453)
    print('H count, score, upper', word.count('H'), value, upper(word), flush=True)


if __name__ == '__main__':
    if sys.argv[1:2] == ['--dual']:
        dual(*sys.argv[2:])
    else:
        assert len(sys.argv) == 1
        integrity()
        small()
        physical()

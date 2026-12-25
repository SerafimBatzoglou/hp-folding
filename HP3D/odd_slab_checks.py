"""Independent cubic-coordinate and exact counting checks for ODD_SLAB.md."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from fold import score
import odd_slab as alg
import slab_mix
import surface_shift
import uniform_checks
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')


def lift(x, y, z):
    return x+y, y+z, z+x


def adjacent(a, b):
    return sum((x-y)**2 for x, y in zip(a, b)) == 2


def columns():
    # Turn either way in cubic space. Test the extra hole and exceptional turn.
    shapes = [(d, sum(d)) for d in ((2, 1), (1, 2), (2, 2), (2, 3), (3, 2), (3, 3),
                                    (2, 3, 2), (2, 3, 3), (3, 3, 3))]+[((2, 2), 3)]
    tested = 0
    for d, count in shapes:
        for slope in product((-1, 1), repeat=len(d)-1):
            path = alg.tile_path(d, count, slope)
            loss = 2*int(slope == (-1, 1) and d == (2, 3, 2))
            assert len(path) == len(set(path)) == count-loss
            assert path[0] == (0, d[0]-1) and path[-1] == (len(d)-1, d[-1]-1)
            assert all(0 <= c < len(d) and 0 <= j < d[c] for c, j in path)
            for side, axis in product((-1, 1), (0, 1)):
                footprint = [(0, 0)]
                for t in slope:
                    p = list(footprint[-1])
                    p[axis] -= side*t
                    footprint.append(tuple(p))
                    axis = 1-axis
                points = [lift(footprint[c][0], int(side > 0)+side*j, footprint[c][1])
                          for c, j in path]
                assert all(adjacent(a, b) for a, b in zip(points, points[1:]))
                tested += 1
    print('Tile checks', tested, flush=True)


def pricing():
    # One term in 10^-4 contacts. For every m >= 4 the increment at m+3
    # is exactly 132813 once the extra rebate at m = 4 is past.
    for m in range(3, 501):
        n = max(2, (m+2)//3)
        s = int(m == 3)
        q = 3*n-m-s
        value = ((F(27, 2)-F(2187, 10000))*n-7*q-11*s+int(m <= 4)
                 +F(77, 25)*(s-1+F(q, 2))+s-F(1, 2)+F(27, 25)*q)
        diff = 10000*value-44271*(m-1)
        assert diff == (-5516 if s else 19413 if m == 4 else (8471, 9413, 8942)[m % 3])
    assert 34896*194 < 6770000 and 34896*162 > 5625000 and 34896*1111 > 38755000
    cases = 0
    for m in range(1, 7):
        for sizes in product((3, 4, 5, 6, 7), repeat=m):
            word = 'P'.join('H'*v for v in sizes)
            tiles = alg.layout(word)
            N, K, S, Q, M = alg.parameters(tiles)
            B = {sum(max(2, (v+2)//3) for v in sizes[:i]) for i in range(m)}
            q = sum(max(2, (v+2)//3)*3-v-(v == 3) for v in sizes)
            assert N == (sum(sizes)+q+sizes.count(3))//3 and len(Q) == q
            assert K == m and S == sizes.count(3)
            assert all(i-1 in Q and i+1 in Q and i in Q for i in M)
            assert len(M) >= S-(2*m-q)/2-1
            assert sum(i-1 in M for i in M) >= S-(m+1)/2
            assert sum(i-1 in Q for i in Q) >= q-m-1+sizes.count(4)+S
            assert all(i in B or i-1 in B for i in M)
            lower = 44271*(sum(sizes)-m)-5516*S+8471*(m-S)
            assert 10000*alg.estimate(tiles) >= lower-45800
            cases += 1
    print('Layout price checks', cases, flush=True)


def actual(faces, w, start, dz):
    # Independently generate the missing FCC sites, including cross-level pairs.
    total = 0
    for side, (q, m) in zip((-1, 1), faces):
        sites = []
        for height, marks in ((3, q), (2, m)):
            for i in marks:
                z, x = divmod(i+start, w)
                if z % 2:
                    x = w-1-x
                sites.append((i, z, lift(x, height if side == 1 else 1-height, dz*z)))
        total += sum(abs(j-i) > 1 and z != t and adjacent(x, y)
                     for (i, z, x), (j, t, y) in combinations(sites, 2))
    return total


def transverse():
    rng = Random(217)
    tests = 0
    for _ in range(40):
        word = 'P'.join('H'*rng.choice((3, 3, 3, 4, 5, 7, 11, 19)) for _ in range(17))
        tiles = alg.layout(word)
        k, D, faces = alg.split(tiles)
        for w in range(1, 6):
            for start, dz in product(range(2*w), (1, -1)):
                amount = actual(faces, w, start, dz)
                assert amount == alg.transverse(faces, w, start, dz)
                tests += 1
    # Rebuild the contribution for each pair of disjoint two-column
    # supports to the extra diagonal count, without using the solver.
    edge_tests = 0
    for W in range(2, 18):
        for d, r, t in product(range(2, 2*W), (0, 1), (0, 1)):
            i, j = 3, 3+d
            a, b = i+(1-2*r), j+(1-2*t)
            if len({i, j, a, b}) != 4:
                continue
            # Moved holes i,j use the opposite tile's cut at odd distance.
            visits = 0
            for w in range(1, W+1):
                for start in range(2*w):
                    for z in (-1, 1):
                        for x, y in ((i, j if d % 2 else b), (j, i if d % 2 else a)):
                            def pos(u, h):
                                k, c = divmod(u+start, w)
                                return lift(w-1-c if k % 2 else c, h, z*k)
                            visits += abs(x-y) > 1 and adjacent(pos(x, 2), pos(y, 3)) and (
                                (start+x)//w != (start+y)//w)
            if d >= 3:
                assert visits >= 2*(2*W-d-1)
            edge_tests += 1
    print('Cubic transverse checks', tests, 'diagonal counts', edge_tests, flush=True)


def walks():
    rng = Random(201)
    tests = 0
    for j in range(480):
        letters = ['P'*(j % 12)]
        for _ in range(rng.randrange(7, 24)):
            letters.extend(('H'*rng.choice((1, 2, 3, 3, 3, 4, 5, 6, 7, 7, 8, 9, 15, 45)),
                            'P'*rng.choice((1, 1, 2, 3, 5, 25))))
        word = ''.join(letters)
        tiles = alg.layout(word)
        if len(tiles) < 4:
            continue
        k, D, faces = alg.split(tiles)
        for dz in (-1, 1):
            w = rng.randrange(1, 13)
            walk = alg.build(word, tiles, k, w, rng.randrange(2*w), dz)
            assert audit(word, walk) == score(word, walk)
            tests += 1
        walk = alg.slab(word)
        assert audit(word, walk) == score(word, walk)
        tests += 1
    print('Walk checks', tests, flush=True)


def examples():
    assert max(surface_shift.decision(key, 9)[0] for w in slab_mix.WEIGHTS
               for key in w) == 2637784
    # Groups of four gaps, three long. Each 9-run pays 83/2 asymptotically.
    for copies in (50, 800, 5000):
        word = ('H'*9+'PHPPHPPHPP')*copies
        price = alg.estimate(alg.layout(word))
        assert price == F(83*copies, 2)
        walk = alg.slab(word)
        value = audit(word, walk)
        assert value == score(word, walk) and alg.new_class(word)
        print('Nine-H runs', copies, 'score', value, 'upper', alg.upper(word), flush=True)


if __name__ == '__main__':
    columns()
    pricing()
    transverse()
    walks()
    examples()
    uniform_checks.small(solver=alg)

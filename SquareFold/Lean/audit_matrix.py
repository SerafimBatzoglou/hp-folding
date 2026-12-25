"""Test the new bound against the manuscript's scalar credit function.

Enumerate both orientations. This is an implementation diagnostic,
independent of Lean and not used by its proofs.
"""
import sys
from pathlib import Path
from itertools import product

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_inner_counts import parts, bound


def compare(q):
    profiles = 0
    low = None
    for left, right in product(parts(q), repeat=2):
        f,c,i,A = left
        g,d,j,B = right
        for z in range(max(0, c+d+f+i+g+j-q), min(f+i,g+j)+1):
            for h in range(max(0, g+j-z-A, f+i-z-B), min(f,g,g+j-z,f+i-z)+1):
                actual = bound(q, left, right, z, h)
                assert actual is not None
                profiles += 1
                first = (q-f)*(q-g)-c*j-d*i
                assert 2*(first+f*g) >= q*q
                n, m = max(0,d-A), max(0,c-B)
                extra = A*(q-g-j)+(f+c)*B+n*d+c*m
                e = q-f-i-g-j+z
                floor = (first-(q-f)-(q-g)+max(0,f*g+extra-e-min(f,g))
                         +2*z+max(0,i-z)+max(0,j-z))
                assert actual >= floor and 2*floor >= q*q-3*q, (left,right,z,h)
                low = actual if low is None else min(low,actual)
    return profiles, low


if __name__ == '__main__':
    assert __debug__
    results = [compare(q) for q in range(13)]
    assert [v for _,v in results[:12]] == [0,0,2,3,6,9,13,17,24,30,39,47]
    print('Directed profiles through 12', sum(c for c,_ in results))
    print('Minimum credits', [v for _,v in results])

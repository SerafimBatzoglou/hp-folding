"""Adversarial checks of the separated-marks argument, independent of Lean.

Use the archive's scalar function on oriented profiles, including profiles
that may have no geometric realization. Then enumerate the possible failure
inventories in increasing a and u, without the Lean cubic or root cutoffs.
"""
from ast import literal_eval
from functools import lru_cache
from itertools import product
from pathlib import Path
from subprocess import check_output
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_inner_counts import bound, parts


def profiles(q):
    count = 0
    for left, right in product(parts(q), repeat=2):
        f, c, i, A = left
        g, d, j, B = right
        if d > A+f or c > B+g:
            continue
        # Check the largest potentially admissible separated subset.
        P = q-max(f,g)
        if P < 6:
            continue
        for z in range(max(0, c+d+f+i+g+j-q), min(f+i,g+j)+1):
            for h in range(max(0, g+j-z-A, f+i-z-B), min(f,g,g+j-z,f+i-z)+1):
                val = bound(q, left, right, z, h)
                assert val is not None and 6*val >= 5*P*P-18*P, (q,left,right,z,h,val)
                count += 1
    return count


@lru_cache(None)
def max_j(m, lower, spaced):
    # Direct enumeration, shared by all cells with the same lower bound.
    P = (lower+1)//2
    best = None
    for u in range(lower,2*m+1):
        q = max(1,(u+1)//2)
        credit = 3*(q*q-3*q)
        if spaced and P >= 6:
            credit = max(credit,5*P*P-18*P)
        limit = (36*u-credit)//9
        best = limit if best is None else max(best,limit)
    return best


def survives(c, goal, spaced):
    m = (c-1)//2
    T = 2*goal-1
    for N,L in {(m,c//2), (c//2,m)}:
        for a in range((N+1)//2,N+1):
            for b in range((L+1)//2,min(a,L)+1):
                D = 2*a*(L+2*b-T)-4*b*b
                if D > 4*L:
                    continue
                J = N*L+2*m+2*a*b-T*(a+b)
                limit = max_j(m, max(0,(D+3)//4), spaced and b<a)
                if limit is not None and J <= limit:
                    return True
    return False


if __name__ == "__main__":
    assert __debug__
    targets = {}
    for c in range(61,901):
        targets.setdefault((69*c+199)//200,c)
    tasks = [(c,t) for t,c in targets.items()] + [(62,22),(68,24)]
    assert len(tasks) == 292
    expected = [[i for i,(c,t) in enumerate(tasks) if not survives(c,t,step)]
                for step in (False,True)]
    print("Excluded", *map(len,expected), "new", sorted(set(expected[1])-set(expected[0])))
    actual = check_output(["lake","env","lean","--stdin"], text=True, input="""
import SquareFold.SpacedTable
open SquareFold
#eval IO.println (((List.finRange 292).filter Middle.basic).map Fin.val)
#eval IO.println (((List.finRange 292).filter Middle.covered).map Fin.val)
""")
    assert expected == list(map(literal_eval, actual.splitlines()))
    print("Matched all 292 indices in both checks.")
    print("Oriented profiles with 6 to 14 marks", sum(map(profiles,range(6,15))))

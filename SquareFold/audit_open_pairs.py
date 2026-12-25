"""S100. Cross-check physical profiles, sponsor prices, entries and contacts."""
from collections import Counter
from itertools import product
from random import Random
from audit_one_sponsor import check,counts,stats
from audit_one_credits import payments,stats as credit
from audit_coupled_marks import inspect
from audit_restore import grouping
from audit_matched_edges import classify
from replay_open_products import profile,CREDIT
from check_open_products import vector
from matched_edges import candidate,bonus,SURPLUS
from paired_slots import plans
from switch_ends import fold


def inventory(x,y):
    if not x or not y:
        return
    selected = set(x+y)
    expected = [Counter() for _ in range(4)]
    g = j = b = 0
    for first in selected:
        if first-1 in selected or first+1 not in selected:
            continue
        last = first+1
        while last+1 in selected:
            last += 1
        l = r = 0
        while first-2*l-2 in selected:
            l += 1
        while last+2*r+2 in selected:
            r += 1
        h = profile(last-first,int(first in y),l,r)
        for v,L in zip(expected,h[:4]):
            v.update(L)
        g += h[4]
        j += h[5]
        b += h[6]
        counts["runs"] += 1
    actual = []
    B = J = G = 0
    for d in (1,-1):
        A = grouping(x[::d])
        lone = {v[0] for v in grouping(y[::d]) if len(v)==1}
        if d==1:
            G = sum(len(v)==2 and (v[-1]-1 in y or v[-1]+1 in lone) for v in A)
        J += sum(v[-1]-d in y for v in A)
        B += sum(v[-1]-d in y and v[-1]+d not in y for v in A)
        marked = {p for p in x if p-d in y}
        L = classify(A,marked,d)
        R = classify(grouping(y[::-d]),{p-d for p in marked},-d)
        actual.extend(Counter(i for i in tags.values() if i>=3) for tags in (L,R))
    assert expected==actual and (g,j,b)==(G,J,B)
    counts["inventories"] += 1


def test(w,draw,compare=False):
    n = len(w)
    x,y = [[i for i in range(j,n,2) if w[i]=='H'] for j in (0,1)]
    for a,b in ((x,y),(y,x)):
        inventory(a,b)
        check(w,a,b,draw,extended=True)
        m = n+4+n%2
        payments(a,b,m,extended=True)
        if compare and len(grouping(a))>len(grouping(b))>0:
            old = max(v for v,h,p in plans(a,b,m,premium=True))
            v,h,p = max(plans(a,b,m,premium=True,extended=True),key=lambda z:z[0])
            if v>old:
                assert inspect(w,fold(w,h,p))>=v
                counts["improvements"] += 1


def boundaries():
    for i,(m,r,c) in enumerate(SURPLUS):
        # At each transition and right below it. Give X fewer units
        # in even cases and more in odd cases.
        M = (m*r+999)//1000+c
        for t in (M-1,M):
            dense,sparse = (m,t) if i%2 else (t,m)
            a = {2*k for k in range(dense)}
            b = {4*k+1 for k in range(sparse)}
            w = ''.join('H' if k in a or k in b else 'P' for k in range(4*sparse))
            v = inspect(w,candidate(w))
            if t==M:
                assert 4*v>=3*(m+1)
            print(m,t,v,flush=True)


def main():
    assert CREDIT==tuple(tuple(bonus(i,j) for j in range(3,10)) for i in range(3,10))
    for n,c,l,r in product(range(1,25),range(2),range(5),range(5)):
        a = vector(n,c,l,r)
        h = profile(n,c,l,r)
        for i,k in enumerate((0,7,17,24)):
            assert a[k:k+7]==tuple(h[i].count(j) for j in range(3,10))
        assert h[4:]==(a[14],a[15]+a[32],a[16]+a[33])
    for n in range(3,15):
        for v in product('HP',repeat=n):
            test(''.join(v),n<=9)
    print(counts,credit,stats,flush=True)
    rng = Random(100)
    for j in range(1000):
        s = ''.join(rng.choice(['HPHHHP','HPHPP','HPHHPH','HHHH','HPP','HPPPP','HPP',
                                'HHHPHP','HPHHHHPP']) for _ in range(rng.randrange(10,40)))
        test(s,j%20==0,j<200)
    print(counts,credit,stats,flush=True)
    assert counts["improvements"] and counts["both adjacent"]
    boundaries()


if __name__=="__main__":
    main()

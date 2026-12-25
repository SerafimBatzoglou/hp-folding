"""S99. Check long-entry counts, short HH runs and integer consequences."""
from collections import Counter
from itertools import product
from check_inner_counts import bound, parts, table, test
from matched_edges import groups, label, bonus


def extrema(q):
    # Count ordered profiles and refine the minima by the number of long firsts.
    out = Counter()
    for X,Y in product(parts(q),repeat=2):
        f,c,i,A = X
        g,d,j,B = Y
        for z in range(min(f+i,g+j)+1):
            for h in range(min(f,g)+1):
                if bound(q,X,Y,z,h)!=4*q-11:
                    continue
                for F,G in product(range(max(0,d-A),f+1),range(max(0,c-B),g+1)):
                    if bound(q,X,Y,z,h,(F,G))<=4*q-11:
                        assert A+B+F+G<=2
                        out[A+B+F+G] += 1
    return out


def pieces(u,count):
    lengths = [(u,)] if count==1 else [(j,u-j) for j in range(1,u)]
    for runs in lengths:
        for data in product(product(range(2),range(4),range(4)),repeat=count):
            # Color zero means the first H has parity X.
            if sum(1-2*c for n,(c,l,r) in zip(runs,data) if n%2):
                continue
            yield tuple((n,*row) for n,row in zip(runs,data))


def local(run,reverse):
    n,c,l,r = run
    sites = list(range(-2*l,0,2))+list(range(n+1))+list(range(n+2,n+2*r+1,2))
    d = -1 if reverse else 1
    X,Y = ([p for p in sites if p%2==a] for a in (c,1-c))
    out = []
    for side,U,V,j in [(0,X,Y,d),(1,Y,X,-d)]:
        for g in groups(U[::j]):
            t = label(g,U,V,j)
            if t>=3:
                out.append((side,d*g[0],t))
    return out


def credit(runs,reverse):
    arms = [[],[]]
    for index,row in enumerate(runs):
        for side,p,t in local(row,reverse):
            arms[side].append((index,p,t))
    total = 0
    for (i,p,t),(j,r,w) in product(*arms):
        # Overlaps always lie in the same run. At other pairs only first
        # marks on both arms contribute to this lower bound.
        if i==j and 0<r-p<=2*((t!=3)+(w!=3)):
            total += 2 if r-p==1 else 3+int(t>=8 and w>=8)
        elif t not in (6,7) and w not in (6,7) and (i!=j or p-r not in (1,3)):
            total += bonus(t,w)
    return total


def runs():
    for q in (5,6,7):
        print("extremal classes",q,extrema(q))
        for count in (1,2):
            scores = [max(credit(C,False),credit(C,True)) for C in pieces(2*q,count)]
            print("marks, runs, cases, minimum",q,count,len(scores),min(scores))
            assert min(scores)>4*q-11


def finite():
    T = []
    C = Counter()
    for q in range(15):
        tab,n = table(q,both=True)
        T.append(tab)
        C["profiles"] += n
        assert tab[-1][0]>4*q-11 or q in (5,6,7)
    # The old rounded comparison is sufficient except at these U.
    for U in range(35,1025):
        m = (U-1)//2
        old = (34622*U-108100+99999)//100000
        if m>=39:
            old = max(old,(47*U+139)//140)
        if m>=256:
            old = max(old,694*m//1000)
        t = max((9*U-1)//26-1,(34622*U-105333)//100000)
        if t>=old:
            assert m<288
            C["new sizes"] += 1
            test(m,U-m-1,t,T,C,penalty=10)
    print("comparison",C)
    # V > 0.6945m-1 suffices from m=512 onward, checking the endpoint
    # and the nonnegative differences of slopes.
    assert 6945*26>18*10000 and 69450>2*34622
    assert 6945*512*26>=9*1026*10000
    assert 69450*512-100000>=34622*1026-105332


def rounded():
    for U in range(35,2049):
        m = (U-1)//2
        v = max((9*U-1)//26,(34622*U-105332+99999)//100000)
        if m>=39:
            v = max(v,(47*U+139)//140)
        if m>=256:
            v = max(v,694*m//1000)
        if m>=512:
            v = max(v,6945*m//10000)
        for start,r in [(78,340),(156,343),(403,345),(659,346)]:
            if m>=start:
                assert 1000*v>=r*U
        assert 37*v>=12*U
        if 140*v<47*U:
            assert U in range(36,79,3) or U in range(37,53,3)
            assert 140*v>=47*(U-(1 if U%3==0 else 2))
    assert 6945*1024-10000>=3460*2050


if __name__=="__main__":
    runs()
    finite()
    rounded()

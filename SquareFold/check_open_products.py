"""S100. Prove three quadratic product bounds by exact simplex subdivision."""
from fractions import Fraction as Q
from itertools import product
from matched_edges import groups, label, bonus


def row(x,y,d):
    X = groups(x[::d])
    Y = groups(y[::-d])
    a = [label(g,x,y,d) for g in X]
    b = [label(g,y,x,-d) for g in Y]
    lone = {g[0] for g in groups(y[::d]) if len(g)==1}
    gam = sum(len(g)==2 and (g[-1]-d in y or g[-1]+d in lone) for g in X)
    j = sum(g[-1]-d in y for g in X)
    B = sum(g[-1]-d in y and g[-1]+d not in y for g in X)
    return tuple(a.count(i) for i in range(3,10))+tuple(b.count(i) for i in range(3,10))+(gam,j,B)


def vector(n,c,l,r):
    s = list(range(-2*l,0,2))+list(range(n+1))+list(range(n+2,n+1+2*r,2))
    x,y = ([i for i in s if i%2==p] for p in (c,1-c))
    return row(x,y,1)+row(x,y,-1)


def types():
    inc = ((0,0,0,0,0,0,1)*2+(1,1,0))*2
    T = {inc}
    for c,l,r in product(range(2),range(3),range(3)):
        for n in range(1,13):
            a = vector(n,c,l,r)
            T.add(a)
            if n>=9:
                assert vector(n+4,c,l,r)==tuple(p+q for p,q in zip(a,inc))
    return sorted(T)


def cross(x,y):
    return sum(v*w*bonus(i,j) for i,v in enumerate(x[:7],3) if v
               for j,w in enumerate(y[7:14],3) if w)


def reduce_rows(M):
    I = list(range(len(M)))
    for i in I[:]:
        if any(j!=i and all(M[j][k]<=M[i][k] for k in I) for j in I):
            I.remove(i)
    return [[M[i][j] for j in I] for i in I]


def certify(M):
    M = reduce_rows(M)
    v,i,j = min((v,i,j) for i,r in enumerate(M) for j,v in enumerate(r))
    if v>=1:
        return 1,0
    assert i!=j
    cells,depth = 1,0
    for k in (i,j):
        A = [r[:] for r in M]
        for h in range(len(A)):
            A[k][h] = A[h][k] = (M[i][h]+M[j][h])/2
        A[k][k] = (M[i][i]+M[j][j]+2*v)/4
        a,b = certify(A)
        cells += a
        depth = max(depth,1+b)
    return cells,depth


def check():
    T = types()
    print(len(T),"distinct vectors")
    for p,q,fac,weight in [
        (1,2,Q(6,7),lambda g,j,b:g),
        (1,1,Q(13,4),lambda g,j,b:j),
        (2,3,Q(235),lambda g,j,b:10*g+2*j+3*b),
    ]:
        def charge(a):
            return weight(a[14],a[15]+a[32],a[16]+a[33])

        def value(a,b):
            z = p*(cross(a,b)+cross(b,a))+q*(cross(a[17:],b[17:])+cross(b[17:],a[17:]))
            return z*fac/(2*(p+q)*charge(a)*charge(b))

        active = [a for a in T if charge(a)]
        M = [[value(a,b) for a in active] for b in active]
        print(fac,len(M),len(reduce_rows(M)),certify(M),flush=True)


if __name__=="__main__":
    check()

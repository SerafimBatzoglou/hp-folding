"""Check the isolated-site correction independently of the Lean proof.

Enumerate oriented incidence matrices and actual masks. Then check the
three exclusions by direct integer loops, without the Lean square-root
cutoff, cubic tail, affine endpoint shortcut or generated certificates.
"""
from itertools import product
from audit_units import bound, split
from check_inner_counts import parts


def profiles(q):
    tested = 0
    for X,Y in product(parts(q),repeat=2):
        f,c,i,A = X
        g,d,j,B = Y
        if d>A+f or c>B+g:
            continue
        for z in range(max(0,c+d+f+i+g+j-q),min(f+i,g+j)+1):
            for h in range(max(0,g+j-z-A,f+i-z-B),min(f,g,g+j-z,f+i-z)+1):
                credit = bound(q,X,Y,z,h)
                assert credit is not None
                assert q*q <= 2*credit+6*min(f+c+i,g+d+j)+9
                tested += 1
    return tested


def masks():
    tested = 0
    for n in range(1<<14):
        x,y = ({i for i in range(p,14,2) if n>>i & 1} for p in (0,1))
        for s,t in ((x,y),(y,x)):
            # A site of t counted twice has an s site on both sides.
            both = sum(z-1 in s and z+1 in s for z in t)
            for d in (1,-1):
                X = split(s,t,d)[0]
                assert sum(X[:3])<=both
                tested += 1
    return tested


def direct(c,W):
    m = (c-1)//2
    T = 2*W-1
    cells = 0
    prior = 0
    left = 0
    for N,L in {(m,c//2),(c//2,m)}:
        for b in range((L+1)//2,L+1):
            k,y = 2*b-L,L-b
            for a in range(max(b,(N+1)//2),N+1):
                x = N-a
                J = N*L + 2*m + 2*a*b - T*(a+b)
                D = 2*a*(L+2*b-T)-4*b*b
                if D>4*L:
                    continue
                for u in range(max(0,(D+3)//4),2*m+1):
                    cells += 1
                    # Necessary half bound on the larger of the two counts.
                    q = (u+1)//2
                    limit = 12*u-3*J
                    if (q*(q-3) if q>=3 else -2)>limit:
                        continue
                    K = 2*u-J+2*m
                    possible = a==b
                    i = 0
                    while i*(i-3)<=K and not possible:
                        for z in range(i+1):
                            l,r = max(0,x-k-i),max(0,x-k-z)
                            extra = max(0,k-i)*max(0,k-z)+i*z
                            if 2*(D-4*u-2*x+extra)+min(4*l*r,y*l)<=0:
                                possible = True
                                break
                        i += 1
                    if possible:
                        prior += 1
                        left += q*q<=limit+9
    assert prior>0 and not left,(c,W,cells,prior,left)
    return cells,prior


if __name__=='__main__':
    assert __debug__
    base = {}
    for c in range(61,901):
        base.setdefault((69*c+199)//200,c)
    tasks = [(c,W) for W,c in base.items()]
    for idx in [114,150,168]:
        print(idx,tasks[idx],direct(*tasks[idx]),flush=True)
    print(masks(),'physical checks')
    print(sum(profiles(q) for q in range(15)),'profiles through 14 marks')

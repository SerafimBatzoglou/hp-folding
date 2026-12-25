"""S95 independent arithmetic, using Bernstein nets and direct tests on flags."""
from itertools import product
from math import isqrt


def mass(extra):
    # Tensor quadratic Bernstein coefficients in x,y,1/m. At each of
    # the two extremes of rounding the majority, check success in
    # the same plan. All expressions are concave in that rounding.
    def evaluate(p):
        x,y,z = p
        M = 100000*2**31
        z = z//64 if extra else 0
        for N in ([147*M//125+5*z,147*M//125+6*z] if extra else [M]):
            L = M
            a,b = N-x,L-y
            T = 3*M//2+2*z if extra else 27998*M//20000
            yield 3*a*b+x*b+y*a+x*y-T*(a+b)
            for f,g,d,e in [(a,b,x,y),(b,a,y,x)]:
                A = 2*f+d-z
                yield A*(3*g+e-T)-4*g*g+(g-e)**2-(d-z)*(g-e)
                yield f-g
            yield 2*x-N
            yield 2*y-L

    M = 100000*2**31
    dims = 3 if extra else 2
    queue = [((0,0,0),M)]
    for origin,width in queue:
        assert width % 128 == 0
        vals = {idx:tuple(evaluate(tuple(v+i*width//2 for v,i in zip(origin,idx+(0,)))))
                for idx in product(range(3),repeat=dims)}
        for axis in range(dims):
            for k,row in vals.items():
                if k[axis]==1:
                    def side(i):
                        return vals[k[:axis]+(i,)+k[axis+1:]]
                    numer = [4*v-a-b for v,a,b in zip(row,side(0),side(2))]
                    assert all(v%2 == 0 for v in numer)
                    vals[k] = tuple(v//2 for v in numer)
        lo = [min(col) for col in zip(*vals.values())]
        if extra:
            lo = [min(x,y) for x,y in zip(lo[:7],lo[7:])]
        s,a,da,b,db,X,Y = lo
        if max(X,Y,s)>0 or a>0 and da>0 or b>0 and db>0:
            continue
        assert width%2==0 and width>4,(origin,width)
        queue.extend((tuple(v+i*width//2 for v,i in zip(origin,idx+(0,))),width//2)
                     for idx in product(range(2),repeat=dims))
    return len(queue)


def flags(X,Y,K,M,L,U,G,H):
    # X <= x <= Y and K <= k <= M. G controls the individual flag
    # costs, H is an upper bound on the allowed restoration term.
    def min_gain(x,t):
        return min(t*x,t*t*2)
    todo = [(0,L,0,L)]
    for p,q,r,s in todo:
        if r>q or r+p>U:
            continue
        if min_gain(X,p)+min_gain(X,r)>G(q+s):
            continue
        extra = max(K-q,0)*max(K-s,0)+p*r
        v,w = max(0,X-M-q),max(0,X-M-s)
        if 4*extra+min(8*v*w,max(0,L-M)*min(v,w))>4*H:
            continue
        if q-p+s-r<=10*(Y-X+M-K):
            return False,len(todo)
        t,d = (p+q)//2,(r+s)//2
        todo.extend([(a,b,c,e) for a,b in [(p,t),(t,q)] for c,e in [(r,d),(d,s)]])
    return True,len(todo)


def replay():
    L = 50000*2**25
    T = 34627*L//50000
    Z = L//4096
    todo = [(0,L,0,2*L)]
    fc = 0
    for X,Y,K,M in todo:
        if 2*X>L+Z or K>L+Z or K+2*X>L+2*Z:
            continue
        # Double the common allowance before corrections. Use x,k directly.
        R = max((2*T-L-k)*(2*L-2*x)-(2*L*L-2*T*(L+k))
                for x in (X,Y) for k in (K,M))
        def corr(t):
            return (Z*max(0,10*t-3*(3*L-2*Y+K))+4)//5
        # Either the correction was zero, or the quadratic inequality
        # in the adjacency count includes 6*Z*u and the rounding term.
        if R+corr(2*(2*L+Z))<0:
            continue
        reduced = R-(3*(3*L-2*Y+K)*Z)//5
        disc = 192**2*Z*Z+4*7*32*reduced
        q0 = isqrt(max(0,32*R)//7)+1
        q1 = (192*Z+isqrt(max(0,disc)))//14+1
        U = min(2*L+Z,max(q0,q1))
        C = R+corr((9*U+1)//2)
        if C<0:
            continue
        # The total effective loss cannot exceed this radius unless
        # the marked-product estimate is clipped by the double count.
        if 27*X*X>128*C:
            E = isqrt(4*C//3)+1
            slots = 2*L-Y-2*E-Z
            if (2*(L-Y-E)>L+M+Z and
                    2*slots*(L-T)>L*L+2*(Y+E)*M):
                continue
        # Original S93 directed deficit as a convex function of k.
        upper = (L+M)**2-2*(L-Y)*(2*L+M-2*T)
        upper += (Z*max(0,20*U+16*Y-6*L)+4)//5
        if upper<0:
            continue
        ok,n = flags(X,Y,K,M,L,U,lambda v:R+corr(2*U+4*v),upper)
        fc += n
        if ok:
            continue
        assert min(Y-X,M-K)>5,(X,Y,K,M)
        if Y-X>=M-K:
            t = (X+Y)//2
            todo.extend([(X,t,K,M),(t,Y,K,M)])
        else:
            t = (K+M)//2
            todo.extend([(X,Y,K,t),(X,Y,t,M)])
    return len(todo),fc


if __name__=="__main__":
    print("clean and extra",mass(False),mass(True))
    print("all",replay())

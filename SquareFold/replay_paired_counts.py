"""S97. Alternate enclosure using quadratic roots and a two-part cost bound."""
from math import isqrt


def replay(num,den,c,start):
    L = 375000*2**28
    assert L%den==L%start==0
    T = num*L//den
    Z = L//start
    # c is the score correction in twentieths.
    rho = 2*c-20
    todo = [(0,L,0,2*L)]
    for X,Y,K,M in todo:
        if 2*X>L+Z or K>L+Z or K+2*X>L+2*Z:
            continue
        # Double the common allowance before corrections. Use x,k directly.
        R = max((2*T-L-k)*(2*L-2*x)-(2*L*L-2*T*(L+k))
                for x in (X,Y) for k in (K,M))
        def corr(t):
            return (Z*max(0,40*t-rho*(3*L-2*Y+K))+19)//20
        # Either the correction was zero, or the quadratic inequality
        # in the adjacency count includes 6*Z*u and the rounding term.
        if R+corr(2*(2*L+Z))<0:
            continue
        reduced = R-(rho*(3*L-2*Y+K)*Z)//20
        disc = 192**2*Z*Z+4*7*32*reduced
        q0 = isqrt(max(0,32*R)//7)+1
        q1 = (192*Z+isqrt(max(0,disc)))//14+1
        U = min(2*L+Z,max(q0,q1))
        C = R+corr((9*U+1)//2)
        if C<0:
            continue
        # The new directed score decreases in x and k for fixed bounds
        # on gamma and blocked switches (x occurs positively once).
        if M+2*T<2*L:
            excluded = isqrt(R+corr((13*U+1)//2))+1
            if 2*excluded>=L-M:
                excluded = min(Y,excluded+Z)
            excluded = min(excluded,U)
            blocked = isqrt(C)+1
            if X==0:
                blocked = U
            elif X*X<=2*C:
                blocked = max(blocked,(8*C+X*X)//(8*X)+1)
            blocked = min(U,blocked)
            defect = 3*(4*(L-Y)*(L-T)-L*L-2*Y*M-M*blocked)
            defect += max(0,Y-excluded)*(4*L-4*T-2*M)
            error = Z*max(0,120*U+(60-3*c)*(L-Y)+20*(2*L-2*T-K))
            if 5*defect>error:
                continue
        assert min(Y-X,M-K)>5,(X,Y,K,M)
        if Y-X>=M-K:
            t = (X+Y)//2
            todo.extend([(X,t,K,M),(t,Y,K,M)])
        else:
            t = (K+M)//2
            todo.extend([(X,Y,K,t),(X,Y,t,M)])
    return len(todo)


def wide():
    # Work with twice the symmetric allowance. Invert both branches of the
    # positive part and both flag polynomials directly.
    L = 375000*2**28
    N,Z = 1221*L//1000,L//384
    todo = [(0,L,0,L)]

    def upper_root(a,b,c):
        # Outward bound on nonnegative t with a*t*t <= b*t+c.
        den = 2*a
        return max(0,(b+isqrt(max(0,b*b+4*a*c)))//den+1)

    for X,Y,K,M in todo:
        hi = N+9*Z-X
        if 2*X>N+9*Z or 2*hi<L+K:
            continue
        R = max((L-2*k)*(N-x)+3*L*(L+k)//2-2*N*L
                for x in (X,Y) for k in (K,M))
        Q = R+Z*(4*hi+2*M-6*L-16*K)
        if max(R,Q+8*L*Z)<0:
            continue
        U = min(2*L,max(upper_root(7,0,32*R),upper_root(7,192*Z,32*Q)))
        D = max(R,Q+9*Z*U)
        if D<0:
            continue
        B = U
        if X:
            limit = isqrt(D)+1
            if X*X<=2*D:
                limit = max(limit,(8*D+X*X)//(8*X)+1)
            B = min(U,limit)
        # Either no split contributes, or the extra term is monotone
        # with the number of X doubles for fixed bounds on gamma and B.
        base = min((N-L-Y)*(L+2*k) for k in (K,M))
        if 2*M<L:
            bound = isqrt(max(R,Q+13*Z*U))+1
            if 2*bound>=L-M:
                bound = Y
            bound = min(U,bound)
            directed = 3*(base-M*B)+(L-2*M)*max(0,X-bound)
            penalty = 18*hi+6*Y+24*U-22*L-52*K
            if directed>Z*max(0,penalty):
                continue
        F = min(B,max(upper_root(w,d-penalty,constant)
                      for d,constant in [(0,16*R),(176*Z,16*Q+64*U*Z)]
                      for w,penalty in [(32,0),(7,16*X)]))
        p,q = max(0,X-M-F),max(0,2*(X-M)-min(B,2*F))
        allowance = M*M-base+Z*max(0,4*(hi+U)+2*Y-8*L-16*K)
        if p*min(4*q,L-M)>4*allowance:
            continue
        assert Y-X>4 and M-K>4
        if Y-X>M-K:
            k = (X+Y)//2
            todo.extend([(X,k,K,M),(k,Y,K,M)])
        else:
            k = (K+M)//2
            todo.extend([(X,Y,K,k),(X,Y,k,M)])
    return len(todo)


if __name__=="__main__":
    print("from 640",replay(347,500,31,640))
    print("from 512",replay(3471,5000,41,512))
    print("from 384, surplus",wide())

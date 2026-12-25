"""S96. Alternate enclosure using quadratic roots and a two-part cost bound."""
from math import isqrt
from replay_split_counts import flags


def replay(num,den,c,start):
    L = 375000*2**28
    assert L%den==L%start==0
    T = num*L//den
    Z = L//start
    # c is the score correction in twentieths.
    rho = 2*c-20
    todo = [(0,L,0,2*L)]
    fc = 0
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
        if M+T<L:
            excluded = isqrt((C<<12)//2359)+1
            if 2*excluded>=L-M:
                excluded = min(Y,excluded+Z)
            excluded = min(excluded,U)
            blocked = isqrt(C)+1
            if X==0:
                blocked = U
            elif X*X<=2*C:
                blocked = max(blocked,(8*C+X*X)//(8*X)+1)
            blocked = min(U,blocked)
            defect = 4*(L-Y)*(L-T)-L*L-2*Y*M
            defect += max(0,Y-excluded)*(L-T-M)-M*blocked
            error = Z*max(0,80*U-rho*(L-Y)+30*(L-T-K))
            if 10*defect>error:
                continue
        # Original S93 directed deficit as a convex function of k.
        upper = (L+M)**2-2*(L-Y)*(2*L+M-2*T)
        upper += (Z*max(0,10*L+20*U-c*(L-Y))+4)//5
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
    print("from 768",replay(693,1000,17,768))
    print("from 1024",replay(2166,3125,26,1024))

"""S98. Independent bisection with quadratic roots and doubled allowances."""
from math import isqrt

L = 375000*2**28


def root(a,b,c):
    """Upper bound if a*t*t <= b*t+c and t>=0. Empty branches are harmless."""
    return max(0,(b+isqrt(max(0,b*b+4*a*c)))//(2*a)+1)


def replay(start,rate,c=None,off=None):
    assert L%start==L%100000==0 and (c is None)!=(off is None)
    z = L//start
    ordinary = off is None
    if ordinary:
        N = L
        T = L*rate//100000
        H = 4*(L-T)
    else:
        N = L*rate//1000
        H = L
    stack = [(0,L,0,2*L if ordinary else L)]
    boxes = 0
    while stack:
        X,Y,K,M = stack.pop()
        boxes += 1
        if ordinary:
            if 2*X>L+z or K>L+z or 2*X+K>L+2*z:
                continue
            R = max(2*(2*T-L-k)*(L-x)-2*L*L+2*T*(L+k)
                    for x in (X,Y) for k in (K,M))
            Q = R-(z*(c-50)*(3*L-2*Y+K))//50
            initial = 2*L+z
        else:
            hi = N+(off+1)*z-X
            if 2*X>N+(off+1)*z or 2*hi<L+K:
                continue
            R = max((L-2*k)*(N-x)+3*L*(L+k)//2-2*N*L
                    for x in (X,Y) for k in (K,M))
            Q = R+z*(4*hi+2*(L+M)-off*(L+2*K))
            initial = 2*L
        # Twice the allowance at t is bounded by max(R, Q+2tz).
        U = min(initial,max(root(7,0,32*R),root(7,192*z,32*Q)))
        if max(R,Q+4*U*z)<0:
            continue
        q = min(U,max(root(7,0,8*R),root(7,32*z,8*(Q+4*U*z))))
        D = max(R,Q+(4*U+8*q)*z)
        rad = isqrt(50*D//69)+1
        B = min(U,isqrt(8*D//7)+1)
        C = max(R,Q+9*z*U)
        if X*X>2*C:
            B = min(B,isqrt(C)+1)
        joint = (217*rad+99)//100-min(X,rad)
        restored = max(0,X-rad)
        if ordinary:
            E = (L-Y)*(H+2*M)-L*(L+2*M)
            penalty = 200*U+(100-c)*(L-Y)
        else:
            E = min((N-L-Y)*(L+2*k) for k in (K,M))
            penalty = 6*hi+8*U-off*(L+2*K)
        # S97, splitting one in three.
        if H>=2*M:
            blocked = min(B,joint) if H>=5*M else B
            test = 3*(E-M*blocked)+restored*(H-2*M)
            if ordinary:
                if 25*test>z*max(0,3*penalty+50*(H-2*K)):
                    continue
            elif test>z*max(0,3*penalty+6*Y+2*(H-2*K)):
                continue
        # S98, splitting one in two. Minimize over the two B endpoints.
        if H>=3*M+U:
            blocked = min(B,joint) if H>=5*M+U else B
            test = min(2*(E-M*b)+restored*(H-3*M-U+b) for b in (0,blocked))
            if ordinary:
                if 25*test>z*max(0,2*penalty+25*(H-3*K)):
                    continue
            elif test>z*max(0,2*penalty+6*Y+H-3*K):
                continue
        if not ordinary:
            F = min(B,max(root(w,d-v,r)
                          for d,r in ((0,16*R),(176*z,16*Q+64*U*z))
                          for w,v in ((32,0),(7,16*X))))
            p = max(0,X-M-F)
            twice = max(0,2*(X-M)-min(B,2*F))
            loss = z*max(0,4*(hi+U)+2*Y-off*(L+2*K))
            if p*min(4*twice,L-M)>4*(M*M-E+loss):
                continue
        assert min(Y-X,M-K)>4,(X,Y,K,M)
        if Y-X>=M-K:
            t = (X+Y)//2
            stack.extend([(X,t,K,M),(t,Y,K,M)])
        else:
            t = (K+M)//2
            stack.extend([(X,Y,K,t),(X,Y,t,M)])
    return boxes


if __name__=="__main__":
    for m,t,c in [(256,69400,100),(512,69450,100),(512,69480,155),(512,69500,180)]:
        print(m,t,c,replay(m,t,c=c))
    for m,n,a in [(256,1221,8),(512,1220,8),(1536,1219,8),(2048,1218,10)]:
        print(m,n,a,replay(m,n,off=a))

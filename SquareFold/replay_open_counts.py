"""S100. Independent bisection with quadratic roots and doubled allowances."""
from math import isqrt

L = 375000*2**28


def root(a,b,c):
    """Upper bound if a*t*t <= b*t+c and t>=0. Empty branches are harmless."""
    return max(0,(b+isqrt(max(0,b*b+4*a*c)))//(2*a)+1)


# Coefficients on gamma,J,B indexed by the product constant.
JOINT = {65:(6,1,1), 124:(10,2,-2), 159:(10,1,2), 206:(10,2,2),
         726:(20,3,4), 776:(20,3,5), 879:(20,4,5)}


def replay(start,rate,c=None,off=None,*,residue=None,joint=False):
    d0 = 6 if residue is None else residue
    alpha = max(0,d0-2)
    assert 0<=d0<=6 and (residue is None or off is not None)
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
            # Twice P drops by (N-N0)*(1+2*k). Round the half upward.
            Q = R+z*((alpha*(2*hi+L+M)+1)//2-off*(L+2*K))
            initial = 2*L
        # Twice the allowance at t is bounded by max(R, Q+2tz).
        U = min(initial,max(root(7,0,32*R),root(7,192*z,32*Q)))
        if residue is not None and max(R,Q+20*z*z)<0:
            continue
        if max(R,Q+4*U*z)<0:
            continue
        q = min(U,max(root(7,0,8*R),root(7,32*z,8*(Q+4*U*z))))
        D = max(R,Q+(4*U+8*q)*z)
        rad = isqrt(3*D//7)+1
        B = min(U,isqrt(8*D//7)+1)
        C = max(R,Q+9*z*U)
        if X*X>2*C:
            B = min(B,isqrt(C)+1)
        J = min(U,isqrt(13*D//8)+1)
        restored = max(0,X-rad)
        if ordinary:
            E = (L-Y)*(H+2*M)-L*(L+2*M)
            penalty = 200*U+(100-c)*(L-Y)
        else:
            E = min((N-L-Y)*(L+2*k) for k in (K,M))
            penalty = d0*hi+8*U-off*(L+2*K)
        if H>=3*M+J:
            # A multiple of the joint inequality may be added before
            # minimizing over the endpoints of the box for B and J.
            test = None
            products = JOINT if joint else {235:(10,2,3)}
            for factor,(r0,r1,r2) in products.items():
                cut = isqrt(factor*D//2)+1
                residual = 2*M-restored
                w = min((H-3*M-J)//r0,restored//r1,
                        abs(residual)//abs(r2) if r2*residual>0 else 0)
                low = max(min(2*(E-M*b)+restored*(H-3*M-j+b)
                              +v*(r0*rad+r1*j+r2*b-cut)
                              for j in (0,J) for b in (0,B)) for v in (0,w))
                test = low if test is None else max(low,test)
            if ordinary:
                if 25*test>z*max(0,2*penalty+25*(H-3*K)):
                    continue
            elif test>z*max(0,2*penalty+d0*Y+H-3*K):
                continue
        if not ordinary:
            F = min(B,max(root(w,d-v,r)
                          for d,r in ((0,16*R),(176*z,16*Q+64*U*z))
                          for w,v in ((32,0),(7,16*X))))
            p = max(0,X-M-F)
            twice = max(0,2*(X-M)-min(B,2*F))
            loss = z*max(0,alpha*hi+4*U+2*Y-off*(L+2*K))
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


def endpoints(rows):
    """Check advertised thresholds by testing each capacity requirement."""
    floors = [(474,34600),(507,34620),(596,34650),(711,34670),(915,34700),
              (1106,34720),(1517,34740),(1718,34750),(2103,34760),(2738,34770),
              (3353,34775),(4090,34780),(6946,34790),(11243,34795),(21094,34799),
              (28023,34800),(42210,34801),(84646,34802)]
    losses = [(34803,194182),(34800,191200),(34750,169500)]
    scale = 10**5
    for r,c in losses:
        assert 105332+320*(r-34622)<=c and scale+2*r<=c
    # From 100000 on the final row alone covers all the claims.
    assert rows[-1][0]<=scale and (rows[-1][1]-2*floors[-1][1])*scale>=scale+2*floors[-1][1]
    for U in range(321,2*scale+1):
        m = (U-1)//2
        assert 2*m+1<=U<=2*m+2
        T = next(t for a,t in reversed(rows) if m>=a)
        req = max([r*U-c for r,c in losses]+[r*U for a,r in floors if m>=a])
        v = (req-1)//scale
        # This integer would violate at least one assertion.
        assert 26*(v+1)<9*U or scale*v<34622*U-105332 or scale*(v+1)<=T*m
    print("checked",2*scale-320,"intermediate capacities")


if __name__=="__main__":
    ordinary = [(160,69400),(192,69450),(256,69530),(320,69550),(512,69575),
                (768,69580),(1024,69590),(1536,69597),(2048,69600),
                (4096,69604),(8192,69605),(16384,69606)]
    surplus = [(256,1212,10),(256,1208,12),(512,1214,8),(512,1212,9),(1024,1208,11)]
    for n,r in ordinary:
        print(n,r,replay(n,r,c=100),flush=True)
    for n,r,a in surplus:
        print(n,r,a,replay(n,r,off=a),flush=True)
    from matched_edges import ORDINARY, SURPLUS
    assert ordinary==ORDINARY and surplus==SURPLUS
    endpoints(ordinary)

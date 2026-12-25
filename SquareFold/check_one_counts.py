"""S98. Integer enclosures for all sizes in ONE_SPONSOR.md."""
from math import isqrt
from itertools import product

S = 300000*2**29


def verify(rate,loss,start):
    assert S%start==0
    Z = S//start
    T = rate*S//100000
    # loss in hundredths of a contact
    c = loss
    size = 0
    # The normalized variables here are x and k.
    todo = [(0,0,S)]
    while todo:
        l,r,h = todo.pop()
        size += 1
        x,k = l+h,r+2*h
        a,A = S-x,S-l
        B,b = (S+r)//2,(S+k)//2
        if 2*l>S+Z or B>A+Z or r>S+Z:
            continue
        P = max(2*(p+q)*T-S*S-2*p*q for p,q in product((a,A),(B,b)))
        def cap(t):
            return P+(max(0,100*t-(2*c-100)*(a+B))*Z+99)//100
        u = 2*S+Z
        for _ in range(5):
            if cap(3*u)<0:
                break
            u = min(u,isqrt(64*cap(3*u)//7)+1)
        if cap(2*u)<0:
            continue
        q = u
        for _ in range(4):
            q = min(q,isqrt(16*cap(2*u+2*q)//7)+1)
        D = cap(2*u+4*q)
        R = isqrt(100*D//69)+1
        blocked = min(u,2*(isqrt(4*D//7)+1))
        if l:
            g = 2*cap((9*u+1)//2)
            if 2*g<l*l:
                blocked = min(blocked,isqrt(g)+1)
        H = 4*S-4*T
        gap = max(0,l-R)
        core = 4*a*(S-T)-S*S-2*x*k
        common = 800*u+(400-4*c)*a
        if H>=2*k:
            W = blocked
            if H>=5*k:
                W = min(W,(217*R+99)//100-min(l,R))
            lhs = 3*(core-W*k)+gap*(H-2*k)
            rhs = 3*common+200*(H-2*r)
            if 100*lhs>Z*max(0,rhs):
                continue
        if H>=3*k+u:
            W = blocked
            if H>=5*k+u:
                W = min(W,(217*R+99)//100-min(l,R))
            lhs = 2*core+gap*(H-3*k-u)-W*max(0,2*k-gap)
            rhs = 2*common+100*(H-3*r)
            if 100*lhs>Z*max(0,rhs):
                continue
        assert h>2 and h%4==0,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+h)))
    return size


def wide(ratio,off,m):
    # X is the majority. Only the case with more X units needs subdivision.
    N = ratio*S//1000
    assert S%m==0
    Z = S//m
    todo = [(0,0,S)]
    size = 0
    while todo:
        l,r,h = todo.pop()
        size += 1
        x,k = l+h,r+h
        a,A = N-x,N+(off+1)*Z-l
        b,B = (S+r)//2,(S+k)//2
        if A<b or 2*l>N+(off+1)*Z:
            continue
        assert h%4==0
        P = max(3*S*(v+w)//2-N*S-2*v*w for v,w in product((a,N-l),(b,B)))

        def cap(t):
            return P+Z*max(0,t+2*(A+B)-off*(S//2+r))

        u = 2*S
        for _ in range(5):
            if cap(3*u)<0:
                break
            u = min(u,isqrt(64*cap(3*u)//7)+1)
        if cap(2*u)<0:
            continue
        qmax = u
        for _ in range(4):
            qmax = min(qmax,isqrt(16*cap(2*u+2*qmax)//7)+1)
        D = cap(2*u+4*qmax)
        rad = isqrt(100*D//69)+1
        blocked = min(u,2*(isqrt(4*D//7)+1))
        G = 2*cap((9*u+1)//2)
        if 2*G<l*l:
            blocked = min(blocked,isqrt(G)+1)
        core = min((a-S)*(S+2*t) for t in (r,k))
        if 2*k<S:
            W = blocked
            if 5*k<=S:
                W = min(W,(217*rad+99)//100-min(l,rad))
            left = 3*(core-k*W)+max(0,l-rad)*(S-2*k)
            right = Z*max(0,18*A+6*x+24*u-3*off*(S+2*r)+2*(S-2*r))
            if left>right:
                continue
        if 3*k+u<S:
            W = blocked
            if 5*k+u<=S:
                W = min(W,(217*rad+99)//100-min(l,rad))
            gap = max(0,l-rad)
            left = 2*core+gap*(S-3*k-u)-W*max(0,2*k-gap)
            right = Z*max(0,12*A+6*x+16*u-2*off*(S+2*r)+S-3*r)
            if left>right:
                continue
        # Largest flag f satisfies min(2f^2, xf+7f^2/16) <= 2 C(2u+11f/2).
        F = blocked
        for _ in range(5):
            D = 2*cap(2*u+(11*F+1)//2)
            quad = (isqrt(64*l*l+112*D)-8*l)//7+1
            F = min(F,max(isqrt(D//2)+1,quad))
        p,q = max(0,l-k-F),max(0,l-k-min(F,(blocked+1)//2))
        if 4*(core-k*k)+p*min(8*q,S-k)>4*Z*max(0,4*A+4*u+2*x-off*(S+2*r)):
            continue
        assert h>8,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+w)))
    return size


def joint():
    from fractions import Fraction as Q
    def lower(t):
        return min(t+t*t if t<=Q(1,2) else 2*t-Q(1,4),
                   2*t-Q(9,8)*t*t,(1+t)/2)
    assert lower(Q(47,100))>Q(69,100)
    assert Q(628,1000)**2>Q(69,100)*Q(4,7)
    for i in range(91,100):
        t = Q(1542,10*(i+1))-1
        assert 0<t<1 and lower(t)*Q(i,100)**2>Q(69,100)


ordinary = [(69400,100,256),(69450,100,512),(69480,155,512),(69500,180,512)]
surplus = [(1221,8,256),(1220,8,512),(1219,8,1536),(1218,10,2048)]


def ratios():
    for r in [34620,34650,34670,34700,34710,34720,34725,34730,34740,34745,34749]:
        stop = min(max(m,(c*1000+t-1)//(t-2*r)) for t,c,m in ordinary if t>2*r)
        last = 255
        for m in range(256,stop):
            v = max((t*m-c*1000)//100000+1 for t,c,a in ordinary if a<=m)
            if 100000*v<2*r*(m+1):
                last = m
        print(r,last+1)


if __name__=="__main__":
    joint()
    for p in ordinary:
        print(p,verify(*p))
    for p in surplus:
        print(p,wide(*p))
    ratios()

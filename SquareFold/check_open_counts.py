"""S100. Integer box enclosures, using the bounds from check_open_products."""
from math import isqrt
from itertools import product

S = 300000*2**29


# S104. The last entry bounds the square of the weighted count in units of D.
JOINT = ((10,2,-2,124), (6,1,1,65), (20,3,4,726), (20,3,5,776),
         (20,4,5,879), (10,2,2,206), (10,1,2,159))


def directed(l,k,H,B,R,U,D,joint):
    gap = max(0,l-R)
    h = H-3*k-U
    w = max(0,2*k-gap)
    base = gap*h-B*w
    improvement = 0
    for a,i,j,c in JOINT if joint else ((10,2,3,235),):
        # j<0 can be used if the coefficient of B before correction is positive.
        t = min(h//a,gap//i,max(0,(2*k-gap)//j))
        improvement = max(improvement,t*(a*R+max(j,0)*B+i*U-isqrt(c*D)-1))
    return base+improvement


def verify(rate,loss,start,*,joint=False):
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
        R = isqrt(6*D//7)+1
        blocked = min(u,2*(isqrt(4*D//7)+1))
        if l:
            g = 2*cap((9*u+1)//2)
            if 2*g<l*l:
                blocked = min(blocked,isqrt(g)+1)
        H = 4*S-4*T
        core = 4*a*(S-T)-S*S-2*x*k
        common = 800*u+(400-4*c)*a
        U = min(u,isqrt(13*D//4)+1)
        if H>=3*k+U:
            lhs = 2*core+directed(l,k,H,blocked,R,U,D,joint)
            rhs = 2*common+100*(H-3*r)
            if 100*lhs>Z*max(0,rhs):
                continue
        assert h>2 and h%4==0,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+h)))
    return size


def wide(ratio,off,m,*,residue=None,joint=False):
    d = 6 if residue is None else residue
    assert 0<=d<=6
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
            return P+Z*max(0,t+(max(0,d-2)*(A+B)+1)//2-off*(S//2+r))

        u = 2*S
        for _ in range(5):
            if cap(3*u)<0:
                break
            u = min(u,isqrt(64*cap(3*u)//7)+1)
        if cap(2*u)<0 or (residue is not None and cap(10*Z)<0):
            continue
        qmax = u
        for _ in range(4):
            qmax = min(qmax,isqrt(16*cap(2*u+2*qmax)//7)+1)
        D = cap(2*u+4*qmax)
        rad = isqrt(6*D//7)+1
        blocked = min(u,2*(isqrt(4*D//7)+1))
        G = 2*cap((9*u+1)//2)
        if 2*G<l*l:
            blocked = min(blocked,isqrt(G)+1)
        core = min((a-S)*(S+2*t) for t in (r,k))
        U = min(u,isqrt(13*D//4)+1)
        if 3*k+U<S:
            left = 2*core+directed(l,k,S,blocked,rad,U,D,joint)
            right = Z*max(0,2*d*A+d*x+16*u-2*off*(S+2*r)+S-3*r)
            if left>right:
                continue
        # Largest flag f satisfies min(2f^2, xf+7f^2/16) <= 2 C(2u+11f/2).
        F = blocked
        for _ in range(5):
            D = 2*cap(2*u+(11*F+1)//2)
            quad = (isqrt(64*l*l+112*D)-8*l)//7+1
            F = min(F,max(isqrt(D//2)+1,quad))
        p,q = max(0,l-k-F),max(0,l-k-min(F,(blocked+1)//2))
        if 4*(core-k*k)+p*min(8*q,S-k)>4*Z*max(0,max(0,d-2)*A+4*u+2*x-off*(S+2*r)):
            continue
        assert h>8,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+w)))
    return size


def ratios(rows):
    def lower(m,U):
        return max((9*U+25)//26-1,(34622*U-105332+99999)//100000,
                   max(t*m//100000 for n,t in rows if n<=m))

    first = rows[0][0]
    final,rate = rows[-1]
    for r in (34600,34620,34650,34670,34700,34720,34740,34750,34760,34770,34775,34780,
              34790,34795,34799,34800,34801,34802,34803):
        scale = 100000
        delta = rate-2*r
        # Below first use S99, from final on use the last row.
        loss = max([105332+2*first*max(r-34622,0),scale+2*r]+
                   [r*U-scale*lower(m,U) for m in range(first,final) for U in (2*m+1,2*m+2)])
        if delta:
            stop = max(final,(scale+2*r+delta-1)//delta)
            last = max((m for m in range(first,stop)
                        for U in (2*m+1,2*m+2) if scale*lower(m,U)<r*U),default=first-1)
        print(r,last+1 if delta else None,loss)


if __name__=="__main__":
    from matched_edges import ORDINARY, SURPLUS
    for n,t in ORDINARY:
        print(n,t,verify(t,100,n),flush=True)
    for n,r,c in SURPLUS:
        print(n,r,c,wide(r,c,n),flush=True)
    ratios(ORDINARY)

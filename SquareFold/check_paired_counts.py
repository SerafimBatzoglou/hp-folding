"""S97. Integer enclosures for all sizes in PAIRED_SLOTS.md."""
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
        # The same bound controls both the incidence sum and exclusions.
        g = 2*cap((9*u+1)//2)
        if g<0:
            continue
        if k+2*T<2*S:
            gam = min(u,isqrt(2*cap((13*u+1)//2))+1+(Z if 2*x+k>S else 0))
            blocked = min(u,isqrt(g)+1)
            if 2*g>=l*l:
                blocked = min(u,max(blocked,g//max(1,l)+l//8+2)) if l else u
            # Lower bound on the left, upper bound on the right.
            core = 2*a*(2*S+k-2*T)-S*S-2*S*k-blocked*k
            scaled = 3*core+max(0,l-gam)*(4*S-4*T-2*k)
            residual = 2400*u+(1200-12*c)*a+200*(4*S-4*T-2*r)
            if 100*scaled>max(0,residual)*Z:
                continue
        assert h>2 and h%4==0,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+h)))
    return size


def wide():
    # X is the majority. Only the case with more X units needs subdivision.
    N = 1221*S//1000
    Z = S//384
    todo = [(0,0,S)]
    for l,r,h in todo:
        x,k = l+h,r+h
        a,A = N-x,N+9*Z-l
        b,B = (S+r)//2,(S+k)//2
        if A<b or 2*l>N+9*Z:
            continue
        assert h%4==0
        P = max(3*S*(v+w)//2-N*S-2*v*w for v,w in product((a,N-l),(b,B)))

        def cap(t):
            return P+Z*max(0,t+2*(A+B)-4*S-8*r)

        u = 2*S
        for _ in range(5):
            if cap(3*u)<0:
                break
            u = min(u,isqrt(64*cap(3*u)//7)+1)
        if cap(2*u)<0:
            continue
        D = 2*cap((9*u+1)//2)
        blocked = isqrt(D)+1
        if 2*D>=l*l:
            blocked = max(blocked,D//l+l//8+2) if l else u
        blocked = min(u,blocked)
        core = min((a-S)*(S+2*t) for t in (r,k))
        if 2*k<S:
            rad = isqrt(2*cap((13*u+1)//2))+1
            gam = min(u,rad if 2*rad<S-k else x)
            left = 3*(core-k*blocked)+max(0,l-gam)*(S-2*k)
            right = Z*max(0,18*A+6*x+24*u-24*(S+2*r)+2*(S-2*r))
            if left>right:
                continue
        # Largest flag f satisfies min(2f^2, xf+7f^2/16) <= 2 C(2u+11f/2).
        F = blocked
        for _ in range(5):
            D = 2*cap(2*u+(11*F+1)//2)
            quad = (isqrt(64*l*l+112*D)-8*l)//7+1
            F = min(F,max(isqrt(D//2)+1,quad))
        p,q = max(0,l-k-F),max(0,l-k-min(F,(blocked+1)//2))
        if 4*(core-k*k)+p*min(8*q,S-k)>4*Z*max(0,4*A+4*u+2*x-8*(S+2*r)):
            continue
        assert h>8,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+w)))
    return len(todo)


def thresholds():
    bounds = [(69400,155,640),(69420,205,512)]
    for r in [34620,34640,34650,34656,34660,34670,34680,34690,34700,34705,34709]:
        stop = min((1000*c+t-1)//(t-2*r) for t,c,m in bounds if t>2*r and (c*1000+t-1)//(t-2*r)>=m)
        first = min(m for t,c,m in bounds)
        last = max(m for m in range(first,stop)
                   if 100000*max((t*m-1000*c+99999)//100000 for t,c,a in bounds if m>=a)
                   <2*r*(m+1))
        print(r,last+1)


if __name__=="__main__":
    print("ordinary",verify(69400,155,640))
    print("large",verify(69420,205,512))
    print("wide",wide())
    thresholds()

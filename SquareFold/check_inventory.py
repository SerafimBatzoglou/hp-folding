"""S111. Extra symmetric contacts from the inventory of unmarked doubles."""
from fractions import Fraction
from itertools import product
from math import isqrt
from check_open_counts import JOINT, S, directed
from check_open_products import types, cross, certify


def twice(v, w, a, b):
    # a/2 and b are the required double counts per mark on X and Y.
    q = sum(w[:7])+sum(w[5:7])
    assert q == sum(w[7:14])+sum(w[12:14])
    x = a*q-2*sum(w[1:7])
    y = b*q-sum(w[8:14])
    assert min(x,y)>=0
    return 2*cross(v,w) + (v[8]+v[12])*x + 2*(v[1]+v[5])*y


def products():
    T = types()
    for a,b,G,F in [(2,3,61,173), (3,4,59,165)]:
        for p,f,g,j in [(3,G,10,0), (5,F,10,2)]:
            def charge(v):
                return g*v[14]+j*(v[15]+v[16]+v[32]+v[33])

            def entry(v,w):
                def pair(x,y):
                    return twice(x,y,a,b)+twice(y,x,a,b)
                s = p*pair(v,w)+(20-p)*pair(v[17:],w[17:])
                return Fraction(f*s,80*charge(v)*charge(w))

            H = list(filter(charge,T))
            M = [[entry(v,w) for w in H] for v in H]
            print("product",a,b,f,len(H),certify(M),flush=True)



def weighted_limits(P,u,q,x,y2):
    """Coefficients for 10 gamma and 10 gamma + 2 J + 2 B, respectively."""
    for a,b,o,G,F in [(2,3,8,61,173),(3,4,10,59,165)]:
        if 2*x>=a*q and y2>=2*b*q:
            D = P(2*u+o*q)
            yield isqrt(G*D),isqrt(F*D)


def finite():
    sizes = boxes = refined = 0
    for m,e in product(range(25,512),range(2)):
        U = 2*m+1+e
        v = (34813*U-160001)//100000
        if 26*(v+1)<9*U or 100000*v<34622*U-105332:
            continue
        sizes += 1
        for N,L in sorted({(m,m+e),(m+e,m)}):
            for a in range((N+1)//2,N+1):
                x = N-a
                for b in range((L+1)//2,min(a,L)+1):
                    P = (2*v+1)*(a+b)-N*L-2*a*b
                    if P < -11:
                        continue
                    assert a>b
                    boxes += 1
                    k = 2*b-L
                    u = (192+isqrt(192**2+1792*P))//14
                    if P+2*u<0:
                        continue
                    q = min(u,(32+isqrt(32**2+448*(P+2*u)))//14)
                    D = P+2*u+4*q
                    R = min(x,isqrt(6*D//7))
                    J = min(u,isqrt(13*D//4))
                    B = min(J,2*isqrt(4*D//7))
                    if x*x>4*P+18*u:
                        B = min(B,isqrt(2*P+9*u))
                    d = 4*(L-v-1)
                    c = a*(d+2*k)-L*(L+2*k)-8*u

                    def test(t):
                        return c+t*(d-3*k-J)-max(0,k-t)*B

                    if min(test((x-R)//2),test(x//2))>0:
                        continue
                    refined += 1
                    rows = [(g,h,l,isqrt(f*D)) for g,h,l,f in JOINT]
                    for r,z in weighted_limits(lambda w:P+w,u,q,x,L-k):
                        R = min(R,r//10)
                        rows.append((10,2,2,z))
                    for r in range(R+1):
                        t = (x-r)//2
                        for j in range(J,-1,-1):
                            A = c+t*(d-3*k-j)
                            if A>max(0,k-t)*B:
                                break
                            lo,hi = 0,min(j,B)
                            for g,h,l,w in rows:
                                if l>0:
                                    hi = min(hi,(w-g*r-h*j)//l)
                                else:
                                    lo = max(lo,-((w-g*r-h*j)//(-l)))
                            assert lo>hi or A>max((k-t)*lo,(k-t)*hi),(m,e,N,L,v,a,b,r,j)
    print("finite",sizes,boxes,refined,flush=True)


def band(start,stop,e):
    assert S%start==0 and (stop==0 or S%stop==0)
    Z,Z0 = S//start,S//stop if stop else 0
    T = 69626*S//100000
    H = 4*(S-T)
    size = 0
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
        # c=0.90 with one extra H, c=1.25 at equal counts.
        deduct = e*min(2*S+r-2*T,S+a-T)

        def cap(t):
            z = 10*(t-deduct)-(8 if e else 15)*(a+B)
            return P+(max(z*Z,z*Z0)+9)//10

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
        g = 2*cap((9*u+1)//2)
        if 2*g<l*l:
            blocked = min(blocked,isqrt(g)+1)
        J = min(u,isqrt(13*D//4)+1)
        if H>=3*k+J:
            core = a*H-S*S-2*x*k
            best = directed(l,k,H,blocked,R,J,D,True)
            for rad,bound in weighted_limits(cap,u,q,l,S-k):
                radius = min(R,rad//10+1)
                gap = max(0,l-radius)
                slack = H-3*k-J
                w = max(0,2*k-gap)
                t = min(slack//10,gap//2,w//2)
                bump = t*max(0,10*radius+2*(blocked+J)-bound-1)
                best = max(best,gap*slack-blocked*w+bump)
            credit = e*min(H+2*r,4*a-2*S-2*k-Z)
            common = 5*(8*u-credit)+(2*(S+Z-l//2) if e else -5*a)
            rhs = 2*common+5*(H-3*r)
            if 5*(2*core+best)>max(Z0*rhs,Z*rhs):
                continue
        assert h>2 and h%4==0,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+h)))
    return size


if __name__=="__main__":
    products()
    finite()
    ends = [512,768,1536,3072,6144,12288,24576,0]
    for a,b in zip(ends,ends[1:]):
        print("band",a,b,band(a,b,0),band(a,b,1),flush=True)

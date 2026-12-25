"""S117. Check the unreduced product at corners, intersections and seeded counts."""
from collections import Counter
from random import Random


C = Counter()


def threshold(m,hh):
    return (18*m+76)//77+(4 if hh else 2)


def test(N,L,a,b,p,q,hh):
    m = min(N,L)
    R = min(p,q)
    if 4*R>=m+8*hh:
        return
    assert m>=124 and a>=b and R>=threshold(m,hh)
    C["profiles"] += 1
    x,k = N-a,2*b-L
    u = min(N+L,L-q+2*x) if hh else 0
    Z = p*q+(0 if hh else m-p)
    h,j = a+b,2+hh
    A,B = max(0,N-4*x-3*q),max(0,N-3*x-2*q)
    old = max(0,p-2*k)*A-h*j
    target = (3*m+4)*h-2*(N*L+2*a*b-2*u+2*p*q+2*Z)
    # Twice the two extra terms are increasing and decreasing in T.
    # The minimum of their maximum is at an endpoint, the kink or
    # the crossing of the first term with either affine piece.
    lo = max(p-2*k,0)
    choices = {lo,p,max(p-k,lo)}
    for Y in (0,B):
        t = (2*(p-k)*Y-(2+j)*h)//(A+2*Y+2*q)
        choices.update((t,t+1))
    credit = min(max(0,T*A-h*j,2*(max(0,p-k-T)*B-T*q-(j+1)*h))
                 for T in choices if lo<=T<=p)
    assert credit>target,(N,L,a,b,p,q,hh,target,credit)
    C["previous product insufficient"] += max(0,old)<=target
    C["without HH"] += not hh
    C["R above m/4"] += 4*R>m
    C["X units above m"] += a>m


if __name__=="__main__":
    rng = Random(117)
    for m in [*range(1,2501),10000,100000,1000000]:
        for hh in (False,True):
            R = threshold(m,hh)
            # Include the intersection of the two bonuses at T = p - 2k.
            A,B = m-3*R,m-2*R
            den = 2*(A+B+2*R)
            if den<=0:
                continue
            k0 = (R*(A+2*R)+(4+int(hh))*(3*m//2))//den
            for x in {0,1,m//2,m//4,max(0,A//4),max(0,A//4+1)}:
                a = m-x
                for k in {0,R//2,R//2+1,m-2*x,k0-2,k0-1,k0,k0+1,k0+2}:
                    b = (m+k+1)//2
                    if m<=2*b<=2*a:
                        test(m,m,a,b,R,R,hh)
    print("balanced boundary",C)
    for i in range(100000):
        m = rng.randrange(124,10001)
        N,L = m,m+rng.choice((0,1,2,m//4,m//2,m))
        if rng.randrange(2):
            N,L = L,N
        hh = bool(i%2)
        p = q = threshold(m,hh)+rng.choice((0,0,1,2))
        if hh and i%3:
            if i%3==1:
                p = rng.randrange(p,m+1)
            else:
                q = rng.randrange(q,m+1)
        x = rng.choice((0,max(0,(m-3*q)//4),m//4,rng.randrange(N//2+1)))
        a = N-x
        if 2*a>=L:
            b = rng.choice(((L+1)//2,min(a,L),rng.randrange((L+1)//2,min(a,L)+1)))
            test(N,L,a,b,p,q,hh)
    print("combined",C)
    assert C["previous product insufficient"]>0

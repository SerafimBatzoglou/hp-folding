"""S96. Exact scaled integer bounds. See THREE_SPONSORS.md."""
from math import isqrt
from itertools import product

S = 300000*2**29


def verify(rate,loss,start):
    assert S%start==0
    Z = S//start
    T = rate*S//100000
    # loss in hundredths of a contact
    c = loss
    size = flags = 0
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
        if k+T<S:
            gam = min(u,isqrt(4096*g//2359)+1+(Z if 2*x+k>S else 0))
            blocked = min(u,isqrt(g)+1)
            if 2*g>=l*l:
                blocked = min(u,max(blocked,g//max(1,l)+l//8+2)) if l else u
            # Lower bound on the left, upper bound on the right.
            core = 2*a*(2*S+k-2*T)-S*S-2*S*k
            core += max(0,l-gam)*(S-T-k)-blocked*k
            residual = 800*u+(200-4*c)*a+300*(S-T-r)
            if 100*core>max(0,residual)*Z:
                continue
        D = 2*a*(2*S+k-2*T)-(S+k)**2-(max(0,200*S+400*u-4*c*a)*Z+99)//100
        if D>0:
            continue
        work = [(0,S,0,S)]
        while work:
            I,i,J,j = work.pop()
            flags += 1
            if I+J>u or j<I or J>A-B+Z:
                continue
            if I*min(l,2*I)+J*min(l,2*J)>2*cap(2*u+4*(i+j)):
                continue
            p,q = max(0,l-k-i),max(0,l-k-j)
            R = I*J+max(0,r-i)*max(0,r-j)
            if 4*(D+R)+min(8*p*q,max(0,S-k)*min(p,q))>0:
                continue
            if max(i-I,j-J)<=4*h:
                break
            if i-I>=j-J:
                mid = (I+i)//2
                work.extend([(I,mid,J,j),(mid,i,J,j)])
            else:
                mid = (J+j)//2
                work.extend([(I,i,J,mid),(I,i,mid,j)])
        else:
            continue
        assert h>2 and h%4==0,(l,r,h)
        w = h//2
        todo.extend((i,j,w) for i,j in product((l,l+w),(r,r+h)))
    return size,flags


def thresholds():
    bounds = [(69300,85,768),(69312,130,1024)]
    for r in [34620,34627,34630,34640,34650,34655]:
        stop = min((1000*c+t-1)//(t-2*r) for t,c,m in bounds if t>2*r)
        first = min(m for t,c,m in bounds)
        last = max(m for m in range(first,stop)
                   if 100000*max((t*m-1000*c+99999)//100000 for t,c,a in bounds if m>=a)
                   <2*r*(m+1))
        print(r,last+1)


if __name__=="__main__":
    print("ordinary",verify(69300,85,768))
    print("large",verify(69312,130,1024))
    thresholds()

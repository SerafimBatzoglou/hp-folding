"""S95. Integer boxes for clean and general selections. No floating point."""
from itertools import product
from math import isqrt

S = 100000*2**26
Z = S//4096


def clean():
    T = 139990*S//100000
    def evaluate(i,j):
        a,b = S-i,S-j
        return (S*S+2*a*b-T*(a+b),a-b,
                (2*a+i)*(2*S-T)-2*i*(2*b-S)-S*S)
    task = [(0,0,S//2)]
    count = 0
    while task:
        x,y,w = task.pop()
        count += 1
        if x>y+w:
            continue
        rows = [evaluate(i,j) for i,j in product((x,x+w),(y,y+w))]
        l = [min(col) for col in zip(*rows)]
        if l[0]>=0 or l[1]>0 and l[2]>=0:
            continue
        assert w%2==0 and w>1,(x,y,w)
        h = w//2
        task.extend((i,j,h) for i,j in product((x,x+h),(y,y+h)))
    return count


def extra():
    # After replacing the majority count by its lower endpoint with
    # fixed majority double count, check both directions separately.
    # Each polynomial has degree <=2. A pure positive square requires
    # a downward correction of at most its coefficient times width^2/4.
    def values(x,y,z):
        N,L = 1176*S//1000+5*z,S
        a,b = N-x,L-y
        T = 3*S//2+2*z
        def gain(a,b,x,L):
            return (2*a+x-z)*(2*L-T)+2*(a-L)*(2*b-L)-L*L
        return N*L+2*a*b-T*(a+b),a-b,gain(a,b,x,L),b-a,gain(b,a,y,N)-2*z*(N+2*z-S)
    center = values(0,0,0)
    err = [0]*5
    for step in [(S,0,0),(0,S,0),(0,0,S)]:
        for i,(a,b,c) in enumerate(zip(values(*step),values(*(-t for t in step)),center)):
            assert (a+b-2*c)%(2*S*S)==0
            err[i] += max(0,(a+b-2*c)//(2*S*S))
    task = [(0,0,0,S)]
    count = 0
    while task:
        x,y,z,w = task.pop()
        count += 1
        if 64*z>S or 2*x>1176*S//1000+6*(z+w) or y>S//2:
            continue
        rows = [values(*p) for p in product((x,x+w),(y,y+w),(z,z+w))]
        l = [4*min(col)-e*w*w for col,e in zip(zip(*rows),err)]
        # Direction selects the actual larger unit count. The upper
        # end of the majority count is at most z higher.
        if l[0]>0 or (l[3]>=4*(z+w) or l[2]>0) and (l[1]>=0 or l[4]>0):
            continue
        assert w%2==0 and w>1,(x/S,y/S,z/S)
        h = w//2
        task.extend((*p,h) for p in product((x,x+h),(y,y+h),(z,z+h)))
    return count


def general():
    T = 69254*S//100000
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
            return P+(max(0,5*t-3*(a+B))*Z+4)//5
        u = 2*S+Z
        for _ in range(5):
            if cap(3*u)<0:
                break
            u = min(u,isqrt(64*cap(3*u)//7)+1)
        if cap(2*u)<0:
            continue
        Q = 4*(S-T)
        E = max(0,min(a-b-Z//2,(Q*(S-x//2-Z//2)-S*S-2*x*k)//(Q+2*k)))
        if 3*min(32*E*E,9*l*l)>256*cap(9*u//2+1):
            continue
        D = 2*a*(2*S+k-2*T)-(S+k)**2-(max(0,10*S+20*u-16*a)*Z+4)//5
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
    for t,c,start,targets in [
            (69254,80000,4096,[(34620,10390),(34625,37213),(34626,74304)]),
            (69995,80005,1,[(34900,745),(34990,9497),(34995,28997)])]:
        for r,want in targets:
            stop = (c+t-1)//(t-2*r)  # ceil((c+2*r)/(t-2*r))
            assert t*stop-c>=2*r*(stop+1)
            last = max(m for m in range(start,stop)
                       if 100000*((t*m-c+99999)//100000)<2*r*(m+1))
            assert last+1==want
            print("ratio per 100000",r,"from",want)


if __name__=="__main__":
    print("clean and extra",clean(),extra())
    print("all",general())
    thresholds()

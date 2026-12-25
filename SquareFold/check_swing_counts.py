"""Integer proofs of both count theorems. See SWING.md."""
from functools import lru_cache
from itertools import combinations_with_replacement, product


def polynomials(x,y,z,d,k):
    # x,y normalized pair counts, z=1/m, inputs have common denominator d.
    # Multiply all count variables by 5 to clear fifths.
    m,n = 5*d,6*d+(15+k)*z
    x,y = 5*x,5*y
    a,b = m-x,n-y
    t = 3*m+20*z  # twice the upper bound on 2g-1
    base = 2*(3*a*b+x*b+y*a+x*y+12*(5*z)**2)-t*(a+b)

    def sides(a,b,x,y):
        q = 2*a*(3*b+y)-4*b*b+(b-y)**2-a*t+x*x
        return [a-b,b-x,x-b+y,q+(x-b+y)**2,q+(3*b+y)*5*z]

    return [n-2*y,base]+sides(a,b,x,y)+sides(b,a,y,x)


def certify(k):
    D = 2**24
    offsets = list(product((-1,1),repeat=3))

    def val(x,y,z):
        # Unit cube, with z coordinate rescaled to 1/17.
        return polynomials(17*x,17*y,z,17*D,k)

    zero = val(0,0,0)
    err = [0]*len(zero)
    for j in range(3):
        a = [0,0,0]
        a[j] = 1
        b,c = val(*a),val(*[-t for t in a])
        for i in range(len(err)):
            err[i] += max(0,(b[i]+c[i]-2*zero[i])//2)
    queue = [(D//2,D//2,D//2,D//2)]
    count = 0
    while queue:
        x,y,z,h = queue.pop()
        count += 1
        lines = [val(x+i*h,y+j*h,z+l*h) for i,j,l in offsets]
        p = [min(a)-e*h*h for a,e in zip(zip(*lines),err)]
        if x-h>=D//2 or max(a[0] for a in lines)<0 or p[1]>0:
            continue
        if any(p[i]>0 and p[i+1]>=0 and (p[i+4]>0 or p[i+2]>=0 and p[i+3]>0)
               for i in (2,7)):
            continue
        assert h>1, (k,x,y,z,h)
        h //= 2
        queue.extend((x+i*h,y+j*h,z+l*h,h) for i,j,l in offsets)
    return count


def cap(a,b,x,y,g):
    """Maximum length of one X run before that run alone certifies the score."""
    for size in range(1,a+1):
        t = min(size,b)
        u = min(t,max(0,size-(a-x)))
        v = min(t,y)
        if 3*t+u+v+max(0,u+v-t)>=2*g:
            return size-1
    return a


@lru_cache(None)
def gain(u,v):
    out = 3*min(u,v)
    for a,b in ((u,v),(v,u)):
        for s in range(1,b):
            t = min(a,b-s)
            out += max(0,3*t-min(s,(s+t)//2))
    return out


@lru_cache(None)
def hist(total,r,limit):
    return [v for v in combinations_with_replacement(range(1,min(5,limit)+1),r)
            if sum(v)<=total<=sum(v)+v.count(5)*(limit-5)]


@lru_cache(None)
def lower(u,v):
    p = [min(i,j) for i,j in zip(u,v[::-1])]
    base = 2*sum(gain(min(i,j),1)-3 for i in u for j in v)
    return base+sum(gain(min(i,j),min(i,j))-2*gain(min(i,j),1)+6 for i in p for j in p)


def small():
    counts = residual = tiles = two = 0
    for m in range(17,397):
        for n in (m,m+1):
            g = (69*(m+n+1)+199)//200
            for u in range(1+m//2):
                for v in range(1+n//2):
                    counts += 1
                    a,b,x,y = m-u,n-v,u,v
                    if a<b:
                        a,b,x,y = b,a,y,x
                    w = 3*a*b+x*b+y*a+x*y
                    need = 2*((2*g-1)*(a+b)-w)+1
                    if need<=6*4*4:
                        continue
                    num = 2*a*(3*b+y)-4*b*b+(b-y)**2+3*b+y+min(x,b)**2
                    if a>b and num>2*a*(2*g-1):
                        continue
                    assert need<=6*6*6
                    for r in (4,5):
                        if need<=6*r*r:
                            break
                        residual += 1
                        for I in hist(a,r,cap(a,b,x,y,g)):
                            for J in hist(b,r,cap(b,a,y,x,g)):
                                if J[-3]<5:
                                    keep = b-sum(J[:-2])
                                    f = min(keep,(a+2*keep+3)//4)
                                    if 3*f+max(0,f-(b-y))+max(0,f-(a-x))>=2*g:
                                        two += 1
                                        continue
                                assert lower(I,J)>=need, (a,b,x,y,r,I,J,need)
                                tiles += 1
    print(counts,"counts",residual,"residual run cases",tiles,"tile tests",two,"two-run tests")


if __name__=="__main__":
    print("surplus boxes by residue", [certify(k) for k in range(5)],flush=True)
    small()

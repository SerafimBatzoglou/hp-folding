"""Exact S85 count proof by integers below 128 and quadratic boxes thereafter."""
from itertools import product


def quadratics(x,y,z,d,i,j):
    a,b = d+i*z-x,d+j*z-y
    n = b+y
    w = 3*a*b+x*b+y*a+x*y
    target = 341*(2*d+(1+i+j)*z)-1700*z
    f = 1000*(w-(a+b+2*n+4*x)*z)-2*target*(a+b)
    g = 1000*(2*a*n-2*b*b+(b-y)**2-2*n*z)-2*target*a
    return a-b,a-x,b-y,f,g


def large(i,j):
    # Unit cube for x/m, y/m and 128/m.
    corners = list(product((-1,1),repeat=3))
    scale = 1<<24

    def val(x,y,z):
        return quadratics(x*128,y*128,z,scale*128,i,j)

    base = val(0,0,0)
    err = [0]*len(base)
    for r in range(3):
        pt = [0]*3
        pt[r] = 1
        for k,(p,q) in enumerate(zip(val(*pt),val(*[-u for u in pt]))):
            err[k] += max(0,(p+q-2*base[k])//2)
    work = [(scale//2,)*4]
    count = 0
    while work:
        x,y,z,h = work.pop()
        count += 1
        block = list(zip(*(val(x+r*h,y+s*h,z+t*h) for r,s,t in corners)))
        if any(max(col)<0 for col in block[:3]):
            continue
        if any(min(block[k])>=h*h*err[k] for k in (3,4)):
            continue
        assert h>1,(x,y,z,i,j)
        h //= 2
        work.extend((x+r*h,y+s*h,z+t*h,h) for r,s,t in corners)
    return count


def ceil(v,w):
    return -((-v)//w)


def small():
    total = 0
    worst = (0,)
    last = 0
    for m in range(17,128):
        for n in (m,m+1):
            u = m+n+1
            for x,y in product(range(m//2+1),range(n//2+1)):
                total += 1
                a,b = m-x,n-y
                w = 3*a*b+x*b+y*a+x*y
                val = ceil(w-a-b-2*min(n+2*x,m+2*y),2*(a+b))
                for A,B,N,l in ((a,b,n,n-2*y),(b,a,m,m-2*x)):
                    if A>=B:
                        val = max(val,ceil(2*A*N-2*B*B+l*l-2*N,2*A))
                worst = max(worst,(341*u-1000*val,m,n,x,y))
                if 3*val<=u:
                    last = m
    assert worst[0]<=1700 and last<99
    return total,worst,last


def surplus():
    count = 0
    for m in range(17,54):
        n = (283*m+215)//216+10
        g = (3*m+2)//4  # greatest integer strictly below 3(m+1)/4
        for a in range((n+1)//2,n+1):
            for b in range((m+1)//2,m+1):
                count += 1
                if m*n+2*a*b>(2*g+1)*(a+b)+2*(m+2*(n-a)):
                    continue
                assert a>=b and 2*a*(m-g)>m*m-2*(m-b)**2+2*m
    return count


if __name__=="__main__":
    print("surplus",surplus())
    print("small inputs, largest thousandths lost, last non-strict m",small())
    print("large boxes",[large(i,j) for i,j in [(0,0),(1,0),(0,1)]])

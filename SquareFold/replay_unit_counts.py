"""S85 independent proof in unit counts, using integer thresholds and Bernstein bounds."""
from itertools import product


def finite():
    nchecked = 0
    for m in range(17,128):
        for n in (m,m+1):
            u = m+n+1
            bad = (341*u-1701)//1000
            if m>=99:
                bad = max(bad,u//3)
            for a in range((m+1)//2,m+1):
                for b in range((n+1)//2,n+1):
                    nchecked += 1
                    # The symmetric bound must survive HH at either choice of centers.
                    edges = min(n+2*(m-a),m+2*(n-b))
                    if m*n+2*a*b>(a+b)*(1+2*bad)+2*edges:
                        continue
                    for A,B,N in ((a,b,n),(b,a,m)):
                        if A>=B and 2*A*(N-bad)>N*N-2*(N-B)**2+2*N:
                            break
                    else:
                        raise AssertionError((m,n,a,b,bad))
    return nchecked


def proof(i,j):
    scale = 1<<23
    # A and B are unit counts divided by m. The third coordinate is 1/m.
    queue = [((scale//2,scale*9//8),(scale//2,scale*9//8),(0,scale//128))]
    visited = 0
    while queue:
        cell = queue.pop()
        visited += 1
        (al,ah),(bl,bh),(zl,zh) = cell
        if al>scale+i*zh or bl>scale+j*zh or ah<bl:
            continue
        if 2*ah<scale+i*zl or 2*bh<scale+j*zl:
            continue
        mesh = [(l,(l+h)//2,h) for l,h in cell]
        assert all(l<c<h for l,c,h in mesh)
        data = []
        for a,b,z in product(*mesh):
            x,y = scale+i*z,scale+j*z
            req = 341*(x+y+z)-1700*z
            s = 1000*(x*y+2*a*b-(a+b+2*y+4*(x-a))*z)-2*(a+b)*req
            t = 2*a*(1000*y-req)-1000*(y*y-2*(y-b)**2+2*y*z)
            data.append((s,t))
        for d in (1,3,9):
            for k in range(27):
                if k//d%3==1:
                    data[k] = tuple(4*q-p-r for p,q,r in zip(data[k-d],data[k],data[k+d]))
            for k in range(27):
                if k//d%3!=1:
                    data[k] = tuple(2*t for t in data[k])
        if any(min(col)>=0 for col in zip(*data)):
            continue
        queue.extend(product(*[((l,c),(c,h)) for l,c,h in mesh]))
    return visited


def check_surplus():
    checked = 0
    for m in range(17,151):
        n = 10-((-283*m)//216)
        for x in range(n//2+1):
            for y in range(m//2+1):
                a,b = n-x,m-y
                w = 3*a*b+x*b+y*a+x*y
                v = -((2*(m+2*x)+a+b-w)//(2*(a+b)))
                if a>=b:
                    v = max(v,m-(2*b*b-(m-2*y)**2+2*m)//(2*a))
                assert 4*v>=3*(m+1)
                checked += 1
    return checked


if __name__=="__main__":
    print("surplus up to 150",check_surplus())
    print("finite",finite())
    print("boxes",[proof(i,j) for i,j in ((0,0),(1,0),(0,1))])

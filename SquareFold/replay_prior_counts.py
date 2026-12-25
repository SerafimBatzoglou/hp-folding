"""S93. Reconstruct the two score bounds, eliminate x by a determinant, subdivide flags."""
from fractions import Fraction
from math import comb,lcm
from itertools import product


def evaluate(M,k,z,mode,branch,cuts,inner=False):
    assert z>0
    if mode==3:
        N,L = M*1223//1000+9*z,M
        score = (3*M+2*z)//4
        c = 72
        H,W = [(90,15 if branch else 40),(45,0),(0,0)][cuts]
    else:
        N,L = M+(z if mode==1 else 0),M+(z if mode==2 else 0)
        score = (17311*(N+L+z)-(54050 if inner else 61250)*z)//50000
        c = 85
        H,W = [(53,70),(20,20),(0,0)][cuts]
    h,w = M*H//1000,M*W//1000
    b,y = (L+k)//2,(L-k)//2
    assert b+y==L and y%2==0

    def directed(x,i,j,u):
        a = N-x
        value = 2*a*(3*b+y)-4*b*b-(2*N+4*u)*z-4*a*score
        if cuts==2:
            return value+i*j
        gap = (i-j)**2//4
        if branch:
            value += y*(x-k-i)//2
        else:
            value += 2*(h*(2*(x-k)-i-j-h)-gap)
        if W:
            value += w*(2*k-i-j-w)-gap
        return value+i*j

    def symmetric(x,u,gain):
        a = N-x
        value = 3*a*b+x*b+y*a+x*y-(a+b)*(z+2*score)-2*u*z
        edges = 7*u*u//64-(u*z if inner else 3*u*z//2)
        return 2*(M*value+c*z*edges)+(M-c*z)*gain

    # Lower bound for x from the unenhanced directed estimate with u = L + 2x.
    def necessary(x):
        a = N-x
        return 2*a*(L+2*b)-4*b*b-(4*(L+2*x)+2*N)*z-4*a*score
    yield necessary(0)
    yield necessary(0)-necessary(M)

    def det(i=0,j=0,u=0,gain=0):
        return (symmetric(M,u,gain)*directed(0,i,j,u)
                -symmetric(0,u,gain)*directed(M,i,j,u))

    base = det()
    a,big = det(u=M),det(u=-M)
    r,d = a+big-2*base,a-big
    assert r>0 and r%z==d%z==0
    r,d = r//z,d//z
    yield 8*r*base-z*d*d
    for v in (det(M),det(-M),det(0,M),det(0,-M),det(M,M),
              det(gain=M*M),det(gain=M*z)):
        yield 8*r*(v-base)


def interpolation():
    # Seven interior nodes. Invert the degree-six Bernstein evaluation matrix.
    mat = []
    for i in range(1,8):
        vals = [Fraction(comb(6,j)*i**j*(8-i)**(6-j),8**6) for j in range(7)]
        mat.append(vals+[Fraction(i==j) for j in range(1,8)])
    for col in range(7):
        mat[col] = [t/mat[col][col] for t in mat[col]]
        for j in range(7):
            if j!=col:
                mat[j] = [v-mat[j][col]*u for u,v in zip(mat[col],mat[j])]
    m = lcm(*(x.denominator for row in mat for x in row[7:]))
    return [[int(m*x) for x in row[7:]] for row in mat]


def quadratic(net,first,second,kind,D):
    _,_,v,p,n,s,t,j,g,b = net
    X,Y = first[2:],second[2:]
    def price(data,z):
        m,h,e = data
        return (m*g*z*z+h*g*z-16*e*b*D*z)
    def value(i,k):
        # The ordinary per-reading and joint credits are given in sixteenths.
        A,B = price(X[:3],i),price(Y[:3],k)
        U,V = price(X[3:],i),price(Y[3:],k)
        extra = [2*(A+B),2*U,2*V,A+B+U,A+B+V][kind]
        poly = 2*v*D*D+(p-n)*D*i+(p+n)*i*i+(s-t)*D*k+(s+t)*k*k+2*(j-p-s)*i*k
        return 16*poly+extra

    def test(l,h,x,y,depth):
        def convert(a,b,c):
            return (2*a,4*b-a-c,2*c)
        i,k = (l+h)//2,(x+y)//2
        cols = [convert(value(r,x),value(r,k),value(r,y)) for r in (l,i,h)]
        if all(min(convert(*v))>0 for v in zip(*cols)):
            return True
        if depth==0 or min(cols[0][0],cols[0][2],cols[2][0],cols[2][2])<=0:
            return False
        return all(test(a,b,c,d,depth-1) for a,b in ((l,i),(i,h)) for c,d in ((x,k),(k,y)))
    return test(*first[:2],*second[:2],4)


def proof(mode,branch,inner=False):
    C = interpolation()
    def tensor(tab):
        def apply(rows):
            return [[sum(t*u for t,u in zip(row,col)) for col in zip(*rows)] for row in C]
        return [v for row in apply(list(zip(*apply(tab)))) for v in row]
    M = 100000*9*2**35
    todo = [(0,9*M//16,0,M//(512 if mode==3 else 288))]
    for p,q,a,b in todo:
        assert (q-p)%8==(b-a)%8==0
        allnets = []
        for cuts in range(3):
            table = [[tuple(evaluate(M,p+(q-p)*i//8,a+(b-a)*j//8,mode,branch,cuts,inner))
                      for j in range(1,8)] for i in range(1,8)]
            allnets.append(list(zip(*(tensor([[v[t] for v in row] for row in table])
                                       for t in range(len(table[0][0]))))))
        assert all(d>0 for _,d,*_ in allnets[0])
        step,D = 64,1024*64
        L = step*max(0,min(512,min(512*v//d for v,d,*_ in allnets[0])))
        mid = (32*L//(25*step))*step
        parts = [(0,L,32,0,8,32,0,11),(L,mid,0,32*L,8,32,0,11),
                 (mid,2*L,0,32*L,8,7,25*mid,11),(2*L,D,16,0,3,23,0,11)]
        parts = [z for z in parts if z[1]>z[0]]
        if all(any(all(quadratic(data,u,v,kind,D) for data in ns)
                   for ns in allnets for kind in range(5))
               for u,v in product(parts,repeat=2)):
            continue
        assert (q-p)*65536>M,(mode,branch,p/M,a/M)
        k,z = (p+q)//2,(a+b)//2
        if (q-p)*16>=(b-a)*2048:
            todo.extend([(p,k,a,b),(k,q,a,b)])
        else:
            todo.extend([(p,q,a,z),(p,q,z,b)])
    return len(todo)


if __name__=="__main__":
    for U in range(35,577):
        m = (U-1)//2
        feasible = -(((-34601*U)+(122500 if U<=64 else 110000))//100000)
        loss = 61700 if m==21 else 61250
        assert 50000*feasible+loss>=17311*U
    for i in range(4):
        print(i,[proof(i,branch) for branch in (False,True)])

"""S88 integer inventories and exact tensor Bernstein check."""
from check_restore_counts import transform


def finite():
    count = checks = 0
    for m in range(17,219):
        if 128<=m<181:
            continue
        for n in (m,m+1):
            u = m+n+1
            t = (34297*u-(172000 if m<24 else 130000)-1)//100000
            if m>=60:
                t = max(t,(53*u-1)//158)
            if m>=181:
                t = (17*u-1)//50
            for X,Y in ([(m,n),(n,m)] if m!=n else [(m,n)]):
                for x in range(X//2+1):
                    a = X-x
                    for b in range((Y+1)//2,min(a,Y)+1):
                        count += 1
                        k = 2*b-Y
                        z = 2*a*(Y-t)-2*b*b+k*k
                        T = 3*z+k*(2*a-Y)-4*a
                        first = max(0,(z+1)//2,(T+5)//6)
                        if first>Y:
                            continue
                        j = X*Y+2*a*b-(2*t+1)*(a+b)-4*x
                        if j>2*Y:
                            continue
                        for p in range(first,Y+1):
                            checks += 1
                            bonus = sum(max(0,v-x)*max(0,v-3) for v in (p//2,(p+1)//2))
                            assert j+bonus>2*p,(m,n,X,Y,a,b,p,t)
    return count,checks


def poly(m,k,z,i,j,sub=130000,delta=6):
    C=900000
    N,L=m+i*z,m+j*z
    R=9*(34297*(N+L+z)-sub*z)
    h=m//12
    P=C*(N*L-(8*N+2*delta*z)*z)-(2*R+C*z)*(L+k)//2
    D=2*R-C*(7*z+L+k)
    w=9*C*z-4*C*h//9
    E=C*(2*L)+C*(2*k-4*z)//3-2*R+w
    F=C*(L+k)**2//2-C*k*k+C*k*L//3+2*C*delta*z*z+w*N+2*C*h*h//9
    return E,E-D,2*P-D*(L+k),P*E-D*F


def proof(i,j,sub=130000,delta=6,m=128):
    scale=600*2**17
    stack=[(0,(m+1)*scale,0,scale)]
    count=0
    while stack:
        l,r,u,v=stack.pop()
        count+=1
        assert (r-l)%3==(v-u)%3==0 and l<r and u<v
        grid=[poly(m*scale,l+(r-l)*a//3,u+(v-u)*b//3,i,j,sub,delta)
                for a in range(4) for b in range(4)]
        def positive(data):
            rows=[transform(*data[t:t+4]) for t in range(0,16,4)]
            return all(min(transform(*p))>0 for p in zip(*rows))
        if all(positive(col) for col in zip(*grid)):continue
        s,t=(l+r)//2,(u+v)//2
        stack.extend((a,b,c,d) for a,b in [(l,s),(s,r)] for c,d in [(u,t),(t,v)])
    return count


if __name__=="__main__":
    print("Bernstein boxes",[proof(i,j) for i,j in ((0,0),(0,1),(1,0))])
    print("inventories and residual counts",finite())

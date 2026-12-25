"""S89 finite replay. Work in unit counts, using a rational upper rounding of the ratio."""


def check():
    counts = pairs = 0
    assert (5*10**6-8*345492)**2 < 5*10**12
    for m in range(17,256):
        for n in (m,m+1,11-((-5*m)//4)):
            if n>m+1:
                if m==18:
                    assert n==34
                    continue
                target = (3*m+6)//4
            else:
                upper = m+n+1
                debt = 1820000 if m<=23 else 1500000
                target = (345492*upper-debt+999999)//1000000
                if m>56:
                    target = max(target,(47*upper+139)//140)
                if m>111:
                    target = max(target,(17*upper+49)//50)
            for i in range((m+1)//2,m+1):
                for j in range((n+1)//2,n+1):
                    counts += 1
                    a,b,N,L = (i,j,m,n) if i>=j else (j,i,n,m)
                    x,y = N-a,L-b
                    w = 3*a*b+x*b+y*a+x*y
                    threshold = 2*(a+b)*(target-1)+a+b
                    if w>threshold+2*min(L+2*x,N+2*y):
                        continue
                    start = 2*a*(3*b+y)-4*b*b-2*a
                    for p in range(L,-1,-1):
                        if start-4*p>4*a*(target-1):
                            break
                        u = min(N+2*y,p+2*x)
                        if w>threshold+2*u:
                            break
                        for v in range(p//2,-1,-1):
                            pairs += 1
                            bonus = 0
                            for z in [v,p-v]:
                                if z>max(3,x):
                                    bonus += z*z-(3+x)*z+3*x
                            assert w+bonus>threshold+2*u
    return counts,pairs


if __name__=="__main__":
    print("unit inventories and split counts",check())

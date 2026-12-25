"""S92 independent replay. Direct class counts, then assignments by direction."""
from fractions import Fraction
from itertools import product
from math import ceil
from functools import lru_cache


def types(q):
    # Number of fully marked units, then numbers marked only as 5, only as 6,
    # and singly marked in some other fashion.
    for both in range(q//2+1):
        for weak in range(q-2*both+1):
            for late in range(q-2*both-weak+1):
                yield both,weak,late,q-2*both-weak-late


def verify(q):
    least = 2*q*q
    checked = 0
    for X,Y in product(types(q),repeat=2):
        if X[1]>Y[0]+Y[3] or Y[1]>X[0]+X[3]:
            continue
        checked += 1
        i,j = sum(X),sum(Y)
        eligible = i*j-X[1]*Y[2]-Y[1]*X[2]
        loss = i+j+min(i-X[1],j-Y[1])
        total = max(0,eligible-loss)
        total += min(X[0],Y[0])*max(0,max(X[0],Y[0])-2)
        total += sum(t[1]**2-t[1] for t in [X,Y])
        least = min(least,total)
        assert total+21>=4*q
    return checked,least


@lru_cache(None)
def allowance(p,h):
    # Distribute p incident to K and h outside K independently over both directions.
    def least(m,n):
        q = m+n
        i,j = max(q-h,0),max(m,-(-q//2))
        prod = i*j-2*min(i,j)-max(i,j)
        return max(prod,4*q-21,0,ceil(Fraction(7*q*q,16))-3*q)
    return min(least(i,j)+least(p-i,h-j) for i in range(p+1) for j in range(h+1))


def test(m,n,need):
    cnt = trials = 0
    for i,j in product(range(m//2+1),range(n//2+1)):
        cnt += 1
        N,L,x,y = (m,n,i,j) if m-i>=n-j else (n,m,j,i)
        a,b = N-x,L-y
        basic = 3*a*b+x*b+y*a+x*y-a-b
        t = need-1
        room = 2*t*(a+b)-basic
        if room < -21:
            continue
        for u in range(0,min(L+2*x,N+2*y)+1):
            if room+2*u<0 or 64*(room+2*u)<7*u*u-96*u:
                continue
            for p in range(max(0,u-2*x),min(u,L)+1):
                if 2*a*(L-t)+(b-y)**2>2*b*b+2*p:
                    continue
                if a*(3*b+y-1-2*t)>2*(b*b+p):
                    continue
                def gain(v):
                    return (v-3)*(v-x) if v>max(3,x) else 0
                bonus = gain(p//2)+gain(p-p//2)
                if bonus>room+2*u:
                    continue
                trials += 1
                assert allowance(p,u-p)>2*(room+2*u),(m,n,x,y,u,p)
    return cnt,trials


def checks():
    for m in range(17,84):
        for u in [2*m+1,2*m+2]:
            want = Fraction(34601*u,100000)-(Fraction(49,40) if m<=31 else Fraction(11,10))
            if m>41:
                want = max(want,Fraction(47*u,140))
            if m>80:
                want = max(want,Fraction(17*u,50))
            yield test(m,u-m-1,ceil(want))
        if 27<=m<=66:
            yield test(m,ceil(Fraction(1227*m,1000))+7,ceil(Fraction(3*(2*m+2),8)))


if __name__=="__main__":
    print("type configurations and minima",[verify(q) for q in range(6,12)])
    print("inventories, incidence choices",list(map(sum,zip(*checks()))))

"""S99 replay. Use directed edges instead of unit lists and exact fractions."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil
import replay_inner_counts as ledger


extremal = Counter()


def refine(q,tx,ty,f,g,c,d,A,B,a,b,h,e,fixed,forced,other,rx,ry):
    assert q in (5,6,7)
    # Choose the counts of SHORT-entry full units directly.
    for l,r in product(range(f+1),range(g+1)):
        if l+d>f+A or r+c>g+B:
            continue
        stop = min(l+c,r+d,a+h+c,b+h+d)
        if tx==ty==h and h:
            stop = min(stop,h-1)
        cost = tx*ty+max(-e-stop+forced,other-rx-ry)
        extra = tx*ty-c*r-d*l-c*d
        value = cost+fixed+max(0,extra-e-min(l,r,stop))
        if value<=4*q-11:
            long = tx+ty-c-d-l-r
            extremal[q,long] += 1
            assert long<=2


def mark(pos,last,tail):
    # Count positions from this site to the end of its same-parity cluster
    # in its own reading. pos measures distance from the run's entering end.
    assert 1<=pos<=last
    after = (last-pos)//2+(tail if pos%2==last%2 else 0)
    if after%2:
        return "long" if pos==1 else "short",pos+2<=last
    if pos==1:
        return "single",False
    return "second",pos>=3


def directed(pieces,back):
    # Record both endpoints of each marked backbone edge. A mixed edge
    # between full units accounts for just half its overlap.
    left,right = [],[]
    score = 0
    for run,(n,c,l,r) in enumerate(pieces):
        if back:
            c,l,r = (c+n)%2,r,l
        for j in range(1,n+1):
            if j%2!=c:
                continue
            s,f = mark(j,n,r)
            t,g = mark(n-j+1,n,l)
            if s!="second":
                left.append((run,j,s,f))
            if t!="second":
                right.append((run,j-1,t,g))
            if s==t=="second":
                score += 3+int(f and g)
            elif "second" in (s,t):
                score += 2 if "single" in (s,t) else 1
    for (i,p,s,f),(j,r,t,g) in product(left,right):
        overlap = (p-r==-1 and (f or g)) or (p-r==-3 and f and g)
        if i==j and (p-r in (1,3) or overlap):
            continue  # short opening, or an overlap already paid
        score += 2-int((s=="short" and not f and t=="short") or
                       (t=="short" and not g and s=="short"))
    return score


def local():
    # Only the extension parities affect these first-marked products.
    for q in (5,6,7):
        row = {}
        for a in range(q+1):
            lengths = (a,2*q-a) if a else (2*q,)
            for data in product(product((0,1),repeat=3),repeat=len(lengths)):
                pieces = tuple((n,*d) for n,d in zip(lengths,data))
                if sum((n+c)//2 for n,c,l,r in pieces)!=q:
                    continue
                score = max(directed(pieces,True),directed(pieces,False))
                assert score>=4*q-10
                key = len(lengths)
                row[key] = min(row.get(key,score),score)
        print("marks and minima",q,row)


def integer():
    for q in range(15):
        ledger.collect(q,both=True,inspect=refine)
    print("equality profiles",sorted(extremal.items()))
    ledger.capacity.cache_clear()
    frac = Fraction(9,26)
    rate,loss = Fraction(17311,50000),Fraction(26333,25000)
    assert frac*2<rate*2<Fraction(1389,2000)
    for m in range(17,1025):
        for extra in (0,1):
            U = 2*m+1+extra
            need = max(ceil(frac*U)-1,ceil(rate*U-loss))
            previous = ceil(rate*U-Fraction(1081,1000))
            if m>=39:
                previous = max(previous,ceil(Fraction(47*U,140)))
            if m>=256:
                previous = max(previous,int(Fraction(347*m,500)))
            if m>=512:
                previous = max(previous,int(Fraction(1389*m,2000)))
            if previous<need:
                assert m<=287
                ledger.count["sizes"] += 1
                ledger.size(m,m+extra,need,penalty=10)
            v = max(need,previous)
            assert v>=Fraction(12*U,37)
            for start,r in [(78,Fraction(17,50)),(156,Fraction(343,1000)),
                            (403,Fraction(69,200)),(659,Fraction(173,500))]:
                if m>=start:
                    assert v>=r*U
            if m==512:
                assert Fraction(1389*m,2000)-1>=max(rate*U-loss,frac*U-1)
            if m==1024:
                assert Fraction(1389*m,2000)-1>=Fraction(173*U,500)
    print("comparison",ledger.count)


if __name__=="__main__":
    local()
    integer()

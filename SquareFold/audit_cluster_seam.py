"""Free-end repairs when the selection admits one odd neighbor of a tight pair."""

from collections import Counter
from random import Random

from check_joined import recount
from check_selection import ok
from hook_pairs import fold
from selection import eligible, guaranteed, optimize


def repaired(h):
    if 0 in h:
        return "drop zero", h[1:]
    if 1 in h:
        # Remove two only from a cluster of even length.
        i=1
        while i<len(h) and h[i]==1+2*i:
            i+=1
        if i%2:
            return "odd",h[1:]
        return "even",h[2:]
    if h[:2]==[2,4]:
        return "pair",h[1:]
    return "unchanged",h


def inspect(h,n,c,physical=False):
    x=sum(i%2==0 for i in h)
    y=len(h)-x
    if min(x,y)<3 or not ok(h,0,n+4,True) or not (0 in h or n-1 in h):
        return
    how,k=repaired(h)
    assert ok(k,0,n,True) and eligible(k,0,n),(how,h,n,k)
    c[how]+=1
    if how=="even" and not ok(h[1:],0,n,True):
        c["single removal breaks test"]+=1
    if physical:
        q=sum(i%2==0 for i in k)
        v=1+guaranteed(q,len(k)-q)
        keep=set(h)|{0,n-1}
        w="".join("H" if i in keep else "P" for i in range(n))
        m=min(w[::2].count("H"),w[1::2].count("H"))
        assert m>=6 and 8*v>=3*(2*m+1)
        actual=recount(w,fold(w,k,0,True))
        assert len(actual)>=v and (0,n-1) in actual
        c["physical"]+=1
        if c["physical"]%25==1:
            assert optimize(w)[0]>=v
            c["selector"]+=1


def small(c):
    for n in range(10,28,2):
        def visit(h,j):
            inspect(h,n,c)
            for i in range(j,n):
                visit(h+[i],i+2)
        visit([],0)


def long(c):
    rng=Random(662387)
    for i in range(240):
        # Odd flank at the far right, even cluster at index one.
        # With one omission at zero, removing just Y at 1 would
        # introduce a second odd flank.
        a=2*rng.randint(1,3)
        b=2*rng.randint(1,3)-1
        h=list(range(1,2*a,2))
        x=h[-1]+3
        h.extend([x,x+2])
        h.extend(range(x+5,x+5+2*b,2))
        # Balance both parity counts in the original word. Keep
        # at least one ordinary X run and one extra final Y.
        m=4*rng.randint(4,8)+i%4
        z=list("X"*(m-3)+"Y"*(m-a-b-1))
        rng.shuffle(z)
        for t in z+["Y"]:
            h.append(h[-1]+(4 if h[-1]%2==(t=="Y") else 5))
        n=h[-1]+1
        assert ok(h,0,n+4,True) and not ok(h[1:],0,n,True)
        inspect(h,n,c,True)


def main():
    count=0
    for z in range(4,220):
        for d in range(1,33):
            for x,y in [(z,z+d),(z+d,z)]:
                assert 4*guaranteed(x,y)>3*(z+1)
                count+=1
    print(count,"strict unequal-count checks",flush=True)
    c=Counter()
    small(c)
    print(c,flush=True)
    long(c)
    print(c)


if __name__=="__main__":
    main()

"""S144. Test the two corrected price estimates separately from the cut total."""
from collections import Counter
from itertools import product,combinations_with_replacement
from audit_solid_caps import mark

counts=Counter()


def side(H,side,n):
    # Read each terminal boundary directly. An HPH boundary inside
    # a run sees the same long gap on the other color in both readings.
    X=sorted(i for i in H if i%2==side)
    if not X or len(X)==len(H):
        return
    Y=H-set(X)
    c=sum((i+2)%n in Y for i in Y)
    t=sum((i+2)%n in Y and (i+1)%n in H for i in Y)
    if len(Y)<2 or len(X)<2:
        return
    marks=loss=unhooked=0
    for i,j in zip(X,X[1:]+[X[0]+n]):
        if j-i<=2:
            continue
        inner=[v for v in range(i+1,j,2) if v%n in Y]
        if not inner:
            continue
        near=(inner[0]==i+1)+(inner[-1]==j-1)
        marks+=near
        # Every internal X here is absent. Count the actual Y short gaps.
        holes=sum(v+2==w for v,w in zip(inner,inner[1:]))
        loss+=2*near*holes
        unhooked+=int(len(inner)==near)
        if near==2 and holes:
            counts["double charged gaps"]+=holes
    assert 0<=unhooked<=marks
    saved=4*(marks-unhooked)
    budget=2*min(marks,2)*max(0,c-t-2)
    assert loss<=saved+budget,(n,H,side,loss,saved,budget)
    # Count all missing marked products, including triples, by finding
    # both terminal sites at each boundary in each orientation.
    lost=0
    sites=sorted(H)
    for d in (1,-1):
        order=sites[::d]
        for k in range(len(sites)):
            seq=order[k:]+order[:k]
            a=next(v for v in seq[::-1] if v%2==side)
            b=next(v for v in seq if v%2!=side)
            end=next(v for v in seq if v%2==side)
            prev=next(v for v in seq[::-1] if v%2!=side)
            if (end-a)*d%n>2 and (b-prev)*d%n==2 and (end-d)%n in H:
                lost+=2+int((b-d)%n in H)
    assert loss<=lost<=loss+3*marks*min(2,marks)
    assert mark(marks,c,t)<=marks*(2*c+t)-lost+saved
    counts["sides"]+=1


def necklaces():
    # All cyclic gap lists up to eight H's. Values 3,4 also stand for
    # longer gaps of the same parity, which do not affect these sums.
    for h in range(4,9):
        for gaps in product(range(1,5),repeat=h):
            n=sum(gaps)
            if n%2:
                continue
            H=set()
            i=0
            for g in gaps:
                H.add(i)
                i+=g
            for s in (0,1):
                side(H,s,n)
    for k in range(3,51):
        w=("HP"*(k-1)+"H")*2
        H={i for i,ch in enumerate(w) if ch=="H"}
        for s in (0,1):
            side(H,s,len(w))


def windows():
    # Compare literal opposite-color counts, assigning each block
    # the same first color to minimize all cross terms at once.
    limits=range(1,25)
    within={z:sum(abs(i-j)>=9 and (i-j)%2 for i in range(z) for j in range(z))
            for z in limits}
    between={(x,y):2*sum((i-j)%2 for i in range(x) for j in range(y))
             for x in limits for y in limits}
    for b in range(1,6):
        for sizes in combinations_with_replacement(limits,b):
            literal=sum(within[x] for x in sizes)
            literal+=sum(between[x,y] for i,x in enumerate(sizes) for y in sizes[:i])
            raw=max(0,sum(sizes)-8)**2
            assert 2*literal>=(raw-raw%2 if b<=2 else max(0,raw-b*b))
            counts["block lists"]+=1
    # Eleven blocks of length nine may have the same starting parity.
    # The two-block improvement must not be extrapolated.
    sizes=(1,)*11
    assert sum(within[x] for x in sizes)+55*between[1,1]==0
    assert max(0,sum(sizes)-8)**2//2==4


if __name__=="__main__":
    necklaces()
    windows()
    print(dict(counts))

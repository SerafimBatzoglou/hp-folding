"""S97–98 and S100. Join equal-size Y offers and upgrade supported double matches."""
from restore_centers import split
from three_sponsors import prepare
from switch_ends import ends


def align(A,B,shift,tie,Y,*,premium=False,n=None,extended=False):
    assert not extended or premium
    uses = {}
    for j,(v,w) in enumerate(zip(A,B[shift:]+B[:shift])):
        if v[2]==w[2]==0:
            continue
        side = tie if v[2]==w[2] else int(v[2]>w[2])
        (x,z),_,_ = w if side else v
        y = (v if side else w)[1]
        uses.setdefault((side,x),[]).append((z,j,y))
    pairs = []
    upgrades = {}
    if premium:
        split_tokens = [{v for v,_,_ in row if v[1]} for row in (A,B)]
    for (side,x),offers in uses.items():
        d = 1-2*side
        p = x[-1]
        if len(offers)==2:
            (_,j,y),(_,last,b) = sorted(offers)
            assert (j+1)%len(A)==last
            price = 2+len(y)+len(b)
            if len(b)==len(y):
                y = y+b
            elif len(b)>len(y):
                y = b
        else:
            _,j,y = offers[0]
            if p-d in Y:
                x = x[-1:]
            bad = p-d in Y and p+d not in Y
            price = 3+len(x) if len(y)==2 else 3-int(bad)
            if extended and (x,1) in split_tokens[side]:
                price = 2+len(y)
        if premium and price==5 and (len(offers)==2 or (x,1) not in split_tokens[side]):
            upgrades[j] = side
        pairs.append((j,(y,x,price) if side else (x,y,price)))
    pairs.sort()
    for i,(j,pair) in enumerate(pairs):
        if j not in upgrades:
            continue
        side = upgrades[j]
        before = pairs[i-1][1]
        if before[side][0]%2==pair[side][0]%2:
            g = before[1-side]
            earn = len(g)==4 or len(g)==2 and not joined(g)
        else:
            earn = (2*side-1)*(pair[1-side][0]-before[1-side][-1])%n>=5
        if earn:
            pairs[i] = j,(pair[0],pair[1],6)
    return [p for _,p in pairs]


def joined(g):
    return len(g)==4 or len(g)==2 and abs(g[0]-g[1])!=2


def trim(part):
    # Keep only the first Y unit at each end. Only the last may lose a point.
    plan = list(part)
    for i in {0,len(plan)-1}:
        l,r,w = plan[i]
        if joined(l) or joined(r):
            if joined(l):
                l = l[:len(l)//2]
            else:
                r = r[:len(r)//2]
            plan[i] = l,r,w-int(i==len(plan)-1)
    return plan


def plans(x,y,n,*,premium=False,extended=False):
    (A,_),(B,_) = prepare(x,y,2 if premium else 3,extended=extended)
    Y = set(y)
    for shift in range(len(A)):
        for tie in (0,1):
            for part in split(align(A,B,shift,tie,Y,premium=premium,n=n,extended=extended),n):
                yield ends(trim(part),n)

"""Vary width and offset while retaining the exact positions of the columns."""
from fractions import Fraction
from math import isqrt
from fold import STEPS,gap,move,score,split
from matched import initial,borrow
from seventy import solve as previous
from special import assign
from thick import level,seam,side_gap


def stations(gaps):
    """Use the last P of every unmatched long gap as a station."""
    pairs=assign(gaps)
    lengths=[]
    polar=set()
    for m in gaps:
        if m>=2 and pairs[len(lengths)][0]==0:
            lengths.append(m-1)
            polar.add(len(lengths))
            lengths.append(0)
        else:
            lengths.append(m)
    return lengths,polar


def layout(lengths,polar):
    pairs=assign(lengths)
    assert len(pairs)==len(lengths)
    plan=initial(pairs)
    idx=0
    marked=set()
    for i,(size,m,d) in enumerate(plan):
        if idx in polar:
            assert size==1
            marked.add(i)
        idx+=size
    assert len(marked)==len(polar)
    return plan,marked


def repair(plan,i):
    return (i>0 and i+1<len(plan) and plan[i][:2]==(2,0)
            and plan[i+1][0]==2 and plan[i+1][1]>0)


def extended(m,i,w):
    """Seam from i-1 to the extra base site immediately before column i."""
    prev=level(w,i-1,0)
    base=level(w,i,0)
    u=(1 if base[0] else -1,0,0)
    extra=move(base,u)
    a=move(prev,u)
    b=move(extra,u)
    if i//w%4==1:
        assert m
        a=move(a,u)
        return [move(prev,u)]+gap(m-1,a,a,b,u)+[extra]
    return gap(m,a,a,b,u)+[extra]


def build(head,plan,tail,w,t,slanted_rise=None):
    """A row repair never moves a later column."""
    path=[]
    jump=False
    skip=False
    for i,(size,m,d) in enumerate(plan):
        q=t+i
        if skip:
            # The four stations of the two doubles were already emitted.
            skip=False
            last=1
        elif jump:
            jump=False
            path.append(level(w,q,0))
            last=0
        elif i and q%w==0 and repair(plan,i):
            if (q//w%4==1 or (slanted_rise and q%(2*w)==0)) and not plan[i-1][1]:
                path.extend(level(w,q+a,j) for a,j in ((1,0),(0,0),(0,1),(1,1)))
                skip=True
                continue
            # The preceding seam added a new base site. Use a double then a single.
            path.extend((level(w,q,1),level(w,q,0)))
            jump=True
            continue
        else:
            outward=(i>0 and q%w==0) or (m and (q+1)%w)
            ordering=(0,) if size==1 else (0,1) if outward else (1,0)
            path.extend(level(w,q,j) for j in ordering)
            last=ordering[-1]
        if slanted_rise and (q+1)%(2*w)==0:
            if m:
                path.extend(slanted_rise(m,q+1,w,repair(plan,i+1)))
        elif (q+1)%w==0 and repair(plan,i+1) and ((q+1)//w%4!=1 or m):
            path.extend(extended(m,q+1,w))
        elif m:
            if (q+1)%w==0:
                path.extend(seam(m,q,w))
            elif d==1:
                path.extend(borrow(m,q,w))
            else:
                path.extend(side_gap(m,q,last,plan[i+1][0]-1,w))
    if slanted_rise:
        path=[(x-z,y,z) for x,y,z in path]
    return ([move(path[0],(0,0,-1),k) for k in range(head,0,-1)]+path+
            [move(path[-1],(0,0,1),k) for k in range(1,tail+1)])


def reference(n,w):
    """All interval edge counts, including both sites per column."""
    period=4*w
    where={level(w,i,j):i for i in range(-2*w,6*w) for j in range(2)}
    fw=[]
    cut=[11*w-7]
    for i in range(period):
        outside=[where.get(move(level(w,i,j),u),i) for j in range(2) for u in STEPS]
        later=sum(k>i for k in outside)
        fw.append(later+1)
        cut.append(cut[-1]+later-sum(k<i for k in outside))
    turns,r=divmod(n,period)
    count=turns*sum(fw)+sum(fw[:r])
    for t in range(period):
        yield count-cut[(t+r)%period]
        count+=fw[(t+r)%period]-fw[t]


def overlaps(holes,w):
    """Counts of adjacent holes across planes at each starting offset."""
    data=b'\0'*(4*w)+holes+b'\0'*(4*w)
    def pack(q,reverse):
        a=data[q:q+w]
        return int.from_bytes(a,'big' if reverse else 'little')
    for t in range(2*w):
        value=0
        for q in range(4*w-t,4*w+len(holes),2*w):
            x=pack(q,False)
            y=pack(q+3*w,True)
            value+=(x & (y<<8)).bit_count()+(x & (y<<16)).bit_count()
            x=pack(q+w,False)
            y=pack(q+2*w,True)
            value+=(x & y).bit_count()+(x & (y<<8)).bit_count()
        yield value


def profile(plan,marked):
    holes=bytes(k==1 for k,m,d in plan)
    costs=[0]*len(plan)
    for i in range(1,len(plan)):
        if holes[i]:
            costs[i]=holes[i-1]+int(i-1 in marked)
        if repair(plan,i):
            costs[i]+=7
    return holes,costs


def pick_width(holes,costs,maximum):
    # Autocorrelation totals for all lags, using packed binary arithmetic.
    bits=int.from_bytes(holes,'little')
    sums=[0]
    for lag in range(1,4*maximum):
        sums.append(sums[-1]+(bits & (bits>>(8*lag))).bit_count())
    n,c=len(holes),sum(costs)
    def mean(w):
        total=sums[4*w-2]-sums[2*w+1]+sums[2*w-1]
        return Fraction((21*n+12)*w-14*n-24*w*w+6+total-2*c,2*w)
    return max(range(4,maximum+1),key=mean)


def pick_offset(holes,costs,w):
    cut=[sum(costs[i::w]) for i in range(w)]
    bonus=list(overlaps(holes,w))
    return max(enumerate(reference(len(holes),w)),
               key=lambda p:p[1]+bonus[p[0]%(2*w)]-cut[-p[0]%w])[0]


def aligned(s):
    head,gs,tail=split(s)
    h=len(gs)+1
    lengths,mark=stations(gs)
    choices=[]
    for rev in (False,True):
        plan,marked=layout(lengths,mark)
        holes,costs=profile(plan,marked)
        n=len(plan)
        w=pick_width(holes,costs,min(n//4,isqrt(3*h//2)))
        t=pick_offset(holes,costs,w)
        if rev:
            choices.append(build(tail,plan,head,w,t)[::-1])
        else:
            choices.append(build(head,plan,tail,w,t))
        lengths.reverse()
        mark={len(lengths)-i for i in mark}
    return max(choices,key=lambda a:score(s,a))


def solve(s):
    best=previous(s)
    if s.count('H')>=64:
        best=max([best,aligned(s)],key=lambda a:score(s,a))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

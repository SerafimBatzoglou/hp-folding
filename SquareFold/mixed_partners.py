"""S121. Combine heavy partner stretches with light pairs. See MIXED_PARTNERS.md."""
from itertools import groupby

from bilateral import draw
from cluster_pairs import maximum
from strip import score
from swing import schedule


def update(state,odd,role,size):
    # 0 is clear, 1 needs another large piece, 2 follows a heavy pair,
    # 3 follows a light pair. X leaves the spacing state unchanged.
    if role!="H" and odd:
        return None
    if role=="X":
        return state,0
    if role=="L":
        return (3,0) if state in (0,3) else None
    if size==2:
        return (2,odd) if state==0 else None
    return int(size==3 and state>=2),odd^(size%2)


def select(word,p,*,short_exits=False):
    """Maximize min(x,y) over cyclically accepted selections by complete pieces."""
    top,trace = 0,None
    for start in range(4):
        for bit in (0,1):
            empty = ({(start,bit,0):(0,None)}, {})
            rows = []
            for i,c in enumerate(word):
                row = tuple(dict(t) for t in (rows[-1] if rows else empty))
                if c=="H":
                    roles = ("X",) if i%2==p else ("H","L")
                    for role in roles:
                        sizes = {"X":(1,2),"H":range(2,8),"L":(2,)}[role]
                        for size in sizes:
                            j = i-2*(size-1)
                            if j<0 or "P" in word[j:i+1:2]:
                                break
                            dest = row[role=="L"]
                            for last in (0,1):
                                gap = 3 if role=="X" else 2
                                if last or role=="L":
                                    # S122 permits X at distance three from light.
                                    gap = 3 if short_exits else 4
                                prev = rows[j-gap] if j>=gap else empty
                                for (state,odd,x),(y,path) in prev[last].items():
                                    new = update(state,odd,role,size)
                                    if new is None:
                                        continue
                                    key = new+(x+size if role=="X" else x,)
                                    value = y if role=="X" else y+size
                                    if value>dest.get(key,(-1,None))[0]:
                                        dest[key] = value,(role,j,i,path)
                rows.append(row)
            for dest in (rows[-1] if rows else empty):
                for (end,odd,x),(y,path) in dest.items():
                    if (end,odd)==(start,bit) and min(x,y)>top:
                        top,trace = min(x,y),path
    pieces = []
    while trace:
        role,j,i,trace = trace
        pieces.append((role,tuple(range(j,i+1,2))))
    return top,pieces[::-1]


def tokens(pieces):
    """Each partner run indexes a contiguous interval in the list of Y pairs."""
    cut = next(k for k,(c,_) in enumerate(pieces) if c=="X")
    prices,refs,units,bounds = [],[],[],[]
    for center,part in groupby(pieces[cut:]+pieces[:cut],lambda t:t[0]=="X"):
        if center:
            for _,sites in part:
                prices.extend([0]*len(sites))
                refs.extend(sites)
            continue
        start = len(units)
        for role,stretch in groupby(part,lambda t:t[0]):
            sites = [i for _,s in stretch for i in s]
            assert len(sites)%2==0
            for i in range(0,len(sites),2):
                units.append((role,tuple(sites[i:i+2])))
                pp = [4] if role=="H" else [3,3]
                prices.extend(pp)
                refs.extend([len(bounds)]*len(pp))
        bounds.append((start,len(units)-1))
    return prices,refs,units,bounds


def allocate(data,pairs):
    prices,refs,units,bounds = data
    plan,charge = [],0
    for left,part in groupby(pairs,lambda ij:prices[ij[0]]==0):
        xy = [(refs[i],refs[j]) if left else (refs[j],refs[i]) for i,j in part]
        # Read Y backwards if X is on the forward arm.
        first = bounds[xy[0][1]][int(left)]
        last = bounds[xy[-1][1]][int(not left)]
        d = -1 if left else 1
        span = [units[(first+d*j)%len(units)] for j in range(1+d*(last-first)%len(units))]
        heavy = min(len(xy),sum(role=="H" for role,_ in span))
        light = len(xy)-heavy
        i = 0
        for role,yy in span:
            if role=="H":
                if not heavy:
                    continue
                k = 1
                heavy -= 1
                charge += 4
            else:
                if not light:
                    continue
                k = min(light,2)
                light -= k
                charge += 3*k
            xx = tuple(x for x,_ in xy[i:i+k])
            plan.append((xx,yy[::-1]) if left else (yy,xx))
            i += k
        assert i==len(xy) and heavy==light==0
    return charge,plan


def fold(word,pieces):
    if not pieces:
        return 0,[(i,0) for i in range(len(word))]
    data = tokens(pieces)
    h,pairs = maximum(data[0],data[0])
    charge,plan = allocate(data,pairs)
    assert charge>=h
    n = len(word)+4+len(word)%2
    value,steps = schedule(plan,n,required=charge)
    walk = draw(word,steps)
    assert score(word,walk)>=value
    return h,walk


def improve(word,current):
    for p in (0,1):
        old = score(word,current)
        # Even without any exclusions, both parities need more sites.
        if 3*(min(word[::2].count("H"),word[1::2].count("H"))+1)<=4*old:
            break
        z,pieces = select(word,p)
        if z>=3 and 3*(z+1)>4*old:
            h,current = fold(word,pieces)
            assert 2*h>=3*(z+1)
    return current

"""S120. Two center tokens and compact partner lists. See DENSE_PARTNERS.md."""
from itertools import groupby

from bilateral import draw
from capacity import match
from sharpen import count
from strip import score
from swing import schedule


def update(mode,state,center,size):
    """State at a boundary between complete pieces. Require circular acceptance."""
    if mode=="A":
        if center:
            return state
        if size==2:
            return 2 if not state else None
        return max(0,state-1) if size==3 else 0
    if not center:
        return state
    # Positive after a triple, negative after a pair.
    if size==1:
        return state+(state<0)-(state>0)
    if size==2 and state<=0:
        return -2
    if size==3 and not state:
        return 2
    return None


def select(word,p,mode):
    """Optimize the S63 count bound over selections by complete pieces."""
    best,trace = 0,None
    for start in (range(3) if mode=="A" else range(-2,3)):
        empty = {(start,0):(0,None)}
        rows = []
        for i,c in enumerate(word):
            row = dict(rows[-1] if rows else empty)
            if c=="H":
                center = i%2==p
                if center:
                    sizes = (1,2) if mode=="A" else (1,2,3)
                else:
                    sizes = range(2,8) if mode=="A" else range(3,6)
                for size in sizes:
                    j = i-2*(size-1)
                    if j<0 or "P" in word[j:i+1:2]:
                        break
                    stop = j-(3 if center else 2)
                    prior = rows[stop] if stop>=0 else empty
                    for (state,x),(y,path) in prior.items():
                        new = update(mode,state,center,size)
                        if new is None:
                            continue
                        key = new,x+size if center else x
                        value = y if center else y+size
                        if value>row.get(key,(-1,None))[0]:
                            row[key] = value,(j,i,path)
            rows.append(row)
        for (end,x),(y,path) in (rows[-1] if rows else empty).items():
            if start==end and count(2*x,y)>best:
                best,trace = count(2*x,y),path
    h = []
    while trace:
        j,i,trace = trace
        h.extend(range(i,j-1,-2))
    return best,h[::-1]


def allocate(h,p,pairs):
    """Each block uses contiguous sublists. Begin Y at a cluster boundary."""
    xs,ys = ([j for j in h if j%2==q] for q in (p,1-p))
    at_x = {j:i for i,j in enumerate(xs)}
    at_y = {j:i for i,j in enumerate(ys)}
    plan = []
    for left,block in groupby(pairs,lambda ij:ij[0]%2==p):
        group = list(block)
        d = 1 if left else -1
        x,y = group[0][::d]
        a,b = at_x[x],at_y[y]
        while d*(ys[(b+d)%len(ys)]-ys[b])==2:
            b = (b+d)%len(ys)
        size = len(group)
        last = (b-d*(size-1))%len(ys)
        if size%2 and d*(ys[last]-ys[(last-d)%len(ys)])==2:
            size += 1
        for i in range(0,size,2):
            center = (xs[(a+d*(i//2))%len(xs)],)
            partners = tuple(ys[(b-d*t)%len(ys)] for t in range(i,min(i+2,size)))
            plan.append((center,partners) if left else (partners,center))
    return plan


def fold(word,p,h):
    pairs = match(h,p)
    if not pairs:
        return 0,[(i,0) for i in range(len(word))]
    plan = allocate(h,p,pairs)
    n = len(word)+4+len(word)%2
    price = sum(max(len(a),len(b)) for a,b in plan)
    assert price>=len(pairs)
    value,steps = schedule(plan,n,required=2*price)
    walk = draw(word,steps)
    assert score(word,walk)>=value
    return len(pairs),walk


def improve(word,current):
    for p in (0,1):
        for mode in "AB":
            bound,h = select(word,p,mode)
            if bound>score(word,current):
                size,current = fold(word,p,h)
                assert size>=bound
    return current

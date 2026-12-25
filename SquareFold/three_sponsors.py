"""S96. Split selected centers even in the presence of adjacent H sites."""
from bilateral import groups
from restore_centers import split
from switch_ends import ends


def tokens(x,y,d):
    units = [(g,()) for g in groups(x[::d])]+[((),g) for g in groups(y[::d])]
    return sorted(units,key=lambda t:d*(t[0] or t[1])[-1])


def eligible(seq,Y):
    return [g for g,_ in seq if len(g)==2 and g[-1]-1 not in Y and g[-1]+1 not in Y]


def build(seq,active,group_size=4):
    """Return slots and groups, each with a split followed by its sponsors."""
    assert group_size>=2 and len(active)%group_size==0
    low = start = height = 0
    for p,(g,_) in enumerate(seq):
        height += 1 if g else -1
        if height<low:
            low,start = height,p+1
    assert height>0
    seq = seq[start:]+seq[:start]
    stack = []
    for p,(g,_) in enumerate(seq):
        if g:
            stack.append(p)
        else:
            stack.pop()
    k = stack[0]
    seq = seq[k:]+seq[:k]
    cuts = {0}
    forced,free = [],[]
    need = 0
    p = len(seq)-1
    while p>=0:
        g,_ = seq[p]
        end = p
        p -= 1
        if g not in active:
            need = max(0,need-1) if g else need+1
            continue
        if need<2:
            free.append((need,[end]))
            cuts.add(end)
            need = 0
            continue
        group = [end]
        key = 2
        need -= 2
        while True:
            assert p>=0
            g,_ = seq[p]
            k = p
            p -= 1
            if not g:
                need += 1
                continue
            if g in active:
                group.append(k)
            if len(group)==group_size:
                forced.append(group)
                need = max(0,need-1)
                break
            if not need:
                cuts.add(k)
                free.append((key,group))
                break
            need -= 1
            key += 1
    assert not need
    count = len(active)//group_size-len(forced)
    free.sort(reverse=True)
    selected = [g for _,g in free[:count]]
    spare = [p for _,g in free[count:] for p in g]
    for g in selected:
        while len(g)<group_size:
            g.append(spare.pop())
    assert not spare
    opened = {g[0] for g in forced+selected}

    plain = set()
    for k in reversed(range(len(seq))):
        g,_ = seq[k]
        if g:
            for z in reversed(range(1+int(k in opened))):
                if need:
                    need -= 1
                else:
                    plain.add((k,z))
        else:
            need += 1
        assert k not in cuts or need==0
    row,queue = [],[]
    rank = 0
    for k,(g,y) in enumerate(seq):
        if k in cuts:
            assert rank==len(queue)
            rank,queue = 0,[]
        if not g:
            rank += 1
            row.append((queue[rank-1],y,rank))
            continue
        for z in range(1+int(k in opened)):
            if (k,z) in plain:
                assert rank==len(queue)
                rank,queue = 0,[]
                row.append(((g,z),(),0))
            else:
                queue.append((g,z))
    assert rank==len(queue)
    sets = [tuple(seq[p][0] for p in group) for group in forced+selected]
    ranks = {v:r for v,y,r in row}
    assert all(ranks[g,0]<=ranks[h,1] for h,*gs in sets for g in gs)
    return row,sets


def open_pairs(seq,Y,d):
    starts = {g[0] for _,g in seq if len(g)==2}
    return [g for g,_ in seq if len(g)==2 and g[-1]-d not in Y
            and (g[-1]+d not in Y or g[-1]+d in starts)]


def prepare(x,y,group_size=4,*,extended=False):
    Y = set(y)
    seq = [tokens(x,y,d) for d in (1,-1)]
    if extended:
        assert group_size==2
        choices = [open_pairs(s,Y,d) for s,d in zip(seq,(1,-1))]
    else:
        choices = [eligible(s,Y) for s in seq]
    t = min(map(len,choices))//group_size
    return [build(s,set(c[:group_size*t]),group_size) for s,c in zip(seq,choices)]


def align(A,B,shift,tie,Y):
    uses = {}
    for j,(v,w) in enumerate(zip(A,B[shift:]+B[:shift])):
        if v[2]==w[2]==0:
            continue
        side = tie if v[2]==w[2] else int(v[2]>w[2])
        (x,_),_,_ = w if side else v
        y = (v if side else w)[1]
        key = side,x
        if key not in uses or len(y)>len(uses[key][1]):
            uses[key] = j,y
    pairs = []
    for (side,x),(j,y) in uses.items():
        d = 1-2*side
        p = x[-1]
        if p-d in Y:
            x = x[-1:]
        bad = p-d in Y and p+d not in Y
        price = 3+len(x) if len(y)==2 else 3-int(bad)
        pairs.append((j,(y,x,price) if side else (x,y,price)))
    return [p for _,p in sorted(pairs)]


def plans(x,y,n):
    (A,_),(B,_) = prepare(x,y)
    Y = set(y)
    for shift in range(len(A)):
        for tie in (0,1):
            for part in split(align(A,B,shift,tie,Y),n):
                yield ends(part,n)

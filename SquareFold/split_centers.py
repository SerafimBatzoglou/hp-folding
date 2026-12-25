"""S95. Two virtual slots for selected double centers. Input units are disjoint."""
from bilateral import groups, price
from restore_centers import split


def build(tokens):
    """Tokens are (X unit, ()) or ((), Y unit), ordered in the reading."""
    level = low = start = 0
    for k,(g,_) in enumerate(tokens):
        level += 1 if g else -1
        if level<low:
            low,start = level,k+1
    assert level>0
    seq = tokens[start:]+tokens[:start]
    stack = []
    for p,(g,_) in enumerate(seq):
        if g:
            stack.append(p)
        else:
            stack.pop()
    k = stack[0]
    seq = seq[k:]+seq[:k]
    # Pending Y count for the reverse scan. A forced pair places one split
    # center after its sponsor. A free center has the same comparison rank
    # in both choices by cutting before the indicated token.
    cuts = {0}
    forced,free = [],[]
    need = 0
    p = len(seq)-1
    while p>=0:
        g,_ = seq[p]
        if len(g)<2:
            need = max(0,need-1) if g else need+1
            p -= 1
            continue
        if need<=1:
            free.append((need,p))
            cuts.add(p)
            need = 0
            p -= 1
            continue
        end,need = p,need-2
        p -= 1
        rank = 2
        while True:
            assert p>=0
            g,_ = seq[p]
            if len(g)==2:
                forced.append((p,end))
                need = max(0,need-1)
                p -= 1
                break
            if not g:
                need += 1
            elif not need:
                free.append((rank,end))
                cuts.add(p)
                p -= 1
                break
            else:
                need -= 1
                rank += 1
            p -= 1
    assert need==0
    order = [k for _,k in sorted(free)]
    pairs = forced+list(zip(order[:len(order)//2],order[::-1]))
    opened = {j for i,j in pairs}

    # Each reverse pending count of zero is a legal block boundary.
    plain = set()
    need = 0
    for k in reversed(range(len(seq))):
        g,_ = seq[k]
        if g:
            copies = 1+int(k in opened)
            for z in reversed(range(copies)):
                if need:
                    need -= 1
                else:
                    plain.add((k,z))
        else:
            need += 1
        assert k not in cuts or not need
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
            v = (g,z)
            if (k,z) in plain:
                assert rank==len(queue)
                rank,queue = 0,[]
                row.append((v,(),0))
            else:
                queue.append(v)
    ranks = {v:r for v,y,r in row}
    sponsors = [(seq[i][0],seq[j][0]) for i,j in pairs]
    assert all(ranks[g,0]<=ranks[h,1] for g,h in sponsors)
    return row,sponsors


def make_row(x,y,d):
    X,Y = groups(x),groups(y)
    # Fix the physical units once on the circle, even in odd clusters.
    if d<0:
        X,Y = ([g[::-1] for g in reversed(row)] for row in (X,Y))
    return build(sorted([(g,()) for g in X]+[((),g) for g in Y],
                        key=lambda t:d*(t[0] or t[1])[0]))


def align(A,B,shift,tie):
    # Physical recovery keeps the larger partner if both virtual sites win.
    uses = {}
    for j,(v,w) in enumerate(zip(A,B[shift:]+B[:shift])):
        if not (v[2] or w[2]):
            continue
        side = tie if v[2]==w[2] else int(v[2]>w[2])
        (x,_),_,_ = w if side else v
        y = (v if side else w)[1]
        key = side,x
        if key not in uses or len(y)>len(uses[key][1]):
            uses[key] = j,y
    out = []
    for (side,x),(j,y) in uses.items():
        p = (y,x) if side else (x,y)
        out.append((j,(*p,price(*p))))
    return [e for _,e in sorted(out)]


def plans(x,y,n):
    A,_ = make_row(x,y,1)
    B,_ = make_row(x,y,-1)
    for shift in range(len(A)):
        for tie in (0,1):
            for part in split(align(A,B,shift,tie),n):
                yield sum(t for _,_,t in part),[(g,h) for g,h,_ in part]

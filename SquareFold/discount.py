"""S71 and S72. Maximize half-contact weight minus local losses over nonadjacent H selections."""

from hook_pairs import draw, realize
from priced import both
from strip import score


def compressed(word, joined):
    # Preserve parity and all distances up through two. Keep the seam fixed.
    n = len(word)
    ring = word if joined else word + "P"*(4+n%2)
    index = []
    for i, ch in enumerate(ring):
        if ch == "H":
            start = index[-1]+1 if index else 0
            size = i-start
            index.extend(range(start, start+(size if size<2 else 2+size%2)))
            index.append(i)
    start = index[-1]+1 if index else 0
    size = len(ring)-start
    index.extend(range(start, start+(size if size<2 else 2+size%2)))
    return "".join(ring[i] for i in index), index


# Positive states have X on the left, negative on the right. Bit 4
# means the next position on the Y side is two past the last Y.
# The low two bits 1 and 2 mean X is fresh, without or with an
# outstanding short gap. Z preserves this flag. After an X-side skip
# only state 2 needs memory (3).
STATES = tuple(range(8))+tuple(range(-7,0))


def advance(f, side, hook):
    if not f:
        return 0
    if side*f < 0:
        return -side*(abs(f)%4)
    y, x = divmod(abs(f),4)
    keep = x == 2 or (x == 3 and not hook)
    return side*(4*y+3*keep)


SKIP = {(side,h):tuple(advance(f,side,h) for f in STATES)
        for side in (1,-1) for h in (False,True)}


def search(word, p, joined=False, forbidden=(), *, parallel=False):
    """Return optimal adjusted half-weight and a block plan for a fixed center parity."""
    ring, index = compressed(word,joined)
    n = len(ring)
    if n<4 or "H" not in ring:
        return 0, []
    live = [ch=="H" and i not in forbidden for ch,i in zip(ring,index)]
    hook = [ch=="H" and i%2!=p for ch,i in zip(ring,index)]
    # (width, start, state) uses the circular interval including both ends.
    # Seven successive widths suffice for scores, two bits per decision suffice.
    rows = [[[0]*15 for i in range(n)] for _ in range(7)]
    steps = [None]*4
    for size in range(4,n):
        trace = bytearray(15*n)
        steps.append(trace)
        prev = rows[(size-1)%7]
        row = rows[size%7]
        for i in range(n):
            j = (i+size-1)%n
            left, right = prev[(i+1)%n], prev[i]
            a, b = SKIP[1,hook[i-1]], SKIP[-1,hook[(j+1)%n]]
            table, base = row[i], 15*i
            for f in STATES:
                x, y = left[a[f]], right[b[f]]
                if x>=y:
                    table[f] = x
                else:
                    table[f] = y
                    trace[base+f] = 1
            if not (size%2==0 and live[i] and live[j]):
                continue
            s = 1 if i%2==p else -1
            single = rows[(size-4)%7][(i+2)%n]
            pair = None
            if size>=6 and live[(j-2)%n if s==1 else (i+2)%n]:
                pair = rows[(size-6)%7][(i+(2 if s==1 else 4))%n]
            for f in STATES:
                old = f*s if f*s>0 else 0
                x = old%4
                nxt = s*(5+(x in (1,2)))
                loss = int(x>=2)
                if old<4:
                    value = 3-loss+single[nxt]
                    if value>table[f]:
                        table[f] = value
                        trace[base+f] = 2
                elif parallel and x in (1,2):
                    # Simultaneous advances of two. Keep the previous
                    # short-gap obligation unchanged and take a single.
                    value = 3+single[f]
                    if value>table[f]:
                        table[f] = value
                        trace[base+f] = 2
                if pair is not None:
                    value = 4-loss+pair[nxt]
                    if value>table[f]:
                        table[f] = value
                        trace[base+f] = 3
    size = n-1
    row = rows[size%7]
    i = max(range(n),key=lambda k:row[k][0])
    total, f, plan = row[i][0], 0, []
    while size>=4:
        j = (i+size-1)%n
        op = steps[size][15*i+f]
        if op<2:
            if op==0:
                f = SKIP[1,hook[i-1]][f]
                i = (i+1)%n
            else:
                f = SKIP[-1,hook[(j+1)%n]][f]
            size -= 1
            continue
        s = 1 if i%2==p else -1
        x,y = (i,j) if s==1 else (j,i)
        if not plan or plan[-1][0]!=s:
            plan.append((s,[],[]))
        plan[-1][1].append(index[x])
        plan[-1][2].append(index[y])
        if op==3:
            plan[-1][2].append(index[(y-2*s)%n])
        if op!=2 or f*s not in (5,6):
            f = s*(5+(f*s>0 and abs(f)%4 in (1,2)))
        else:
            assert parallel
        i = (i+2+2*(op==3 and s==-1))%n
        size -= 2*op
    return total, plan


def choices(word, *, parallel=True):
    for p in (0,1):
        yield (*search(word,p,parallel=parallel),False)
    n = len(word)
    if n>=4 and n%2==0 and word[0]==word[-1]=="H":
        for skip in ((0,1),(0,n-1),(n-2,n-1)):
            for p in (0,1):
                yield (*search(word,p,True,skip,parallel=parallel),True)


def fold(word, total, plan, joined=False):
    if not plan:
        return draw(word, [], joined)[0]
    value, moves = max((realize(word,z,joined,turns=True,four=True) for z in both(plan)),
                       key=lambda v:v[0])
    assert value>=total//2
    walk, claims = draw(word,moves,joined)
    assert score(word,walk)>=len(claims)+joined==value+joined
    return walk


def improve(word, current):
    total, plan, joined = max(choices(word),key=lambda v:v[0]//2+v[2])
    if total//2+joined<=score(word,current):
        return current
    return fold(word,total,plan,joined)

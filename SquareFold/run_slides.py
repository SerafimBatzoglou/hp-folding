"""S80. Reflect parity runs with independent choices of the first and last rung."""

from bundles import square
from capacity import double
from reflect_runs import plans, runs
from sparse import realize
from strip import link, reflect, score, switch, zig
from weighted import possibilities


def block(x, y, entry):
    """entry maps masks to (score before first rung, trace). Keep the best per exit."""
    cells = [[{} for j in range(len(y)+1)] for i in range(len(x)+1)]
    out = {}
    for i, row in enumerate(cells):
        for j, here in enumerate(row):
            for mask, (z, prev) in entry.items():
                if mask not in here or z+1 > here[mask][0]:
                    here[mask] = z+1, (prev, i, j, mask, "start")
            for mask, (z, trace) in here.items():
                if mask not in out or z > out[mask][0]:
                    out[mask] = z, trace
                if i == len(x) or j == len(y):
                    continue
                for a, b, new, gain, op in possibilities(x,y,i,j,mask):
                    nxt = cells[a][b]
                    if new not in nxt or z+gain > nxt[new][0]:
                        nxt[new] = z+gain, (trace, a, b, new, op)
    return out


def plan(n, groups):
    """Across a switch either make a plain rise or spend both rays."""
    entry = {3: (0,None)}
    for a,b in groups:
        x = [(v-u)%n for u,v in zip(a,a[1:])]
        y = [(u-v)%n for u,v in zip(b,b[1:])]
        result = block(x,y,entry)
        entry = {3: max(result.values(),key=lambda t:t[0])}
        if 3 in result:
            z, trace = result[3]
            entry[0] = z+2, trace
    return entry[3]


def draw(word, groups, trace):
    n = len(word)+2+len(word)%2
    pairs, moves = [], []
    k = len(groups)-1
    while trace is not None:
        prev,i,j,mask,op = trace
        a,b = groups[k]
        pairs.append((a[i],b[j]))
        if op == "start":
            k -= 1
            if prev is None:
                break
            a,b = groups[k]
        _,l,r,f,_ = prev
        x,y = pairs[-1]
        d,e = (x-a[l])%n,(b[r]-y)%n
        if op == "start":
            assert min(d,e)>=3 and (mask==3 or f==3)
            step = switch(d,e) if mask==3 else square(d,e)
        elif op == "L":
            step = link(d,e,f)
        elif op == "Z":
            step = zig(d,e)
        elif op == "z":
            step = reflect(zig(e,d))
        elif op == "M":
            gap = (b[r]-b[r+1])%n
            step = double(d,gap,e-gap,f)
        else:
            assert op == "m"
            gap = (a[l+1]-a[l])%n
            step = reflect(double(e,gap,d-gap,(f>>1)+2*(f&1)))
        assert step.free == mask
        moves.append(step)
        trace = prev
    assert k == -1
    return realize(len(word),pairs[::-1],moves[::-1])


def candidate(word, sites=None):
    if sites is None:
        sites = [i for i,h in enumerate(word) if h=="H"]
    assert all(v-u>=2 for u,v in zip(sites,sites[1:]))
    assert all(word[i]=="H" for i in sites)
    n = len(word)+2+len(word)%2
    best = 0
    winner = [(i,0) for i in range(len(word))]
    for _,groups in plans(runs(sites)):
        z,trace = plan(n,groups)
        if z > best:
            best = z
            winner = draw(word,groups,trace)
    assert score(word,winner)>=best
    return best,winner

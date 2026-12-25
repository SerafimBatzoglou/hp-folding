"""S123. Greedy embeddings and horizontal slides. See PAIRED_NEIGHBORS.md."""
from bilateral import draw
from cluster_pairs import maximum
from sharpen import count
from strip import score


def choose(word):
    """Maximize 3 f(x,y) minus one per singleton cluster beyond the first."""
    empty = {(0,0):(0,None)}
    rows = []
    for i,c in enumerate(word):
        row = dict(rows[-1] if rows else empty)
        if c=="H":
            for t in (1,2,3):
                j = i-2*(t-1)
                if j<0 or word[j]!="H":
                    break
                # Prefix j-2 is at offset j-2-i before appending row i.
                previous = rows[j-2-i] if j>=2 else empty
                for (x,y),(cost,trace) in previous.items():
                    key = (x,y+t) if i%2 else (x+t,y)
                    val = cost+(t==1)
                    if key not in row or val<row[key][0]:
                        row[key] = val,(j,i,trace)
        rows.append(row)
        if len(rows)>6:
            rows.pop(0)
    end = rows[-1] if rows else empty
    def value(key):
        return 3*count(*key)-max(0,end[key][0]-1)
    best = max(end,key=value)
    sites = []
    trace = end[best][1]
    while trace:
        j,i,trace = trace
        sites.extend(range(i,j-1,-2))
    return value(best),sites[::-1]


def embed(h,pairs):
    """Earliest embeddings on the two arms from the outer matched pair."""
    if not pairs:
        return []
    cut = pairs[0][0]
    ring = h[cut:]+h[:cut]
    a,b = 0,len(h)-1
    out = []
    for i,j in pairs:
        while ring[a]%2!=h[i]%2:
            a += 1
        while ring[b]%2!=h[j]%2:
            b -= 1
        assert a<b
        out.append((ring[a],ring[b]))
        a += 1
        b -= 1
    return out


def conflict(first,second):
    """The long side of a mixed step was long on the preceding ordinary step."""
    d,e = first
    u,v = second
    return d%2==u%2==0 and (d>=4 and u>=4 and v==2 or e>=4 and v>=4 and u==2)


def schedule(pairs,n):
    if not pairs:
        return 0,[]
    gaps = [((k-i)%n,(j-l)%n) for (i,j),(k,l) in zip(pairs,pairs[1:])]
    x,y = pairs[0]
    f,total = 3,1
    steps = [(1,x,y,y,"opening",f)]
    for i,((d,e),(x,y)) in enumerate(zip(gaps,pairs[1:])):
        assert min(d,e)>=2 and d%2==e%2
        if d%2:
            if f==3:
                kind,f,g = "square",0,3
            else:
                kind,f,g = "change",3,1
        elif f==3:
            # Aim the surviving ray at the following long arm when possible.
            u,v = gaps[i+1] if i+1<len(gaps) else (2,2)
            if d==2 and (e!=2 or u>=4 and v==2):
                kind,f,g = "left",1,2
            else:
                kind,f,g = "right",2*int(e==2),2
        else:
            f = 3 if min(d,e)>=4 else f | int(d==2) | (2*int(e==2))
            kind,g = "link",1
        steps.append((1,x,y,y,kind,f))
        total += g
    debt = sum(conflict(a,b) for a,b in zip(gaps,gaps[1:]))
    assert 2*total>=3*len(pairs)-1-debt
    return total,steps


def penalty(h):
    sites = set(h)
    isolated = [0,0]
    short = [0,0]
    for i in h:
        isolated[i%2] += i-2 not in sites and i+2 not in sites
        short[i%2] += i+2 in sites
    directed = min(isolated[0],short[1])+min(isolated[1],short[0])
    return min(directed,max(0,sum(isolated)-1))


def both(pairs,n):
    """Change the cut to the other end of the same nested list."""
    reverse = [(j,i) for i,j in reversed(pairs)]
    best = max((schedule(pairs,n),schedule(reverse,n)),key=lambda t:t[0])
    gaps = [((k-i)%n,(j-l)%n) for (i,j),(k,l) in zip(pairs,pairs[1:])]
    either = sum(conflict(a,b) or conflict(b,a) for a,b in zip(gaps,gaps[1:]))
    assert 2*best[0]>=3*len(pairs)-1-max(0,either-1)
    return best


def fold(word,h):
    """Any sorted nonconsecutive selection, including a word with skipped H's."""
    colors = [i%2 for i in h]
    size,pairs = maximum(colors,colors) if h else (0,[])
    if not size:
        return 0,[(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    value,steps = both(embed(h,pairs),n)
    assert 2*value>=3*size-1-penalty(h)
    walk = draw(word,steps)
    assert score(word,walk)>=value
    return value,walk


def improve(word,current):
    # Keep both the full no-HH selection and the strongest subset bound.
    if "HH" not in word:
        _,walk = fold(word,[i for i,c in enumerate(word) if c=="H"])
        current = max((current,walk),key=lambda v:score(word,v))
    bound,h = choose(word)
    if bound//2>score(word,current):
        value,current = fold(word,h)
        assert 2*value>=bound-1
    return current

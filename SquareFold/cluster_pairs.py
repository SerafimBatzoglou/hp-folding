"""S119. Direction-dependent tokens for square HP. See CLUSTER_PAIRS.md."""
from itertools import groupby

from bilateral import draw
from spaced_gap import moves
from strip import score
from swing import schedule


def select(word,p):
    """Maximize the smaller selected count. Keep best Y count for each X count."""
    empty = {0:(0,None)}
    rows = []
    for i,c in enumerate(word):
        row = dict(rows[-1] if rows else empty)
        if c=="H":
            for size in ((1,2) if i%2==p else (2,)):
                j = i-2*(size-1)
                if j<0 or word[j]!="H":
                    continue
                # A new X unit cannot follow another X at distance two.
                stop = j-(3 if i%2==p else 2)
                dx = size if i%2==p else 0
                for x,(y,trace) in (rows[stop] if stop>=0 else empty).items():
                    if y+size-dx>row.get(x+dx,(-1,None))[0]:
                        row[x+dx] = y+size-dx,(i,j,trace)
        rows.append(row)
    last = rows[-1] if rows else empty
    k = max(last,key=lambda x:min(x,last[x][0]))
    trace = last[k][1]
    sites = []
    while trace:
        i,j,trace = trace
        sites.append(i)
        if j!=i:
            sites.append(j)
    return sites[::-1]


def clusters(run,n):
    groups = []
    for h in run:
        if not groups or (h-groups[-1][-1])%n!=2:
            groups.append([])
        groups[-1].append(h)
    return groups


def heavy(cc):
    """A final size-two cluster is heavy. Protect a unique initial one as well."""
    last = len(cc)-1
    unique = sum(len(c)==2 for c in cc)==1
    return [len(c)>2 or j==last or (not j and unique) for j,c in enumerate(cc)]


def prices(cc):
    y = sum(map(len,cc))
    s = sum(len(c)//2 for c,a in zip(cc,heavy(cc)) if a)
    return [4]*s+[3]*(y-2*s)+[-1]*s


def tokens(h,p,n):
    """The two arrays refer to the same physical positions. -1 is unavailable."""
    i = next(j for j,k in enumerate(h) if k%2==p)
    ring = h[i:]+h[:i]
    forward,backward,refs,runs = [],[],[],{}
    for color,g in groupby(ring,lambda k:k%2):
        sites = list(g)
        if color==p:
            forward.extend([0]*len(sites))
            backward.extend([0]*len(sites))
            refs.extend(sites)
        else:
            cc = clusters(sites,n)
            assert all(len(c)%2==0 for c in cc)
            key = len(refs)
            runs[key] = cc
            forward.extend(prices(cc))
            backward.extend(prices(cc[::-1]))
            refs.extend([key]*len(sites))
    return forward,backward,refs,runs


def maximum(a,b):
    """Cyclic interval DP. Read a at the left end and b at the right end."""
    n = len(a)
    val = [[0]*(n+1) for _ in range(n)]
    for k in range(2,n+1):
        for i in range(n):
            t = val[(i+1)%n]
            u,v = a[i],b[(i+k-1)%n]
            gain = u+v if min(u,v)==0 else 0
            val[i][k] = max(t[k-1],val[i][k-1],gain+t[k-2])
    i = max(range(n),key=lambda j:val[j][n])
    k = n
    value,pairs = val[i][k],[]
    while k>=2 and val[i][k]:
        j = (i+k-1)%n
        t = val[(i+1)%n]
        u,v = a[i],b[j]
        if min(u,v)==0<max(u,v) and val[i][k]==u+v+t[k-2]:
            pairs.append((i,j))
            i,k = (i+1)%n,k-2
        elif val[i][k]==t[k-1]:
            i,k = (i+1)%n,k-1
        else:
            k -= 1
    return value,pairs


def assign(cc,q):
    """Repack q matched partners in one Y run. Heavy first, then light in pairs."""
    flags = heavy(cc)
    s = sum(len(c)//2 for c,h in zip(cc,flags) if h)
    a,t = min(q,s),max(0,q-s)
    for h,c in zip(flags,cc):
        if h:
            for k in range(0,min(len(c),2*a),2):
                yield "A",tuple(c[k:k+2])
                a -= 1
        elif t:
            yield ("C" if t>=2 else "B"),tuple(c)
            t -= min(2,t)
    assert a==t==0


def regroup(labels,refs,runs,pairs):
    plan = []
    value = 0
    for left,block in groupby(pairs,lambda ij:labels[ij[0]]==0):
        oriented = [(refs[i],refs[j]) if left else (refs[j],refs[i]) for i,j in block]
        xs = [x for x,_ in oriented]
        i = 0
        for key,part in groupby(oriented,lambda uv:uv[1]):
            cc = runs[key]
            if left:
                cc = [c[::-1] for c in reversed(cc)]
            for kind,yy in assign(cc,len(list(part))):
                m = 1+int(kind=="C")
                xx = tuple(xs[i:i+m])
                plan.append((xx,yy) if left else (yy,xx))
                i += m
                value += {"A":4,"B":3,"C":6}[kind]
        assert i==len(xs)
    return value,plan


def match(word,p,selection=None):
    n = len(word)+4+len(word)%2
    h = select(word,p) if selection is None else list(selection)
    assert all(word[i]=="H" for i in h) and all(j-i>=2 for i,j in zip(h,h[1:]))
    xs = [i for i in h if i%2==p]
    ys = [i for i in h if i%2!=p]
    assert all(v-u>=6 for u,v in zip(xs,xs[2:]))
    assert len(ys)%2==0 and all(j==i+2 for i,j in zip(ys[::2],ys[1::2]))
    z = min(len(xs),len(ys))
    if not z:
        return 0,[]
    kept = sorted(xs[:z]+ys[:z+z%2])
    a,b,refs,runs = tokens(kept,p,n)
    value,pairs = maximum(a,b)
    assert z<3 or 2*value>=3*(z+1)
    result = regroup(a,refs,runs,pairs)
    assert result[0]>=value
    return result


def fold(word,result):
    price,plan = result
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    v,steps = schedule(plan,n,required=price,positioned=moves(word,short=True))
    walk = draw(word,steps)
    assert score(word,walk)>=v
    return walk


def improve(word,current):
    for p in (0,1):
        h = select(word,p)
        if len(h)<=score(word,current):
            continue
        result = match(word,p,h)
        if result[0]>2*score(word,current):
            current = fold(word,result)
    return current

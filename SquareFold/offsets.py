"""S79. Expand both signs of an offset in the same two-copy alignment."""

from dataclasses import dataclass
from fractions import Fraction

from long_changes import run_data
from reflected_sites import counts


def kernel(b,d,L):
    """Loss allowance for two runs of one color, with top row first at a zero margin."""
    if b>d:
        b,d = d,b
    diff = d-b
    def request(margin):
        return max(0,min(b,L-margin))
    return sum(max(0,request(i)+request(diff-i)-b+1) for i in range(diff))


def worst(L):
    """Maximum mean cost for both lengths at least L."""
    H = L+1
    reciprocal = sum((Fraction(1,2*i-1) for i in range(2,H+1)),Fraction())
    for j in range(1,H+1):
        if reciprocal<1:
            mean = j/(1-reciprocal)
            if 2*j-1<=mean<=2*j+1:
                return j*(mean-j)
        if j<H:
            reciprocal -= Fraction(1,2*j+1)
    raise AssertionError(L)


def terms(pos,L):
    """Estimate summed before division by 2h. One selection, any L>=1."""
    assert L>=1
    (a,r,A,_,_),(m,_,B,_,_) = counts(pos)
    if not m:
        return dict(raw=0,loss=0,base=0,same=0,guarantee=0)
    runs = run_data(pos)
    sizes = list(map(len,runs))
    x,y = sizes[::2],sizes[1::2]
    raw = 2*sum(min(u,t,L)*min(v,w,L)
                for u,v in zip(x,y) for w,t in zip(x,y[-1:]+y[:-1]))
    loss = 0
    for side,row in enumerate((x,y)):
        total = sum(kernel(b,d,L) for b in row for d in row)
        if L==2:
            color_short = sum(j-i==2 for run in runs[side::2]
                              for i,j in zip(run,run[1:]))
            singles = sum(kernel(1,b,L) for b in row)*2*row.count(1)
            total = min(total,singles+2*row.count(2)*row.count(3)+4*r*color_short)
        loss += total
    same = A*B+(a-r-A)*(m-r-B)
    if L>2:
        same = max(0,same-sum((u-1)*(u-2) for i in x for j in y
                              for u in (min(i,j,L),)))
    base = 2*a*m+2*(a+m)*(r-1)
    return dict(raw=raw,loss=loss,base=base,same=same,guarantee=base+raw-loss+same)


@dataclass
class Group:
    start: int
    size: int
    color: int
    forward: bool
    k: int


def groups(pos,s,L):
    """Constant opposite pieces and zero-length pieces at a double change."""
    h = len(pos)
    types = [(p%2,pos[(s-i)%h]%2) for i,p in enumerate(pos)]
    cuts = [i for i in range(h) if types[i-1]!=types[i]]
    assert cuts
    parts = [(j,k-j,types[j]) for j,k in zip(cuts,cuts[1:]+[cuts[0]+h])]
    out = []
    for t,(j,n,(x,y)) in enumerate(parts):
        _,p,(u,v) = parts[t-1]
        _,q,(w,z) = parts[(t+1)%len(parts)]
        if x!=y:
            k = min(p,q,max(0,L-n)) if u==v and w==z and u!=w else 0
            out.append(Group(j,n,x,x==u,k))
        elif u==v:
            out.append(Group(j,0,u,True,min(p,n,L)))
    return out


def bridges(seq,h):
    for prev,cur in zip(seq[-1:]+seq[:-1],seq):
        gap = (cur.start-prev.start-prev.size)%h
        # With a single opposed piece and no other columns the gap is zero.
        yield prev,cur,gap


def align(pos,s,L):
    """Return rank pairs and the combined two-drawing payment before the cut."""
    h = len(pos)
    seq = groups(pos,s,L)
    initial = sum(g.k for g in seq)
    charged = 0
    for prev,cur,b in bridges(seq,h):
        if prev.color!=cur.color:
            continue
        assert b>0
        # For the same orientation the equal piece is on a common arm.
        # Each neighboring group uses k sites on that arm.
        charged += max(0,prev.k+cur.k-b+1)
        over = prev.k+cur.k-b
        if over<=0:
            continue
        for g in sorted((prev,cur),key=lambda g:g.size==0):
            drop = min(over,g.k-int(g.size==0))
            g.k -= drop
            over -= drop
        assert not over
    paid = 2*len(seq)
    pairs = []
    blocks = []
    for g in seq:
        i = g.start-g.k*g.forward
        j = g.start-g.k*(not g.forward)
        part = [((i+v)%h,(s-j-v)%h) for v in range(g.size+g.k)]
        assert part and all(pos[x]%2==g.color!=pos[y]%2 for x,y in part)
        for (a,b),(c,d) in zip(part,part[1:]):
            paid += int((pos[c]-pos[a]==2)==(pos[b]-pos[d]==2))
        pairs.extend(part)
        blocks.append(part)
    for (prev,cur,b),left,right in zip(bridges(seq,h),blocks[-1:]+blocks[:-1],blocks):
        if prev.color==cur.color:
            assert prev.k+cur.k<=b
            if prev.k+cur.k==b:
                i,j = left[-1]
                k,l = right[0]
                paid -= 2*int(pos[k]-pos[i]==2 or pos[j]-pos[l]==2)
    paid += 2*len(pairs)
    return pairs,paid,initial,charged


def split(h,pairs):
    """Two nested matchings by a cut where the second row reads backwards."""
    for cut in range(h):
        row = sorted(((i-cut)%h,(j-cut)%h) for i,j in pairs)
        if all(a[1]>b[1] for a,b in zip(row,row[1:])):
            return [[((i+cut)%h,(j+cut)%h) for i,j in row if (i<j)==side]
                    for side in (True,False)]
    raise AssertionError((h,pairs))


def coefficient(L):
    """Universal quadratic coefficient for runs of size at least L."""
    assert L>=2
    if L==2:
        return Fraction(89,14)
    return 2*L*L-2*worst(L)


def threshold(m,L):
    """Smallest integer r with r>=1+m/(2+sqrt(4+C_L))."""
    c = coefficient(L)
    lo,hi = 0,m+1
    while hi-lo>1:
        r = (lo+hi)//2
        if c*(r-1)**2+4*m*(r-1)>=m*m:
            hi = r
        else:
            lo = r
    return hi


def select(word,L):
    """For L=2 maximize 2r+m-z. For L>=3 require minimum L and use 2r+m."""
    assert L>=2
    # Imbalance, first color, last color, completed first size (0 while
    # monochromatic), current size and whether the last H was taken.
    table = {(0,None,None,0,0,False):(0,None)}
    previous = -2
    for i,c in enumerate(word):
        if c!="H":
            continue
        nxt = {}
        p = i%2
        for (d,f,l,t,k,used),(v,trail) in table.items():
            skip = d,f,l,t,k,False
            if skip not in nxt or v>nxt[skip][0]:
                nxt[skip] = v,trail
            if used and previous+1==i:
                continue
            flip = l is not None and l!=p
            if L>2 and flip and t and k<L:
                continue
            first = t or (k if flip else 0)
            last = 1 if flip else min(L,k+1)
            take = d+1-2*p,p if f is None else f,p,first,last,True
            value = v+1+2*flip-2*int(L==2 and flip and t>0 and k==1)
            if take not in nxt or value>nxt[take][0]:
                nxt[take] = value,(i,trail)
        previous,table = i,nxt
    best,back = 0,None
    for (d,f,l,t,k,_),(v,trail) in table.items():
        if not t or (L>2 and (t+k if f==l else min(t,k))<L):
            continue
        value = v-abs(d)+2*(f!=l)
        if L==2 and f!=l:
            value -= 2*((t==1)+(k==1))
        if value>best:
            best,back = value,trail
    sites = []
    while back:
        i,back = back
        sites.append(i)
    return best//2,sites[::-1]


def sufficient(word,L):
    m = min(word[p::2].count("H") for p in (0,1))
    value,sites = select(word,L)
    t = value-m-2
    return (not m or t>=0 and coefficient(L)*t*t+8*m*t>=4*m*m),sites

"""Two contacts per X against paired Y's, allowing separated two-step X gaps."""

from priced import maximum
from sharpen import count as bound
from strip import cap, mirror, path, rise, score
from turns import step as regular


def step(state, change, d, e):
    """Same axes as turns.py. W allows obstructions at height 2 to the left."""
    assert state in "HVW" and d%2 == e%2 == change
    assert min(d,e) >= (3 if change else 2)
    if state != "W" and d != 2:
        a,b = regular(state=="V", change, d, e)
        return a,b,("V" if (state=="V") != change else "H")

    if state == "H":
        # Height two with both new partners used, ending vertically.
        return [(0,1),(0,2)], mirror(rise(e,False)[0])+[(1,3),(0,3)], "V"

    if state == "V":
        # Claim the old Y and the new first Y. Leave its mate pending.
        if e == 2:
            upper = [(0,2),(1,2)]
        else:
            t = (e-4)//2
            upper = path((0,1),(0,2),(-t,2),(-t,3),(1,3),(1,2))
        return [(1,0),(1,1)],upper,"W"

    if not change and d==4:
        # Use the pending mate as a first partner. Leave another mate pending.
        t = (e-2)//2
        upper = [(1,1),(1,2)]
        upper += ([(1,3),(2,3)] if not t else
                  path((1,2),(1,3),(2-t,3),(2-t,4),(2,4),(2,3)))
        return [(1,0),(2,0),(2,1),(2,2)],upper,"W"

    if not change:
        assert d>=6
        a,t = (d-2)//2,(e-2)//2
        bottom = path((0,0),(a,0),(a,1),(2,1),(2,4))
        top = path((0,1),(1,1),(1,3),(1-t,3),(1-t,4),(1,4),(1,5),(2,5))
        return bottom,top,"V"

    assert e>=5 and d>=5
    a = (e-1)//2
    bottom = path((0,0),(a,0),(a,1),(2,1),(2,3))
    t = (d-5)//2
    top = path((0,1),(1,1),(1,3),(1-t,3),(1-t,4),(2,4))
    return top,bottom+[(3,3),(3,4)],"H"


def draw(word, seq):
    # Groups use X and the first Y on the other arm in inward order.
    if not seq:
        return [(j,0) for j in range(len(word))], [], ""
    n = len(word)+6+len(word)%2
    sites = [None]*n
    def put(i,z):
        assert sites[i] is None
        sites[i] = z

    left,x,y = seq[0]
    sign = 1 if left else -1
    a = ((sign*(x-y))%n - 1)//2
    assert a>=1
    lower = [(0,0)]+path((0,0),(-a,0),(-a,-1),(1,-1),(1,0))
    for k,(i,j) in enumerate(lower):
        put((x-sign*k)%n,(sign*i,j))
    claims = [(x,y)]
    y = (y-2*sign)%n
    claims.append((x,y))
    state = "H"
    trace = [state]
    for new_left,X,Y in seq[1:]:
        change = left != new_left
        s = 1 if new_left else -1
        i,j = (y,x) if change else (x,y)
        d,e = (s*(X-i))%n,(s*(j-Y))%n
        gap = e-2 if state=="W" and not change else e
        px,py,out = step(state,change,d,gap)
        assert len(px)==d and len(py)==e+2*(out!="W")
        u,v = sites[x]
        refl = sign if state=="H" else -sign
        for start,inc,arm in ((i,s,px),(j,-s,py)):
            for k,(a,b) in enumerate(arm,1):
                put((start+inc*k)%n,(u+refl*a,v+b))
        if out == "W":
            claims.append((X,y if state=="V" else (y-2*s)%n))
            x,y = X,Y
        else:
            claims.append((X,Y))
            x,y = X,(Y-2*s)%n
        claims.append((x,y))
        left,sign,state = new_left,s,out
        trace.append(state)
    length = (sign*(y-x))%n
    assert length>=3 and length%2
    u,v = sites[x]
    for k,(a,b) in enumerate(cap(length)[:-1],1):
        z = (u+sign*a,v+b) if state=="H" else (u-sign*b,v+a)
        put((x+sign*k)%n,z)
    assert None not in sites
    return sites[:len(word)],claims,"".join(trace)


def estimate(x,b):
    """Integer lower bound for nested opposite pairs on a token circle."""
    a,b = max(x,b),min(x,b)
    if b<2:
        return b
    return b - (b*(b-1)-1)//(2*(a-1))


def select(word,p,*,free_joins=False):
    # At each possible start, keep the most Y pairs at fixed X count,
    # recent end and type. T is an X component with one two-step gap,
    # B a component where an earlier three-step join prevents that gap.
    dp = {(-6,"-",0):(0,None)}
    for i,t in enumerate(word):
        if t!="H":
            continue
        x_site = i%2==p
        if not x_site and (i+2>=len(word) or word[i+2]!="H"):
            continue
        token = ("X",(i,)) if x_site else ("S",(i,i+2))
        new = {}
        for (end,tag,x),(b,trace) in dp.items():
            gap = i-end
            if gap>=6:
                end,tag = i-6,"-"
            key = end,tag,x
            if key not in new or b>new[key][0]:
                new[key] = b,trace
            if gap<2:
                continue
            if not x_site:
                if not free_joins and gap==3 and tag=="T":
                    continue
                out = "S"
            elif tag=="S":
                out = "B" if not free_joins and gap==3 else "X"
            elif tag=="-":
                out = "X"
            elif gap==2:
                if tag!="X":
                    continue
                out = "T"
            else:
                assert gap==4
                out = tag
            key = token[1][-1],out,x+x_site
            value = b+(not x_site)
            if key not in new or value>new[key][0]:
                new[key] = value,(token,trace)
        dp = new
    price = bound if free_joins else estimate
    _,_,_,trace = max(((price(x,b),x+b,b,trace)
                       for (_,_,x),(b,trace) in dp.items()),key=lambda r:r[:3])
    out = []
    while trace is not None:
        token,trace = trace
        out.append(token)
    return out[::-1]


def plan(word,p):
    z = select(word,p)
    value,pairs = maximum("".join(t for t,_ in z))
    assert value==4*len(pairs)
    groups = []
    for i,j in pairs:
        if z[i][0]=="X":
            groups.append((True,z[i][1][0],z[j][1][-1]))
        else:
            groups.append((False,z[j][1][0],z[i][1][0]))
    return groups


def candidate(word):
    walks = []
    for p in range(2):
        seq = plan(word,p)
        if seq:
            v,claims,_ = draw(word,seq)
            assert score(word,v) >= len(claims) == 2*len(seq)
            walks.append(v)
    return max(walks,key=lambda v: score(word,v),default=None)

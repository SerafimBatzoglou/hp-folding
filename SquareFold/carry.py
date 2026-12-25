"""Full two-to-one matching with separated HPH centers and arbitrary Y gaps."""

from bridge import estimate, step as short_step
from capacity import match
from pivot import repack, step as pivot_step
from strip import cap, link, mirror, path, rise, score, switch, zig


def finish(x, y, r):
    """First Y to the right of X, the whole row outside them clear."""
    if not r:
        return x,y,"H"
    i,j = x[-1]
    assert y[-1]==(i+1,j)
    a = i+r//2
    return x,y+path((i+1,j),(a,j),(a,j+1),(i,j+1)),"V"


def vertical_switch(wide, d, e, r):
    # Last center below Y, free rays to the right. The new X is on top's arm.
    b = int(wide)
    assert d>=3+2*b and e>=5+2*b
    h = 4+b
    a = (e-3)//2
    bottom = path((0,0),(a,0),(a,1),(1+b,1),(1+b,h))
    top = path((0,1),(b,1),(b,1+b))
    top += [(i+b,j+1+b) for i,j in switch(d-2*b,3).left]
    return finish(top,bottom,r)


def wide_step(d, e, r):
    """Same X arm as before. Start with obstruction up through level 2."""
    assert d>=6 and (not r or d==6 or e>=4)
    h = 2 if e==2 else 4 if e==4 or d==6 else 6
    a = (d-h+2)//2
    bottom = path((0,0),(a,0),(a,1),(2,1),(2,h))
    top = [(1,1),(1,2)]
    if e>2:
        t = (e-h)//2
        top += path((1,2),(1,3),(1-t,3),(1-t,4),(1,4),(1,h))
    if not r:
        return bottom,top,"H"
    if d>=8:
        # Clear left ray at the first Y, finish to the left.
        b = 2-r//2
        top += path((1,h),(b,h),(b,h+1),(2,h+1))
        return bottom,top,"V"
    # A loop above the old obstruction gives W whatever the partner distance.
    if r==2:
        top += [(1,h+1),(2,h+1)]
    else:
        t = (r-4)//2
        top += path((1,h),(1,h+1),(1-t,h+1),(1-t,h+2),(2,h+2),(2,h+1))
    return bottom,top,"W"


def move(state, d, e, r):
    # Incoming X left for H, right for V and W. A switch exchanges the arms.
    assert d%2==e%2 and r>=0 and r%2==0
    if d%2:
        if state=="H":
            return pivot_step("H",d,e,r)[:3]
        return vertical_switch(state=="W",d,e,r)
    assert state in "VW"
    if state=="W":
        return wide_step(d,e,r)
    if d==2:
        assert not r
        return short_step("V",False,2,e)
    assert d>=6
    if not r and e>=4:
        # Use the higher rise even for one partner, leaving both outer rays clear.
        a = (d-4)//2
        x = path((0,0),(a,0),(a,1),(1,1),(1,5))
        y = [(1-i,j+1) for i,j in link(4,e,0).right]
        return x,y,"H"
    # The previous routine normalizes the X arm to the left.
    x,y,end,_ = pivot_step("V",d,e,r)
    return [(-i,j) for i,j in x],[(-i,j) for i,j in y],end


def horizontal_short(e,r):
    """From a horizontal square after leaving a pending partner, advance two."""
    assert e>=2 and r>=2
    y = mirror(rise(e,False)[0])
    if r==2:
        y += [(1,3),(0,3)]
    else:
        t = (r-4)//2
        y += path((1,2),(1,3),(1+t,3),(1+t,4),(0,4),(0,3))
    return [(0,1),(0,2)],y,"W"


def square(d,e):
    """Switch after a single on a clear horizontal row. New X is on the left."""
    assert min(d,e)>=3 and d%2==e%2==1
    a,b = d//2,e//2
    return (path((0,0),(-a,0),(-a,1),(0,1)),
            path((1,0),(1+b,0),(1+b,1),(1,1)), "H")


def draw(word, plan, joined=False, *, extra=None):
    """Expand S55 groups, optionally gaining one at a designated S57 single."""
    if extra is not None:
        assert 0<=extra<len(plan)-1 and len(plan[extra][2])==1
    n = len(word) if joined else len(word)+8+len(word)%2
    if not plan:
        walk = [(0,0)]+cap(n-1) if joined else [(i,0) for i in range(len(word))]
        return walk,[],""
    sites = [None]*n
    def put(pos,pt):
        assert sites[pos] is None
        sites[pos] = pt

    left,x,ys = plan[0]
    s = 1 if left else -1
    gap = s*(x-ys[0])%n
    assert gap>=3 and gap%2
    if len(ys)==1:
        opening = [(0,0)]+[(s*i,-j) for i,j in cap(gap)]
        state = "H"
    else:
        r = s*(ys[0]-ys[1])%n
        a,b = gap//2,r//2
        raw = path((0,0),(0,-a),(-1,-a),(-1,0),(-b,0),(-b,1),(0,1))
        opening = [(0,0)]+[(-s*i,j) for i,j in raw]
        state = "V"
    for k,z in enumerate(opening):
        put((x-s*k)%n,z)
    y = ys[-1]
    pending = None
    claims = [(x,t) for t in ys]
    history = [state]
    for number,(new_left,X,Y) in enumerate(plan[1:],1):
        change = left!=new_left
        sign = 1 if new_left else -1
        i,j = (y,x) if change else (x,y)
        d = sign*(X-i)%n
        assert d%2==change
        # A designated single either already earned two in W, or gave
        # clear rays, which we now use for the slide or the square.
        gain = extra==number-1 and state=="H"
        if gain and change:
            use = [Y[0]]
            pending = Y[1] if len(Y)>1 else None
            claims.extend([(X,y),(x,Y[0])])
        elif not change and state=="H" and pending is not None and d==2:
            use = [pending,Y[0]]
            pending = Y[1] if len(Y)>1 else None
        elif not change and d==2 and state=="V":
            use = [Y[0]]
            pending = Y[1] if len(Y)>1 else None
            claims.append((X,y))
        elif state=="W" and d==6 and pending is not None:
            use = [pending,Y[0]]
            pending = Y[1] if len(Y)>1 else None
        else:
            use,pending = Y,None
        e = sign*(j-use[0])%n
        r = sign*(use[0]-use[-1])%n
        if gain and change:
            px,py,out = square(d,e)
        elif gain:
            assert not r
            px,py,_,_ = zig(d,e)
            claims.append((X,y))
            out = "H"
        elif not change and state=="H":
            if r and d==2:
                px,py,out = horizontal_short(e,r)
            else:
                assert not r or d>=6 and e>=4
                px,py,_,_ = link(d,e,0)
                px,py,out = finish(px,py,r)
        else:
            px,py,out = move(state,d,e,r)
        assert len(px)==d and len(py)==e+r
        # H switches are drawn in the NEW X coordinates.
        reflect = sign if state=="H" else -s
        u,v = sites[x if state!="H" else i]
        for start,inc,arm in ((i,sign,px),(j,-sign,py)):
            for k,(a,b) in enumerate(arm,1):
                put((start+inc*k)%n,(u+reflect*a,v+b))
        claims.extend((X,t) for t in use)
        left,s,x,y,state = new_left,sign,X,use[-1],out
        history.append(state)
    u,v = sites[x]
    inside = s*(y-x)%n
    assert inside>=3 and inside%2
    for k,(a,b) in enumerate(cap(inside)[:-1],1):
        point = (u+s*a,v+b) if state=="H" else (u-s*b,v+a)
        put((x+s*k)%n,point)
    assert None not in sites
    return sites[:len(word)],claims,"".join(history)


def select(word,p,rule=estimate):
    """Maximize the strict cardinality bound, with two copies of each X."""
    dp = {(-8,"-",0):(0,None)}
    for i,t in enumerate(word):
        if t!="H":
            continue
        is_x = i%2==p
        new = {}
        for (end,tag,x),(y,trace) in dp.items():
            g = i-end
            if g>=8:
                end,tag = i-8,"-"
            key = end,tag,x
            if key not in new or y>new[key][0]:
                new[key] = y,trace
            if is_x:
                if tag=="-":
                    out = "X"
                elif tag=="Y":
                    if g<5:
                        continue
                    out = "B" if g==5 else "X"
                elif g==6:
                    out = tag
                elif g==2 and tag=="X":
                    out = "T"
                else:
                    continue
            else:
                if tag not in ("-","Y") and g<(7 if tag=="T" else 5):
                    continue
                out = "Y"
            key = i,out,x+is_x
            cnt = y+(not is_x)
            if key not in new or cnt>new[key][0]:
                new[key] = cnt,(i,trace)
        dp = new
    _,_,_,tail = max(((rule(2*x,y),x+y,y,trace)
                       for (_,_,x),(y,trace) in dp.items()),key=lambda row:row[:3])
    h = []
    while tail is not None:
        t,tail = tail
        h.append(t)
    return h[::-1]


def fold(word,h,p,joined=False):
    pairs = match(h,p)
    v,claims,_ = draw(word,repack(h,p,pairs),joined)
    assert score(word,v)>=len(claims)+joined and len(claims)>=len(pairs)
    return v


def candidate(word):
    h = [i for i,t in enumerate(word) if t=="H"]
    walks = []
    for p in (0,1):
        chosen = select(word,p)
        if len(chosen)<2:
            continue
        walks.append(fold(word,chosen,p))
        if chosen==h and len(word)%2==0 and word[0]==word[-1]=="H":
            walks.append(fold(word,h[1:-1],p,True))
    return max(walks,key=lambda v:score(word,v),default=None)

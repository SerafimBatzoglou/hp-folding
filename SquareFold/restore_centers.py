"""S87. Restore the other H at selected centers and insert pairs at common run ends."""
from bilateral import groups, draw
from hook_pairs import unit_options
from strip import score
from swing import schedule
from unit_switch import costs, symmetric, realize, search as unit_search
import long_entry


def slots(x,y,sign):
    """Return (center group, partner group or (), rank, blocked after this run)."""
    X = groups(x[::sign])
    Y = groups(y[::sign])
    assert len(X)>len(Y)>0
    # Order by the last physical site. Rotate after a minimum prefix.
    tokens = sorted([(sign*g[-1],1,g) for g in X]+[(sign*g[-1],-1,g) for g in Y])
    total = low = start = 0
    for i,(_,step,_) in enumerate(tokens):
        total += step
        if total<low:
            low,start = total,i+1
    tokens = tokens[start:]+tokens[:start]
    stack = []
    for i,(_,step,_) in enumerate(tokens):
        if step==1:
            stack.append(i)
        else:
            stack.pop()
    # A minimum can also split a marked run. Start at a surviving center.
    j = stack[0]
    plain = {t-j for t in stack}
    tokens = tokens[j:]+tokens[:j]
    # A center is assigned the rank of its ordinal, not that of its own slot.
    result = []
    centers = []
    rank = 0
    for i,(_,step,g) in enumerate(tokens):
        if i in plain:
            assert len(centers)==rank
            centers = []
            rank = 0
            result.append((g,(),0))
        elif step==1:
            centers.append(g)
        else:
            result.append((centers[rank],g,rank+1))
            rank += 1
    assert len(centers)==rank
    out = []
    for i,(c,g,k) in enumerate(result):
        first,_,j = result[(i+1)%len(result)]
        blocked = bool(k and not j and len(first)==2 and first[-1]-g[-1]==sign)
        out.append((c,g,k,blocked))
    return out


def base(x,y):
    return (4 if len(y)==1 else 6)+(len(x)-1)*len(y)


def alignment(A,B,shift,tie):
    """Output triples of physical groups in reading order and charge in thirds."""
    a = len(A)
    rows = (A,B[shift:]+B[:shift])
    matches = []
    suppliers = []
    for i in range(a):
        k,h = A[i][2],rows[1][i][2]
        suppliers.append(None if not (k or h) else tie if k==h else int(k>h))
    for i,s in enumerate(suppliers):
        if s is None:
            continue
        j = (i+1)%a
        v,u = rows[s],rows[1-s]
        x,y = v[i][0],u[i][1]
        # A plain center immediately after a retained Y keeps only its last H.
        if v[i-1][3] and suppliers[i-1]==1-s:
            x = x[-1:]
        matches.append((x,y,base(x,y)) if not s else (y,x,base(x,y)))
        if v[i][3] and not u[j][2]:
            # Both next slots plain. The supplying row omitted its final partner.
            r,t = v[i][1][-1:],u[j][0][-1:]
            cost = 2+int(abs(y[-1]-t[0])==1)
            matches.append((r,t,cost) if not s else (t,r,cost))
    return matches


def split(pairs,n):
    """The positive arc from left to right shrinks until it crosses a fixed point."""
    if not pairs:
        return []
    if len(pairs)==1:
        return [pairs]
    cuts = []
    for i,(x,y,_) in enumerate(pairs):
        u,v,_ = pairs[i-1]
        d = (x[0]-u[0])%n+(v[0]-y[0])%n
        gap = (v[0]-u[0])%n
        if d>gap:
            cuts.append(i)
        assert d!=gap
    assert len(cuts) in (1,2)
    if len(cuts)==1:
        i, = cuts
        return [pairs[i:]+pairs[:i]]
    i,j = cuts
    return [pairs[i:j],pairs[j:]+pairs[:i]]


def ends(part,n):
    l,r,_ = part[-1]
    if (r[0]-l[0])%n<=2*(len(l)+len(r)-2):
        part = part[:-1]
    plan = [(a,b) for a,b,_ in part]
    return sum(v for _,_,v in part)-3*costs(plan,n),plan


def plans(x,y,n):
    X,Y = groups(x),groups(y[::-1])
    a,b = len(X),len(Y)
    if a==b:
        for shift in range(a):
            pairs = [(u,v,base(u,v)) for u,v in zip(X,Y[shift:]+Y[:shift])]
            for part in split(pairs,n):
                yield ends(part,n)
        return
    A,B = slots(x,y,1),slots(x,y,-1)
    for tie in (0,1):
        for shift in range(a):
            for part in split(alignment(A,B,shift,tie),n):
                yield ends(part,n)


def search(x,y,n):
    """Use all shifts, selecting the strongest net bound before the drawing."""
    if not x or not y:
        return 0,[]
    a,b = len(groups(x)),len(groups(y))
    assert a>=b
    v,plan = max(plans(x,y,n),key=lambda t:t[0])
    X,L = len(x),len(y)
    k = 2*b-L
    targets = set(y)
    u = sum((i+1 in targets)+(i-1 in targets) for i in x)
    need = 3*(2*a*L-2*b*b+k*k)+k*(2*a-L)-6*u-3*(X-a)
    assert 6*a*v>=3*need+2*min(X-a,b)**2,(x,y,v,need)
    return v,plan


def fold(word,v,plan):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    goal = v//3+costs(plan,n)
    value,steps = schedule(plan,n,choices=unit_options,required=2*goal)
    pts = draw(word,steps)
    assert score(word,pts)>=value-costs(plan,n)
    return pts


def candidate(word):
    sites = [[i for i,c in enumerate(word) if c=="H" and i%2==p] for p in (0,1)]
    m,M = sorted(map(len,sites))
    if not m:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    limit = (253*m+199)//200+11
    wide = m>=17 and M>=limit
    count = limit if wide else m+int(m<M)
    x,y = sorted((h[:count] for h in sites),key=lambda h:(-len(groups(h)),len(h)))
    val,plan = search(x,y,n)
    walk = fold(word,val,plan)
    if m<17:
        return walk
    u = m+count+1
    target = (3*m+6)//4 if wide else (34297*u-185000+99999)//100000
    if not wide and m>=284:
        target = max(target,(17*u+49)//50)
    if score(word,walk)>=target:
        return walk
    value,plan = symmetric(word,x,y)
    if value>=target:
        return realize(word,plan,False)
    # S85 and S86 optimize over the whole input, including this selection.
    for p in (x[0]%2,y[0]%2):
        value,plan = long_entry.search(word,p)
        if value//3>=target:
            return long_entry.fold(word,plan)
        value,plan = unit_search(word,p)
        if value>=target:
            return realize(word,plan,True)
    raise AssertionError((m,M,target))

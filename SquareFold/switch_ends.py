"""S89. Singles at unit switches paid by rank comparisons and common run ends."""
from bilateral import groups, draw
from restore_centers import slots, split
from hook_pairs import unit_options
from swing import schedule
from strip import score
from unit_switch import costs
from coupled_marks import plans as symmetric_plans, fold as marked_fold


def thin(x):
    out = []
    for i in x:
        if not out or i>=out[-1]+4:
            out.append(i)
    return out


def row(K,y,d):
    base = slots(K,y,d)
    ans = []
    for i,(x,g,r,_) in enumerate(base):
        u,_,k,_ = base[(i+1)%len(base)]
        flag = bool(r and not k and u[0]-g[-1]==d)
        ans.append((x,g,r,flag))
    return ans


def alignment(A,B,shift,tie):
    a = len(A)
    rows = A,B[shift:]+B[:shift]
    supplier = []
    for t,u in zip(*rows):
        i,j = t[2],u[2]
        supplier.append(None if i==j==0 else tie if i==j else int(i>j))
    matches = []
    for i,s in enumerate(supplier):
        if s is None:
            continue
        v,u = rows[s],rows[1-s]
        x,y = v[i][0],u[i][1]
        near = v[i-1][3] and supplier[i-1]==1-s
        w = 4 if len(y)==2 else 3-int(near)
        matches.append((x,y,w) if not s else (y,x,w))
        j = (i+1)%a
        if v[i][3] and not u[j][2]:
            # The unused Y on the supplying side and the next unused plain X.
            r,t = v[i][1][-1:],u[j][0]
            w = 1+int(u[i][3])
            matches.append((r,t,w) if not s else (t,r,w))
    return matches


def ends(part,n):
    l,r,_ = part[-1]
    if (r[0]-l[0])%n<=2*(len(l)+len(r)-2):
        part = part[:-1]
    plan = [(a,b) for a,b,_ in part]
    w = sum(v for _,_,v in part)
    return w//2-costs(plan,n),w,plan


def plans(K,y,n):
    a = len(K)
    Y = groups(y[::-1])
    assert a>=len(Y)>0
    if a==len(Y):
        for shift in range(a):
            pairs = [((i,),g,2+len(g)) for i,g in zip(K,Y[shift:]+Y[:shift])]
            for part in split(pairs,n):
                yield ends(part,n)
        return
    A,B = row(K,y,1),row(K,y,-1)
    for shift in range(a):
        for tie in (0,1):
            for part in split(alignment(A,B,shift,tie),n):
                yield ends(part,n)


def fold(word,w,plan):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    value,steps = schedule(plan,n,choices=unit_options,required=w-1)
    walk = draw(word,steps)
    assert score(word,walk)>=value-costs(plan,n)
    return walk


def candidate(word):
    sites = [[i for i,c in enumerate(word) if c=="H" and i%2==p] for p in (0,1)]
    m,M = sorted(map(len,sites))
    if not m:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    limit = (5*m+3)//4+11
    wide = m>=17 and M>=limit
    count = limit if wide else m+int(M>m)
    x,y = sorted((h[:count] for h in sites),key=lambda g:(-len(groups(g)),len(g)))
    K = thin(x)
    a,b = len(K),len(groups(y))
    set_y = set(y)
    p = sum((j-1 in set_y)+(j+1 in set_y) for j in K)
    val,w,plan = max(plans(K,y,n),key=lambda t:t[0])
    assert 4*a*val>=2*a*(len(y)+2*b)-4*b*b-2*a-4*p
    walk = fold(word,w,plan)
    for X,Y in ((x,y),(y,x)) if wide else [(x,y)]:
        for reverse in (False,True):
            if reverse:
                X,Y = ([len(word)-1-i for i in reversed(g)] for g in (X,Y))
            v,h,t = max(symmetric_plans(X,Y,n),key=lambda t:t[0],default=(0,0,[]))
            if v>val:
                drawn = marked_fold(word[::-1] if reverse else word,h,t)
                val,walk = v,drawn[::-1] if reverse else drawn
    assert score(word,walk)>=val
    if wide and m!=18:
        assert 4*val>=3*(m+1)
    elif not wide and m>=57:
        assert 140*val>=47*(m+count+1)
        if m>=112:
            assert 50*val>=17*(m+count+1)
    return walk

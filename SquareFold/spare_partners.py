"""S122. Read the S61 matching backwards to protect light exits."""
from bilateral import draw
from cluster_pairs import maximum
from mixed_partners import allocate, select, tokens
from recover import pattern, rows, runs
from strip import score
from surplus import shifts
from swing import schedule


def price(w,pairs):
    return sum(4-int("L" in (w[i],w[j])) for i,j in pairs)


def halves(w,pairs):
    """Cut a decreasing circle matching, reversing the order on both nested lists."""
    n = len(w)
    # Index by the first endpoint, then scan from each prospective cut.
    other = dict(pairs)
    assert len(other)==len(pairs)
    for k in range(n):
        left,right = [],[]
        last = n
        for u in range(n):
            i = (k+u)%n
            if i not in other:
                continue
            j = other[i]
            v = (j-k)%n
            if v>=last:
                break
            last = v
            if u<v:
                left.append((j,i))
            else:
                right.append((j,i))
        else:
            return left[::-1],right[::-1]
    raise AssertionError("no decreasing cut")


def match(w):
    """Optimize the full two-copy shift first. Keep the more valuable reversed half."""
    r = rows(w)
    lengths = [max(q for _,q in runs(pattern(w,t))) for t in r]
    pairs,_ = max(shifts(w,flip=lengths[0]>lengths[1]),key=lambda p:price(w,p[0]))
    part = max(halves(w,pairs),key=lambda p:price(w,p))
    return price(w,part),part


def prepare(pieces):
    data = tokens(pieces)
    pp,_,units,_ = data
    x = min(pp.count(0),2*len(units))
    b = (x+1)//2
    s = min(b,pp.count(4))
    if x<3:
        return 0,[],"small"
    if s==b:
        # All retained partners are heavy. No exit needs protection.
        mode = "heavy"
    elif 2*b-s>=x:
        # S84 on the light pairs alone. Do not reassign to a heavy pair.
        mode = "light"
        data = tokens([(c,v) for c,v in pieces if c!="H"])
        pp = data[0]
        s = 0
        b = min(b,pp.count(3)//2)
    else:
        mode = "mixed"
    quota = {0:x,4:s,3:2*(b-s)}
    kept = []
    for i,v in enumerate(pp):
        if quota[v]:
            kept.append(i)
            quota[v] -= 1
    assert not any(quota.values())
    labels = [pp[i] for i in kept]
    if mode=="mixed":
        w = "".join({0:"X",4:"S",3:"L"}[k] for k in labels)
        high,pairs = match(w)
    else:
        high,pairs = maximum(labels,labels)
    charge,plan = allocate(data,[(kept[i],kept[j]) for i,j in pairs])
    assert charge>=high and 2*high>=3*(x+1)
    return charge,plan,mode


def fold(word,pieces):
    charge,plan,mode = prepare(pieces)
    if not plan:
        return 0,[(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    value,steps = schedule(plan,n,required=charge)
    walk = draw(word,steps)
    assert score(word,walk)>=value
    return charge,walk


def improve(word,current):
    for p in (0,1):
        old = score(word,current)
        if 3*(min(word[::2].count("H"),word[1::2].count("H"))+1)<=4*old:
            break
        z,pieces = select(word,p,short_exits=True)
        if z>=3 and 3*(z+1)>4*old:
            _,current = fold(word,pieces)
    return current

"""S124. Two consecutive advances per arm. See GAP_PRODUCT.md."""
from hook_credit import split
from marked import inventory, plan
from sparse import realize
from strip import score


def opposite(word):
    """The other choice of forward parity in the S74 optimizer."""
    value,pairs,moves = plan(word,hooks=True,swap=True)
    if not pairs:
        return [(i,0) for i in range(len(word))]
    walk = realize(len(word),pairs,moves)
    assert score(word,walk)>=value
    return walk


def features(ring,sites,direction):
    """At each site record current and previous short bits, hook and end mark."""
    data = []
    n = len(ring)
    for i,j in zip(sites,sites[1:]+sites[:1]):
        d = (direction*(j-i))%n or n
        data.append((int(d==2),int(bool(split(ring,i,d,direction))),
                     int(d>=4 and ring[(j-direction)%n]=="H")))
    return [(s,data[k-1][0],hook,mark) for k,(s,hook,mark) in enumerate(data)]


def price(left,right):
    s,p,f,i = left
    t,q,g,j = right
    return (3*s*t-s-t-(s-p)*(t-q) + f*(1-t)+g*(1-s)+3*f*g
            + 2*(i*t+j*s))


def costs(word,swap=False):
    """Full product price, omitted price, nonempty cuts, certified score."""
    ring,x,y = inventory(word)
    if not y:
        return 0,0,0,0
    if swap:
        x,y = y[::-1],x[::-1]
    n,m = len(x),len(y)
    h = n+m
    left,right = features(ring,x,1),features(ring,y,-1)
    a,b = (sum(v[0] for v in row) for row in (left,right))
    p,q = (sum(v[2] for v in row) for row in (left,right))
    u,v = (sum(t[3] for t in row) for row in (left,right))
    whole = 3*a*b-m*a-n*b+(m-b)*p+(n-a)*q+3*p*q+2*(b*u+a*v)
    # Boundary k is just after the first arc, whose length in H sites is m.
    prefix = [0]
    for i,c in enumerate(word):
        if c=="H":
            prefix.append(prefix[-1]+int(i%2==x[0]%2))
    omitted = cuts = 0
    for k in range(h):
        before = prefix[k-m] if k>=m else prefix[k-m+h]-n
        if prefix[k]==before:
            continue
        i = (prefix[k]-1)%n
        j = (prefix[k]-k-1)%m
        omitted += price(left[i],right[j])
        cuts += 1
    edges = sum(c==d=="H" for c,d in zip(word,word[1:]))
    total = 3*n*m+whole-omitted-cuts-2*edges
    return whole,omitted,cuts,max(0,-(-total//(2*h)))


def stats(word):
    """Return M,m, short counts A,B, eligible minimum R, HH edges u and blocks b."""
    ring,x,y = inventory(word)
    rows = features(ring,x,1),features(ring,y,-1)
    a,b = (sum(t[0] for t in row) for row in rows)
    r = min(sum(t[2] for t in row) for row in rows)
    u = sum(c==d=="H" for c,d in zip(word,word[1:]))
    blocks = sum(word[i:i+2]=="HH" and (not i or word[i-1]=="P")
                 for i in range(len(word)))
    return len(x),len(y),a,b,r,u,blocks


def bounds(word):
    """Count-only lower bounds on twice the score times the total H count."""
    n,m,a,b,r,u,k = stats(word)
    h = n+m
    w = h-a-b
    base = 3*n*m+3*a*b-m*a-n*b+r*w+3*r*r-8*r-2*u
    return (base-2*h,base-3*h+2*k*min(a,b),
            base-3*w-2*(u-k))


def tests(word):
    """Each named test implies three eighths in the combined solver."""
    n,m,a,b,r,u,k = stats(word)
    if not m:
        return {"zero"}
    d = abs(min(a,m)-b)
    z = r-(5 if u else 3)
    passed = set()
    if z>=0 and 32*z*z+16*z*m>=4*m*m+9*d*d:
        passed.add("runs")
    if a*b and 3*a*b>=m*a+n*b:
        if u<=1 or r>=16 or k>=11 or (r>=5 and 4*u<=r*(3*r-8)):
            passed.add("density")
    if 3*a>=2*n+12 and 3*b>=2*m+12:
        passed.add("offset")
    return passed

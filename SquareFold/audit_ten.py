"""S81. Check the selector, marked runs, direct schedules and endpoint algebra."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from audit_discount import evaluate
from between_centers import certificate
from check_joined import recount
from discount import fold
from priced import units
from recover import rows
from ten import construct,matchings,required,select,target,witness


def measure(sites):
    if not sites:
        return 0
    p = sum(i%2 for i in sites)
    if not 0<p<len(sites):
        return 0
    switches = [k for k,i in enumerate(sites) if (i-sites[k-1])%2]
    distances = [j-i for i,j in zip(switches,switches[1:]+[switches[0]+len(sites)])]
    if max(distances)>10:
        return 0
    return 399*min(p,len(sites)-p)+len(switches)//2


def brute(w,stats):
    def go(i,pos):
        if i>=len(w):
            stats["leaves"] += 1
            return measure(pos)
        val = go(i+1,pos)
        if w[i]=="H":
            val = max(val,go(i+2,pos+[i]))
        return val
    val = go(0,[])
    for minimum in {0,val,val+1}:
        z,h = select(w,minimum)
        assert z==measure(h)==(val if val>=minimum else 0)
        assert all(w[i]=="H" for i in h) and all(b-a>=2 for a,b in zip(h,h[1:]))
    stats["strings"] += 1


def read(w,row):
    """Describe marked runs by actual X/partner group sizes in reading order."""
    cut = next(k for k,cell in enumerate(row) if w[cell[-1]]=="X")
    out = []
    run = []
    for cell in row[cut+1:]+row[:cut+1]:
        if w[cell[-1]]=="X":
            if run:
                out.append(run)
            run = []
        elif len(cell)>1:
            run.append([len(cell)-1,1])
        else:
            run[-1][1] += 1
    assert not run
    return out


def lists(run):
    p = q = 0
    left,right = [],[]
    for c,b in run:
        p += c
        q += b
        assert p>=q
        left.append(p)
        right.append(q)
    assert p==q
    return (p,left[:-1],right[:-1],sum(max(0,c-10) for c,b in run),
            sum(max(0,b-5) for c,b in run))


def pair(x,y,c):
    v,a,b,p,q = x
    u,s,t,h,extra_y = y
    d,e = sorted((len(a),len(s)))
    j = sum(i<=l for i in a for l in t)+sum(i<=l for i in s for l in b)
    # Denominator 98 in the local comparison lemma.
    assert 196*(min(v,u)-1)+147*j>=39*d*e-d*(12*(p+h)+27*(q+extra_y))
    for k in (1,2,3,4,5,7,10,11,16,25):
        def excess(t):
            length,left,right,_,_ = t
            def cost(prefix):
                return sum(max(0,j-i-k) for i,j in zip([0]+prefix,prefix+[length]))
            return cost(left),cost(right)
        rho = min(a+b for a,b in zip(excess(x),excess(y)))
        assert k*(4*(min(v,u)-1)+3*j)>=3*d*(e-rho)
        c["one-sided"] += 1
    c["run comparisons"] += 1
    c["with excess"] += p+h+q+extra_y>0
    c["insertions"] += j
    return j


def check(sites,word,p,stats,physical):
    info = certificate(sites,p)
    if not info:
        return
    w = "".join(typ for typ,_ in units(sites,p))
    v,u = [[lists(t) for t in read(w,row)] for row in rows(w)]
    r = sum(len(x[1])+1 for x in v)
    assert r==sum(len(x[1])+1 for x in u)
    j = sum(pair(x,y,stats) for x in v for y in u)
    def multiple(x,y):
        _,a,b,_,_ = x
        length,s,t,_,_ = y
        return sum(min(after-before,right-left)
                   for i,before,after in zip(a,[0]+b,b)
                   for l,left,right in zip(t,s,s[1:]+[length]) if i<=l)
    all_gaps = sum(multiple(x,y)+multiple(y,x) for x in v for y in u)
    assert sum(t["gaps"] for t in info["rows"])==all_gaps>=j
    starts = len(v)*len(u)
    excess = sum((12*x[3]+27*x[4]) for x in v+u)
    bound = 39*(r-len(v))*(r-len(u))-r*excess
    assert 196*(info["ends"]-starts)+49*sum(t["gain"] for t in info["rows"])>=bound
    stats["profiles"] += 1
    if not physical:
        return
    both = list(matchings(word,sites,p))
    assert len(both)==4*info["a"]
    ring = word+"P"*(4+len(word)%2)
    for weight,plan in both:
        assert weight==evaluate(ring,plan,p)
        stats["nested"] += 1
    for i,row in enumerate(info["rows"]):
        total = sum(v for j,(v,_) in enumerate(both) if j%4//2==i)
        bottom = (info["base"]+info["rank"]+2*info["ends"]+row["heavy"]
                  +row["gain"]-info["b"]*info["cost"])
        assert total>=bottom
    v,plan = max(both,key=lambda t:t[0])
    walk = fold(word,v,plan)
    assert len(recount(word,walk))>=v//2
    stats["walks"] += 1


def polynomial():
    for a,b,c in ((144,9,0),(133,F(9,2),1)):
        def value(w):
            t = w/18
            f = 3*t*t+F(39,98)*(1-t)**2
            return (a*(w*f-F(4,3)*(1+w/2)*(F(9,32)-2*(w-F(27,8))**2))
                    -F(4,3)*b*(1+w/2)-c*w*(1+w))
        x = F(84,25)
        h = value(x)
        i = (8*(value(x+1)-value(x-1))-value(x+2)+value(x-2))/12
        j = (value(x+1)+value(x-1)-2*h)/2
        k = (value(x+1)-value(x-1))/2-i
        assert h>F(17,100) and abs(i)<4 and j>950 and 0<k<200
        for t in range(4):
            assert value(x+t)==h+t*(i+t*(j+t*k))
        print("cubic",a,h,i,j,k)
    for m in range(1,5000):
        for e in range(2):
            g = (6*m+3+3*e+7)//8
            assert required(g)-399*m==144+133*(4*(g-1)-3*m+2)
            assert 144<=required(g)-399*m<=676


def fixtures(rng):
    # Balanced or one extra odd H. For L=2 both free ends are minority.
    for L in range(-2,4):
        r = 144+133*(L+2)
        m = round(4.36*r)
        m += (L-m)%4
        def sizes(total):
            out = [1]*r
            # Mix extreme sizes with 2s and 3s.
            count = total-r
            for k in range(r):
                x = min(count,(1,2,9,9,9)[k%5])
                out[k] += x
                count -= x
            rng.shuffle(out)
            return out
        left,right = sizes(m),sizes(m+(L==2))
        sites = [0]
        for i,(a,b) in enumerate(zip(left,right)):
            if i:
                sites.append(sites[-1]+3)
            for _ in range(a-1):
                sites.append(sites[-1]+(2 if rng.randrange(50)==0 else 4))
            sites.append(sites[-1]+3)
            for _ in range(b-1):
                sites.append(sites[-1]+2)
        if L==2:
            # Move one member of an X run across the linear seam.
            k = next(j for j in range(len(sites)-1) if sites[j]%2==0 and sites[j+1]-sites[j]==4)
            origin = sites[k+1]
            sites = [z-origin for z in sites[k+1:]]+[z-origin+sites[-1]+3 for z in sites[:k+1]]
        w = word_at(sites)
        if L==3:
            # Force a loss of one on the selected minority side by
            # adding two H sites of opposite parity next to existing H's.
            j = next(i+1 for i in sites if i%2)
            w = w[:1]+"H"+w[2:j]+"H"+w[j+1:]
        assert required(target(w))==r+399*m==measure(sites)
        yield w
        if L in (-2,0):
            # An extra majority H, adjacent to the first H.
            assert sites[1]-sites[0]>=2
            yield w[:1]+"H"+w[2:]


def word_at(sites):
    letters = ["P"]*(sites[-1]+1)
    for i in sites:
        letters[i] = "H"
    return "".join(letters)


def verify_walk(word,walk):
    # Scan all four grid neighbors, including those of the free ends.
    at = {point:i for i,point in enumerate(walk)}
    assert len(at)==len(walk)==len(word)
    assert all(abs(x-u)+abs(y-v)==1 for (x,y),(u,v) in zip(walk,walk[1:]))
    return sum(1 for (x,y),i in at.items() if word[i]=="H"
               for dx,dy in ((1,0),(0,1),(-1,0),(0,-1))
               if (j:=at.get((x+dx,y+dy),-1))>i+1 and word[j]=="H")


def main():
    rng = Random(8100401)
    stats = Counter()
    polynomial()
    for n in range(13):
        for letters in product("HP",repeat=n):
            brute("".join(letters),stats)
    for n in (10,11,12,13):
        for j in range(1,n):
            brute("HP"*j+"PHPP"+"HP"*(n-j),stats)
    print(stats,flush=True)
    for k in range(1,9):
        for gaps in product((2,3,4),repeat=k):
            h = [0]
            for d in gaps:
                h.append(h[-1]+d)
            for p in (0,1):
                check(h,word_at(h),p,stats,k<=6)
    print(stats,flush=True)
    for j in range(1200):
        sites = [rng.randrange(2)]
        for i in range(rng.randrange(1,16)):
            if i:
                sites.append(sites[-1]+rng.choice((3,5,17)))
            for _ in range(rng.randrange(1 if j<600 else 15)):
                sites.append(sites[-1]+rng.choice((2,2,2,4,6,24)))
        if j<600:
            sites = [0]
            for i in range(rng.randint(3,30)):
                sites.append(sites[-1]+rng.choice((2,2,3,4,11)))
        w = list(word_at(sites))
        for i in range(len(w)):
            if rng.randrange(8)==0:
                w[i] = "H"
        for p in (0,1):
            check(sites,"".join(w),p,stats,j<600)
    # Two very long Dyck runs with different lengths, slopes and excesses.
    for k in (25,51,97,119,200,600):
        for a,b in ((10,5),(12,8),(10,10),(7,4)):
            def extreme(n):
                return lists([[1+min(a-1,max(0,n-(a-1)*i)),
                               1+min(b-1,max(0,n-(b-1)*(n-1-i)))] for i in range(n)])
            pair(extreme(k),extreme(k),stats)
            pair(extreme(k),extreme(k+11),stats)
    print(stats,flush=True)
    for w in fixtures(rng):
        h = witness(w)
        assert h and measure(h)>=required(target(w))
        walk = construct(w)
        value = verify_walk(w,walk)
        assert value>=target(w)
        print("length, HH, threshold, actual",len(w),"HH" in w,target(w),value,flush=True)


if __name__=="__main__":
    main()

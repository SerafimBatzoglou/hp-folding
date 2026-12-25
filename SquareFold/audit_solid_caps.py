"""S125 with the S144 correction. Independent cuts, walk checking, inequalities and stress examples."""

from collections import Counter
from itertools import product
from random import Random
import solid_caps as solver

totals = Counter()


def entries(ring, sites, direction):
    data = {}
    n = len(ring)
    for i,site in enumerate(sites):
        end = sites[(i+1)%len(sites)]
        prev = sites[i-1]
        d = (direction*(end-site))%n or n
        hook = any(ring[(site+k*direction)%n]=="H" for k in range(3,d-2,2))
        data[site] = (int(d==2),int(((site-prev)*direction)%n==2),int(hook),
                      int(d>2 and ring[(end-direction)%n]=="H"),
                      int(d==2 and ring[(site+direction)%n]=="H"))
    return data


def physical(ring, points):
    assert len(points)==len(ring)==len(set(points))
    n = len(ring)
    index = {p:i for i,p in enumerate(points)}
    for i,(x,y) in enumerate(points):
        a,b = points[i-1]
        assert abs(x-a)+abs(y-b)==1
    contacts = 0
    for i,(x,y) in enumerate(points):
        if ring[i]=="H":
            for p in ((x,y+1),(x+1,y)):
                j = index.get(p)
                if j is not None and 1<abs(i-j)<n-1 and ring[j]=="H":
                    contacts += 1
    return contacts


def cost(a,b):
    i,p,f,l,t = a
    j,q,g,r,v = b
    table = ((0,-1,-1,0),(0,-1,0,1),(0,0,-1,1),(-1,-1,-1,1))
    value = table[p+2*q][i+2*j]
    if i+j==0:
        return value+(0,1,5)[f+g]
    return value+l*(2*j+v)+r*(2*i+t)


def can_hook(arc):
    return "H" in arc[3:-1:2] or "H" in arc[::-1][3:-1:2]


def directed(ring, order, p):
    n = len(ring)
    x = [i for i in order if i%2==p]
    y = [i for i in order[::-1] if i%2!=p]
    left = entries(ring,x,1)
    right = entries(ring,y,-1)
    used = set()
    value = 0
    for k in range(len(order)):
        l = [order[j] for j in range(k-len(y),k) if order[j]%2==p]
        r = [order[j] for j in range(k-1-len(y),k-1-len(order),-1) if order[j]%2!=p]
        assert len(l)==len(r)
        if not l:
            continue
        pairs = list(zip(l,r))
        before = ring[r[0]:]+ring[:r[0]+1]
        after = ring[l[-1]:]+ring[:l[-1]+1]
        credit = int(can_hook(before[:(l[0]-r[0])%n+1]))
        credit += can_hook(after[:(r[-1]-l[-1])%n+1])
        totals["cap credits"] += credit
        raw = 3*len(l)-1+credit
        run = 0
        for a,b in pairs:
            assert (a,b) not in used
            used.add((a,b))
            raw -= 2*int(abs(a-b) in (1,n-1))
            if a==l[-1]:
                break
            raw += cost(left[a],right[b])
            run = run+1 if left[a][-1] and right[b][-1] else 0
            if run>=4:
                raw += 2
                totals["solid windows"] += 1
        result = solver.schedule(ring,pairs)
        assert 2*result[0]>=raw,(ring,pairs,result,raw)
        points = solver.draw(ring,pairs[0],result)
        found = physical(ring,points)
        assert found>=result[0],(ring,pairs,result,points,found)
        totals["walks"] += 1
        totals["contacts"] += found
        value += raw
    assert len(used)==len(x)*len(y)
    return value


def mark(e,c,t):
    if e==0:
        return 0
    return max(0,e*(2*c+t-3*min(2,e))-2*min(2,e)*max(0,c-t-2))


def check(word):
    ring = solver.circle(word)
    order = [i for i,c in enumerate(ring) if c=="H"]
    x,y = sorted(([i for i in order if i%2==k] for k in range(2)),key=len,reverse=True)
    if not y or "P" not in ring:
        return
    n,m = len(x),len(y)
    h = n+m
    physical_lower = sum(directed(ring,order,p) for p in (0,1))
    left,right = entries(ring,x,1),entries(ring,y,1)
    (A,_,p,_,a),(B,_,q,_,v) = [map(sum,zip(*data.values())) for data in (left,right)]
    u = sum(c==ring[i-1]=="H" for i,c in enumerate(ring))
    b = sum(ring[i-2]=="P" and ring[i-1]==c=="H" for i,c in enumerate(ring))
    assert u==a+v+b
    w = h-A-B
    D = min(n-A,A-a)+min(m-B,B-v)
    R = min(p,q)
    H = p*(m-B-2)+q*(n-A-2)+3*p*q-8*R+4*int(p==q>0 and a+v>0)
    coarse = w-9+(4 if min(n-A,m-B)>=3 else 2)*int(a+v>0) if u+2*b<2*m else -6*b-12
    assert H>=coarse,(ring,H,coarse)
    M = mark(b-a+v,B,v)+mark(b+a-v,A,a)
    Z = max(0,u-7*b-8)**2
    Z = Z-Z%2 if b<=2 else max(0,Z-b*b)
    rhs = 2*(3*n*m+3*A*B-n*B-m*A+2*h-2*w-D-6*u-2*b+H)+M+Z
    assert physical_lower>=rhs,(ring,physical_lower,rhs,n,m,A,B,a,v,u,b,p,q,H,M,Z)
    if n==m==29 and word==("HP"*28+"H")*2:
        assert (physical_lower,rhs)==(6706,6676)
        old=rhs-M+sum(max(0,4*c-12-2*max(0,c-2)) for c in (A,B))
        assert old==6772>physical_lower
    totals["words"] += 1
    totals["seam "+str(len(ring)-len(word))] += 1
    if m>=26 and solver.dense(word) and u>=2 and b<=11 and n-m<8:
        ends = [sum(word[i]=="H" and i%2==k for i in (0,len(word)-1)) for k in range(2)]
        upper = min(2*word[k::2].count("H")+ends[k] for k in range(2))
        target = (3*upper+7)//8-int(len(ring)==len(word))
        assert rhs>4*h*(target-1),(word,rhs,target)
        totals["density"] += 1


def main():
    for n in range(1,12):
        for letters in product("HP",repeat=n):
            check("".join(letters))
    # Direct closures, both orientations of every interior HPH
    # face a mark. The old mark bound fails already for k=13.
    for k in (9,13,17,21,25,29,33,45):
        check(("HP"*(k-1)+"H")*2)
    rng = Random(125)
    for i in range(90):
        check("".join(rng.choices("HP",weights=(rng.randrange(1,25),4),
                                  k=rng.randrange(50,100))))
        check("P".join("H"*rng.randrange(2,27) for _ in range(rng.randrange(2,6))))
    for k in (26,30,34):
        for _ in range(12):
            # The shorter parity owns both ends. Also test tied counts.
            word = list("H"*(2*k+3))
            word[rng.randrange(2,2*k+1,2)] = "P"
            word[rng.randrange(2,2*k+1,2)] = "P"
            if word.count("P")==2:
                check("".join(word))
            width = rng.randrange(1,2*k)
            check("H"*width+"PP"+"H"*(2*k+6-width))
    # Equality example from SOLID_CAPS.md, with zero surplus in (1).
    example = "H"*21+"PPH"+"PH"*11+"PPPH"*8+"PPH"+"PH"*10+"PPPH"*8
    assert all(arm.count("H")==30 and sum(c==d=="H" for c,d in zip(arm,arm[1:]))==20
               for arm in (example[::2],example[1::2]))
    assert solver.dense(example)
    check(example)
    from solve import best
    from strip import score
    for w in (example, "H"*58, "H"*19+"PP"+"H"*39, "H"*14+"P"+"H"*33+"P"+"H"*6):
        assert solver.dense(w)
        smaller = min(w[::2].count("H"), w[1::2].count("H"))
        for routine in (solver.fold,best):
            assert 8*score(w,routine(w)) >= 3*(2*smaller+1+(w[::2].count("H")!=w[1::2].count("H")))
    print(dict(totals))


if __name__=="__main__":
    main()

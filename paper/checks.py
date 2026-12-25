"""Direct checks of the common geometry, the opening example and both viewers.
Requires Python 3.10+ with no external packages. No network or proof assistant.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
SOURCE = BASE / "source"


def squared(v):
    return sum(a*a for a in v)


def sub(v, w):
    return tuple(a-b for a,b in zip(v,w))


SQUARE, TRI, CUBIC, FCC = [
    frozenset(v for v in product(range(-1,2),repeat=dim) if squared(v) == n)
    for dim,n in [(2,1),(2,1),(3,1),(3,2)]
]
TRI = TRI | {(1,1),(-1,-1)}


def score(w, p, steps):
    assert set(w) <= {"H","P"} and len(w) == len(p) == len(set(p))
    assert all(sub(y,x) in steps for x,y in zip(p,p[1:]))
    if steps == FCC:
        assert all(sum(v)%2 == 0 for v in p)
    return {(i+1,j+1) for i,j in combinations(range(len(p)),2)
            if i+1<j and w[i] == w[j] == "H" and sub(p[i],p[j]) in steps}


def optimum(w, steps):
    """Exhaust all direction lists up to the symmetry of the first step."""
    first = min(steps)
    origin = tuple(0 for _ in first)
    # All four lattice automorphism groups are transitive on steps. In
    # triangular coordinates the map (x,y) -> (x-y,x) cycles the six steps.
    def visit(p, total):
        if len(p) == len(w):
            return total, 1
        best, count = 0,0
        for q in neighbors[p[-1]]:
            if q in p:
                continue
            gain = 0
            if w[len(p)] == "H":
                gain = sum(w[i]=="H" and p[i] in neighbors[q] for i in range(len(p)-1))
            value,num = visit(p+(q,), total+gain)
            best = max(best,value)
            count += num
        return best,count
    neighbors = {x: {tuple(a+b for a,b in zip(x,v)) for v in steps}
                 for x in product(range(1-len(w),len(w)),repeat=len(first))}
    return visit((origin,first),0)


def seven():
    body = (SOURCE/"introduction.tex").read_text().replace(r"\bar","-")
    table = body.split(r"$\HH_7$")[1].split(r"\bottomrule")[0]
    drawings = re.findall(r"\\miniword\{([^}]*)\}\{([^}]*)\}\{([^}]*)\}\{(\d+)\}",
                          (SOURCE/"seven.tex").read_text())
    assert len(drawings) == 4
    for name,steps,drawing in zip(["Square","Triangular","Cubic","FCC"],
                                  [SQUARE,TRI,CUBIC,FCC],drawings):
        word = "HHPHPHH"
        row = next(r for r in table.splitlines() if r.startswith(name+" &"))
        p = tuple(tuple(map(int, c.split(","))) for c in re.findall(r"\(([^)]+)\)",row))
        pairs = score(word,p,steps)
        pos,edges,label,n = drawing
        assert len(pos.split(",")) == 7 and name.lower() in label.lower()
        assert pairs == {tuple(map(int,t.split("/"))) for t in edges.split(",")}
        best,walks = optimum(word,steps)
        assert best == int(n) == len(pairs)
        print(name, "optimal score",best,"from",walks,"walks with first step fixed")


def local(steps, lam, kappa):
    crown = {p:{u for u in steps if u == p or sub(u,p) in steps} for p in steps}
    for p in steps:
        assert len(crown[p]) == lam+1
        assert max(len(crown[p]&crown[q]) for q in steps if q!=p)==kappa
        if steps == FCC:
            assert Counter((squared(sub(p,q)),len(crown[p] & crown[q]))
                           for q in FCC if q != p) == {(2,3):4,(4,2):2,(6,1):4,(8,0):1}
            # Every triangle through 0,p has exactly one fourth vertex.
            for q in crown[p]-{p}:
                assert sum(sub(u,p) in steps and sub(u,q) in steps for u in steps)==1
    count=0
    for k in range(len(steps)+1):
        for opposite in combinations(steps,k):
            o = set(opposite)
            for m in range(min(2,k)+1):
                for marks in combinations(o,m):
                    loss=k+kappa*(m==2)-sum(len(o&crown[p]) for p in marks)
                    assert loss>=0
                    if not loss:
                        assert o==set().union(*(o&crown[p] for p in marks))
                        if kappa and m==2:
                            assert sub(*marks) in steps
                    count+=1
    return count,crown


def ledger(w, path, steps, lam, kappa, crown):
    """Compute opposite sets on physical sites, including the vacant side."""
    S = len(score(w,path,steps))
    black = {p for c,p in zip(w,path) if c=='H'}
    opposites, marks = {}, {}
    def insert(t,x,y):
        t.setdefault(x,set()).add(sub(y,x))
    for v in black:
        for direction in steps:
            u=tuple(a+b for a,b in zip(v,direction))
            if u not in black:
                insert(opposites,v,u)
                insert(opposites,u,v)
    for x,y in zip(path,path[1:]):
        if (x in black)!=(y in black):
            insert(marks,x,y)
            insert(marks,y,x)
    losses={}
    for v,o in opposites.items():
        marked = marks.get(v,set())
        assert marked<=o
        losses[v]=len(o)+kappa*(len(marked)==2)-sum(len(o&crown[p]) for p in marked)
    h, a = len(black), len(re.findall("H+",w))
    m = sum(x!=y for x,y in zip(w,w[1:]))
    b = sum(x!=y!=z for x,y,z in zip(w,w[1:],w[2:]))
    D=sum(losses.values())
    fourU=(2*len(steps)-4)*h+4*a-(lam+2)*m+kappa*b
    assert D==fourU-4*S
    if lam==0:
        for c in (0,1):
            sites=set(path[c::2])&black
            ends=sum(v in sites for v in path[:1]+path[-1:])
            assert S==(len(steps)-2)*len(sites)+ends-sum(losses.get(v,0) for v in sites)
    if w.startswith("H") and w.endswith("H"):
        flags=[len(s) for s in w.split('H')[1:-1]]
        g=sum(x>0 for x in flags)
        ell=sum(x>=2 for x in flags)
        r=sum(x>0 and (i==0 or flags[i-1]==0) for i,x in enumerate(flags))
        assert (a,m,b)==(g+1,2*g,2*g-r-ell)
        if steps==TRI:
            assert fourU==8*h+4-2*(r+ell)
        if steps==FCC:
            assert fourU==20*h+4-2*g-3*(r+ell)
            price=29380*h+5876-2926*g-4338*r-4464*ell
            assert price-5876*S==1469*D+12*g+69*r-57*ell>=0
        return (g,ell,r),fourU,D,S


def examples():
    body=(SOURCE/"introduction.tex").read_text().split('HPHHHPH}')[1]
    p=tuple((int(x),int(y),0) for x,y in re.findall(r"\((-?\d+),(-?\d+)\)",body.split(r'\]')[0]))
    assert score('HPHHHPH',p,CUBIC)=={(1,4),(4,7)}
    assert optimum("HPHHHPH",CUBIC)==(2,2821)
    print("HPHHHPH has cubic optimum 2")
    for name,steps,lam,kappa in [('Square',SQUARE,0,0),('Triangular',TRI,2,2),
                                 ('Cubic',CUBIC,0,0),('FCC',FCC,4,3)]:
        count,crown=local(steps,lam,kappa)
        first=min(steps)
        origin=tuple(0 for _ in first)
        # Exhaust short walks, fixing the first edge, and every binary coloring.
        def visit(path):
            tests=0
            for letters in product('HP',repeat=len(path)):
                ledger(''.join(letters),path,steps,lam,kappa,crown)
                tests+=1
            if len(path)<4:
                for d in steps if len(path)>1 else [first]:
                    q=tuple(a+b for a,b in zip(path[-1],d)) if path else origin
                    if q not in path:
                        tests+=visit(path+(q,))
            return tests
        print(name,count,"local configurations and",visit(()),"colored walks")
    panels={p['panel']:p for p in json.loads((BASE/"output/viewers/fcc.json").read_text())}
    sites=[]
    for panel,answer in [('B',((8,1,8),321,145,44)),('C',((17,0,1),327,115,53))]:
        w=panels[panel]['word']
        path=tuple(map(tuple,panels[panel]['xyz']))
        sites.append([v for v,c in zip(path,w) if c=='H'])
        assert ledger(w,path,FCC,4,3,crown)==answer
    assert sites[0]==sites[1] and len(sites[0])==18
    assert sum(sub(x,y) in FCC for x,y in combinations(sites[0],2))==53
    print("FCC panels B and C have identical H sites and local losses 145 and 115")


def cuts():
    rows=[s for s in (SOURCE/"cuts.tex").read_text().splitlines() if s.startswith('$X_')]
    printed=[[int(re.search(r'\d',field)[0]) for field in row.split('&')[1:]] for row in rows]
    total=0
    for n in range(2,11):
        for word in product("XY",repeat=n):
            xs=[j for j in range(n) if word[j]=='X']
            ys=[j for j in range(n) if word[j]=='Y']
            p,q=len(xs),len(ys)
            if not p*q:
                continue
            pairs={}
            for j in range(n):
                left=[k%n for k in range(j,j+q) if word[k%n]=='X']
                right=[k%n for k in range(j-1,j-p-1,-1) if word[k%n]=='Y']
                assert len(left)==len(right)
                for x,y in zip(left,right):
                    assert (x,y) not in pairs
                    # Lift the cut to the interval [x-q+1,x] before using ranks.
                    start=j-n if x<j else j
                    assert x-q+1<=start<=x
                    assert ys.index(y)==(start-1-xs.index(x))%q
                    pairs[x,y]=j
            assert len(pairs)==p*q
            if ''.join(word)=='XYXXYXYX':
                assert printed==[[pairs[x,y] for y in ys] for x in xs]
            total+=1
    print(total,"two-type lists through length 10 and the printed cut table checked")


def viewers():
    root = BASE/"output/viewers"
    for name,steps,offset,number in [("cubic",CUBIC,1,"5.3"),("fcc",FCC,0,"6.1")]:
        html = (root/(name+".html")).read_text()
        assert "Figure "+number in html
        embed = re.search(r'<script [^>]*type="application/json"[^>]*>(.*?)</script>',html,re.S)
        data = json.loads((root/(name+".json")).read_text())
        assert embed and json.loads(embed[1]) == data
        assert len(data) == 3
        for a in data.values() if offset else data:
            p = tuple(map(tuple,a["points" if offset else "xyz"]))
            pairs = score(a["word"],p,steps)
            assert len(pairs) == len(a["contacts"])
            assert pairs == {(i+offset,j+offset) for i,j in a["contacts"]}
            print(name,len(p),"residues and",len(pairs),"contacts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    seven()
    examples()
    cuts()
    viewers()

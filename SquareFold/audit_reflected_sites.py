"""Check S76 with direct edge pairs, distinct failure witnesses and grid walks."""

from collections import Counter
from itertools import combinations, product
from random import Random

from bundles import schedule
from chain import plan
from check_chain import direct
from check_joined import recount
from check_tiles import check
from reflected_sites import axis, columns, counts, estimate, expected, threshold
from sparse import realize


def inventory(pos):
    # Number a directed H-list edge by the rank of its first endpoint.
    h = len(pos)
    color = [v%2 for v in pos]
    turn = [i for i in range(h) if color[i]!=color[(i+1)%h]]
    straight = set(range(h))-set(turn)
    short = {i for i in straight if pos[(i+1)%h]-pos[i]==2}
    corners = set()
    for i in turn:
        for j in turn:
            if color[i]==color[j]:
                continue
            if (i-1)%h in short and (j+1)%h in turn:
                corners.add((i,j,color[i]))
            if (i+1)%h in short and (j-1)%h in turn:
                corners.add((i,j,color[(i+1)%h]))
    flips = {tuple(sorted((i,j))) for i,j in combinations(turn,2) if color[i]!=color[j]}
    direct_pairs = {tuple(sorted((i,j))) for i,j in combinations(straight,2)
                    if color[i]!=color[j]}
    equal = sum((u in short)==(v in short) for u,v in direct_pairs)
    return corners,flips,direct_pairs,equal


def ledger(pos, s, available, flips, direct_pairs):
    h = len(pos)
    # Reconstruct the involution on ranks with one oriented representative.
    rev = [(s-i)%h for i in range(h)]
    start = next(i for i,j in enumerate(rev) if (i-j)%h==s%2
                 and (2*i-s)//h==0)
    row = []
    i = start
    while True:
        j = rev[i]
        row.append((i,j))
        if i==j and len(row)>1 or (i+1)%h==j:
            break
        i = (i+1)%h
    assert [(pos[i],pos[j]) for i,j in row]==columns(pos,s)
    a,b = zip(*row)
    col = [(pos[i]%2,pos[j]%2) for i,j in row]
    indices = [k for k,(u,v) in enumerate(col) if u!=v]
    for k in range(len(row)-1):
        pair = tuple(sorted((a[k],b[k+1])))
        if col[k]==col[k+1] and col[k][0]!=col[k][1]:
            direct_pairs.remove(pair)
        if (col[k][0]==col[k][1] and col[k+1][0]==col[k+1][1]
                and col[k][0]!=col[k+1][0]):
            flips.remove(pair)
    paid = 0
    for i,j in zip(indices,indices[1:]):
        changes = [k for k in range(i+1,j-1) if col[k]!=col[k+1]]
        if not changes:
            continue
        keys = []
        for direction in (1,-1):
            u,v,k = ((i,i+1,changes[0]) if direction>0 else (j,j-1,changes[-1]))
            face = 0 if col[u][0]==col[v][0] else 1
            edge = (a[k],b[k+1])
            if abs(pos[row[u][face]]-pos[row[v][face]])!=2:
                break
            if k!=min(u,v)+direction:
                break
            keys.append((edge[face],edge[1-face],col[v][0]))
        if len(keys)==2:
            if (col[i][0]==col[i+1][0]) == (col[j][0]==col[j-1][0]):
                for key in keys:
                    available.remove(key)
                paid += 1
    return paid


def example(word, pos, c, literal=True):
    if len({i%2 for i in pos})<2:
        return
    (a,r,A,u,f),(m,_,B,v,g) = counts(pos)
    h = m+a
    assert all(word[i]=="H" for i in pos)
    # The proof counts only selected H's. Recount on the original walk.
    circle = word_at(pos).ljust(len(word)+2+len(word)%2,"P")
    keys,changes,straight,equal = inventory(pos)
    assert len(keys)==f*u+g*v
    assert len(changes)==r*r and len(straight)==(a-r)*(m-r)
    assert equal==A*B+(a-r-A)*(m-r-B)
    paid = total = 0
    stats = Counter()
    base = {tuple(sorted((i,j))) for i,j in combinations(pos,2) if (i-j)%2}
    best = 0
    for s in range(h):
        for i,j in columns(pos,s):
            if (i-j)%2:
                base.remove(tuple(sorted((i,j))))
        pairs,st = axis(pos,s)
        assert st["miss"]==ledger(pos,s,keys,changes,straight),(word,pos,s,st)
        assert len(pairs)==st["base"]+st["changes"]
        assert all((i-j)%2 for i,j in pairs)
        ranks = [pos.index(i) for i,j in pairs]+[pos.index(j) for i,j in reversed(pairs)]
        assert len(set(ranks))==len(ranks)
        assert sum((j-i)%h for i,j in zip(ranks,ranks[1:]+ranks[:1]))==h
        stats.update(st)
        val = schedule(circle,pairs)[0]
        assert sum(val)>=expected(st),(word,pos,s,pairs,val,st)
        total += sum(val)
        paid += expected(st)
        best = max(best,*val)
        if literal:
            for t in (0,1):
                val,moves = schedule(circle,pairs,trace=t)
                f0 = 3
                for z in moves:
                    check(z,f0)
                    f0 = z.free
                contacts = recount(word,realize(len(word),pairs,moves))
                assert len(contacts)>=val[t]
                assert all(tuple(sorted(e)) in contacts for e in pairs)
                c["axis walks"] += 1
        c["axes"] += 1
    assert not base and not changes and not straight
    assert stats["same"]==equal and paid == estimate(pos)+len(keys)
    assert total>=estimate(pos)>=2*a*m+2*h*(r-1)+r*r
    if 3*r<=m:
        assert 2*estimate(pos)>=4*a*m+4*h*(r-1)+3*r*r
    if literal:
        v0,p0,steps = plan(word,extended=True)
        assert v0>=best,(word,v0,best)
        assert len(recount(word,realize(len(word),p0,steps)))>=v0
        c["covered by search"] += 1
    c["changes"] += stats["changes"]
    c["miss"] += stats["miss"]
    c["selections"] += 1


def far_check(w, c):
    value,pairs,moves = plan(w,extended=True)
    assert value==direct(w,extended=True)
    old = plan(w)[0]
    assert value>=old
    if pairs:
        assert len(recount(w,realize(len(w),pairs,moves)))>=value
    c["optimizer comparisons"] += 1
    c["extended gains"] += value>old
    c["far hooks"] += sum(t.kind=="hook" for t in moves)


def word_at(pos):
    chosen = set(pos)
    return "".join("H" if i in chosen else "P" for i in range(pos[-1]+1))


def test():
    c = Counter()
    for h in range(2,11):
        for gaps in product((2,3,4),repeat=h-1):
            pos = [0]
            for gap in gaps:
                pos.append(pos[-1]+gap)
            example(word_at(pos),pos,c,h<=7)
    print(c,flush=True)
    for n in range(1,12):
        for letters in product("HP",repeat=n):
            far_check("".join(letters),c)
    for gaps in product((1,2,3,4,5,6),repeat=5):
        far_check("H"+"".join("P"*(g-1)+"H" for g in gaps),c)
    rng = Random(7605)
    reset = "PHPPHPHPHPPPPHPHPHPHPHPPPPHPPPPPPPPPPPPHPPPHPHPPPHPPH"
    assert plan(reset, extended=True)[0]>=9
    far_check(reset,c)
    for trial in range(260):
        pos = [rng.randrange(3)]
        for _ in range(rng.randrange(10,68)):
            pos.append(pos[-1]+rng.choice((2,2,3,3,4,5,rng.randrange(2,14))))
        w = word_at(pos)
        if trial%2:
            w = "".join("H" if rng.randrange(10)==0 else z for z in w)
        example(w,pos,c)
        if trial%4==0:
            far_check(w[:58],c)
    print(c,flush=True)
    for m in range(17,100001):
        r = threshold(m)
        assert (30*r+40*m-33)**2>2200*m*m>(30*(r-1)+40*m-33)**2
        for a in (m,m+1,5*m):
            h = a+m
            goal = (3*(2*m+1+(a!=m))+7)//8
            for k in (r,m//3+1,m):
                z = 4*a*m+4*h*(k-1)+(3 if 3*k<=m else 2)*k*k
                assert z>4*h*(goal-1)
                c["thresholds"] += 1
    print(c)


if __name__=="__main__":
    test()

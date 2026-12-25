"""S142. Recover eleven pairs in actual layouts and test the 28,30 solver."""
from random import Random
from itertools import combinations
import swing
from pathlib import Path
from audit_blocked import matches,exercise
from audit_concentration import check_walk,C
from audit_retain import tables,short
from concentration import improve
from solve import best
from matched_edges import candidate
from sparse import ceiling


def repairs(rng):
    base=Path(".scratch/s142/eleven").read_text().splitlines()
    assert len(base)==69768
    for count,centers in ((12,26),(13,23)):
        words=set()
        for w in rng.sample(base,len(base)):
            for _ in range(count-11):
                pos=rng.randrange(len(w))
                w=w[:pos]+"X"+w[pos:]
            if not matches(w,11):
                words.add(w)
            if len(words)>=12:
                break
        assert len(words)==12
        for w in sorted(words):
            for t in range(4):
                exercise(w,rng,t,11,2,centers)
    assert C["inside"] and C["both"] and C["across"] and C["need 1"]
    print("graph checks",dict(C),flush=True)


def hard_case():
    # The five indicated doubles are flanked on both sides.
    s="XXXXXXXXXXYYYYYXYYXYXYYYYYY"
    flanked={16,17,19,21,22}
    x,units=set(),{}
    for i,t in enumerate(s):
        pos=10*i+2
        if t=="X":
            x.add(pos)
        else:
            units[i]={pos+1} if i in (10,11) else {pos+1,pos+3}
            if i in flanked:
                x.update((pos,pos+4))
    assert len(x)==23 and len(units)==14 and sum(map(len,units.values()))==26
    hits={v:{i for i,g in units.items() if g.intersection((v-1,v+1))} for v in x}
    blocked={v for v in x if hits[v]}
    assert len(blocked)==10
    def recover(use):
        omit=set().union(*(hits[v] for v in use))
        left=x-blocked|set(use)
        right=[g for i,g in units.items() if i not in omit]
        order=sorted([(u,"X") for u in left]+[(min(g),"Y") for g in right])
        return "".join(c for _,c in order),left.union(*right)
    assert recover([])[0]==s and not matches(s,11)
    assert all(not matches(recover([v])[0],11) for v in blocked)
    full=x.union(*units.values())
    def word(sites):
        return "".join("H" if i in sites else "P" for i in range(max(full)+1))
    for pair in combinations(sorted(blocked),2):
        order,sites=recover(pair)
        if matches(order,11):
            w=word(sites)
            assert "HH" not in w
            value,plan=swing.search(w)
            assert value>=42
            walk=swing.fold(w,plan)
            assert check_walk(word(full),walk)>=check_walk(w,walk)>=21
            C["need 2"]+=1
    assert C["need 2"]


def physical(rng):
    for t in range(32):
        colors=[0]*26+[1]*30
        rng.shuffle(colors)
        if t<4:
            colors.sort()
        if t in (4,5):
            colors=[1,0]*26+[1]*4
        w="H"
        for p in colors+[0]:
            w+="P"*((len(w)-p)%2+2*rng.randrange(1+t%4))+"H"
        assert ceiling(w)==58 and [w[i::2].count("H") for i in (0,1)]==[28,30]
        if "H"*24 in w:
            C["long block"]+=1
        for word in (w,"PP"+w[::-1]+"PP"):
            assert check_walk(word,improve(word,[(i,0) for i in range(len(word))]))>=21
            assert check_walk(word,candidate(word,request=(30,21)))>=21
            C["solver steps"]+=1
            C["direct"]+=1
        if t in (0,4,18,31):
            assert check_walk(w,best(w))>=21
            C["full solver"]+=1
    assert C["long block"]
    print("all walks",dict(C))


if __name__=="__main__":
    rng=Random(142)
    tables(20)
    short()
    repairs(rng)
    hard_case()
    physical(rng)

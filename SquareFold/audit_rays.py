"""S138. Independent projections, opposite recurrences and physical walks."""
from itertools import combinations, product
from random import Random
from subprocess import check_output
from check_universal import verify_walk
from sublist import sublist


def test_split():
    def contains(x,y):
        it=iter(x)
        return all(c in it for c in y)
    count=0
    for n in range(3,14):
        for w in product("01",repeat=n-1):
            w="".join(w)+"1"
            a,b=w.count("0"),w.count("1")
            for i in range(1,a+1):
                for j in range(2,b+1):
                    assert (contains(w,"0"*i+"1"*j) or
                            contains(w,"1"*(b-j+1)+"0"*(a-i+1)+"1"))
                    count+=1
    print("suffix tests",count)


def labels(rng):
    # Fix the first parity. Include every spacing label for up to eight sites.
    for m in range(2,5):
        for odd in combinations(range(1,2*m),m):
            color=[int(i in odd) for i in range(2*m)]
            alph=["13" if x!=y else "024" for x,y in zip(color,color[1:]+[0])]
            yield from map("".join,product(*alph))
    for m in range(5,33):
        for _ in range(96):
            c=[0,1]*m
            rng.shuffle(c)
            yield "".join(rng.choice("13" if x!=y else "024") for x,y in zip(c,c[1:]+c[:1]))


def check(orders):
    forward=list(map(int,check_output([".scratch/probe_rays"],
                text=True,input="\n".join(orders)+"\n").split()))
    reverse=list(map(int,check_output([".scratch/replay_rays","links"],
                text=True,input="".join("R "+s+"\n" for s in orders)).split()))
    assert len(forward)==len(reverse)==len(orders)
    for s,x,y in zip(orders,forward,reverse):
        assert x==y,(s,x,y)
    return forward


def draw(s,lower,rng):
    places=[i+1 for i,c in enumerate(s) if c in "034"]
    assert places
    for expanded in (0,1):
        cut=rng.choice(places)
        w=s[cut:]+s[:cut]
        lengths=[int(c) or 2 for c in w]
        if w[-1]=="0": lengths[-1]=4
        if expanded:
            for i,c in enumerate(w):
                if c in "034": lengths[i]+=2*rng.randint(1,7)
        pad=2+expanded
        padded="".join("H"+"P"*(l-1) for l in lengths)
        assert padded.endswith("P"*pad)
        word=padded[:-pad]
        assert word[::2].count("H")==word[1::2].count("H")==len(s)//2
        if expanded:
            word="".join("H" if rng.randrange(15)==0 else c for c in word[::-1])
        score=verify_walk(word,sublist(word))
        assert score>=lower,(s,word,score,lower)
        yield score


def verify():
    test_split()
    rng=Random(138)
    orders=list(labels(rng))
    small=sum(len(s)<=8 for s in orders)
    # This exact label sequence failed the old j=26 leaf test.
    example="2224222422242232222222111111111111111111111122222223"
    orders.append(example)
    result=check(orders)
    print("recurrences",len(result),"exhaustive",small,"example",result[-1])
    assert result[-1]==28
    cases=[len(orders)-1]
    for lo,hi,k in ((0,small,200),(small,len(orders)-1,120)):
        cases.extend(rng.sample([i for i in range(lo,hi) if set(orders[i]) & set("034")],k))
    scores=[v for i in cases for v in draw(orders[i],result[i],rng)]
    print("physical walks",len(scores),"contacts",sum(scores),"example",scores[:2])


if __name__=="__main__":
    verify()

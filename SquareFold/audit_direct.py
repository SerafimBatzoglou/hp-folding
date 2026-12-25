"""Exercise the proof algorithm. Independent index-pair scoring, no optimizer."""
from collections import Counter
from pathlib import Path
from random import Random

from check_universal import verify_walk
from direct_fold import candidates,fold,request
from strip import score


def recount(word,path):
    n=verify_walk(word,path)
    assert n==score(word,path)
    return n


def population(m,M,rng,pad=0):
    n=M+pad
    w=["P"]*(2*n)
    for p,count in enumerate((m,M)):
        for i in rng.sample(range(n),count):
            w[2*i+p]="H"
    return "".join(w)[::rng.choice((1,-1))]


def verify():
    rng=Random(690200)
    assert fold("")==[]
    short=0
    for n in range(1,16):
        opt=Path(f".scratch/table{n}").read_bytes()
        assert len(opt)==1<<n
        for mask,v in enumerate(opt):
            word="".join("H" if mask>>i&1 else "P" for i in range(n))
            value=recount(word,fold(word))
            assert 3*v<=8*value and value<=v,(word,v,value)
            short+=1
    print("exact comparisons",short,flush=True)

    selections=Counter()
    for U in range(61,905):
        m,M=(U-1)//2,U//2
        for word in ("H"*m+"HP"*(M-m)+"H"*m,
                     population(m,M,rng,3)+"P",
                     population(m,M+17*(m!=M),rng,9)):
            # The first pattern has 2m H's plus one extra on departure from a tie.
            assert sorted(word[p::2].count("H") for p in (0,1))[0]==m
            sites,goal,ends=request(word)
            limit=min(2*word[p::2].count("H")+sum(word[i]=="H" and i%2==p
                      for i in [0,len(word)-1]) for p in (0,1))
            assert 200*(goal or 21)>=69*limit
            c=sites.count("H")+1
            assert all(h=="P" or w=="H" for h,w in zip(sites,word))
            assert not goal or sorted(sites[p::2].count("H") for p in (0,1))==[(c-1)//2,c//2]
            assert not goal or c not in (61,67) or ends and sites==word
            selections[c]+=1
    print("selection checks",sum(selections.values()),flush=True)

    attempts=Counter()
    for U in list(range(61,103))+[116,145,174,258,490,899,900,901,902]:
        m,M=(U-1)//2,U//2
        examples=["H"*(U-1),population(m,M,rng,1+m//2)]
        if U<103:
            examples.extend([population(m,M+12*(m!=M),rng,pad) for pad in (0,m,2*m)])
        if U in (61,67):
            v=list(population(m-1,m-1,rng,7))
            examples.extend(["H"+"".join(v)+"H","P"+"".join(v)+"PHH"])
        for word in examples:
            sites,goal,ends=request(word)
            v=recount(word,fold(word))
            assert v>=(goal or 21)
            attempts["driver"]+=1
            if goal and U<=116:
                values=[]
                for i,path in enumerate(candidates(sites,True)):
                    values.append(recount(sites,path))
                    attempts["all plans"]+=1
                if ends:
                    values.append(recount(sites,ends(sites)))
                assert max(values)>=goal
    for m in range(7,31):
        for extra in (0,8,21):
            word=population(m,m+extra,rng,10)
            assert recount(word,fold(word))>=min(21,(6*m+13)//8)
            attempts["small populations"]+=1
    print("additional walks",dict(attempts))


if __name__=="__main__":
    verify()

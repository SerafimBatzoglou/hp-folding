"""Replay using edge types, the smallest sufficient populations and integer expansion."""
from collections import Counter
from replay_retain_counts import load_edges
from replay_lift import compare


def expr(*terms):
    # Sum of products of affine forms in m-450 and 2b-L, clearing 100^2.
    out=Counter()
    for weight,*factors in terms:
        block={(0,0):weight}
        for factor in factors:
            state=Counter()
            for (r,k),a in block.items():
                for (i,j),b in zip(((0,0),(1,0),(0,1)),factor):
                    if b:
                        state[r+i,k+j]+=a*b
            block=state
        out.update(block)
    return dict(sorted(out.items()))


def verify():
    for n,l in ((450,450),(450,451),(451,450)):
        N,L,m=(n,1,0),(l,1,0),(450,1,0)
        T,s=(69*(n+l+1)+100,138,0),(l,1,1)
        e=(100*(2*l)-T[0],62,100)
        values=expr((200,N,L,e),(400,m,e),(-24800,e),(-1,T,s,e),
                    (-100,s,s,T),(10000,s,s,s))
        print((n,l),values,flush=True)
        assert len(values)==10 and min(values.values())>0
    # Group by the score permitted to a failing fold. The unpadded
    # end comparison on an actual tie cannot be transferred by deletion.
    requests=set()
    for U in range(900,60,-1):
        allowed=(69*U-1)//200
        v=U
        while v>61 and 69*(v-1)>200*allowed and v-1 not in (61,67):
            v-=1
        i,j=(v-1)//2,v//2
        assert i<=(U-1)//2 and j<=U//2 and (v not in (61,67) or v==U)
        requests.add((i,j,allowed+1))
    assert len(requests)==292
    compare(sorted(requests,reverse=True),limit=42,coarse=load_edges(42),
            retighten=True,direct=True)


if __name__=="__main__":
    verify()

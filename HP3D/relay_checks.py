"""Independent geometry, objective, and adaptive prefix checks for RELAY.md."""
from collections import Counter
from itertools import product
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from charged import parameters
from fold import gap
from patterns import adj,edges,crossing
from policy import ROOT
from ray_checks import check_ladder,disjoint,ZERO
from relay import library,values,row,join,top,plan,assemble,relay
from terrace_checks import check
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def geometry(out,deep=False,with_prices=True):
    lib=library(deep)
    n=len(lib)
    assert n==(113 if deep else 93)
    print(n,file=out)
    bar=tuple(product(range(3),range(2),(0,)))
    assert edges(bar)==9 and crossing(bar,bar)==13
    stats=Counter()
    extras=[[],[]]
    for j,(width,shape,paths) in enumerate(lib):
        assert width in (3,4) and 3<=len(shape)<=14 and paths
        print(len(shape),len(paths),*sorted(paths),file=out)
        for phase in (0,1):
            expected={((width-1-x+y if phase else x),-y,0) for x,y in shape}
            assert {p for p in expected if p[1]==0}=={(x,0,0) for x in range(width)}
            extra=tuple(sorted(expected-set(bar)))
            extras[phase].append(extra)
            assert len(extra)<=11 and crossing(bar,extra)<=3 and crossing(extra,bar)<=3
            assert crossing(bar,extra)+crossing(extra,bar)<=4
            for flags in paths:
                p,r=row(j,flags,phase,0,deep)
                assert len(p)==len(expected) and set(p)==expected
                assert p[0]==(phase*(width-1),0,0)
                assert p[-1]==((1-phase)*(width-1),0,0)
                assert flags==sum(1<<k for k,s in enumerate(r) if s)
                stats['ladders']+=check(p,r,0)
                stats['sides']+=1
    for phase in (0,1):
        # In the even phase the fictitious previous shape 0 is empty off the bar.
        assert extras[phase][0]==()
        for i,(old,_,_) in enumerate(lib):
            prev=extras[1-phase][i]
            scores=[]
            for j,(new,shape,_) in enumerate(lib):
                if phase and old<new:
                    assert values(phase,deep)[j][i] is None
                    scores.append(-1)
                    continue
                q=extras[phase][j]
                # All interactions in the same plane, and both neighboring bars.
                inside=edges(bar+q)-edges(bar)
                b=(11+inside+crossing(q,bar)+crossing(bar,q)
                   +crossing(prev,q)-len(shape))
                assert 0<=b<=53 and crossing(prev,q)<=33
                assert b==values(phase,deep)[j][i]
                scores.append(b)
                stats['transitions']+=1
            print(*scores,file=out)
    assert max(crossing(q,bar) for seq in extras for q in seq)+max(
        crossing(bar,q) for seq in extras for q in seq)<=4
    for x,y in ((0,0),(2,2),(3,3),(3,2)):
        p,q=(x,0,0),(y,0,1)
        u=(1 if x else -1,0,0)
        spec=join(p,q,u)
        pairs={m:gap(m,*spec) for m in range(6)}
        assert adj(p,q) and pairs[1][0] in pairs[2]
        rays=check_ladder(p,q,pairs)
        assert disjoint(*rays)
        for (a,d),v in zip(rays,(p,q)):
            assert d==u and a==tuple(i+j for i,j in zip(v,d))
        stats['joins']+=1
    for t in range(6,29):
        p,r=top(t,1)
        assert len(p)==t and all(c>=1 for a,b,c in p)
        check([(0,0,0)]+p+[(2,1,0)],r)
        # At z=0 these two rays point away from both half bars.
        assert r[0][1]==(-1,0,0) and r[0][-1]==(-1,0,0)
        assert r[-1][2]==(3,1,0) and r[-1][-1]==(1,0,0)
        assert all(a[2]>=1 and b[2]>=1 and not u[2] for _,a,b,u in r[1:-1])
        stats['caps']+=1
    if with_prices:
        labels=(ROOT/('deep_labels.txt' if deep else 'relay_labels.txt')).read_text()
        nums=list(map(int,labels.split()))
        assert (len(nums),min(nums),max(nums))==((3616,209,1616) if deep else (2976,494,1835))
        out.write(labels)
    print(dict(stats),flush=True)


def forward(gs,deep=False):
    # Propagate exact unpenalized scores without stopping at h. Compare
    # different terminal offsets only after completing the forward pass.
    h=len(gs)+1
    tab=[{} for _ in range(h+12)]
    tab[0][0,0]=0
    for s,entries in enumerate(tab):
        if not entries:
            continue
        for j,(_,shape,paths) in enumerate(library(deep)):
            k=len(shape)
            if s+k>=len(tab):
                continue
            x=sum(1<<i for i,g in enumerate(gs[s:s+k-1]) if g)
            if x not in paths:
                continue
            group=tab[s+k]
            for (p,i),old in entries.items():
                cost=values(p%2,deep)[j][i]
                key=((p+1)%4,j)
                if cost is not None and group.get(key,-1)<old+cost:
                    group[key]=old+cost
    return max(3*score-8*d for d,entry in enumerate(tab[h:])
               for (p,j),score in entry.items() if p==2)


def objective(deep=False):
    rng=Random(323245)
    for h in range(1,73):
        gs=[rng.randrange(2) for _ in range(h-1)]
        prev=size=b=0
        for p,(j,x) in enumerate(plan(gs,deep)):
            k=len(library(deep)[j][1])
            assert x==sum(1<<i for i,g in enumerate(gs[size:size+k-1]) if g)
            b+=values(p%2,deep)[j][prev]
            size+=k
            prev=j
        assert (p+1)%4==2 and h<=size<=h+11
        assert 3*b-8*(size-h)==forward(gs,deep)
    print('72 forward optimizer checks',flush=True)


def physical(deep=False):
    rng=Random(796442)
    stats=Counter()
    for h in (141,144,156,175,211,339,501,707):
        for motif in ([0],[1],[3],[0,1,3,0,0,5],[0]*12+[1]*6+[2]*4,None):
            if motif:
                gs=[motif[i%len(motif)] for i in range(h-1)]
            else:
                gs=[rng.choice([0,0,0,1,2,7,33]) for i in range(h-1)]
            s='PPPH'+''.join('P'*m+'H' for m in gs)+'PPPP'
            _,g,r,l=parameters(s)
            path=relay(s,deep)
            val=audit(s,path)
            schedule=plan(gs,deep)
            a,b=assemble(schedule,deep)
            assert len(a)==len(b)+1
            d=len(a)-h
            assert 0<=d<=11 and len(schedule)%4==2
            raw=0
            prev=0
            for i,(j,x) in enumerate(schedule):
                raw+=values(i%2,deep)[j][prev]
                prev=j
            assert val>=raw+g-160-11*d
            if deep:
                assert 300*raw>=3*(360*h-154*g-61*r-8200)+800*d
                assert 100*val>=360*h-54*g-61*r-33400
                stats['deep rows']+=sum(j>=93 for j,x in schedule)
            else:
                assert 300*raw>=3*(356*h-153*g-60*r-11000)+800*d
                assert 100*val>=356*h-53*g-60*r-36200
            stats['walks']+=1
            stats['beads']+=len(path)
            stats['wide rows']+=sum(library(deep)[j][0]==4 for j,x in schedule)
    print(dict(stats),flush=True)


def main(deep=False):
    (ROOT/'.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'.scratch') as d:
        with open(d+'/input','w') as f:
            geometry(f,deep)
        exe=d+'/replay'
        run(['clang++','-std=c++17','-Wall','-Wextra','-O3',
             str(ROOT/'relay_replay.cpp'),'-o',exe],check=True)
        with open(d+'/input') as f:
            run([exe,'deep'] if deep else [exe],check=True,stdin=f)
    objective(deep)
    physical(deep)


if __name__=='__main__':
    main()

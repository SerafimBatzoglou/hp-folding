"""Check the full catalogue, unbounded ladders, terminal loss and four certificates."""
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run,DEVNULL
from tempfile import TemporaryDirectory
from collections import Counter
import sys

from fold import score,wide,split
from patterns import adj
from ray_checks import disjoint, ZERO, advance
from terraces import catalogue,sites,embed,write_game
from two_ends import TARGETS,side,cap,two_ends,solve
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def check(path,specs,upper=None):
    assert len(path)==len(specs)+1
    objects=[(p,ZERO) for p in path]
    count=0
    for p,q,s in zip(path,path[1:],specs):
        if s is None:
            assert adj(p,q)
            continue
        one,a,b,u=s
        assert one in (a,b) and adj(one,p) and adj(one,q)
        assert adj(a,p) and adj(b,q) and adj(a,b) and adj(u,ZERO)
        assert adj(advance(a,u),b) or adj(advance(b,u),a)
        for r in (a,b):
            if upper is not None:
                assert r[2]==p[2] and u[2]==0
                if upper:
                    assert r[1]>1 and u[1]>=0
                else:
                    assert r[1]<0 and u[1]<=0
            objects.append((r,u))
        count+=1
    assert all(disjoint(x,y) for x,y in combinations(objects,2))
    return count


def local():
    cat=catalogue()
    stats=Counter()
    assert len(cat)==46 and cat[0][0]==0
    for j,(key,d) in enumerate(cat):
        k=3+key.bit_count()
        for upper in (0,1):
            for ph in (0,1):
                expected={embed(p,ph,upper,ph) for p in sites(key)}
                for flags in d:
                    p,r=side(j,flags,ph,upper)
                    assert set(p)==expected and len(p)==k
                    assert 0<=flags<(1<<(k-1))
                    assert flags==sum(1<<i for i,s in enumerate(r) if s)
                    assert p[0]==(2*ph,upper,ph) and p[-1]==(2-2*ph,upper,ph)
                    stats['ladders']+=check(p,r,upper)
                    stats['sides']+=1
    losses=[0]*len(TARGETS)
    for ph in (0,1):
        bar=[(i,j,ph-1) for i in range(3) for j in (0,1)]
        for t in range(2,26):
            p,r=cap(t,ph)
            assert len(p)==t and p[0]==(2*ph,0,ph) and p[-1]==(2*ph,1,ph)
            assert all(q[2]>=ph for q in p)
            assert all(s is not None and s[3][2]==0 and s[1][2]>=ph and s[2][2]>=ph for s in r)
            check(p,r)
            # Incoming bridge rays in the terminal plane are free.
            dx=1 if ph else -1
            for y in (0,1):
                lane=((2*ph+dx,y,ph),(dx,0,0))
                assert all(disjoint(lane,(q,ZERO)) for q in p)
                assert all(disjoint(lane,(a,s[3])) for s in r for a in s[1:3])
            e=sum(adj(a,b) for i,a in enumerate(p) for b in bar+p[:i])
            for i,(A,B,C) in enumerate(TARGETS):
                losses[i]=max(losses[i],A*t-C*(e-t+1))
            stats['caps']+=1
    assert losses==[3750,1775],losses
    # All-XYZ score at h+12 is the score at h plus 32 once h>=6.
    for h in range(6,18):
        s='H'*h
        assert 3*audit(s,wide(s,lambda *_:'XYZ'))>=8*h-48
    print(dict(stats),'cap losses',losses,flush=True)


def physical():
    rng=Random(33463)
    total=0
    for h in list(range(2,60))+[75,100,200,370]:
        for unit in ([0],[1],[2],[31],[2,2,2,2]+[0]*10,None):
            gaps=[unit[i%len(unit)] if unit else rng.choice([0,0,0,1,2,25,31])
                  for i in range(h-1)]
            s='PPH'+''.join('P'*i+'H' for i in gaps)+'PPP'
            g=sum(bool(x) for x in gaps)
            for target,loss in zip(TARGETS,[53,51]):
                w=two_ends(s,target)
                val=audit(s,w)
                assert score(s,w)==val
                A,B,C=target
                if h>=26:
                    assert C*(val+loss)>=A*h+B*g
                total+=1
    print(total,'end-to-end walks',flush=True)


def full(targets=TARGETS,bounds=((1330,574),(1670,834)),charged=False):
    root=Path(__file__).resolve().parent
    scratch=root/'.scratch'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as folder:
        d=Path(folder)
        for exe in ['terrace_game','terrace_replay','slabs']:
            run(['clang++','-std=c++17','-O3','-Wall','-Wextra',root/(exe+'.cpp'),
                 '-o',d/exe],check=True)
        run([d/'slabs','extended','terraces']+(['charged'] if charged else []),stdout=DEVNULL,check=True)
        assert 9*4201>600*(53*3+2)//3
        for upper in (0,1):
            with (d/'input').open('w') as f:
                write_game(f,upper)
            for i,target in enumerate(targets):
                args=list(map(str,target[:3]))
                extra=list(map(str,target[3:]))
                bound=bounds[upper][i]
                with (d/'input').open() as f:
                    run([d/'terrace_game','15',*args,'150',d/'table',*extra],stdin=f,check=True)
                with (d/'input').open() as f:
                    run([d/'terrace_replay',str(upper),*args,str(bound),d/'table',*extra],
                        stdin=f,check=True)
                (d/'table').unlink()


if __name__=='__main__':
    local()
    if '--full' in sys.argv:
        full()
    physical()
